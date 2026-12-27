import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s27871 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954862082686615563) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 7896044232040197341236) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 792708304429285384) (lf 48933703852041) (lf 48933703852041)) (node (lf 110621361578709332299202606) (lf 999900278654697492) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1155211) (lf 1035944471588290644) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 1117009263874179126) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461164236816) (lf 765686710423339016) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13872496543862660726840) (lf 891795196571336726) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14161240211) (lf 7896017197248293535772) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1080973869248675912) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 6272568601973985820684) (lf 6510288981) (lf 6510288981)) (node (lf 3375405) (lf 8191120070829955956772) (lf 3375405) (lf 3375405))) (node (node (lf 121506840682651) (lf 810742497369554988) (lf 121506840682651) (lf 121506840682651)) (node (lf 55530505183301) (lf 1117010363385905238) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 765694402843820052) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359079) (lf 909820588586516522) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335431) (lf 109960223064118) (lf 1335431) (lf 1335431)) (node (lf 3825524773) (lf 954862083492184116) (lf 3825524773) (lf 3825524773)) (node (lf 13893214411) (lf 675614716265152520) (lf 13893214411) (lf 13893214411)) (node (lf 7583965233) (lf 6979977236) (lf 7583965233) (lf 7583965233))) (node (node (lf 7526974222789667537028) (lf 131950455947360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 1117018059967332406) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 7305766411889671651336) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040481) (lf 6272631660065350516762) (lf 1040481) (lf 1040481))) (node (node (lf 2214780949) (lf 7822257242551085383708) (lf 2214780949) (lf 2214780949)) (node (lf 16644513972) (lf 954875277631717452) (lf 16644513972) (lf 16644513972)) (node (lf 136354006204616) (lf 6493974566855176880140) (lf 136354006204616) (lf 136354006204616)) (node (lf 3424567) (lf 882795692287361060) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 8412553061706957799468) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 1117018059967332448) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 84667764260884) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506547) (lf 882806689014251576) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630683653) (lf 918836587893719098) (lf 4630683653) (lf 4630683653)) (node (lf 7046897713) (lf 1116991671688233012) (lf 7046897713) (lf 7046897713)) (node (lf 121509793800333) (lf 7969714090555602108424) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 6272631657866327261206) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 1117019160754192486) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 954865382027067450) (lf 11879702701) (lf 11879702701)) (node (lf 103367511405016791359471638) (lf 8191246156226359771144) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211535) (lf 7453232291282698944544) (lf 3211535) (lf 3211535))) (node (node (lf 3825475593) (lf 954848889352650780) (lf 3825475593) (lf 3825475593)) (node (lf 69823216705591) (lf 1026932873683042380) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832738461) (lf 8781388846397831544844) (lf 14832738461) (lf 14832738461)) (node (lf 3293511) (lf 792724800862027814) (lf 3293511) (lf 3293511))) (node (node (lf 10625756950164884652048) (lf 8855392013067104190508) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217785703672605851654) (lf 125352782151780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 828752495148040212) (lf 66528037642343) (lf 66528037642343)) (node (lf 85771235541020) (lf 1071957873766760504) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 1630343) (lf 1080973869248479243) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 102263037575222) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893198023) (lf 6789149491433807593480) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 765694407004733462) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436088337) (lf 774704901438930972) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 8412634141893413404744) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 738667307118788620) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293467) (lf 972865486348484640) (lf 3293467) (lf 3293467))) (node (node (lf 12550643867) (lf 1116978477548699676) (lf 12550643867) (lf 12550643867)) (node (lf 4765294659) (lf 116555346870356) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 7453313345080875483148) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 891803992664358950) (lf 3424597) (lf 3424597))) (node (node (lf 12013887651) (lf 1026915281496997932) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 6051162634893771505672) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098538) (lf 91266444738580) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 837764092583575563) (lf 108858631127110) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 286731) (lf 963869285632622644) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 7527172400960118521908) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 74772159561736) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957436235950) (lf 972881979022753812) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1155085) (lf 116557293273172) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 1035945568885194806) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1745107) (lf 792708306576998408) (lf 1745107) (lf 1745107)) (node (lf 1121531563521802424) (lf 8191327228716233981974) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5704687637) (lf 810733701947621404) (lf 5704687637) (lf 5704687637)) (node (lf 1515577) (lf 8855464086054305038408) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 6051225687487578062860) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522861) (lf 7305703376888051138596) (lf 3522861) (lf 3522861))) (node (node (lf 120957017759898) (lf 810742499382820908) (lf 120957017759898) (lf 120957017759898)) (node (lf 97926681079912863791333380) (lf 8855464093750886432854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 891795194289242132) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359083) (lf 828759095439196208) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597579) (lf 116557561364534) (lf 1597579) (lf 1597579)) (node (lf 3288653833) (lf 8855392017465150701620) (lf 3288653833) (lf 3288653833)) (node (lf 44535388921925) (lf 5903651732698609958920) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124990128) (lf 122052770775060) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 385035) (lf 136348770959456) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 8456585270) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 8191210127429340741640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 6494019610548032061466) (lf 3195139) (lf 3195139))) (node (node (lf 2214780937) (lf 7527172387765978988572) (lf 2214780937) (lf 2214780937)) (node (lf 1414162721943142426) (lf 8412679180088710447180) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832722075) (lf 7969714092754625363980) (lf 14832722075) (lf 14832722075)) (node (lf 3473723) (lf 891802893152731172) (lf 3473723) (lf 3473723))) (node (node (lf 10805829783) (lf 900814489917128748) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 1117019159478976608) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 765699900402040852) (lf 131407143297191) (lf 131407143297191)) (node (lf 3449251) (lf 8191246182614638837816) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 1035930178205564986) (lf 11074117765) (lf 11074117765)) (node (lf 10920940896786177097736) (lf 1026919679543509044) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1062962225558880396) (lf 6272631650169745866760) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 7969732112650693017622) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 131948912394251) (lf 1433759) (lf 1433759)) (node (lf 16174686381) (lf 8412679170193105797178) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 909801898499457032) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326223) (lf 7231916398394055458848) (lf 3326223) (lf 3326223))) (node (node (lf 10330573028832359645192) (lf 8855392004271011168284) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12819325087) (lf 1080976068272013388) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 7231871351402665394188) (lf 14967038159) (lf 14967038159)) (node (lf 3375437) (lf 7453313359374526644262) (lf 3375437) (lf 3375437))) (node (node (lf 1335331) (lf 8486466138791496826924) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 9150666050922397696102) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274569) (lf 909817289648668692) (lf 7047274569) (lf 7047274569)) (node (lf 918820095219302428) (lf 999903577860980798) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 598025) (lf 1026932874287022156) (lf 598025) (lf 598025)) (node (lf 24741897609229) (lf 1035937872303685686) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 747672310303211528) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 7969786155846221561878) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 7895981168451274506268) (lf 11879456909) (lf 11879456909)) (node (lf 1387139475112869908) (lf 918844283602698312) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9076798001593970114710) (lf 828739301008375820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490077) (lf 6494001601647080685604) (lf 3490077) (lf 3490077))) (node (node (lf 6862900449933387776138) (lf 1026906485403975708) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 8855464092651374805076) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 7453340366678639755276) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 91266445082662) (lf 3359063) (lf 3359063))) (node (node (lf 3557138469) (lf 1080958477025542188) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874311) (lf 7010393326728413020168) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175177933) (lf 909820588183601172) (lf 16175177933) (lf 16175177933)) (node (lf 1026915282369413164) (lf 972888577166475338) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026919677798285323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 9150485879449511854132) (lf 6912663591) (lf 6912663591)) (node (lf 972888033719779464) (lf 5903633718300100444168) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407076245678) (lf 972885277557686292) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017446539126980612) (lf 1035945571368353878) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 125351037239350) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 8781442887394336833544) (lf 14430134467) (lf 14430134467)) (node (lf 1941725) (lf 1071939182069088278) (lf 1941725) (lf 1941725))) (node (node (lf 5838659603) (lf 837755296490635292) (lf 5838659603) (lf 5838659603)) (node (lf 466999) (lf 8855473093253559795784) (lf 466999) (lf 466999)) (node (lf 119311441764553) (lf 7305604284502109274124) (lf 119311441764553) (lf 119311441764553)) (node (lf 3375413) (lf 792723701350400036) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 94564442882092) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 1080981565830152278) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 999881586956746772) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539307) (lf 8191327243009885143088) (lf 3539307) (lf 3539307)))) (node (node (node (lf 7158066364012550996100) (lf 6442893323) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 8412679166894570913844) (lf 7046750217) (lf 7046750217)) (node (lf 1495239061920104516) (lf 7969687068957837836296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974931) (lf 6125039690877872898070) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 1035953267949748324) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 7822320309438543102010) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269854716100) (lf 7453367386077380771848) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3547567) (lf 6125057710773940551712) (lf 3547567) (lf 3547567))) (node (node (lf 5972877321) (lf 8486403079600620503068) (lf 5972877321) (lf 5972877321)) (node (lf 102816351084699) (lf 1026932871938179148) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060556288154) (lf 7010501415318493364236) (lf 122060556288154) (lf 122060556288154)) (node (lf 3547567) (lf 8781623046772594769956) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 918828888426643500) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 8456585312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071983720075411622) (lf 891800691847462932) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3219847) (lf 909828286778523704) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 954873081225707592) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 9150666023434607001652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 7453223270889304653832) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 7231871356900223533078) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187857) (lf 1117024657037197323) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 102261695709242) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 8191327221019652587528) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326231) (lf 792721502327144480) (lf 3326231) (lf 3326231))) (node (node (lf 32437539397651) (lf 8412679153700431380508) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819243169) (lf 1117004866230616140) (lf 12819243169) (lf 12819243169)) (node (lf 53332689952801) (lf 7453250294686092181516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539277) (lf 828753597881057318) (lf 3539277) (lf 3539277))) (node (node (lf 6644097059) (lf 1026915279752134700) (lf 6644097059) (lf 6644097059)) (node (lf 127008023109831) (lf 1117024657439916144) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258185) (lf 90166933094420) (lf 7047258185) (lf 7047258185)) (node (lf 963856087935844363) (lf 972885277557784644) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 900799099506311300) (lf 1080976068271767563) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351104630041640972) (lf 112156629106742) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750395977) (lf 8781397851398063046664) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 8191183113528157863958) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 8855211860285916020764) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 9150539933640156676168) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 909804095509004300) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 7969741127546529169444) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 9150666010240467468316) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1080980466318524500) (lf 13624729795) (lf 13624729795)) (node (lf 57731139264581) (lf 8781559983183671934988) (lf 57731139264581) (lf 57731139264581)) (node (lf 3342687) (lf 999890383721447462) (lf 3342687) (lf 3342687))) (node (node (lf 99517413499043) (lf 918833285130797108) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259986953) (lf 630578719991365640) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 882802288551657492) (lf 15906480301) (lf 15906480301)) (node (lf 98965106638900) (lf 999917871512141912) (lf 98965106638900) (lf 98965106638900))))) (node (node (node (node (lf 1335429) (lf 1116991672695062580) (lf 1335429) (lf 1335429)) (node (lf 126455045701766) (lf 8412634130898297126964) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663051) (lf 6789077433839769534472) (lf 1663051) (lf 1663051)) (node (lf 7584211025) (lf 111056043720724) (lf 7584211025) (lf 7584211025))) (node (node (lf 112711552868493) (lf 125351037239307) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 136347495694390) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 7969822176946659196936) (lf 1744981) (lf 1744981)) (node (lf 8523604031) (lf 7010483408616565243930) (lf 8523604031) (lf 8523604031))) (node (node (lf 86871553228934) (lf 85768349859868) (lf 86871553228934) (lf 86871553228934)) (node (lf 8120639541) (lf 109959619362888) (lf 8120639541) (lf 8120639541)) (node (lf 119311374647496) (lf 8781343810401557757964) (lf 119311374647496) (lf 119311374647496)) (node (lf 3506485) (lf 828752498369429540) (lf 3506485) (lf 3506485))) (node (node (lf 6375612447) (lf 1116987273641377836) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 1117010363788755030) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 747682203089190932) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342703) (lf 7969849224932702535736) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409392645) (lf 9329000502) (lf 1409392645) (lf 1409392645)) (node (lf 3825508361) (lf 1026919677798645812) (lf 3825508361) (lf 3825508361)) (node (lf 1495239061920055308) (lf 6493974564656153624584) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 679987) (lf 7969714098252183502870) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 125352782102539) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 900822188511789114) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 8781532959386884407304) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 7453223284083444187168) (lf 3260685) (lf 3260685))) (node (node (lf 5972959253) (lf 918820092333621276) (lf 5972959253) (lf 5972959253)) (node (lf 102816283967642) (lf 1117004865827766348) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810637) (lf 738667310071709708) (lf 1810637) (lf 1810637)) (node (lf 3162439) (lf 765703203097755686) (lf 3162439) (lf 3162439))) (node (node (lf 14966841503) (lf 7896161321232462676012) (lf 14966841503) (lf 14966841503)) (node (lf 47833655337027) (lf 8855473108646722584676) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129454243941) (lf 87967909806100) (lf 62129454243941) (lf 62129454243941)) (node (lf 810733703893778460) (lf 1071957873766563896) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 581639) (lf 1026930675263766600) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 954865381221548086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 738665112659066888) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 8191102048734865047574) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 136348502573176) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 9150611983537613340730) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 1071931485487693832) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162395) (lf 891800692518862880) (lf 3162395) (lf 3162395))) (node (node (lf 87421711769747) (lf 1026906483659112476) (lf 87421711769747) (lf 87421711769747)) (node (lf 12752126112) (lf 9150548947436481200212) (lf 12752126112) (lf 12752126112)) (node (lf 6510223393) (lf 7453277316283856453644) (lf 6510223393) (lf 6510223393)) (node (lf 3260753) (lf 855775195645329446) (lf 3260753) (lf 3260753))) (node (node (lf 15235063971) (lf 1116987273641721900) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093574) (lf 1103483074916057126) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8121032777) (lf 909818389160312852) (lf 8121032777) (lf 8121032777)) (node (lf 1035913685531148316) (lf 8191264204709729747014) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 106507) (lf 116557293027412) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 116554675683382) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 7305676339897124077576) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 8191210135125922136086) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 6862999529118679597084) (lf 10403111059) (lf 10403111059)) (node (lf 134152768102564) (lf 963880279876485192) (lf 134152768102564) (lf 134152768102564)) (node (lf 5973401673) (lf 76972793430028) (lf 5973401673) (lf 5973401673)) (node (lf 3457321) (lf 7305676355290286866468) (lf 3457321) (lf 3457321))) (node (node (lf 1279039888305635340) (lf 6862999537914772619308) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235375299) (lf 1117009264277127252) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 693636807732150292) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424613) (lf 7453277332776530870314) (lf 3424613) (lf 3424613))) (node (node (lf 125906229502117) (lf 1026919677798301748) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 693629111150739464) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574827) (lf 882806686598234132) (lf 69826572574827) (lf 69826572574827)) (lf 900818886352863243))))) (node (node (node (node (node (lf 286725) (lf 954862086377865268) (lf 286725) (lf 286725)) (node (lf 1026919682161262724) (lf 837768493180338228) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874249) (lf 828737101985120264) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192058063) (lf 101162049536020) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269899) (lf 116555346771979) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 116556688949302) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 6789194527430081380360) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 7969903249436533407766) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 945853788618670227) (lf 810733701276532764) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93696104730989123407855654) (lf 1117002666804510792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865737) (lf 6493929530858903093260) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440941) (lf 765702103586127908) (lf 3440941) (lf 3440941))) (node (node (lf 121506572230797) (lf 8486313016404165951532) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042054213) (lf 117656200675414) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260036) (lf 792716001010696212) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424615) (lf 8191264189316566958122) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597575) (lf 112159514787894) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 8412670159695316156468) (lf 2617548809) (lf 2617548809)) (node (lf 13758980291) (lf 7969669054559328321544) (lf 13758980291) (lf 13758980291)) (node (lf 132507192107185) (lf 999917870841004052) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7527046280383705464964) (lf 131948912312331) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 125352782102582) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 7453340364479616499720) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 991345) (lf 7453223280784909303834) (lf 991345) (lf 991345))) (node (node (lf 1543675913) (lf 7896044218846057807900) (lf 1543675913) (lf 1543675913)) (node (lf 1531963) (lf 8855392030659290234956) (lf 1531963) (lf 1531963)) (node (lf 14967087307) (lf 7010483400919983849484) (lf 14967087307) (lf 14967087307)) (node (lf 3522871) (lf 7969876235535350530084) (lf 3522871) (lf 3522871))) (node (node (lf 6375596055) (lf 8855274919476792344620) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 125352782102624) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008828350631) (lf 972862187813158932) (lf 127008828350631) (lf 127008828350631)) (node (lf 3252619) (lf 8781532985775163473976) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 963872584167505978) (lf 9463472261) (lf 9463472261)) (node (lf 7046832137) (lf 98964503003188) (lf 7046832137) (lf 7046832137)) (node (lf 130305886822541) (lf 8191075019440519381000) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 6493992586751244533782) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 126452897923174) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 8855392020763685584954) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215052822) (lf 891787499989942280) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244303) (lf 747685504442744864) (lf 3244303) (lf 3244303))) (node (node (lf 5972959241) (lf 8412670146501176623132) (lf 5972959241) (lf 5972959241)) (node (lf 11732412989545260630046) (lf 8855473095452583051340) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 6494001588452941152268) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 7010591501604692099110) (lf 3342663) (lf 3342663))) (node (node (lf 10805829789) (lf 954857687458938924) (lf 10805829789) (lf 10805829789)) (node (lf 98531217821735768226848774) (lf 9150666049822886068324) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 855774093314916372) (lf 62129454243913) (lf 62129454243913)) (node (lf 837755301926486044) (lf 7969876249829001691198) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1122313) (lf 109960223506504) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 918844280247222326) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 7010510420318724866056) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 7231916392896497319958) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 6862963500321660567580) (lf 5436219409) (lf 5436219409)) (node (lf 837768498751226002) (lf 8486421118188385828936) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061571222) (lf 747674506507747340) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326235) (lf 87967910199328) (lf 3326235) (lf 3326235))) (node (node (lf 10671579283) (lf 85770363469852) (lf 10671579283) (lf 10671579283)) (node (lf 5033730115) (lf 1080980466318442580) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 828739302619283468) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 8781559997477323096102) (lf 3473749) (lf 3473749))) (node (node (lf 15235113123) (lf 1035922480751755308) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 6124949611188743929864) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545428901930) (lf 792726996127137812) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 918828887084204043) (lf 972886378143219782) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 548875) (lf 98965106982964) (lf 548875) (lf 548875)) (node (lf 6912532515) (lf 7822320306140008218676) (lf 6912532515) (lf 6912532515)) (node (lf 119310502125705) (lf 972852292208459784) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080995317645164718) (lf 999903577189629972) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 42334217805837) (lf 117656804655190) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 1080981565829988406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 7969786148149640167432) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 972859989864153110) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801187861) (lf 8855247889082935050268) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 9150611991234194735176) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 6125012663782550487052) (lf 6510288969) (lf 6510288969)) (node (lf 3178801) (lf 7453277329477995986980) (lf 3178801) (lf 3178801))) (node (node (lf 990879889489084556) (lf 900814488306368556) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115943860034904068) (lf 1026938371241181270) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1099008066820014244) (lf 909809593067159572) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3441003) (lf 7969876242132420296752) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335443) (lf 117656804573238) (lf 1335443) (lf 1335443)) (node (lf 7046832167) (lf 9150539922645040398388) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921869) (lf 6272586614173472079880) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175186096) (lf 130849266532372) (lf 16175186096) (lf 16175186096))) (node (node (lf 385031) (lf 9060728928) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 131949851967542) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269854716114) (lf 855758702970912776) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3227907) (lf 7231889373497756303386) (lf 3227907) (lf 3227907))) (node (node (lf 3825475607) (lf 7822320292945868685340) (lf 3825475607) (lf 3825475607)) (node (lf 105015911276715) (lf 8486466156383682871372) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966939803) (lf 720652913172807692) (lf 14966939803) (lf 14966939803)) (node (lf 3244351) (lf 90166933454884) (lf 3244351) (lf 3244351))) (node (node (lf 12819112095) (lf 8486403088396713525292) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167502018) (lf 126452293746784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805189808295) (lf 792721498568917012) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473785) (lf 891813888269008952) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221601413) (lf 102263910383674) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8855473082258443518004) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 6493992579054663139336) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859795) (lf 738672809240461334) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 136347495776267) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 8855401027962940342330) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 972852292208951304) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227925) (lf 7305703374689027883040) (lf 3227925) (lf 3227925))) (node (node (lf 10330573028833030733832) (lf 9150539909450900865052) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 105015844126878) (lf 112158642618444) (lf 105015844126878) (lf 105015844126878)) (node (lf 14967038111) (lf 7453232280287582666764) (lf 14967038111) (lf 14967038111)) (node (lf 3440973) (lf 828753596270444582) (lf 3440973) (lf 3440973))) (node (node (lf 2617548835) (lf 963864885371519020) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 1117019159881777254) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 90165322481684) (lf 62129454227529) (lf 62129454227529)) (node (lf 954848891969896476) (lf 891820483728162884) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 110510650499205) (lf 1026932871938015243) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 1117002666804314166) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 7969741112153366380552) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 792716004769005590) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715081) (lf 774704904257503260) (lf 10805715081) (lf 10805715081)) (node (lf 11363446580124630417428) (lf 7896161336625625464904) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777753) (lf 855760899175251980) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 6789149506826970382372) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 8855473069064303984668) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 9150611997831264501844) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 855760901994168332) (lf 15504007331) (lf 15504007331)) (node (lf 3211615) (lf 8191327237512327004198) (lf 3211615) (lf 3211615))) (node (node (lf 6778363941) (lf 1116987274044571692) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453641) (lf 7231754255613330292744) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177901) (lf 93463857414164) (lf 16175177901) (lf 16175177901)) (node (lf 94565113888779) (lf 118754235842640) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 1106053) (lf 1035926879402246196) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 900818889976905780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514207752328) (lf 6051207670890045292552) (lf 110514207752328) (lf 110514207752328)) (node (lf 1974385) (lf 108857020432404) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136398098442) (lf 1117010364661170262) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 126450683084854) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 7231952413996934955016) (lf 14430134419) (lf 14430134419)) (node (lf 16376496348) (lf 6051252716781923729434) (lf 16376496348) (lf 16376496348))) (node (node (lf 5838725143) (lf 918820090991263772) (lf 5838725143) (lf 5838725143)) (node (lf 8120639543) (lf 9150620998433449492552) (lf 8120639543) (lf 8120639543)) (node (lf 136903762043093) (lf 7453178237092054122508) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391797) (lf 8781442902787499622436) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 1026915279751790636) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 117656200757334) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 82470351585300) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162479) (lf 972874283515314224) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1089541) (lf 9328918582) (lf 1089541) (lf 1089541)) (node (lf 3825606693) (lf 8486466143189543338036) (lf 3825606693) (lf 3825606693)) (node (lf 12248998395249496195084) (lf 693629116385280008) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974899) (lf 6789122477532624715798) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 125351439925259) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 900822186498523194) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 882780299124572168) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 6272631663363885400096) (lf 3178765) (lf 3178765))) (node (node (lf 5973155863) (lf 8855337961075482624028) (lf 5973155863) (lf 5973155863)) (node (lf 104466155454634) (lf 1035940071327137868) (lf 104466155454634) (lf 104466155454634)) (node (lf 120960373571738) (lf 7231862344203410636812) (lf 120960373571738) (lf 120960373571738)) (node (lf 3178821) (lf 999889284209819684) (lf 3178821) (lf 3178821))) (node (node (lf 14966579355) (lf 8412634126500250615852) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 1117024657037197408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108012517094375590) (lf 909815090625380372) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3416479) (lf 972878680488017976) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 963880280480464968) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 1080962875072053300) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 738665111048454152) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 7305658333195195957270) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 131950456062064) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 1080966172667281466) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 972852293282758664) (lf 119311441649815) (lf 119311441649815)) (node (lf 3408153) (lf 828750297735561248) (lf 3408153) (lf 3408153))) (node (node (lf 85231410240267290920763402) (lf 8486466129995403804700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416589985) (lf 963886874932985940) (lf 12416589985) (lf 12416589985)) (node (lf 6510338081) (lf 7969759128750899150860) (lf 6510338081) (lf 6510338081)) (node (lf 3178833) (lf 8781478932684030279718) (lf 3178833) (lf 3178833))) (node (node (lf 11208532131) (lf 1035922479141093420) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1103490769484300296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 765703198936973332) (lf 66528037642313) (lf 66528037642313)) (node (lf 85768349646859) (lf 107759119499332) (lf 85768349646859) (lf 85768349646859)))) (node (node (node (lf 109960357789828) (lf 1117004867103031372) (lf 109960357789828) (lf 109960357789828)) (node (lf 1351106279510409228) (lf 1080976068271767606) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843418185) (lf 6494019600652427411464) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130775) (lf 828744801788035094) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 9150359765465805717532) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 954873080621727816) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973401685) (lf 76971182817292) (lf 5973401685) (lf 5973401685)) (node (lf 3260711) (lf 8191102056431446442020) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 1080949680932519964) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 116556689129556) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 999876089399083020) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 1071947978162110502) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565667) (lf 954862082686631988) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 7969624018563054534664) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080994217999302828) (lf 972874282441244692) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 98965375074356) (lf 1071975465952804952) (lf 98965375074356) (lf 98965375074356))))) (node (node (node (node (lf 1597573) (lf 1116991672963498036) (lf 1597573) (lf 1597573)) (node (lf 126455515504774) (lf 9150503893848021368884) (lf 126455515504774) (lf 126455515504774)) (node (lf 12175202411205714526218) (lf 7010438362724686807048) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7584210993) (lf 972888576092618772) (lf 7584210993) (lf 7584210993))) (node (node (lf 95118293049477) (lf 126452897726560) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 8456503350) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 8191183105831576469512) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438225983) (lf 7305631313796454940698) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 963857191810515078) (lf 1035913683047727132) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120639541) (lf 9150666034429723279432) (lf 8120639541) (lf 8120639541)) (node (lf 136354006221012) (lf 6051252709085342334988) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522869) (lf 7231979450987862016036) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 94566456148012) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 1035953265466703968) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 765696601867108372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3482023) (lf 8191210153817619808312) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 9060728886) (lf 2483134469) (lf 2483134469)) (node (lf 7046897701) (lf 1035926877187604532) (lf 7046897701) (lf 7046897701)) (node (lf 121509793849541) (lf 6789122469836043321352) (lf 121509793849541) (lf 121509793849541)) (node (lf 1666396739890462770) (lf 8191075027137100775446) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 126453166194790) (lf 1695889) (lf 1695889)) (node (lf 3288719405) (lf 7896125300132025040954) (lf 3288719405) (lf 3288719405)) (node (lf 47834326425623) (lf 7453376393276635529224) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 738678306798600224) (lf 3293453) (lf 3293453))) (node (node (lf 3825377289) (lf 8855355975473992138780) (lf 3825377289) (lf 3825377289)) (node (lf 855786745484361882) (lf 112158642536524) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810589) (lf 7969732107153134878732) (lf 1810589) (lf 1810589)) (node (lf 3211591) (lf 6789194543922755797030) (lf 3211591) (lf 3211591))) (node (node (lf 8191210140627843104918) (lf 954857685445673004) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687899719) (lf 9150621013826612281444) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 747687700647411732) (lf 66527500755045) (lf 66527500755045)) (node (lf 810733698323546123) (lf 972878681561825336) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1122439) (lf 1035937874518523976) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 102261024309302) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 8781388844198808289288) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 747680008495218710) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 136347898544139) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 1026922978078392378) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 675616911396077580) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195163) (lf 891800694129475616) (lf 3195163) (lf 3195163))) (node (node (lf 10671595675) (lf 1035913683048071196) (lf 10671595675) (lf 10671595675)) (node (lf 104465954111648) (lf 963886876946251860) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859683) (lf 7969786150348663422988) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 7969876236634862157862) (lf 3342673) (lf 3342673))) (node (node (lf 11476983971) (lf 94566456492076) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 630578715964833800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820872) (lf 91264834125844) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 1080949679992307723) (lf 8781560015069509140550) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 221195) (lf 116554675683339) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 1026937269984591926) (lf 130303739125925) (lf 130303739125925)) (node (lf 101553310987325458780586000) (lf 7453250292487068925960) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147481) (lf 882787997316579350) (lf 8121147481) (lf 8121147481))) (node (node (lf 12013723795) (lf 7379508363183486566428) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 1026930672914923592) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901719) (lf 1071933684510261260) (lf 8120901719) (lf 8120901719)) (node (lf 3522857) (lf 7453250307880231714852) (lf 3522857) (lf 3522857))) (node (node (lf 1279038238836817932) (lf 7379508371979579588652) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 1026938369496318038) (lf 1613893) (lf 1613893)) (node (lf 1603338648727093284) (lf 720658405899026452) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457381) (lf 792726998274670634) (lf 3457381) (lf 3457381))) (node (node (lf 125906229436549) (lf 1080962874132054068) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 720650709317615624) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 891813885987192852) (lf 69826572574823) (lf 69826572574823)) (lf 918833285130780683))))) (node (node (node (node (node (lf 548869) (lf 963869285364187188) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 8855274923874838855732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 855758700151996424) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058031) (lf 1071957873766367252) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1400971) (lf 1080980466318344203) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 117654187327542) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 7305703361494888349704) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437720) (lf 999881586957221910) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3557007381) (lf 8412526031313100505116) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855638) (lf 109959619280968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 7969669056758351577100) (lf 5973385289) (lf 5973385289)) (node (lf 3457325) (lf 6789194542823244169252) (lf 3457325) (lf 3457325))) (node (node (lf 121506840682637) (lf 8855247897879028072492) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042086981) (lf 8486529212276024311894) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 828744798566531092) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457383) (lf 909820590197129258) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204363) (lf 116557292929078) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 8486457135990288580660) (lf 7046750245) (lf 7046750245)) (node (lf 927853687049044106) (lf 8191029983444245594120) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175186156) (lf 118754235842580) (lf 16175186156) (lf 16175186156))) (node (node (lf 7527046286980976582794) (lf 136348502524000) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 1080990361923141686) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 855758701360300040) (lf 119311307530437) (lf 119311307530437)) (node (lf 991329) (lf 6789149501329412243482) (lf 991329) (lf 991329))) (node (node (lf 3825393685) (lf 837755299040804892) (lf 3825393685) (lf 3825393685)) (node (lf 34638576050203) (lf 954875279644983372) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967087259) (lf 7305631306099873546252) (lf 14967087259) (lf 14967087259)) (node (lf 3359035) (lf 882795693897973796) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 7527172396562072010796) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 126450951569504) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941383) (lf 738678302235164692) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375481) (lf 891813886658396216) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074084997) (lf 102263910301754) (lf 11074084997) (lf 11074084997)) (node (lf 7046897673) (lf 8855464075059188760628) (lf 7046897673) (lf 7046897673)) (node (lf 1062970472097464516) (lf 720650714149552136) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023651) (lf 6789140491931134230550) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 126452293746699) (lf 1433735) (lf 1433735)) (node (lf 16174686383) (lf 954865384040333370) (lf 16174686383) (lf 16174686383)) (node (lf 122610110882003) (lf 8781541966586139164680) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260687) (lf 747685506053357600) (lf 3260687) (lf 3260687))) (node (node (lf 5973155849) (lf 8486457122796149047324) (lf 5973155849) (lf 5973155849)) (node (lf 11732696719070564040734) (lf 9150621000632472748108) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701911) (lf 6789149493632830849036) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195211) (lf 7231952430489609371686) (lf 3195211) (lf 3195211))) (node (node (lf 10805813393) (lf 963864884700430380) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 1080989263351119972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161895) (lf 882795691481792532) (lf 7584161895) (lf 7584161895)) (node (lf 900805692213133323) (lf 909831583702794302) (lf 900805692213133323) (lf 900805692213133323)))) (node (node (node (lf 73733) (lf 954875280248963148) (lf 73733) (lf 73733)) (node (lf 26941055131685) (lf 954873077803057206) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 7305658325498614562824) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 7305703369191469744150) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 7379472334386467536924) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 8855355999663247949896) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 765688905285664780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3440925) (lf 8191327234213792120864) (lf 3440925) (lf 3440925))) (node (node (lf 12550660251) (lf 8855464061865049227292) (lf 12550660251) (lf 12550660251)) (node (lf 5033746499) (lf 1117009263874277460) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 828739304229896204) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 972868784883367974) (lf 3490133) (lf 3490133))) (node (node (lf 8338730055520019054755) (lf 94566456573996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 6272523563778688778248) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630361895557480490) (lf 828755793682972692) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94564442800139) (lf 999907975907491910) (lf 94564442800139) (lf 94564442800139))))) (node (node (node (node (lf 286739) (lf 98962489376779) (lf 286739) (lf 286739)) (node (lf 3691372583) (lf 900818887963639860) (lf 3691372583) (lf 3691372583)) (node (lf 119310502109321) (lf 999873890375335944) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957436039342) (lf 909834881834975252) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 80999653353768227677749252) (lf 1026938371845161046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 1117010363385823286) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 8191147077034557440008) (lf 14295916691) (lf 14295916691)) (node (lf 136905573990584) (lf 8781623039076013375510) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 83418980840616371454885892) (lf 9150395794262824747036) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825655861) (lf 1026930674659786824) (lf 3825655861) (lf 3825655861)) (node (lf 8120967257) (lf 6272586616372495335436) (lf 8120967257) (lf 8120967257)) (node (lf 3244337) (lf 792723699739787300) (lf 3244337) (lf 3244337))) (node (node (lf 120956816408716) (lf 954857684640120876) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111478853827) (lf 8855473100950141190230) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 82468740972564) (lf 1892455) (lf 1892455)) (node (lf 3457387) (lf 972874282441506864) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 117653515976715) (lf 1597587) (lf 1597587)) (node (lf 3825524745) (lf 954862085505450036) (lf 3825524745) (lf 3825524745)) (node (lf 42336231399437) (lf 6493947543058389352456) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175169712) (lf 5903651740395191353366) (lf 16175169712) (lf 16175169712))) (node (node (lf 385055) (lf 8456503307) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 136347898544182) (lf 11745452199) (lf 11745452199)) (node (lf 1098997070630109380) (lf 8781505937789120135176) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3318163) (lf 7453250302382673575962) (lf 3318163) (lf 3318163))) (node (node (lf 5972959255) (lf 900805693824106524) (lf 5972959255) (lf 5972959255)) (node (lf 105015911276699) (lf 8855401037858544992332) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060556353738) (lf 6125057699778824273932) (lf 122060556353738) (lf 122060556353738)) (node (lf 3309887) (lf 8191327236412815376420) (lf 3309887) (lf 3309887))) (node (node (lf 14966595743) (lf 9150485875051465343020) (lf 14966595743) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 131948912394336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846534) (lf 828750296124751892) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539321) (lf 8781541992974418231352) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221798021) (lf 1080966172666970123) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 1035926878798266420) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097415308) (lf 6789140484234552836104) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859763) (lf 6494001593950499291158) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 136348770959466) (lf 1695919) (lf 1695919)) (node (lf 16174686353) (lf 1026922976333529146) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 999873890375827464) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227927) (lf 792721500716531744) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 954848891365916700) (lf 1269787) (lf 1269787)) (node (lf 12819308721) (lf 9150666036628746534988) (lf 12819308721) (lf 12819308721)) (node (lf 122609909481630) (lf 747674510937079820) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457357) (lf 7969822193439333613606) (lf 3457357) (lf 3457357))) (node (node (lf 2885984291) (lf 8855401020266358947884) (lf 2885984291) (lf 2885984291)) (node (lf 118211393151171) (lf 131949851967594) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584161893) (lf 972867685371379732) (lf 7584161893) (lf 7584161893)) (node (lf 954848888546885643) (lf 7969885260326791331908) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 79174032212100) (lf 1035940073541779532) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351106279510458404) (lf 109959619084342) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750412361) (lf 8191102041038283653128) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 828744800177422358) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 8412490002516081475612) (lf 11879456905) (lf 11879456905)) (node (lf 1387137825643986964) (lf 954873078608461896) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348821) (lf 882782497342128140) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244321) (lf 7010510435711887654948) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 1035913684658733084) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 1026937271729553492) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 8191264172823892541452) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277151) (lf 972868785957175334) (lf 3277151) (lf 3277151))) (node (node (lf 6778429477) (lf 837768490630168628) (lf 6778429477) (lf 6778429477)) (node (lf 57730333745223) (lf 7305541231908302716936) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676941) (lf 972870983906312212) (lf 15906676941) (lf 15906676941)) (node (lf 1080958476085461003) (lf 1071975465952673872) (lf 1080958476085461003) (lf 1080958476085461003))))) (node (node (node (node (lf 1138821) (lf 98963160465419) (lf 1138821) (lf 1138821)) (node (lf 95668720124038) (lf 7896125296833490157620) (lf 95668720124038) (lf 95668720124038)) (node (lf 118760746303624) (lf 6124994647185017716744) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856913489) (lf 972886377069330452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321394720901) (lf 117656804900950) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719399) (lf 7114326070) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 7305739390291907379208) (lf 1728707) (lf 1728707)) (node (lf 8523735135) (lf 6125039693076896153626) (lf 8523735135) (lf 8523735135))) (node (node (lf 5838921751) (lf 954848888547098652) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 1035937873914544200) (lf 8120639543) (lf 8120639543)) (node (lf 136903762043081) (lf 693631313797922828) (lf 136903762043081) (lf 136903762043081)) (node (lf 3424565) (lf 7010591500505180471332) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 1035922479140749356) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 9150666042126304673878) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 1071939182068416532) (lf 56631493189671) (lf 56631493189671)) (node (lf 3285391) (lf 8781623053369664536624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 126452897726518) (lf 872488965) (lf 872488965)) (node (lf 3288637449) (lf 8855401024664405458996) (lf 3288637449) (lf 3288637449)) (node (lf 1495239061920104460) (lf 6051252706886319079432) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811091) (lf 7010483406417541988374) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 1080989262411497483) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8486403096093294919738) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 7969876220142187741192) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 6493992592248802672672) (lf 3195149) (lf 3195149))) (node (node (lf 2214764553) (lf 9150485866255372320796) (lf 2214764553) (lf 2214764553)) (node (lf 104466155454618) (lf 112157300359244) (lf 104466155454618) (lf 104466155454618)) (node (lf 122059885199514) (lf 7305649320498383061004) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195205) (lf 1071946878650482724) (lf 3195205) (lf 3195205))) (node (node (lf 12819095703) (lf 8855355984270085161004) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167501956) (lf 131949851967584) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720617126) (lf 87966299193364) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3383707) (lf 999900278654894136) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 109957605818375) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 1116991672091082804) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 7969732104954111623176) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 747680006884605974) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 131949851967499) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1116994970223116346) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 8781623031379431981064) (lf 135804250415255) (lf 135804250415255)) (node (lf 3490073) (lf 828750299346173984) (lf 3490073) (lf 3490073))) (node (node (lf 10404098780955983101962) (lf 8855401011470265925660) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12752191664) (lf 8486466160781729382484) (lf 12752191664) (lf 12752191664)) (node (lf 6510288977) (lf 765688909446594572) (lf 6510288977) (lf 6510288977)) (node (lf 3211601) (lf 7969849215037097885734) (lf 3211601) (lf 3211601))) (node (node (lf 11476967587) (lf 94565114314796) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 134699569807372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121098345) (lf 792724797103849492) (lf 8121098345) (lf 8121098345)) (node (lf 1026906486276390940) (lf 972885278631592004) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 109960827576454) (lf 112158642372619) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318390292645) (lf 1117004865827602486) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 7010528434717234380808) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 8781478923887937257494) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 774704906270769180) (lf 1812111379) (lf 1812111379)) (node (lf 134152768102578) (lf 963880277863219272) (lf 134152768102578) (lf 134152768102578)) (node (lf 6510288983) (lf 972854491231715340) (lf 6510288983) (lf 6510288983)) (node (lf 3309863) (lf 747687705076613156) (lf 3309863) (lf 3309863))) (node (node (lf 10477894764999764770828) (lf 1116978477951549468) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235342531) (lf 9150666041026793046100) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339076) (lf 76972793921548) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375461) (lf 7231916403891613597738) (lf 3375461) (lf 3375461))) (node (node (lf 125906229436579) (lf 963869282075590708) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874309) (lf 630578721601978376) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 96764002959380) (lf 1957999) (lf 1957999)) (lf 837768496066019380)))) (node (node (node (node (lf 1138823) (lf 98965107228724) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 918833288486420532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 7305586267904576503816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 999910174259494932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112710479093893) (lf 126450683084811) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 1035953265466703926) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 828737105206640648) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1040505) (lf 720660608143589402) (lf 1040505) (lf 1040505))) (node (node (lf 117657878806662) (lf 1080949679992520732) (lf 117657878806662) (lf 117657878806662)) (node (lf 991289) (lf 1080973870188331080) (lf 991289) (lf 991289)) (node (lf 1117012018962530504) (lf 6125039685380314759180) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3359031) (lf 7969849213937586257956) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 7822257251347178405932) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 125351439925344) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563297027211302) (lf 855768595756695572) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359091) (lf 7453367412465659838520) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 8456159243) (lf 4630618117) (lf 4630618117)) (node (lf 7046733833) (lf 98963160825908) (lf 7046733833) (lf 7046733833)) (node (lf 130305886871749) (lf 7305631303900850290696) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 720658410730946582) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 1080990363466727526) (lf 1302667) (lf 1302667)) (node (lf 7583703085) (lf 918836585008037946) (lf 7583703085) (lf 7583703085)) (node (lf 52232641372183) (lf 891787498379329544) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 6494001599448057430048) (lf 3326221) (lf 3326221))) (node (node (lf 5972860937) (lf 918820094346887196) (lf 5972860937) (lf 5972860937)) (node (lf 1564735) (lf 8855464088253328293964) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 8191093036038052151308) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 792724799251415078) (lf 3227975) (lf 3227975))) (node (node (lf 1318945) (lf 8412670155297269645356) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 1035953267077333092) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273498697) (lf 765702099425329172) (lf 57731273498697) (lf 57731273498697)) (node (lf 810733704162213916) (lf 999900279326097464) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1237127) (lf 1035937874786959432) (lf 1237127) (lf 1237127)) (node (lf 837765199746654346) (lf 1026922976333217846) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989319) (lf 6272640657369000624136) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 6494019608349008805910) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957257) (lf 136348771008632) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 1116994970625966138) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 693631310173995020) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244315) (lf 7969903254934091546656) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 85769021292572) (lf 102814874558611) (lf 102814874558611)) (node (lf 12349472928) (lf 1026937269984690260) (lf 12349472928) (lf 12349472928)) (node (lf 6913040483) (lf 792710507210866700) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 7453376409769309945894) (lf 3375445) (lf 3375445))) (node (node (lf 12013854883) (lf 8855464070661142249516) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 5682227753418909384712) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 972868784883023892) (lf 61030076604459) (lf 61030076604459)) (node (lf 85770362912779) (lf 972886377069412422) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 352267) (lf 116557561462868) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 1035944469373550646) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901283135817486237712) (lf 765686708812726280) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121032793) (lf 891795194960723990) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161207443) (lf 7527082315773431414812) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 1035937872303882312) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287332425) (lf 6051207673089068548108) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195179) (lf 765702101975515172) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305586188) (lf 7822230229749414133804) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 46734412128323) (lf 1035945568885276758) (lf 46734412128323) (lf 46734412128323)) (node (lf 130307497681061) (lf 738672804676943892) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506533) (lf 7969786166841337839658) (lf 3506533) (lf 3506533))) (node (node (lf 810742502000967812) (lf 98964502659124) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259970569) (lf 738665108095533064) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 101160438923284) (lf 69826438324327) (lf 69826438324327)) (lf 918833289358835764))))) (node (node (node (node (node (lf 155659) (lf 963869282075574283) (lf 155659) (lf 155659)) (node (lf 1026919682631049348) (lf 837768495193604148) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119310502125765) (lf 891787497707831304) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957436235982) (lf 909831583300042772) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1663115) (lf 1117009265149542484) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 1026938369496236086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 7453277314084833198088) (lf 14430150867) (lf 14430150867)) (node (lf 136905708437688) (lf 82470352060438) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5704491029) (lf 8486313007608072929308) (lf 5704491029) (lf 5704491029)) (node (lf 93696104703966975552176150) (lf 8486529204579442917448) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901717) (lf 675616916899020812) (lf 8120901717) (lf 8120901717)) (node (lf 3506477) (lf 7231916400593078714404) (lf 3506477) (lf 3506477))) (node (node (lf 87971467575436) (lf 9150395803058917769260) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926090784102505085681668) (lf 1026938369899003990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 855766396733407252) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309929) (lf 972870984980430890) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335435) (lf 116553870131211) (lf 1335435) (lf 1335435)) (node (lf 3825606695) (lf 954862084163272756) (lf 3825606695) (lf 3825606695)) (node (lf 1679437) (lf 675614717875765256) (lf 1679437) (lf 1679437)) (node (lf 132507124990128) (lf 1071975465952673812) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7527046286980775231620) (lf 136347495694347) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 126452293746742) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 7969849198544423469064) (lf 121510599237829) (lf 121510599237829)) (node (lf 925793) (lf 7453232287984164061210) (lf 925793) (lf 925793))) (node (node (lf 5972877333) (lf 8855274910680699322396) (lf 5972877333) (lf 5972877333)) (node (lf 1414164371814629418) (lf 963882476886474828) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832787659) (lf 720652911562194956) (lf 14832787659) (lf 14832787659)) (node (lf 3440955) (lf 7969885242734605287460) (lf 3440955) (lf 3440955))) (node (node (lf 10805829787) (lf 7822320301741961707564) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 1080990361923141728) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 747685501624123412) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408249) (lf 7969885253729721565240) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 1026922976333217803) (lf 13221568645) (lf 13221568645)) (node (lf 10920940896786848202788) (lf 9150611980239078457396) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 990904631520952460) (lf 6125057697579801018376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 7010501420816051503126) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 126453166358630) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 963872581281824826) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 909801896888844296) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293455) (lf 7453250305681208459296) (lf 3293455) (lf 3293455))) (node (node (lf 10330573028833030750228) (lf 954848890023739420) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 12819325103) (lf 1035940072937799756) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393488019486) (lf 7010510422517748121612) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342667) (lf 7305739406784581795878) (lf 3342667) (lf 3342667))) (node (node (lf 88521290514576) (lf 8412679162496524402732) (lf 88521290514576) (lf 88521290514576)) (node (lf 113812943986883) (lf 1117018060370149476) (lf 113812943986883) (lf 113812943986883)) (node (lf 8121032807) (lf 891802890870751252) (lf 8121032807) (lf 8121032807)) (node (lf 918820090991050763) (lf 972881980096708670) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 139273) (lf 963882479772155980) (lf 139273) (lf 139273)) (node (lf 26941055131661) (lf 109957605818422) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 7453232278088559411208) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 792716003158392854) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715085) (lf 7822194192156302082076) (lf 10805715085) (lf 10805715085)) (node (lf 1387139475112869924) (lf 9150503904843137646664) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9076798002144061472918) (lf 792710503452540940) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3473693) (lf 972865487422292000) (lf 3473693) (lf 3473693))) (node (node (lf 12550627475) (lf 9150611967044938924060) (lf 12550627475) (lf 12550627475)) (node (lf 6644359235) (lf 116556689047636) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 8781478918390379118604) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 999890383050244134) (lf 3539285) (lf 3539285))) (node (node (lf 1351717) (lf 9150666019036560490540) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 6493884492663606050824) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177957) (lf 882798990016725012) (lf 16175177957) (lf 16175177957)) (node (lf 1026915279751708683) (lf 999910174259544138) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 548899) (lf 98965375418420) (lf 548899) (lf 548899)) (node (lf 6912598055) (lf 8486403092794760036404) (lf 6912598055) (lf 6912598055)) (node (lf 118760746303684) (lf 74773770174472) (lf 118760746303684) (lf 118760746303684)) (node (lf 1080995317645164718) (lf 107757508788244) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000833945388945089052676) (lf 1035945571099918422) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 117656200593462) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761491) (lf 792708308187611144) (lf 1761491) (lf 1761491)) (node (lf 2007277) (lf 999881587628425238) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 810733703289798684) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 1035937872572366920) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 7010456379322219577356) (lf 8120901705) (lf 8120901705)) (node (lf 3326257) (lf 7969786163542802956324) (lf 3326257) (lf 3326257))) (node (node (lf 120957017759884) (lf 963864884029079596) (lf 120957017759884) (lf 120957017759884)) (node (lf 125907571876035) (lf 1035945570495938646) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 972859988789870612) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506539) (lf 96764003221552) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597603) (lf 9060483126) (lf 1597603) (lf 1597603)) (node (lf 7046897703) (lf 963869282746941492) (lf 7046897703) (lf 7046897703)) (node (lf 44535388872717) (lf 7305604282303086018568) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 7010456384819777716246) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 9329164384) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 7527172404258653405242) (lf 12819226795) (lf 12819226795)) (node (lf 1098999269653364932) (lf 7305793433487435923464) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3514795) (lf 972862188887408666) (lf 3514795) (lf 3514795))) (node (node (lf 3825393673) (lf 8412616103305648078876) (lf 3825393673) (lf 3825393673)) (node (lf 105015911211163) (lf 963882478899740748) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060556353690) (lf 6272631652368769122316) (lf 122060556353690) (lf 122060556353690)) (node (lf 3350935) (lf 972867686445547556) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 900814491930394668) (lf 10671579287) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 136347495776352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 855771894291628052) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3187075) (lf 909828285167910968) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882795696314450053) (lf 918844284206678088) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 90067113590792198824411146) (lf 98964503085108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 7305649318299359805448) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 6789149499130388987926) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 9329164394) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080961229026328720) (lf 1035930175722487866) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881943) (lf 74773770665992) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277079) (lf 7969786161343779700768) (lf 3277079) (lf 3277079))) (node (node (lf 32437673631771) (lf 963856088607408156) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819308705) (lf 1080976069211586636) (lf 12819308705) (lf 12819308705)) (node (lf 6510338129) (lf 7305676342096147333132) (lf 6510338129) (lf 6510338129)) (node (lf 3490125) (lf 8191183122324250886182) (lf 3490125) (lf 3490125))) (node (node (lf 2886000675) (lf 963864886713696300) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 136347898544234) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121032805) (lf 999889283538255892) (lf 8121032805) (lf 8121032805)) (node (lf 954848892238331932) (lf 891820485338775620) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 900799099506311300) (lf 112157300195339) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351106279510458380) (lf 954875276826345526) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843434569) (lf 747672311913824264) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986667575) (lf 7969822184643240591382) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 8486276978811053899804) (lf 11879587985) (lf 11879587985)) (node (lf 1387139475112755220) (lf 8855392028460266979400) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106603593) (lf 891789696731086860) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277089) (lf 747687703466000420) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 85770363551772) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 1035944470984310868) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 909804097522712588) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8781623047872106397734) (lf 3318163) (lf 3318163))) (node (node (lf 55528894341157) (lf 900818886352879668) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 7453115184498247565320) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 828759092217905172) (lf 15906676909) (lf 15906676909)) (node (lf 94566456066059) (lf 122052770775120) (lf 94566456066059) (lf 94566456066059))))) (node (node (node (node (lf 1204357) (lf 1080962874132037643) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 918833286473154612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760746287240) (lf 6493929528659879837704) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856913457) (lf 108858631045140) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112710479126669) (lf 125353386082400) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 131948912312374) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 828737103596027912) (lf 1728659) (lf 1728659)) (node (lf 8523735103) (lf 6272613645666841002010) (lf 8523735103) (lf 8523735103))) (node (node (lf 84023517546408279781031942) (lf 963856087936057372) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 466997) (lf 1080973869248757832) (lf 466997) (lf 466997)) (node (lf 136903762026697) (lf 7969687071156861091852) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473717) (lf 8191183121224739258404) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 1080958476085542956) (lf 4228128799) (lf 4228128799)) (node (lf 117111747322053) (lf 1080981566769725526) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 738675003700232212) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309935) (lf 1071953475720249392) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483101701) (lf 126453166161974) (lf 2483101701) (lf 2483101701)) (node (lf 7046832165) (lf 963869284760207412) (lf 7046832165) (lf 7046832165)) (node (lf 1495237412451287052) (lf 6125039683181291503624) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 720658409120333846) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 1117018061242564708) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 9150485882748046737466) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 882780300735184904) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 6789140497428692369440) (lf 3244301) (lf 3244301))) (node (node (lf 3825475605) (lf 900805695837372444) (lf 3825475605) (lf 3825475605)) (node (lf 104466155389082) (lf 1080976068271931468) (lf 104466155389082) (lf 104466155389082)) (node (lf 1810645) (lf 7453223273088327909388) (lf 1810645) (lf 1810645)) (node (lf 3227973) (lf 6789167522324991524902) (lf 3227973) (lf 3227973))) (node (node (lf 14966579351) (lf 918828890439909420) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 136347898544224) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 972865486348091412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9060139019) (lf 101162049732664) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 319495) (lf 109960223260744) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 900822184887795766) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 8191093033839028895752) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 7969741119849947774998) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 136347898544135) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 102263037886522) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 999873891047030792) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522841) (lf 882793494874718240) (lf 3522841) (lf 3522841))) (node (node (lf 10404224882845061103626) (lf 963856090620674076) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12752191648) (lf 8855401042256591503444) (lf 12752191648) (lf 12752191648)) (node (lf 53332287299617) (lf 7305703363693911605260) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244369) (lf 8191210143922015158310) (lf 3244369) (lf 3244369))) (node (node (lf 12013838499) (lf 1080958476085887020) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1103483074781839396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161865) (lf 828753594659684372) (lf 7584161865) (lf 7584161865)) (node (lf 1035913685262712860) (lf 909835981749305414) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 109960827576452) (lf 963886877550231636) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577771) (lf 112158642372662) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192777) (lf 7231889363602151653384) (lf 62128917192777) (lf 62128917192777)) (node (lf 136356019618006) (lf 7969849206241004863510) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1812127763) (lf 810733698457960476) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751396) (lf 9150548940839411433544) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526426882121) (lf 999876089398591500) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408169) (lf 7231889378995314442276) (lf 3408169) (lf 3408169))) (node (node (lf 1279039888305635348) (lf 810742494550982700) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161633475) (lf 1080980467258097748) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339044) (lf 972854492306014220) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391845) (lf 7305703380186586021930) (lf 3391845) (lf 3391845))) (node (node (lf 99517413499013) (lf 98962489393204) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 675614712372822024) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 855785088431357972) (lf 62129856929895) (lf 62129856929895)) (lf 900818890580885556)))) (node (node (node (node (lf 1204359) (lf 102263909990454) (lf 1204359) (lf 1204359)) (node (lf 3288653861) (lf 7896161325630509187124) (lf 3288653861) (lf 3288653861)) (node (lf 12175328513094792527882) (lf 7453160220494521352200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129454063665) (lf 118753162035220) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6346382602072256233604) (lf 7114326027) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 1080989262411497526) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 8781478916191355863048) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1040497) (lf 7969714100451206758426) (lf 1040497) (lf 1040497))) (node (node (lf 117658348609670) (lf 85770363125788) (lf 117658348609670) (lf 117658348609670)) (node (lf 16711622837) (lf 1117002667207360584) (lf 16711622837) (lf 16711622837)) (node (lf 136354006221000) (lf 6272613637970259607564) (lf 136354006221000) (lf 136354006221000)) (node (lf 3408183) (lf 855774096133701668) (lf 3408183) (lf 3408183))) (node (node (lf 6375596059) (lf 837764095133827116) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 1080989262411497568) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526599) (lf 891797393312530452) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424627) (lf 882806687403638840) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 900822189384204346) (lf 2483200005) (lf 2483200005)) (node (lf 3825606665) (lf 1080962874132398132) (lf 3825606665) (lf 3825606665)) (node (lf 112713566560397) (lf 720650712538939400) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 6125057705276382412822) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 1117019160485757030) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795126800) (lf 8855355991966666555450) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151126) (lf 7969885227341442498568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 6789149504627947126816) (lf 3162383) (lf 3162383))) (node (node (lf 5973155861) (lf 7896161312436369653788) (lf 5973155861) (lf 5973155861)) (node (lf 34638576148527) (lf 9150611993433217990732) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832803997) (lf 738667311682322444) (lf 14832803997) (lf 14832803997)) (node (lf 3260743) (lf 7969786164642314584102) (lf 3260743) (lf 3260743))) (node (node (lf 6509830173) (lf 8486457131592242069548) (lf 6509830173) (lf 6509830173)) (node (lf 98530627489893313900199942) (lf 1117018059967381604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274597) (lf 792723697592205332) (lf 7047274597) (lf 7047274597)) (node (lf 85765531074571) (lf 8781650079365475319864) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 1368199) (lf 1080973870792310856) (lf 1368199) (lf 1368199)) (node (lf 837764100167843978) (lf 1080966172666970166) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731143) (lf 6494001586253917896712) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 7969759134248457289750) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 6641602571436743295004) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 918844281589432392) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 720652908340871180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277083) (lf 909815092638990368) (lf 3277083) (lf 3277083))) (node (node (lf 10537361555) (lf 1080949679992864796) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 1035944469373648980) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 7231952416195958210572) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 7969885243834116915238) (lf 3391829) (lf 3391829))) (node (node (lf 15235080355) (lf 9150611975841031946284) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 5903588682303826657288) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 999890383049900052) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 810742494416699403) (lf 999907975236288582) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 614411) (lf 1026937272333533268) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 1080980466318344246) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 7969759126551875895304) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121032761) (lf 8191246163922941165590) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013756563) (lf 7822230220953321111580) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 109958277103688) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 6124994649384040972300) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 7969759141945038684196) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397517) (lf 7896017206044386557996) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 1080981565830070358) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 747680004065902612) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539301) (lf 792726999885283370) (lf 3539301) (lf 3539301))) (node (node (lf 1026919682631049378) (lf 7379535397975390371892) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333810761) (lf 747672307484491784) (lf 57730333810761) (lf 57730333810761)) (node (lf 110620845065368920025317422) (lf 972878680487821332) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 954862086109429812))))))
set_option maxRecDepth 524288 in
private def p27871 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f4127479b88aa41c220fc07f083d1e6614f90a68f2f194c80a479588a6428a3c9c07921491e0e200902282a701ec0a9409180f202420aac07b02a9055e03d8156878301641e0408d80f2023220ec07f08390efe02c83be878b01641e243c380b20f0a109c0570425045e02a8116883701fc20d408f80f2023a049c07901251a1632986848ec31ea43b047798f521e0a390c7a90e411dce3d4877880231e8c00846cb8f461b2a35fc7af0d7d1cc63d787928e371cc438d47098e621c2237dc7310df51bae39886ea8daf1cc436b47658ee61d923a7c7730e9d1ba63b986e88f1b1e6c3c647858f361e123a6c79b0e991dee3cd877a8d571ed435547898f6a1e223c0c7b50f011cbe39787988ee31cbc3b8475b8e5e1d6a3b7c76f0f2d1e1e3b787868edb1e543b646ef8f2a1bba39ac7b10e6918ee3d0863a8d571e7431d40118d560042869c325033a0a741a1421580be0852868c67120b140fe042903ea06f021481b5039810a40e2809c5ed20251a2e329868a814f020405340a38102028a2c2c6550b090bde32c82f6884b021c212421980be086210bc05f042d0986042826084b3021412c425b810a096a12ec08504b9097e042825e8957195c25543d580c20f5208cc05d0231047e02e811e80eb016c03a40a18102028204fc081013d029604080a4823b017408e411b80ba046a2c1c6550b05162e32a858a8b0f19542c345898caa1622258c657096112b632b84ac8953195c25444af8cae12ba038c05b00e10bd632c82f485f3196417c42f38cb20bca344c6530d1105a6041816887af01841eb43d980c20f621e9c06107a5433e338904ca03b196480e501786e2405a804c045201101be023806e843b017c10e50cd84e2432e38b87058f361c12864c2010bda1a4a85fc05d217d431e2f882888d0b1454339868487b701841ed50c58a9a1cb624785328e571dbc39646f18de21e8c39547478e5e1d1a861c6b30db31ebc36c50c1805a0eca85fc1a9023142f615a9074a17706a406750b983a6080283dc0ed00db017c03682148dfb0fa483d42518dfa09427fcc0851ff142de15886108d8b016c022807081631b1405846f38086016c37950b5808a4032814c04520514276008909d0d6d01b600c806ca16742040484077808e01da858c61d08f9107e1b2841e8e8b1ec43a250af810a0a9406750ad8596033a855c0ef038d42a602f82a7019d429e0ce807b01ee0c0483c421b80be086a852c0350121428e02983eb078142863a9847ca13f03a431646c98d9202c284ec7a30d55107e2ee841ea137154480146bf8d7e02c2838c55108fd1aa600880b120e21aa237fc76f0dfd42661558610a12f01740db84cf02351cde3d18736a12b075414547438e5e1d0a82bd0572115420684080b08d831b040585073864a02c48398152a00702c423f90030d7d424e1558624849f0c9412750838d4a2c12833c05f20cd1ece03e824e8e271ecc3894a278eb61cbc35e46bb8dfe1dbc35d4947810203a413f90829213251c51381071211251e0828109128d08561538214a1231c5c37cc79b0df1419e1539066a11f09fc0c74a3d8d4228f2363c6c701611d7e3d9875ea11b0b54174508b85aa0b9a844c6a51761421e0d8834aa0ff039483f506580ba419237ec0b120e21bf2842c7a30de141e602a80b120f2045a392c7b50e491c4e38982e68d6b1ec435a46f58c761bd43ba50838092027a840c6bf0f5e1aca83fc0810086027a83ec04303191b0e36180b0a0f702c41e086c30e7b1e8c39e46cd8f461b3283cc6cd0f461b0a4c1c5fd130541de159907580be085236fc7950dbd1b6e3d886da8e731ebc39c50738db641c63d886c08de7039403646cf8d9e1e5437946f58f6a1e72356c6ad0de941be154834a840f1bd405886ad0d8d07fe0ff8019040d41b62068072a0d702dc05c834aa0d3017c159906783a60852832c1b5023101ce02d8072a0c71a744d750618036417e01781fc8e47195c1cb853d09511ac6358872283bf07740ef8650a0bb150404b505b8422395a82cc6530a2e1a1282bc7a720ab1ecc3895053a03200c238ec7b50e39414608a83048f3f0b4c10883028ec31e7c31d46d58f521d82343c6530d0d1abe35786d4a09f194c3388687069a18aa826c6530d09412e3ae87698f6a1da2824c335066e0b7c12d504793a21a844f0504585d2410e37287158f521c52820c2cd058a033a81fc1e30562096a04bc1c5012e062a81ec66f09ea045425f503b8c7e3fea81cc2af04b140de156825aa06b14f42f683a3088940ce32a85830d2212a2818c485093940be00b802d075940b619a8339205702140ea82af04b540a602d80ed00d9409e8138ccb07d232fa813d023199e0fb465e50258176032c0e3502387fe0f9c661502180c20f5433a83d2a03f1e54367501d85b20bca80dc0c1018e00c280cc1d703b2194280bc06108c20f4a80ac0610d0a19c433983daa02717a42f889dca023189431682ab201f11ac067468b8ce21a2a806c0eb2017016c036406f81d6016c206806e8d1b194c346500980b603b4038500788f6401639c90038f5e1d4a273c2ab0c1d1386273864709c140060d681c69fff1244249864f0c820bcc7fec1fb03ea00c27fdc5410d253fe6158825c9fef1e9c3bbc7b30eed1236245848d006108760ed82ad04393fd623984771671) (q (ReplayFast.packedGroup 6 0x1f2e3e581050212250a3e5c905020e288a3dcc7ff0f7204243e547ff820e04143ff51d79b8e373425c8d7c8e47145c39151a98abe15d2318c6310c6646a28eac48f0a5a231427451d3835645ba8e8c1ed05d61c5c38c877b0eca15dc31a849ea39f1a440c451cd8ac6160a8e5c5bd0aba15d421891c98e9e1df28e3c2dd05ed47161c783a10061430600b90c0a387012c05351c18abe15dc8a7d14f0efd46fe17e8eeca37b041c8da51b79006467c3e091b1236d46ee0f5857a8d1314543444f9b8ce21a1a73ccf9b1cf20bfc7ab51b9804e41d28dbc7c10d0e030405e80870106191c2a68534a367071c1ab51b18ce61a1a31dc63b0eca12728d0c5e70d2543962bb8daf8ef61c5a6d4c2d3020a0ba26cdc2d305d136066d2816f19c1348e05990e49a3f0d2c1ac47c18f82200c8cf48af83d621f62af8576908b02146cd884502de05c46d448459b3602040428ce502da347a401c6a50d3a22ba3e0c8030f8120fe29d8692906717342bb48298bea207e2af824d0bc1200e04080830a7606323fac5130fe51f063e787c08fe719cc82647cf810e020c29b91a08f87145c8a447c1863e0c243de87c3103e1f043f9882905aa0ba438c86af107e02fc0139075236620ca3dec7bd020e041440147bd8f7a04243e747c38f8602fc013907521d602f405987cf038e02cc00a900b108606fc43e47c3802a0c7c05f802720ea02cc805830921d602f404280830fea1f0c3de82d705d21c4438c871d0eca20fc421884517fe2fdc180834b1809211616b8129028636041828631093d210e6d38bfb1af60c041148daf069a36aa41fc0b3017a071a3fac31f0612348c3fa82d305d21c643578765017a02cc42281c70a0206fc8ad814b1b6e210c0348515107d35e66bc8cdb02de35ea6c0cd81064a35e2828c66f20a1348e05e80b3038e46c469151b5890a13cc24f4d23817e02f41a58d23115d46c605f802720ea46c2691c3411a4546ce1848501037e052c8d68da6a36302cc00a900b037e46be6d38bfb235b08c46dc51ab8cde04542798107097e412c24f51a9893e469e17491a58e361d9a8d1c0810106061a8d0c4890a6543ae05e90eaa33f22a435088dca3371e343944e9783d645726cdc081010a020c6868e9702e6366a691c0810106343e687919b1b5e05c46914d0f9a1e3a62358c6b10f59467632c86928e5b021c041872c8d1319cc3444d1582e605b468a4d0f9b3a05cc687519b82da05bc675519982e234a28cbc04b014546560f081e30ca1464e32881e30671464603e82930d8d463e0e98216a31b14e48aa518b848608fc7a8518983620cbc0b4518781de06ac0675185894e14828c1c0ef230306b4067517f88d20f628bec2a504b545ee152827522f3075412c423f847e323c1168f40a2ef359401c8e02847f0904113823f18dd45d6351869d16393a36247913090d3157c2bc484f9d1a213c1c188689d1b0e141bf88589b2b10ac2148cec9b17362c6ca8123027a3a342ee8e5e9b2b45d40988d810bba36528bacded0bba389a8b9ccf50262336a3d9c267011a1aec3d951718b52085a8b7c085055e033a8b6c0f301ee3372378c04d00610d1614e81cf0602084c3788344a2d7117c2c783c0a2d3033405d8217003201c28b3c4d322cb06bc07c811a918b11844625039865e40e2141c28322c703a40515161a2c217542e68a46a2c329442e78a4489cf11ac2735115867a44528afcf4d05fa395a8aec55d0aed456e24284ed093d45663c08774a2af1ddc2bb5155891e14ba8a9c4890e4523161b883d4913b2314350889c876b179c31641f38ace07cc2c243ab8756006c1da5151a09a19142c2514f8e360b9a8a6c64d0b11452e3a68436a29314dc24484aaa28f0b6419c51458ebe1ddc2ba86350939450e24484aea2830d3c19a513f874612ba89ec48709590db632585850b0601341b683aca277121c25551398f121c0289bc3a30b1144d62fc85e2a26714ec898c1610a5d40ce1ce9032a25f159c018512d8e6a1d52895c5670aca00c2894c4890a5942b616190aca24f042c0bd51258e1209c2891c2c906b1448616a8328a23f1a1c1a68626a23b0ac488dc1d504b5445e03f8079222d446603f807d2225445e23a8434a22b06f41ab51138abe1792888c2af065e421a887c4350e9a1b9a886c08101ce033a885c01703f9442629c8532a20f0da420383d2a20b012c05051038d6a1cea1a1c6c70e560d0a880c043014143fe2a4848f0a5943f60d780f902d143ee07f82d902d143e60d781189fcf07fc10082db05e93f6606c803d085e02427ebcfd908aa11747eb4fd99fce114c7ec459f8b3e169432850f78a7a195c3494d8b9b16048c09e8e829b17362c0988e1aa1eb14fc34950f38602434a878c37506e61942839c07d053a41ca128c07d053a0c9412850ef88ce0f6a876c4550d7d43ae0128118a1d306dc08c50e7802e402a872c015201542ee02e90baa1c70d2406750e18372403a86fc55708f543761b083bea1b701341d650d98f620ec2807c2b7201d435e217808ea1ab14f425550b386d20eb2853c02f075d429680c8200a147194c34950a18d7e4282838c36907b5408e259858d07b54056234836907a91ed61b083c08f630dbc1b68650850b0124142844301451ebe14286928f53067c35f47a38e3a1c423d0c04520151e7603c90b2849f) (ReplayFast.packedGroup 6 0x44fa5eec023002617a42f383ae90db031c011882490b7210c5fd8bdb02de2fe2421c84317be05c4614484382e605b45ee483583de15ea412c5e908491fc61088e4e8f73018402d8c9507d232723dbc06100ba016c61383e9183911de030805b188a0fa461e43bd80d217241dd8cc2841f179c2c1420b85920d72088c5392339031602e805b1c5101467da8c0d0ca6018402f805d00b6031428a851708260dec23b8683063e0444105820f0486014472d420f80be01741078d7f1c9a04d41a98e30841f017c0948123235e0d4c6ea420b80be016c009805d004231bc5ff8c1502421ee461b853b06a61a4c62f8237188e160410141119f6a031428a851700c2016c606841306f611dc18f86830222082c11582250026018402d8021041e0ef46008c0717fa0d342c98203180a47a41808834877b083c06380c302420ef42a68c8c877b031c061805b06a61534621420f8026017402d802117ee305c60987b906a607f429d908e8417017402d8051184d044602e8231045201447358d9306a604d471e405180c2016c08880511c2e048c661411180be016c6f0812318dd0146009805b004201448f4820310da048c1118dd080a3114c02d80511c761fc408a811302221edc41288350212083c10583bd181e037403286a888ef3ed4275805d0d0e196c338920b1086377c23b885b0b263a3c0978fbc90b720d4440888f090a0454825447780ba016c64d8c2519ae0bfc6c840c59f6a3034062882110b6017462783eb00b60fa4613805f18de1a0c009802108ee47a4101886d98b2087c6078c8f02420d4c622447780b6313c1f4805f07d631bc44d87f108e211dc4368211077620ac28991f1104921b602e805b184e017c63788bd106a21b42f483010c5a0d346554c4f8d06018402f805b002600840348c651986175c2e482250456313c642820323ea47a445e485b981a016c343920b108621461f583e919ad210e030805d00b63ea4660812f1cfd208618f87f78d0e192417a40c59f6a018402f805d1042210c062831f0d0e19c4905885b1cb239fc2c98e8e818b3ed441088510a32017402d88430ca6031405a805f002600843fb8e5b182a090c11e85371c9a38fc8fa82cf040621662f786928fef1fdc02e805b00260084108885b0ce247a442c820303da392c1188c1290a3210c02f805d0ce6144c3438851063e1fdc08492171afd210e02f805d00b6045442986730a261a1c428831f0fee042490b8de117fe090c0948dd506a6210a90bc7f700b6004c010821110b647a442c820303da2ff41188dd0a42704242514fb59f6a4884909805f242d4886909805b1f6a3342909c06100b6413433984152429204e33992128fe31fc41088812a43f087c1118c8aa43b453c8ae521b845204f46df5219982e049c6004fb5a4164132606cc0d24163ed237ac2d303da15748ae866d0de9485690a888b0a16214a90ac4f509f2215a909c06100ba121c272520b818e030c339854c981b303402f920b2426485490bcf6b04623fc290ac05f00ba485472c8c0d2416433c27a889b905e084444d5215a4163034098921380c2017402d8cd1184a12e466052118c1a16d2905c05d181a0184270920c9f6b30348264e3b911e08444154e29828238a471d8c031ecf04ac5fb4e3b80ba016c09b8e3382423062714c05d0282016c6088bfb024a30ea0a0ce29028204a409a8d849c5338a46d6812f1af538a6091813b1c6530366068e3b1c511b3e10986cf022d1f5e7fd87d69d8730840908c089c77031c061854d099a38ec3434e858276048c7364e29981a38a43418e3b863e3b0a714cfb500ba016c7424d918b2620d2606c0c7018614542a68ddf1ece303471d83532416323602d8cd704563232606c0c3018e153402e805b1b2230940908c0c9b23017471481351b21482e6ef805d1c5208c47474e3b80ba016c6218e291c753d9e06180c70a2a15347cd8f67241538a66ef8123046238a26efc05f00ba016c6368e590246377a7b3c06100be3fbc7ef85931ecd3a16742812f1999483e41786a11075483644a86a11115482e46186a11135482682a82e8a40f04a409a8d8ca40b0fc4743520387e238828f8c109181d3b0e030805f00b6004c01091f1040607f48f48ec3197a333c63485930456216c64485d7059222f2761c05f00ba01a4410885b04223da472a824302523cf41a98ec2a40308ac62551ff986e08ac61c51fd8462090c75e51fb84862ff28d7c05f00b646ba8fcc109211a1c643b291b4a3ef37d460082311ba93b0e02f805b187e3b0c1188ee2a09712fc825849ca3eb004c01091f3859207f28f8c05f00b647c48f98eef9dde08c462951f380be016c112823d18d147c602f805b199e3da41118f2aa3df08a41118f04a3db17bc2c551eb8446333a8f4c06100be479e2b185b29af304146bc503d890a430c825903ca18704248ad400d81b2067c0b890d7218600328f2c53b031d478e1b083e1077d250e0218942a0db011c83651e1a0360f523d9c46907a91bfe76882291d89054e05d80b90c21003607a817102a9000e0ef907480030c94133800302a6000400687b280071b8436f86ff0d72093c001808c8f670a4c3d951df869e0cca8eec29b0425476e0d08116a3b314e421090fe9287039403847ff88ca0de421247ad8f121c422b8c7110e361aac3d685710d01))) (q (q (ReplayFast.packedGroup 6 0x1e403e870503d209c240ac4670996441a3f7c8a30d4223523f5c69100fe01e42f785eb116a44643c7874f086e0dec1c28381110a218424484a90a2e228c35288d08fc723242f587ea8fc309c421b87090ea109be3ef826f0d4e227a310c07900fa211c3f0861983de09c22f1c161117d09be380826f00fe01f42f19119226a186230dc1d320e918663f785ef1171178e380878f0e9e445c13785e30f1e1d3c88b878b0ee622642af880c8bc717bc3f2426f80fe01e403e86190bc61e443c787090e9e1884137461980f201f430c861b04dd186603f80790e0e1d3c30c84348e0301fc03e87010bde179c2f6886f10e21f8c40a913510e9205603c807d0f221c2415e826e8e031c0443585e9116a1a9c44c470180f201f43808815102e17a446487ed106744640f791250f21205e40a807900fa1f8c0f7886f04e244e488c48158bd617c443847018e0220cc2f8881710dd1c0603c807d03de09c438187010e2a1e2488c88150c6e1574173889d0d460c247cd88ca902b01f403c81ef04e2205438148338fd6205e88c855f0f1620563b9880c902304248da480d83da20ca3efc7df1019188631084348fbf1f7c35388168fbf20542f3881122321e3c3a7807f00f217a43fd84370bd61f7c03e87910e1222bc2b98270915f17ac3ef85e71022205488c878b0ee622ba74bc5bf1d2d44b6153821aa20316fc0f59037849245743bb86f6a04f00ac00b8202a03f074c10c500f8c9a16ca801c2d906693ed6158860a839f073c8ee4e9f870a21a25e9cbd323323a7a09fc13f17ed3ea61f5886c9d0b2c3c58a85f716312c3e2fd85f9161d39fe2ea85c51625377e6ef90269c530ce413a902c8f07377c667878319a5377e7da8e289a9731146138121181d345e2eb85d51615331e58a8381168d321602d80e5201d2f76072910091db075410048bf891214ba45ec6510f6222862b58030911f0ce41a5488d83b640da304c60911be07b4476460983d207ac48246078c0e0334304487f852e038c30f90028faf012c04f47b9981604bc6c7473587e610bc01e80d908a60d843dc91e30e761cf439a8757070e140423d47b987e610bc01e80d909e613d41c3912d08f51ede27984f509f62d92089c36108a610bc01e8fd90f3a1adc089873d077d174e03a80730176006c1e944778a82063a236c05d00b611dc23685d3184211dc3db45d380ba0fac90244779bbe048c23b846d00b6489223bc47707ba22843dc846d1bbe32140918e7f0fae223444784a707ba21fc02f805b18d2164c45f85d3117a2f74349488f82460f743eb888d01e6016c2c6888f1a2e30fc663845906ca017c02d8c690a3e12cc1a783c5194a1cfc0d08301203e045a447c3dd10fe048c3eb8881894e1a4a3ebc87f0046004c1d883ad1d361f5c2b191e924421a0c28e47d780be016c73f8d4b1102041c3eb488d8d06144c02884bd111e22342e88e7f80b6333a447c05f00b647a44478ccf1a97164c6344c858242377a23bcddf024211b41f483eb07ba2284642847710fe030c05a805b0046004c0e38d4b075a0ebc25386930bde028c5fa4d4b90fe016c2a0869308862fd2642c46d11421ee464284a707ba21fc01180130042352c1a986931cfe0ebc2f890c907d20fac02f805b1cf939fe1f483eb00be016c2c08e7d98de323c10f8c589a970fac23b4d17818e008c21e8424990b0f7443f83eb1d36008c0448c8500260eb421dc43b0d2532161ee802300260eb406180b5190a15040e38476990b008c00983ad1d36112a627c1fd0b1130be03c807f1a952fb61f28fd297a705cc0b68d16914339fc23647b99bbe016c236805d0f7230641f58e848f73016c6ef81230f72325a236cddf08da048c030805d1cfa100c740486d9f520fdc1fe8fe08f33008c0098539094e0eb2291c539089511b602d806100ba30746ef8c95189e11b4914446f82e60354047446d80c2016c02e8c1d01e632f402d806100ba30741a78ca10342017c6328353190a0a54180922f01c611b483c879900f230bc0bf8bec88db016c0308bd308aa11b4228846f198232ec450852310da1a4a917c0c3016a071a916c53f22750036020800ca457413432384aa989f016c0308c4f1929485632584ae989f12cc02d806107ba485465f851f063e313a914c1211879489e290851f0a7a121c257522380c2016c9129223195d48966c88cb707be333a911ccbd07ea330a910c06100be19d42d94d9187d23642427c3dd109d485e33a84e8a40709ac0484fa99f523f2a8fac5e7239947c60948e7a9bbf47c46ef920300b630228f8cddf00b60fac709c3e9181d377e030805b1bbe384a8d7c7670e360bba89fc3eb1f65423e2008fa49cff018402d8fb51cfd38c67188fcd080a3f3a718c3fb1c61412e1f283f107de3f527decdaf0af53ed61f783f107d63faa73fd02719a6018402d902707ce333a5f8ce7f197d21fe01180130cae19541d84865998e10b45f8484f909e21941c0887e9f53100c7e74e9b8046004c1d885ed07593a3e32a85ed1ff539fe65a83e319a538c61fe8fe291571a744554e299c5210042018fe29c533f742028fe09bbf301c2018e169b230f8c6594d258ac6161264dc6591ff5323635088d88b6b16d432285b0988714f489d4c2998523a6c0b88d24985305cc0b68d10981b048c7404bf988821a4a5efc4870a7a) (ReplayFast.packedGroup 6 0x462e02480a0a30f0c0c3d18d9aa2731df43bf871b0eca44d61768639094144c62fa8624a24b1d9425151219d3e472421b48af915e1a843528b788aab1a945104431894615542185119a1f2445e5e786a1175d43e6352869d1761435e2ba867d094541ce4ba86a112c1412e52a86a114812136238884c9f0b0e148184f838cea16b27c0c37108c210927bcc40f008e105252ed08d05d20b4c52e4f018ee621a2763c53d074a12ba760cec10d3e1a745ba4ec196ee1a8c5bc4b639d821a7c3508b629d832ddc3538b669d733aac759cead0d3e1a745d94ead9d562ed43518bb69d571a8435386a517a13aa61858d9a985f30bc5e6c6a10d4e2f32753ca53147e3a8e34f8a4294a71a843538a529d43006c1014e8d890a1d82718c67309bd37de3b2877c9bd30de41b585829bbf078c0ea85849bb30e648e64d918f4e35ce82a875f05d218e424f4d718ac635b26b7c6730a2a137a6b6c6710b5917e62fc85fd162135a62fc85fd174d356624986508f07377c3c14d518c7a1a4a58bc2c90c59232e15288ca961f2c3c58b439b873611326a0c30f1b3534be38d8d9a9a330e642094d139bee381434d8e009a231c541744d0d834e033a643cad70d3a2b52642cba30d3e2e7a63dc539214530be5d8869f175930ae8d784a291ab1a8451648d18ce61462465c2b10c4d23260ed82ad04c122e632a8692916b13f427f84ed15ed22ce0ea8202915f2d9434e8b6691471a744b1489f8d3a290a44ccdb71c3e15447114001852e000243ac063231521be0ce907284a30674128486b81d601d237fd1fd0dfd21361c091ca868b06841a2484781023212419c03b2405205e11691ee90270fc46c847efa09638c23f6c19f02ad1fae06c90d68fcf0aa48c347e3890a46aa3efc1ad0a991f6e2f4862c849f0a74127479b81c21e6a20fc459083d1ebe29d87ae8bc714dc2f141dd83ba0862237c03908dd1e4e0d4811a8e0f16e48ae4701856a45c2373c53b1d1909f607c90f881a7034c3c9427b85b20cca137c513102509762f585e902f2097405d8885014909762f585e902f21094442801b014d05e643086210145025613787df00f601fc03c807d0fc61c1c04a81791ada3544689825d04f61fb440b872910de21341978d690d32235213dc07900fa01fc6a887010bde09ec45a8d3722321e3c3a784370ae635ba12ec09502f201e403f85eb0bce1f7c12e81ff1a6d09762f385eb0fcd05e604a87df04de1f8c38084270d2221d413e87ed102e1b9c394886f109a05e43ed825d110905e603d807902f2228c2a985591ae51f96212848906ef0dac257425d80f601e44468377019a1194230825b04ba078c0b0852f1a1634646888647108d0dde212802f06ee44c412f427d84fa025403c807d0fbe09bc43a85e703fe1f9c69746218032006c2d8c25b019a109213ec7df04de21d404a827d05620a94315427d911a179c380842700f2096c01781d503c6109423284610fce34d46a08d2d0b2e16c444e40958fbe09bc3f186210fde1fac07380e901721c1c13e8701084e01fc03c807d0bce227c04a886b1f063e0476385510fca20cc44c486b8172223412d81d510d5227e03f807d014e0064024825b0fce3bea3f5c70704fa1c042138691014a1fac3f688170e5221bc3d7884c8fd71c042f384270146012402180a50fce01ec03f8ea318a237240bf81351d711ebe0b0853084fb1c04348868f00fe01e403e85ef0bd61ebc13e88b51df644643c7874f086e15cc7c246218fbe09bc3f187070e02109c348807b00fa22bc05d8425005e006c1b583770fd621840538885095e227c3ef8701084e029c2f382050c4122be38084270d2201ec03e8875232e02940518019003601248a18425019a096c4428621113f1fb4426881705aa1ca419448858d22220e0b0887b8a5e193c19c46218e0201ec03e85e70c421f9c7508f011dfa05fc759855111320e1443d47e783da07a43f3462180f601fc03c807d086e3aac3a4875102c21c94384886f0c4121d638387eb8fd61c02383c7010d2201fc03c807d0e0d21be03d807d2241218605c80bb04b600bc21247e384de1f7c380869100fe01e403e88610e0f23243f185e7116607bc13887070e9e10dc1bd83852286220a430c7df04de1c043f587ef0bce218443781ff00fe01f403c8d510e02109c77d887505063e14021823d18f521d603e807f1df601e46a887010fd6109c7bc887501ca08d463d487580f201f403f8d5100f63ab405280a302fe010c7638de9026a31ea437c8610fbe09bc38087eb00fe01e4446886f0172096c00c81d510d603a46b78c2f044a34da435c07f00f221d4380842700f601fc072886b014d21be3ef870104de1fac44688610fde179c437889f03fe221244fc07b00f201fc68981b3111a30bc31182a51ade35c412d85910042078c44e90af08ce16c2442c07900fe21d669b8c2f043e3562438c46b0562033a437c88d0e02109c03d807f014a028c00c80430092096c152886b90d621bc753486b80fe05fc435886f90de31441148f0a90df087c1118c8690d73764760813518cd21863ef826f0fde179c38087eb084e01ec03c807d08c61094017801b06f20dc4295820510c2343475080a30506039475482351855218603d8079111a097c12d80b9055e0ac405183351a3234446858649108f165c2db889c902f)) (q (ReplayFast.packedGroup 6 0x28643c585df0bea1a5434b904f1c1528262f5874892d3250421888fd070a01b408585eb0bd2221447785e7133635044f590cf09d60c2c0f68c2a9283250421848fd91fa10c2477c5e70bd6106447e8941141223bc4b488f4941317ac20c8a090d42480c3ba8789223e274a50cc7150daa128c25084eb0c721a3418482e89413042c2f5899b24061dfc38d8ea8928317a42f5923091fb179c2f5904680db10c42f585e9110a293c20c84310bd609742f385e9110a448403689410bd2179c2f58a1d11fa1a7450d81ff03d6041c6e88dcf0ba228243428a170a8a2852036ca19120a022c0ff87cb19c233e411e8237044a2f6c6738ce3059a01b24b4d11f0f161dcc4b45121886217ac8ee48858d2205e444248618b1616141d3912e886321842188539214622ba88bc2d305cd43e66d782eea127424c3165099a13218b204bc539084205843a5852f0c96193c81683350b120abc21f825b0316025c01091d290c310c429c88b9086214e487c8861214641ce3f09072a1f310c429c912121f2428c88b5121962e10c489091990a72108404390a30a721a4c320852f02ca48bc35088a5239148be46c91c9a0821f6a6b7cd6f05dd46a68d38810a333042c20c869d0d4a2e8c2af89db03de18942fa85df0f161c543b982ef0cfe15da8a7c7670dae052a893c1150ece1b5c0a35121913e14e4851904a9307260c4c44b21886e47242bc4a75870a022c3a8454f83de263a294c437239246a2218c54f0e9610c4310843124522c5c8cc84310a9e2c5c20c896f14ea1a845ae855f244207bc590808b115e428c2948a7906720b4c324910f0e061e2c13985df057217d4314510f8e2a0b9c6b7c3090d0d2d1602480a694eb10c458b854f14ea25bc5bc90a30a522d9c19c83370c92270c5b681ef0d0e0d3c08281bf03fe369253ac679115d10c62a7874b0862257458b9199162e153c3a58431149e1064475893912b2157c0f78e9f0eea1e2489885de93331a542ef48eb91ea1a844754883a29e3a7a3a5c53b110510c658b9199162e10c451e810b08322d2c451808b13321a845ce81ef070a10dc3a58a950e2a225a4ccc10b17820e1488748a393ca1a844ea4431962e4664218487b861630aa3a4c9eb0d422762374cd250a4f16d4833862a88631d24085854f1f022c5c20c922f08621ba4350887b0a4e14a419b8339067a0b44324864d1146022c8908a910cd20c2c17487170e221e3438e911f06062e6c10485b291471a8459c8b3114e247f42af81ef0cd21c5c38886ab0ef612144348b27070635bc56f487b962e1d243748431083248bc085887b0116448485191e890f73e0420c887b0abe07bc34990a30c7a18fc53a82d305da1c5c3c6911f0bbe228c5a2487ba1462cfa374c43108322c5c2a78749245e042c7c0887b0a4e14a419c82d11332022c8908ba315460c2c17487170e321d343748435886a15640be499996a22d0459d91ef03de1c5c38c877b0eca21a48ad8383165e35bc574487b8862106458b8749245e21ec045912121462f1a43dd0a316a110c620c8b170a9e1d24085923110f614a419c82d108621a844e8899106160ba438b877b240510c64f089db13360e1418582e90e2e1c643a68765086121ee58b854f0e92106491792310216449c91983850d26428c4cc887b0c860b4c334814d06660cf418582e90e221c6438e86e90eca0c140bb812d094548ce85189dea24f2c5c85189ea8ea3042c21b874b0ea21b5437584a1224e120c0a6852ea46326dc35089b0a45f042c352869d1a8248bc0458ba3224307bc1c29120a45f2d042af81ef21af47bc38b877b0b9e15da6a0c69d021627844db855f070a266c6a087170e321dec3b290d68e932c5c3a49199989e10948a5c4650c49313e017801b189d447e2b085fd0bbd1d262a78b170832227c8a58529066e0ce4324904b2356472c2af838523ba022c21b87490f12177c2fa911ea297227c58b84192146291c50d898712830e1404584370e961dcc0f58e9e914717d42d6489f8d4a227a3c8c2b90c5105e60bc91988b631904349454f8a9e16c44518621929a1a844a045b18a9e2c5c2d8862122961e44914cb730d422d823c8c24b0832481488987910e1248840f782710116489659286a1164148864e186a1137548165b686a116b9452e2a7896f945a1a84510454f962e16c4310824b0832153c451914b12bb25bc350895ca297228c4ac91130f161dcc49c89698c123a7a49cc93d0d4224e24acc9690d422562527c90f0d42240a451c53b10c3058434986410a5d1f8635288a28a9f2c5c2d8862102f221841258419149e042c902854f16960e1488786a113aa07bc04587e0a21f2794887808b22961c5a5a5cb350d422d2a887c9e5221e2aa2902c10b049610642a791130f161c543b991fd240707b474f51fda3de1a84538910f136147be4db8a77221f07bc44bc2d305d9154e59c86a116a1153e04384191662153c350889713a2022c67b86990d2a33ac67d834706921194067454f974627840458cf70aa6153c887817ca3d32f1c3508ba096632cc43508b40949f47a451eca3d149d47a620c91ab22261e3c3a791cb070a10dc04591dd93121a844c051cb943a1a8450b51ab94921a8451c519982c20632465c8cb04b516c6015802d0b6118863109199005e313e1bc836b189d46662128ddf2035) (ReplayFast.packedGroup 6 0x844880523384223da2917c0eb031d48a682a86d28bef158433685f7244308442cd520583de445a901c513219d3b763d883ae9d0718b481484129c37386c74181211db947f600c8e0aa3430b6418f91a0812f3a3c04b51ef856a000a8eec1090869474e2c1804d03f92bae28584f515d5435e28284f315e9412605d854c812f025c86b81610a7641248a2c48f0a92451429950498a76428c0b0825d0a9a030406684632092473c299834f0c8e1a1a8e4c53b02c20d3c8e78692a353142c57851a781fa04728d0d02d05e546660fd82f691a31a1c468868ca28b109400d8e0aa2730b4c0f48884a26b150c028512f9c16012c0c65125a38a160a890c1092351447e2fb8baaa1af3ae4827c53b1099412e2318424812f058429d80970a6138c633a8e30a08b07548be503f8ac6161a7c1c3cb1f0540f62f38d249d53179c2c54e31879616ca3b1c74d0ec5382e0c4818d01ce028a6ffc019005e0eb26eccb3b06fe2c126b6c5010a0a2c0a69ecb670a122bca59ac50d16cd22d615e826c89ef2a6427e8a6a89e329e42818a6684bb02f412e425788c615320f2c02103ca095c06744ef89de22d428687b716b113be27b84f109dd2cc62a2903c89ef2d4c5b284f715d913c6278850315e92aa604180270f1d13be58184ef17012a8e7378c99024637fa54ac65d0cc6197c5534a0985b20c7c17a49e5866a0cdc042896e93ab020c0428336938b13ec2878af492df0b7c170803092db020c040818c92bb033405d82ce92b71794125833692b319843318a8492730ccc81f8650909b19548d047c387461eb61b584248f0f07141ac47798bce428a3a5c647094a41322f1c1e905cd16f62d985af0ad711a41e9425d819206e482441798bda376204bc53b0e9605e42f6809680db01b429b84890a5e05342f1825d0cae25bc21b8a3d12ba15ac5a586a113ca412c554456b966a27548258a94886f17ac34943779b5e457212ec06d0a6e0974244837712de3e0421280cd08ca10dc6b685b50ad641d221bc06d091214dc297825d12de3e0469e85e306ee10942328b9d0f86195c34985eb029a10644ac84370f0e1a8482244378a6e12242de86a1141238c44ad84372096274a21bd11f086e26a43bc89c48b7b157c3d68aa30b7a24f44b6884d126d16f60f7855f1d522ba45a385bd12712a8e59d8ea912c5256659891ab12b22a8c35089d1086e382a551c9e11546412e045874ea08b283451d8779145d256e4a7895b0ef224b2718cb2716661de456f4e0b9746447c5cd4d3d8a2638c2504ca93150a1de4533496f886201b24a0c78f0c9216dc4b7888d05660cda3c7c339066a0abc12d46958a7e12ba218c6570bd214f434943ed87fe0fe41f68fca84bb1d4403685e320e610c4036825d0cae14dc504869284bb01b421885370cae1a4c2f5825d0bce17a424489410f1e157c7c0841903de154c0458437223e177c35085f50d2a2ea469e8d41040a074c2da4aa18ee6382c2bc478f891214dc29786570d2617a42f385eb029a277c59f808b15421d3e1698105061a41140bd44378f1e1d3c21b47798cce157c2fe911f077616f43c587790b31250629b8489083227ac5a88bc703de022c2af894088631d4403684310bc61f82218c06d0d3a10c2754c5370912022c0f789419c162c8249cc105128215da218c5370cae1a4c2f485e70bd6106449c855f0d4a2cec4ed8a9b011607bc169830f08620b9a746c6750ca110de04584371c170dec2574d6f976e447c5d44d418a6e1224697c04d095d313e2f38c4e973b179c3124a7586920cca526c5eb0c49060e0c1828c9333192434347418ede1d024b7d0750b6d24e64778bc691d7042424f48a385a6221618582e68f5b276c4d789e3109a26da3c3ca4314922874526884d14251df658f86a116051d4644f904a8c430e148a245db933604544e744318f5a1c5a036c06d245210c42f585e9110a01b431085db086201b420c87510abe1df40f7878711d61a8404587ad14f21c5c16988a291d7022c54182d30f5a1c5c451c10505d91eb6382878d04e6177c15c85f50c551e1e2f492248efb17ac91047518bce48122edc06d12dd0df608c84e880db10c42f485eb08322214036895d0bd21a4451e837d0bb629d45a545db8bce2f043508b9c86fb17ac451406d80da23ac3d6837d03de0e1474f877d0efe1d9438d810922690df621885eb0bd222142f3837d12b110d68d384a286fb1eb403688eb086217a47c0825d0d22184c20c810b01161d441be837f086a1a743508939133216346778cf719f211741e085db0f0e1d024ccc5e715222e6c57d82d30cd2158488f86850f163a345bd49398bce47a221ac4310d2201b447587ad0832022c3a8837f0216179c5868939178e1a145d18b8b22b61d8c3b3874d0dd610d249cc4310bce23be3528ba28f5b10c42f585e9110a24e403688eb086217ac2f485e70832042c4778b310abe07bc3d68d2f0ce235bc0ff87170f1a26646e74d2f8d3a154a50cc4850d551eb62f485eb0d422ccc8fe87ad223d25a61848d2f0ecd23be08585e90bce17ac5a081ef12d22d4450c838315d21a1459d8b2f22b623bc3b34a19821644e443449698abe435a4a0c77f11df1c6c8f748eb886217ac2f4888511de23aa47ed1250ef923be47e8941070a157c21885eb0bd2221403688ef0832042c4b4869d1412)))) (q (q (q (ReplayFast.packedGroup 6 0x43fc0d980ce89e313c427b4bcd87522f328e9cf1d23a63cc2871c567234139fe7978cd304463db2161c28d051e0b0c1304e3383f639fa136c24d04d930ee0a08c3b1c66300a7bec395091612ba785c69b1e29356633a8d589df7020c04283389a6f34dc78582671df53bfe0a9862a9ab7021c8714d5383720cd269dcd3b1efa356c1348f0e9a7734ec132826b1aa534ee69d82671dfd474e34d8f2ca3930a9412c51bb849a0c9a8d4c04700e5417e026905f075946862f385848fd700f43f5519383aa097a8a2c2610562293289dc31714812a8e3dc8aa283af19340eb91d2a2670b6417a47b98f7204ec0928c22a2171a841888a98a21309f480d50e98056442a871c36b006141763268584a03738e46db8c0b0252363a7f8c21116bd3fbe164828e9c733f5c61181351c713f5e09081231881116e22d8fd69fcb03a48cb858a96ef0eb42b2858494cb2a0434e8b7689e313c42848a6484af095c2994eb3856e1842756c46707a905660ac81890352040a5e7cbcf13d53aae0db810282bf14ec4a0852f084a057c80d4a6594ca299c27f8a6a951b2a347044e7f985e0bd24f4c369185d205e4f48c4d102e3baa4e2c50d1389091e0f482469adf07a48454d6d81fa19425e7cbcf049a2b726b4cfe510a23fba262c4c5099a406269ec5850c9a0bca688c5851907193417b4c2f85b60b740184bcd872a2c42575c1530c51135626a84c90ca127a657589e8975f3fcc7e3869b1fe12e86308862a96ef35b48d48b649623471c17b82db00612bae11a821f18c12b9644484ed11292aa664e8f8904523d42540cae5155234f227bc4f715012b9658f8b7909fa2eda554c50309fe2c12546ce770246329a50cc50115d527a679d8817190508fe11f8245048208bc62f43198cba0c62434c8691e7608c464149599cfe2c442e38b1a928314ec29648a185aa0b4c52d48858a76428a441c211175121a6115824318c10d1e1a390e285cf3ef417344df89ca43a426f47e582c214ca2dbc36907ad10fe3d3868085bf0e1416f43498d3e284a19bcb1f0d3e2c6a18cc6670cd22a3216fc38315cd092e1c185d12375079629f84aa812f079404b82df04962e8434e8ba2862b0c6418a89f8861f18e42f142df8d4a0794125809723d1079612581e52231097643482e683cb079432782df0a7e0584899825d0a6615241a442df8b6e0b7c21f81e50c860b44125869d115e3ab44ed8a9b066e07bc1878883167516de0f282d904961d4221fc6a5087e0b7c0f282d9049616da21fc1e50c9e09721a4c53f095e063421f87e483cb0d240f247a58cea1944396c56911410796125911905be092c0f2854b8a0e22ba0f2c55f05be1cb4572824b03ca09744ac84830d3a22bc2a58a9a8e5b1cb434e87a4869307941a447a595ca1e94521478f872212ba396cae504961cb45204789890e44ec25785110dcf01341d785df805e08022dbc6a1090e14fc32b8aad14aa2f3c4f582d3061a157c0f782e70e2e3aac3bd83370af22d441bd83810952144458f41e595520584816878f067222340f243498912097216fc24b012e47a412585b70f4a0d245d789d91482157c0f786e70c9e190c32682df1d660cdc59c8e9f02c214ec299877508323e043c48d6f0bbe17d44a046e784960d243d28a410b6e3acc12589d903de2ebc2af88a9176e05844f48339205a1e3c59c8a99111a079474f82d30cd22e0450c87748693092c442874883cb058419c81e3005e0cd41a4853b0dce123c2a4853303ca417421248858b6e1e941258ae505a2190c3a891190d423aac0f78aad066e154c74f877f0e362212572c24b1d56058429d878f23fa27a60b083390f1e078c4468335069240b4554905d066e079432091d904b9234e2f4844c8f5f0e1447e8e9e8f4b0b64396c65902c2400c81691c9203916de12588ae8ae3289c23d454b85a60c3c355863b0ae21e9417385730d010cde2f48ffa8497025c125854b066e32122a5c09704961a843538bc5066f49148a2424b84961fd44f4824ba28a150491f8c2f0b6e157c2a0923f249619cc32981610dce123c39691d920ba464c5b18ea70a86152c86282d10212014420c80cf068e0cdc12582a50bca0d543c583091a2116de8a28541247e30bc46981612212468482e86470c96193c5548335205a0ce43c78349049622340f284210f5e119c23585b7176a48f43c586d51d4e2d8c6b488110d3e2dfa469c8d30fea27a44694a0983de491a4f4d14509124422469c8d31411256e1c2838315c9234e92586730d4e1a8432981610a764514373848f0e5a476482e923f0a9643148c98ea7179a234c4f4841905a2157c06781ef221e0d1c3c5895a941328249268b76a4b30b4c186912096ef1a9c3508ea7179a2e5c5bb8aab05a6157c33784850d561d7486152579bee3a7a434cdaf10d149561c2838315bd494e1118148a28b194c04b81610a761a4c2f9924d228a1b9a928c0b10eda151a88fc3cb0b6935a65b38b831022290a5dacd69223e2ed2927c2d3061a0424174524d82c20974327878f0a7649148fe51d18b9a4742925c673063e1a1a924c2e10f1d491e0f68988a48b150491f524387062c92920c1231cd148fe2f490a2a47b157c2f05193a3261e3a12ec53b02c244cc299825d04ad48ee13892398e121dfa884c161221244cc210825d0a9948de18889eea46b) (ReplayFast.packedGroup 6 0xa6c22c83650bba0f1219dc649017e009c10b80bd010a020c447833b109220e445d88cf1096164c1a08c62909343ac05f8027042e0304042861117ca307c62e8593106e231c1a0884898bb31742ee8c70983f31d42ee8cac97cb02fc0138217010e328c60f8c671b3e0c0441b48dd817e02f4042808311522374324888e91bb22a405f80bd010a020c46e864d111d237605f802720ea16ca37ec05901b21bf245bc73d078122a64ea91b6912702140419146910f2f94624826b18e521ce44388730ce21a1c33880bf010a009c04190750b66193419c87c0910f331463c487391ba22dc06080bd010e00a400a80831152224c86285390f9e21cc1d98887070a32ba449c083010e33042a2889324cf123c29a4cc5818202fc0138611042e32ee662859118c931e646088b1017a00942e8885d0d0a046c4488c1d022a20da466c08518f2021c65d8cc50bba23346b888ba90c317b443052658bda160a90ac5eb2145211e29e83a3242a211a931c03102ce2792930c0e9014148e613992390af1497e814835ca4bb1a944fb524da49a288a92dca3903d626024e8c1ed03d22742389c7130e3d49360f5897c96cb194c75c494b8e721cca486c96102162d92313c94b021224321c3c6050c4d01060208386a4630b54194c24d065148863369220a447226c8968626a123069c8554247a122091a906c7810e2143d632b90f4a41707b418582d32381429e00c90a6a4130acc00151fd85b60bca8dcc5ef0b0943fe07581c69f170fdc7c5509988d642626a9c1b31aa539f673e8f419e8208a41118f109e833bd411a8f409fb7014c02a8059183907062a881c09ec7195c29b86929ebb1a4414544a98a7e12a2021c04323f926864d081ed12f13c161a082d7064d36de2f6858a9a1705cc0b68d0a9b6309a4216923084670ac41304227846636c41138f89043e3d426d8cdb1046e089479d4db19e0a08ac77542338466090411d822f1dd108ce113822104663d026d1c23f102d089e7888ef5044e3c626cfcd9f1eba163c7b14d9f8b2616447ed4bc3978633ba422c84519c5366600d8070979333d46d1816f1b6d2f0e6d8816f1b3d21166cc816f1b4d17562ea8844948f07a40f58a4693272f0c4fc81e913252f0e0f681eb12ed2ee61a08d0e8bab171c2e785d5177121164228bc30b8a2eea422c5bf0b9a2f223f4c5d117851f563ea87e904d2211286fd1b9019d35361148d4ca18700a41d750b1a32a0962710ce2107d6385a82dc1291b250dbe1b783ae9f3303241674dd3853e0a746e94e2f832e38ba7b3c31f0d19384e6038e1318113a6e0348c0e9c7f005c71f4e59836e047a09bc1371cb116762ce90ff180139660de81411ece30ea102c04d00620e5410245db8bb6022c53b8115165d38fe01683ae9c7700bc01682e30f6104ae090812b19d1362672282fb1c7d3236022820303fa17bc2c141db83b60ab483a4ae5823e047405b801700e12366230837107b522fe11e8bfe91570f9c86f474186d6412a1e2c58f078a1d042ff48a58bd60a2244dc2b5043522260da811e90f3042490448778216366a431c45108f90816026820490af041c25145698ad20f3c2d94853a29e128a427c64f0c92138a41dc53d089912a624684a8903b01346ad48198b2e16447d54805834e05a23ccc0e321611c8e0ef82188c7b0f6c01782188973114c25c91e2870f0d841f0849b070d167609a81291b05030e2ce80c3060d165629b88be8ab70c047cc44bb82be42320bbcd9b02bf46948ad40c583da0972010c80b0d4a0082061c4bb0d550086906880b0186008440c40c38186004c405806100be0174062866f05a60c3408a846d10f201442a288530a2e22242428109218636246bf875d0d56156c2ca85b3118503164058c8d101620ac02840c38026030c42b904d11b1030e350880a816b410c0bb401390161a9444d880b00262064402802180a2151440e40138e4621e444d86471016030c05a802300260084028920b10761a0c31e80c5038e14ec4a090a30f3210f40af479980c2016c209463d8c7a202c030805b10a61e643498e9b244621b47d4881317d91e66322806100b61a443cc85390b06488c427886d1f52204c7e9483b905619c402f883b10ee38ec28081091bb920ee02f805d0a8a218c572905b11851c8e44d8647101620ec236887900a2482c42987230c8e031c0118537084a14b2431c06100be151425e84b7118608447af485390a61514431483b9136202c41d830b105520ee0288c8c905720ac2a2883a85fb0bf417d8e58913719cc445c85710f3323440548578d4a202a417c12302423112405c82f11562294926846d10ae1a14445805100c2017c02e81151016434482c889b24b612d4729480b91562294926846d10ae1a14445882f022a017c02e805b10f213cc92d8687063e202c0848d931afe08c45fb525ba49a22ac452805f00ba19c444d8e4f0d06395a926c311105d44de2f3839d2399116e2a1845a8fcb14ec3f248478bda44da419c1b9108d035e06b883283e717bc0f9521b8a6e12c2089c05502251126111921a888f11243488446a0a70114829524b8216423284cc2ab23052fc684c86248fdf1fbc5f8523d8c8e192408151fd81ca028a8ecc565072a160a000c0d7000113de29d84f696ef2ddc2c550ff826a048460b45a78b4e194227bc9410a66)) (q (ReplayFast.packedGroup 6 0x8b465c4ffb88c631c41558d1b082512e63a18ced1ff633bc22984b923c6336c25984b51cb233da807ccad19f13fee1ee855701ba33e430f8481084e3e027efc0dd19e2307c228847a98f311a463882ab18f2346a73ecc7105220a6468d8ce69c9b04b466f4c719c9a338c6388ef481bb03740708e7c9deb2f6c1188cf89dd30f7c86e4e93a32a098206fc6910c59036e06f80db1cfb337c11d8bda9c9b02dc06490750032074c8058bdb19c208f467c4e43a0162f6a70cc46907b5046e0da811a9be3118c67b4deba0ce33826d8c0ef21751b3e30a8cf8847733e46d88ce904761b3a6d8ccf9216a338411b835319cd31c66718cf90e1a31c4673472fa1e20f52367d0b519c117fe2c682ad19ca0a9c67382b519f6015414891910ede17fc300861719f117fe06680c90d3636c2004c2ad19ca01f41538ce7056a33ec02a829101c6115c30e86c90d821cbc36d85ff0c02177434d8cf119ee14ac66e916d064a055a003c00700121b3a6f3c61f19e535b608d80fb1ad937260948bda9b63153467b4d9f97b603bc0948cde9b2f33a46c0c34d19d535ee22a909a9af306e42a64d4d869a33a26a1c0eb1a47337c205812d19e934764608ce69a37016c07680ce8f6301f414e86c28e63114c228845508ae33bc6788cf719f6021c46c90990e62339a378c7b10de1328e1ef8ced008e328a666c3c10b2633e2662c45719f532ee0768ce7046e33e265cc35319d132b6071861f08fd328e1ee807298f3007467c487f88ae33ca398c5a90e1f338c386c22b19f11c2e2048070857f0a6430e80e308a601641f48243045608dc5ed8ce319c242d48348cdf19d6065c15f916b06be002c1b2887f214233c42a8842718f10afe385823719c2090c5ed90b519be08ac671906919d6065c30e80e305320afc131845300b21cf4361807d111a3392385c58f07d20a6430e80e308a61c34385870f0e7a1cc43ad916b078618043cc847f06be0d942a2842719e231e68258cf698ef114c6794c75869e33aa639ccf918e308948148ce087cb0f9465a83eb1fa10f961ef83e51995319e4578751021641ca631c2351e5d317e6e28de704ca37c262ec4d1098e1942626c131027a050c6bd4c4b8e92311e34e8c3b8d4a276a616c0b7201525f64be826904ca340a4beccfd04ce390a473c97d11ce042446f497d820a041c4be4c299b2a383a60fcc1f1c3210b46794c1f885e10a46784be788d21c042d4802f07b52f8e229855707ce11fa554c01b07a9251602683b290c710a43de85dd083b1d543a2841c8f7b10a4431408181021ef41464907944e11f2122c2451e323d441118c9c848b0914118822518990916775823d18c108e611c8ef5048a311a11cc239047631ba17ec30905fa39e246ec9450212241a467c8cf11ba2f9c1158be291bb08c41218d42919f35746a68bf4847f08fc4348aa88b3b02fc37f859d1a96233c11488dc8b3b16741188243024239322cec59d0456048460a46ff8dfe47fc6224be58212041c4874be183ae07fa5e9cbc317933ac41188c34978708f41128c36817f47dc05f8c0f0452378246ec1211cd5233e0908e5a878b03fc0b440bf817e08ac5ff41419cfa050442e83c4908704f442141419cfa08dc11e822518bd04de0a08c3b026e2fec0928c10919b0fac1ef8cb6918f0fd47ee48c181da01d245dc121183922c600c802f076122a666683f11fbd208e00a80271126208c77d4891890e3a32401c53f12d91f265e98bc8803b200c00e47bd802a009c10145cb912646da00ec01d233d0cee2f48624803b0cec0608029004a0054013801d23c21a141ed40bf8462090c6ea401d818200a419d87c907a602fc00e80b3002a009c0418f9b00e241d43cb831f0f822794289834f069a468c2e587bd03fa21743eacbfd046e30023e4c33b01820074043808100520054042802701060f2c7cd879721a20c7c3e0833913ca441c326834f069a111c0c387c90b961ef40fe85870fa920de13482671b7d1f5641b87d4911f17c47fd486d8c9219342d64439811610e2433c3f110d90cee19d8867233d221e6c08d9690e7346c74981711b49219e8db801d017a030405980bf21be005404280270106224c4ea888f0c921a1c1a685cb03fa21761188243047a3ba22e5c893010200540428027050e172c10141519ade432c136414f829e0544354484b82e2347219dc8dd0675208e0fe905c86770cec6918085010646dc4ea8339069a208c324868711810cee691833a8fb330a45e145cb810202142f7828a86772374454833b018202fc05e8081010a020c4478eb31046192446688c10b961a1c1a791a304561f645f38c2d02de30e2424c88710922f841328be69093099c1348c4a904702fc0608611004e085c65d85930b951ff6324900e8f93009405e81190102020c41188670f921ff408a8d788fab02040418187010e372470685730faa33c241bc0811b2a20da41ccce10ae633b241bc0870102111c0428dcb1bd633cc6d88e0e8677348c19d43c5a402311a19dc8dd10e602f40128015004e0cec2e58593118220dc41c88bb1092224c826811904060f1408a82251825212605f80bd0696212241cc0bf018218422e5c0bf0182184405f8027042e021c633808518ba31c42c788ba878b164c45880870052005404288910d0a144c42e83b107c6172c63b8cb11972) (ReplayFast.packedGroup 6 0x33da003c2a10162336c0548ce3000e06540d08cdf19d608ec5ed822906a2339a003c0b119b602a4671800705fe33a40088ceb0e1a1072003c007001e33da008c0b119b602a4671800719ee0c04007c07d001e33ec23580a91999003e0548ce3001233bc0588cdb00aa00442cb80db0d861cf4842800e81b7001c67b801f19ba01fc055c52b19e101f603e8ce7017202a467180171c5101f60548ce3001233bc0588cdb00aa004415582a519f633942cb807d040e073a054c00719ee02c466d8055002202ac15682b3054e0ad46728ceb19ce33ec03e81a101b61b243a3801f19ba0024677852b083e33c2003c02b000e338c83b8ceb000e338c3668ce701b602c466d81a30012150c00f8cdd020200ac10c9075242e17fa003c0b119b6001c180811719d5001e0048cef015233ec2cb80b119b6068c25e801101e20a840039078822f1c3467380b119b60bfc6a640a98e1a339c0588cdb0346002467784bd002203c415582a1015241e408b830119be0d4467540a9803e3374015807d0152339208bc70d19ce0a840588cdb0346002467784bd002203c483c8343025502a60b38260803f00246778c77015233ac00f8ce7056231c406d80b119b6066c03d8055002203c436086db06960c8c0ab40a9803e339c08b8ce30162336c1808294803f084c67d80b119b6007c0128c7105560a846cb821319f602c466d819b00f6002467780550022113c232846b0d9233c467b8cf30e860d9425e80a9077d0a5615880db0056124c14d82a9052a3392249c00918ee33ba158c21319f6045c67180b119b6066c07882b7056233ac67283250dc2055a109c2a1022e338c2d580b119b6045c6718cb904250d0e1808d8084270024677845f0162336c0cd801100f6015436487430d8e1ab408b8ce30b2e003e109870d001e072c67383c119c20f74034900917b5045e08b84b8855302c466d807b0336004402a8342853702c466d807b0336004402a85a0822f02c4004814d022e0ad40554117a47a21b42d6864b020502be07f8101053500261548ce30162336c08b82ff19d20c046758009015d0aa60048bdb0056085439540098926163408b80b119b600ac11d8cdf032a0aa4675830119c641d40048cf2855318040588cdb0926007c0128c710792350c67c80cf05520acc67386d18456338a300c01700e5124e016849307aa02c466d860110fe2f6a300c1170162336c097812919d2337c25c8ce3060231d225cc02b0431124e08b80b119b6005c01580cd0176085c671830105fe33ac674849300e202be1a780ae8927336c43f8ef4822f02c466d8055002203c40168117089e119c230846919ee33c46798cfb034601fc06e86c920f21d6c25984b719ea124c1eb83dd080e33b467c86150f79124e08b846719ee02c466d844f034633cc06e80f100221184678807f20f20154364875b0d8e1dbc2348cfb0176005c2c683c900e22f6c67c84030c2a11fc2a28600822f33cc016811707a602c466d849319ee132c67a84b90fce2f6a25cc23b1c99124e06e802d022e0f542c683d3092612cc0588cdb002203c45ea81a308aa41e403d800719ba338c07f829a822f12e45ed86d119c6045c395cd9f19cd045e0158117054e1caa368cef509731cc4368875b07ba08ec204840b19be33cc6768cf50aae3f7c25c8ce7022e31e466247e78162132c8b947318e6233ac0588cdb003e009443f8bdb0252337c67c87e71a451cc60588cdb01e2007c8ed84b310fe2f6c0948cdf19e633e439881171a47090c673487f8476348a08bc0b119b6015400880f1005a21fc15382a9054a338c6758ce5034201f408b82a10d8521fe0588cdb003e00946388d968e5721fc8b88cfa8d9b0a9c05541178d9a421408b9023039d1b86370872b21e538a61148e428b571c3467340b1816216ac67382a719c631cc77a4dc9853608622d5c5ab17b6367e1218cf88b5702c405c90e68b4f12cc08f40b1816233ac0558ce30e1a339c6398bdb045a3532058c0f919ba03ec078802b067a16ac05886df1b3e11ac2d38cf69b3f02ac666cce3004a33e43f6cc71045608c46738d1b17b5169e3f683250b4d1b7621285390a5d02c62d582a101f233740ce80ab19c6015c03d80fd01f600445ea80b10dba33dc679845308a233bc67884db0b3e236236ec45519e516ae15085aa8b4f169c67245ab99f603e466e819d067a02ac671805700f603ec00880f10056169c672832510fe02c436f81568b4f0cd413045a18d8e1cac86942a181ba33ca14dc5a30b56194214ac32304c102be6e48cde8023004414880ab805641d2054c3eb19462f6a01bc5a10b4d0046148801f004a00ac6388ce305420a5414d8cfb19ce3394008825b215a1832008cce305363394148802b04c20a8467d846519e211a4677836508d633dc00f8cf30536339414a8ce7053e33ac05780ab015203c40168017004a0c8c4b7832f19ba1fb436e873d1c5233840e58011006e2f6c6518ccc883b0d34673436388ae33c460f8fdf0bba0d8c20e4d7b833235ea6cbcd1b1b3e033a65cc2ff0602365a367ccef0d9e163c67c46cf99de0d8422983dd07821cf43ab86cf0f351ec66768cef06c2114c02c808707ba037463884631ff633ec65c8cdf0826016c0768d1b215242bc1548ce319ca33ac2cb8197116e1ec265ccc71047603bc5ed90a919c6))) (q (q (ReplayFast.packedGroup 6 0x32ba109c2131f99125e322864d092d2946159821a943317ac87a49e9911e025a4ccc2b906b125f616683b4845b17ac164822d1fdd256e3388d7123ce349415a861a91bb105c8388414851b145c8a941ad835a0a3245bc2d720a121fe2ae922090c717241088f608427084c7ee48598216128a41cc5c512611fb62b085fd0b351f9e0f481eb14891ef61cc820e8f73141c5ad47b59432435c57684f916a517fe2ff897d1a011ec62b18e8c8edf045418344b5822a12d23a3c1db0e87086c15983328bef17142fb4707a1f21c1a1bbc5bf06ee0bba398c31f13320bca395cebf1c9e04a4630470f88a611f2386c109137913b62768f848def41041ac422d83fe080c2f59094844308b411046e39dd63c541808e448dc3133c8b2418b856e06e429d818b02c20d2a36fc95b15de0e0459146d18cf23ae2367c6230d251b362678e5885cf0b5417346c5873236da2ddc5bb24391b0e03089e88d7305a40d9852c8c0332cc2158cb08bff02244be8e4104d639722f0c42f085a3f122d6c8dd020e041451245ab81ce02922d4c10b1855113629c844c8b43179c6ef43278bc2466c1934597a16e3acc19945758bd63d8a25ccd2b085a3b5a25ac105061a051c9148d9a892f43c41eb44958d4a2cea249c691179a453417b4245892e12547fe42398cb230bc328422d848a08bc11c4221848a08e4116822118b1118623084931872088c75e4493846a087c61b44619d6a30d41148eb088bf00ac00b820088b3116422f8bc908c2154477744619de608c462b445f978608f41128c6d0aa231a222cc4591d763ccc2a88f2a88b3116422f82231d8a15447b8445f988a154466b4459a3d63da2062c3850189107e2f58b16883b455c37b43c39906161a1e0c3850ae90d8e0f691c086870f2c8f342bf820e042448142b18562041c084890a856325240828a2885371edc14d85070a1a2d4a156c08708c64602154c2a904ce09a4783842f1e190aa6154826b1eea10bc7bd42a99dee10bc77e40b18162357469f82651aa90a864b8810514a10a6e3db8b810f6e14045ac413b85363634736813b18410a6e14d8c09025e37f214dc1250246325a0d3c1a721fd0a5655180dd052a361409e8c18852b04c40938c02851b40942a642618caa2162120c2c906a908ee6688cd50d36329a109c3e507ee32fa103c6450c8e40ca0abc24d1e0904fe814862c8267173c5d1412b9a8201c208bc1f705ed0406018848d07221a5206ec7b90266051409f40db88aa069435f400588aa036421581550dc61b7c3a386b90836001404740b181623dfc1348f10816309ac1338f0281530384876407185b20bda007c36907a5001e0038bdb19f2090c673800f19f100460ed90670519003e0038bdb046208f46f58ce2800f01c42c680b1000e02a4673400799e602c4038858d001e33bc0038cfb19f2007402d8c7108a60fa438782b5019e11940088cf10eae0d9445b40b199f202e40768ce70162338c11b861b19c102c667c80bb017200743f6407199f200740388ce3016202e405d87ec8163003c6778cf900e2338c2c9800719f6007411d8cdf00b631c4058870f19ce0aac0558cf3019e33c422983e908d60d9467b83c1200a1e6a058c00f19de33e40388ce30b2602a46f38ce68153003c677800719f633e400e823b19be016c63882ab015633cc0678cf101ba114c1f4846b06ca33dc1e085510e7a1d5c23d8d9500ef011c8054071800e226c67d400f801e01c465d8ce080e301c467c800719f631e4673800f0172463c368407199f2001c67d8c7919ce16a4368400f800e33ec63c8ce708d233e400e805b18e2033c15a86d0800f33e400e805b000e003c2c685910b1e338c677821d19ca33cc06e84570c2a01dc670804503a6463c01880b906be0da41b8807119da33c41ee886280ef32ec67c800f0b1a163c6778cf30b22338c10e8ce5003a08ec66f8c7100e20f74204840b19da33d42ab836308c242a411b8ce680e301c48b48aa8801f33cc0078cef19f20afc67388c100ee33d40078cef19f20afc67383e90c2a037411d8cdf081a33b400f86cf0e7a33dc3ab87b1016101de03b889d001e33bc67c83e90c2a037422f8059003a08ec66f8be30eae1d6c39e83c107860d9425a8cf119ee02a42318e7d0d9101de0078cef19f20afc67380ed07d2185406e845f0bea007411d8cdf18e216d4854807701b633b42068cf517c61d5c39e83c107860d9425a8df119e1036e0078cef0bea16d403b8cf9003a31c415f8ce701da42a41f4861501ba08ec66f801f0d9e1cf467b875708c602c63de8cf080ef33e415f8d1c801f33e405880bb08c233cc678800f19ce036c1e4900900ee33b42238d95207e20e41fa8ae081b702c467c8cf30c2a08ec66f846719ee15445d380b119e6003c11d8cdf08ce33dc2a88461226217ac2f385e913a62e6c5998ba503d6157c60f9238801f02c415c80bb019a33e4115823719c6338400783c90d8902c667c801d00b6001c5ea80b119ce08ac11b824119c63384674804503a600c41b4837306ea32341788dc8816333e400e8c7101da42a46398ce2815711941558d1a8153337c0cc819319ee14ac66e407d808a01ca00fc45307be1ed2008c23b19be114c2358cf719461544807400f99ce085c0e9823719c1002619e835a800f0024677801f19ba001c22e84590156) (ReplayFast.packedGroup 6 0x12446c84469c5b412c0364e29a3160a2a0ebc64d03ad161603e91a90b15075e0eb85849be3470c02184169bd700bc00d82009bab173c6ea4de78b9e1a746ea4ddf890e13a26eac5c71779056e0e1853b02b60622583c5cf0bb22c1a6e4c60311f90e1e00e88fd070e033a6d5c6a5110d367e05b904882671a740994d978cae1942099c6a502651a3e347862c9b2b45948014d8d882a1ee67bc900a836715340d9853289f713ec3dc450d89f614345c147a589221e923becd890ef904462f481109b131a748414d818bd2326a57dc6a115f5358e8ca825e95c7084457145bb85a616ea583c5c7160d286650c80969ac3013424644b5837e13d425a4d5f890e1e926aec48d0955356e49a850d1259355612691129a9b0bc43784125825e04946074d438352047a6a0c18f17df012c14148659a82219421584291abd21967ce842f1ac118063008865085210bc5f74d419ac63ebc2168f9e9a73334c0978e8a9a5738ec1d74d299e021c9a670c2f119c1349e1088de09a4709f474547a981d20292009c0130f5132360098c8c93cb004c4f241f3802607ca122c01304890ab600982ac8e5b004c39647a580261e92249c013092508e600982388def004c37b46f180261bc240ec0131039040600981009a3b004c9314d1b802644aa102c013040912a600984a89a2f004c84c44f7802613da686c0131ab534260098e32868f004c1a34c2f802630ba5e6c01317992c460098b1092df004c4b748618026218245ec0131179340600991c499f7004c8574cef8026460a638c01322dd2fae00990ac9617004c88649298026438247ec0132081230e0099010912b004c7fe488b80263ffa067c013019d00c60098030891b004c24648258be2467216fcb1b15ce0b7c4128b0290bf0e144944621814a03a4314443f8c4210fa415c5f12145209623a8fd0901736bc74b47f1859a18b23ebc659111d1aee8e184ae85bf2bc416f8b0a849f23f43eb41cd84fa475201dc03b04d2073404686bb049d18063008bea867f469419f46e38dc631c46c48e468d1307e42f78d3c88db07e4147433f85a60baa139ccef05ed09be17b864f0d29083617b864f0955031e1148e5a80c317a48ce405f85ae083419f830280bb141c08383c080a3375460082231b7d008e6118301194d004e0098311241d008604582728027222c011801300421a2446840218026017c02e8f9b00a2202c350882b1186225408a87f080270c7c030805d00a200840098543091e13a2011ccfb08da09bc40586a710be008429b919d018e008c412913515c133ee13785170d1a0c7c01046f58b7e1bd267cc537228533de9208df299eb305410f8c1299e7212469d81310bfd2f4e5e98ebb188a088c7624cf181ee0552677c64f095d33b6051818699d712f472b4ce98d2a339e32782f499cb17ac8ce4ce3846a31aa5f6c651066242c25ddcbed177617445894bed8b9216fc58548919122333c5f68fe090db1934324864f0b6647bc4364ce1809a3f9a66fc41f0fd122467d488911985337616b82d513ed336e1cc926499a308442e48c6e999b4134662c6450b0d32fe29f84b099771914323851720651e8e3d183069973159c0e9858491df1a74477488793a2496a439c873110d32c6658817102de36d2658c00702da349a651c6150c3e3e52646c0831a1921ce439817302da3422584cd6502e63b523f4c7e90b9e345c2ec8b088fd332343f48b1a991b173468b48f58d3a23d2644c69d13b5289e1d883ad0bda3492463c3e3118d252e7ea8fe307be3faa176c85902160bb232ec42f007a0f7c1b0801f12960e2225cc4b91dbd1146330865c81231144215847b144e0242641c0d901c234a263cc36b073210925dac4570c3a11fa30bc4412209066e0cd8c8f0c3a333a0cdc6150c2e32220c9c193033606540d08e9883272ed40c9819d1c692ed67178e2c975b2ed45d64c7788ca1092438cb5922063f623d4c08510e10f1603d87a8865b06c419683c4950b299c54983bb150931d677e8d3904ce3c32639d0570d0131c617f91be80af015402b8e5a98db07ac9234837906e001a62bcfed0c2e3e325fbcbf705ea0b7461cc119186b06d4602c1a906ad2fde17c8bf7216a04ea5fbcdfd1cda048476948fd8966271427a8b0287830e1447e83c08faf271457b850b1701112e324864d0b5d111622587d708892f9600a90c292c7258c27f894c97c703645154bdb980a04c46c34bd5825a2fda52ccbe5129a041451641f383e64492173c1ed05cd27b64f6891102162962000c171000128ae21584510f39189e3138107020a28aa2e0cad30b822b3a5e4cdb917f6090c6d54bc39b7220bc71e436385aa0d8a14ec29f053a3cda176d1a505d92e9e26790fd22a9046e07d811a974b1ae4299465d8cc6197454748cd863219bc55647ed8cca1fb2448c3e9119921d632b889090bb21747a0479988ae1e62000c19d000118fe1148874892f18fc24b4b5988a63ba258bc5f1022102ae04380aa8f1f14f43c748a5859222922b4c6750ad12bbe2f58fee95c314dc894405b80b6414a089c3df022513de24784f6858717ac1614aa9904a2212504c2e5141121d615c88749547049c7eb46e986d20dcc25743e583fe080c0ea8f5c8793179c30183c90dd1084e10983e507de0f9c1f08cb28427084c55183fb07e632f2551cfcb0802)) (q (ReplayFast.packedGroup 6 0x1cc67af8f5b07be3d92358cfa7227e326228ecf4707d63d2a17dc8891b29096e57486a115bd037606e82fb04b6250c57788f518ae01d4184831f05ee01c405b82cd01d6147427790fb04be0d643e48d3b067a23cc47088e911c60f2433186810d6222da12dc2fb11ea0374578873105b240748ef841f15ee096a398c2fb11ea2bc47c5814101ba0bec47a8af11cfe3e2c1a987310bce34f27c5caf720e939fe8a288a48e630bec39880dd11ea097c277851d15b21df25dfcfd51fa2100c65a4ad99cfe17441e48ad9177e277c126806918fd3cfe162834d04b60cca671c21520ee0d624d6c9ad243e31541148f0e935b3cfc6718ef0871b418c4d642fb80fa03745788f8d0a323d9c17d82f106a618ac1da838d0ad61e0c3be42fb95e23e3428c8f6701ba0bec2f382f505b608043be801b1f161e0a17dcf0115e23e3428c8f6709de0374316862506a23f7c83382fb1fc61e0c53583c91a713f8e2b5917f06d247d27efc2f505b608043be801b0ad61e0a7c6c41f01b93e2e81283d299ef3e2c1148cf69f1737740918e569cef1a745734af19cee0c7c28e84ef15e20d64444901a9d571f248394af181ba0b2473b831f09de1474184901b021e047408f8eab005a032c1e483d30f062bc273ccf8b1f1939de78081369ce304a47274afb98d63d6c1fb8f648ab72bec58642fb9ce20bec2ad8e6e85f70bfc17d8e769ce3457c7aa42fd85fa39e473883011e9d34e67808d391f75177e2ef83b098a3419c8348354875b0eb4611c3690f050d166698fd507ee3faa06ec6d101b908ee63f8c6b1846329c11d834495ef02e406481c681bb314457b83090a3a3c0462b80dc9fbb09d48224f999f32071a628caf706122342624cc5118b617746244e859602224634f86a7160917e674285f89027204c4484fcb809a0be25dec6a117793e7e6648c810bba3362649c8930f81066e0cd8cd8981b0fac6068e16976b3e7c5da840307ea324a5dacc9d07ee3e82285c391176913e628584f917010fbe1f78c9707ce32521f7c3ef211d315e03e82f88c3b315c7f98f930c3a3faa760c4bd1f592c067e58b00972b1a9c5c14b1d96fe1a845cb4af7963a0c7c5ca8af18f6a2bdc49a8af1160629ac0df91bd020e449a5cac31f172a1ed47608fdd063e1a9c4b08fd7237a041c03487670dae05227eec6a717012e563da8b1b176625c45ca8b7500d206fc083914f23792c7675c85190d1917e62fc8b1c9faf045454c4b4d88e22d327e5c6a116393f067d68f530b263f0257fcb190d422bfa7cfcfb7192e0ff47cf4b0f961e2c627e2c31f1f353ebe08385b90aba0f0277ad1491dea33e27d4c63509413df62b085fd244102062f58085010109ce7be827307522c42430c393112a21825dacbb505e93e7676f82f49f0b07b488b4f7f8ac621d27bdc3cf0a42137a7bac6490a42058a7b8c11518313d866748803072a34227a0c075128648ba78ac219003201ca783d06903b609ea781c107021223ea755ce8b023e2b940d48e9499db04d47734bbb823e459405b81a919d9056608e811f01f605625dac64f1d552c1e5838bba919b038c5da46618cc223321bcc64b06f122ae07088aa838303840e04337a2ea0cda430c39310c136a647791e8979b2f34246c80309190c361868da8841b14fc10643938aca0e4a3c7c48b0f1d053e03d814e8dfb01e437e411381b2044a054c199015100160cf800486f30de436e4d1d93aa3472455c453115507060cc81c09a13342417c4f01823a0b7417a4bcd90062f3276ec2330b69045e32c81171db93bf633a83cb090e144426f4ef7813a013a77ac3970a3d3bce4018eef84de0e1c17b4ee982463a2a76fc64f0f1e3aae7638c2e9d2b3894773813519a5328e85a925e98af328c62b4e3d83ea23d2194c2d706511236137869503f61232719c27f22c5301608f8889180914c633c85311d71342e1698d5e90db0b4c52f4533873a3aa2298c41f079105960b285330a62193c6a9453382ca14ca425c64310d91f663ec8593108b2114685884b1d291bde32682db05ba19f6680820e803b00746f345d982ce49222e3c0491c650f2600e85c6871b00bc00d820105ed0e1e1cf838d185d09b661a8357037213a20dac22b04d9058e32782dd09bd04ce0dc81b509c100762ec81330bce00740b18097048a0f240ad8386848b02e405b80bb038a0d2c37b41638cfa04cc2ec8179003a40f48fa83a1071e0f2421285e712fa0e1c0fa8c2f1c7a09140b18eab0a69266e61782f491eb0b6c17b467f8c6a15e233ec5d9026644dc8fa903d06f60e840f381fd03a60d0c33e867f062623d434e898891eb23d434e89c291eb23d41698ede8cff1a744cd467d8cf219fc189869d0cfa1d4489c87190eca3ba44a6903112ad3ba62d488ae8cff1a7433f867d1506247c2d489fc868719d41a14edf8cfa357a714ce290511357e0858434997b039c145448d83ea1232657c5f121ed219e32b8d5e9027219c4098caf07ea32f26c4c107000d17662ec8d889d671a7474cc6a515353a363508a6687270e4c9324e7d8ac6479c72ec3690b79040e29281029c9b0e8c9324e479a02161a408c109235e2042236c5ef08d907ce2f781f29c87032405b82ce9c8302ec46e4e3d803a340468d85829c6b38bc6c645c78d3a1a942e38baa9c67027c4a38efe9c5f38643124d199a32) (ReplayFast.packedGroup 6 0xb6c0b191c914ca3e0435c84050f9214c449a85d712e1122e74a87c9079224d2128c26f0cb20374649839107860bc40fa81fb03e244f4011894706a60c7c532836f0bce2134107862504a215943d94391863e0e4422dd149075500ee16491c900d200ea202c48b00750fe618f839184de1df2128d13d14ca3aac0e4c27d0a4a138202bc87310b500ee6188ca719962fcc63f8c551882320c0b7803a8047008c2b482f119260c7c06e865907f2015c0fd81f517be0e4c0f8902514ca148458783d5076a1e0c071c95919a63e4c1148f6c80af15a402b81d3161d015e18f840507f2008c2b482f11926037432c84dd0fd20d3c57b9025244e1484026839121ee14f42f8843d08be446c86490bf10ce477c0e484c500ae182c1ea877d100a35a422d80e31c42303424940e39956323c6678f9f190230cc071825089bb0c7c1fc80230ad20bc406e8659188613743be44ef809a177a26ed02504de1e0c02690d906d24082202c7db00450fe6011856905e2324c18f80dd0cb210140fd81f50bda2f7c0f8852114ca407c3168e9509b2256420183f889b3322c1158c6a880b10141ac44cd9dc60fac76d44ab978604d482d44058ad2008c18f8405244e14842538431104a1fa422f90650efa01a46a544058ad2008c18f80dd18862994202845f0be218b43f48e94891733b47124405863e008c06e8c4314ca12aa1fcce1f026a3b8216fc783216609be345826f080a0fe41ff8cb280033e4c7578f871f8e38940008d76845f2714613411795c6298a086c50b045e20bc1fb8c0e804715a41788c93063e037432c810d0a42299408b8af70c36008c0fd81f5076a07c424586ec80472bdc5328521028a107c0114117863e04342908a650ad2045c16f81fb076a12661b7848b875a09ba1b7c9591d290b7e5838e94822f15a41788c9301ba196408b81fb03ea07c62b18030822f0c7c086852114ca15a40a2841f08be299429084ee821b15a4178831f01ba19640868af7204a186c08b81f1076a1bb416f8581072a1a4c1ea84a70f050b7e89e848b1025045e2b4810d01ba121c178831f0cea3dfc16f811709990b7e33a8487204a2bdc30d8f7f05be117c37385ab2236477c2b5860d0efa20143f485b5099602fc4678069199e32dc66b800d1865043618f856903e207e406e82f103f6029c7bf901f06de121c32c86cb0afe1bb46498395112a03c4328858109320b9434984a70f06137426c901b017e04f408646ed8c0e17e44ac8f9719b208a47b946cb81ba121c266c537095d0dbe1da81f18ad20bc418f80dd0cb20dbc80f86cb03e207dc3768e3f022e34348a484cd15c11bb6243913d095e1a4431687ef09a23174878856c8d97407c24386e71bd61e2489e86910c5a1fbc2688c5d203215b21b7c0dd0ad20bc464986590cea33e471f90a70de1008e1d5861b069e117c2d590bf00461df457d82291cf10b7e2568d97009a0dba0a2c3ab05bd008e63581451816008c489810714dd00c66ac87a50061043605f88cf0dfe05cc01c810d0d961bb40908c250382308256ccc1f185238323f7cb07102645d4535823b24662c4a397cbfd043e2ffa345c26f0d160fec1f98cce8d1732dc2008fd2868b148453283448ad7037c257449382463a1a139c49304e515a617b82db161e0502285cccf240e3b8a277c359069e12ae832901a847319d42b4872d0471122e268872e845f3b5c8f88cb681bb08bc06e847580ea250c0e291e4845f2084117420d849e0eac5f290a7041a3584255422f845e3ae21a2c26f0ef90b7e137917505bd09be5df826f07ea0fdc669426f99960ff47f5423b96362b9c23a8b02845f037411d851f063e08bc7b088d0845f08bc06e823b0a3e1464127831f10060be428592150dcd093e29f8541075508ee11780dd0476413c127820d091612aa127c0dd209e08bc03083aa847708bc06e853f0a82413c1d5422f845e037428f831f19d21462117c26f01ba3d9c11d8ce909de1df45da8c5115f608bc1a2423b81ba093c7b3904f04de32fc2778ce508be37ac08e877d0fde0d142b583d707a62efc345858d08ce025c1fe834d20ce45ec11d426f81ba093c7b3904f0cb209bc672877d05ee01c4327864905b6358c27787ef17ce2b6410a862a803b00742e88aea97cf3fe45f38ad8849f14ec06ec24f063e147c8a480dc961f3e2c671448b8916013421883ae95e30c7c3be487390e6088c4224aeb967e01a430049c59d0e0fdc73d46b1984e0c04637424f98ae093a1f7c3ef0d61147628e8c608d17204c2b5862a89f30c741888a6a849f0be412780dd08622bac27c804d19ce1b9a27cc0dd0fee147c578424f89f20374345824f15e201342db8ce7160e2c3a345c68d09f3208428f424f81ba32d4345824f138a013427c8ce7872a1f3c4cd44f98d161fa469c424f89f2093a65acf9b0a3d32662db878295d70be464c8cb5059217ac105824103562bac0e34cb5993207e406e8cb51ece486c58385b7161f1e0c12786071fe617e62fc8b0e996b1fdc28f4c999932314411f4c9983e20b044e282f520ea19243268e5d1095271606e8f9b0a3e486a27cc9c509f12bc667384ac91eb39dc5744145996a2fcc2178cca825f04bc7a681311c9d04be0a2812f1cad23ce899834a91c71a7c5ab458f8b1e16442c98fac8b1f3d1c2c78f52916f3edc7d0842f1ac9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18601686751ef5013e027826e8063000417a80610c923384008800101ba1a1c01840e3a4aa2bb2030c00105f1004600080dd2362004475c85e90c5a049400880010b96038c46282f905ea251c030844681c73ae42e582c5024a045c00080dd0cea0f4447e8c3505ea038c32783570a4233bc2714125822e000406e8f7505e9045e00880010b963e72008c00101ba46c40088eb88207256427c8fba807714845328144803b0f3c4254011802200048d880dc802300441668001003a032c8d9801d01960044000803a81c706e4290884e803b004400082c5059a172c0678c35003a037407183570a4233bc42782f481c7038c00882c5059a172c06780dd037206c47c0926681c700442e5801d0002037407182c5059a033c61a83570a4233bc27040e381ba0b142e582cd019e1484099401d8022000400e80cb204a0d5c01dd13320dd0076008800101ba121c16685cb058a033c61a82f50c92193401d8f8100c2083c00082c90f521df45da801d024a08ba030cfcb0d8500ee61a826d19de13a2008c00106aa0d740d58af7069644cc000c00100223a3c00080110a820c7c06e865900760d4c349877d0046110c23b404f98460ec2011c0230a4209ba01dc0110002324c18f80dd0cb2013c03085210076121c76387d708be040426280e3087a2b82071c01119360002030c04f063e0004008854100c21fa406e922d14ca3e4c66987d709de318a018c02306890006008803101c6040c18f85210001040e5e6858121e9000606e831f192600440188001209e038c1a98659245a37fc532810305e207ec0f8849882070bdc32481630d86012c8f240e3863e0044000835300621234532852101c61a44884818881c7038c32682f10b11038e17b91991c664792018c00106a6004432c804f049e350434940018002040c0088c93063e037432c811705e207ec0fa85810afe00c480f904f01c643d429040e3a45a0eb453280e2822f037418f801102062f342908c930002299417b902f00e219240b186c30096479485f904f08da37fc12f8d3b071a028c29885d713cd028e7128ee919a500060088103209e1234649831f01ba19642908a65022e0bc40fd81f503f207c4137836f12b2025c12f834f038a389466980a30246348c00041178786040e18f8eb90022013c12783ab01ba08346498a1919ca1b9c89782f704fa19240818787022e377c3a084f70c560ad40a0411789963e045704103869e063c1229196809f004418f80dd07f21484011c4870d290046011835319260c7c06e8659009e040c08b8011206a21842f683a71c7a299416e86930a4207c42208d1103f2142c3c181c90f923a54245883912650046027831f002206ec2f890f70a4106ee00886590046040c1a98c93063e03740dd82f1009a117c10085df10ce076458384d5072106ee008804f19260c7c01dc5211dbe0bda008c6590046013c0818117069a0d4c18f803b04c617c4163882519be43dc30b8a6500223fac7738fc719a635dc7b68fe91906065c0298035053e28aa01dc103009e037401d804d1886177a01dc02305ee01c401d82db239100ee0818c9305ee0b7406e864f0c92137c361804b063e01c43be82db009e310c011834d06a629940dd884f04fa101401d87e88377013c06e8c43063e29940818c9305ee0b74327864909be1b0c02583690cb2008c11c877d08ce3ab422582ab0c1a0bdc16d8071069a0d4c32c86cf0a4a00ea08bc43d0875040e1fc804f063e489a027c2510206013c18f8659022e16048c28692822f09440278c93063e09cc2904103809e040c0fc91ec8207013c12880231926037432c81bb05e207ec0fa81f10206134462e90f10afa0f543d984dc8207008c1a6804f037607d48be827b0cb2037464982f103f607c483387a904a20d4c18f810312ba204c4ac82a709aa15942128116854f0c7c32c80dd19260bc40fa81fb03e2256401183530c0e17e42558cd882071ea42f3884d041e192c3228d1b020609f440986250ffe045c1e48b1f126a2adc5dc8a6a822f23d408b8ad9026a12e2081c10309d106ee1e1804f84a2008c02783ab094e46740dd82810dcd06ee18f8251004603741a981bb09a60a9c3f48390854f008c128804f07560bdc32480dd0376134c853864d06a6338c253831f0cb21b3c2d784928377094402783ab00460c7c17b80dd10962c1c03884a706a62e9c1c8410d981e333c5fa8c3310b6332407a8004809f09440118353063e03740278cdf0efa204c2698390809f008c02782f101ba09441a98c93063e196422f8deb15e2204c26884c709a6132c62e901903761fa408641bb8ada0d341a983d10b3e3e0479f88fd0c4a06ec34886b8809f0c7c0118353009e337c3be881304a20374269810d821a08ba027c31f00460374128804f066e204c3f484d3045e0d4c0864239854e000a027caf11026094401182cd014a037426884c7058a19640018239063e324c29082f7009e12bc6178691079a2fc211ccc9301ba471c0278238822f31bc300811689272c1c1c8c4ab1a950946011835319260c7c06e86590722094424982f1128e419c0fd81f503f216040f886930a161e0c0e48eab1ab6216c4228843028646b2285c369202a0f5426ec62512b9124e128839100460d341a98c93063e037468886910bce17bc8e182f700e209cc327864905ba) (ReplayFast.packedGroup 6 0x4945d98b4d163500ee01d8bca87c3122401843a5874a3bda1cdc0c90196184204ec541013a0e6a19bc31d0a620cdc2759149066e1a741f0433787a201743688d8100be079c34e90891d6621f4331877b0f560cda1f0c50716690f0e2f4903a861f00bc750405d8a620172030c6631d31017633c830f00ba044475c405d8ade01842e7831d0cf23ae420f83d100020f0c5a2845f0d3a01741f083e71dfa04721f3c6790d4a3acc83983e113b6022c77e8d07022a2e0a1f0c679152a079c3528eb320e6276c5d5808b0aba4574108841d0ef609243d58337027a001a02ec67900b90f46298830e879f0b5443643cd870a12821e4c08b1a090f0e18e805e871f16fc43f438786163e121bcc4b30cc10ca62328378862732ec82c42dd81c235ea12bc4530df90746281831280bf19e475c841f0a62017c16e83290002471c12b811d03a21a7461d86a515362e0c08a836783d6392a194c06511de0c3e34e86a514862a6c9058bb085bb19e434e81d1115e141c24a86a5087e198c54d42db9b5e20d2033c38507022bca02fc06700ca19e434e82db0002172c777807100bd0b6e47786790d4a3acc3a88bab141216ea033c0651bce19e42a5869d00ca2a5433c8da90d021e9c3bb806707a22d1a157c2b706b109ce3d48eff0149074603288ee8123036404841b79ba237d411a8c0e82f706dc2ca414f883e3ae20a4c14d06510196368865500ca179c41f4065863a01940a782af0da205245778bdd059240f4871821904e5052603286d10bce40f48718219029e052434e8103164a25344e1817b16dd05260a480650aaa053e368814f15de25f48828ea8829f074427f84eb05ba01940a785310cf21a742788df105b6258a0e8c6d1207a438c10c81490cf20c3c1648aef17ba0742189c10b06250c3e16e814f0da240f4298830f06370dec75443138c623644340430f861e1e9c34086330cbe357c48d430fa0aa1d7c42c849d061e238216ec14924ba053e0a786630da214c416e86810f4e415443b87e085bb13fc298897d1d52441457787e105b71a744ed8b3b011607a469f417b842207a40458d2c80cb019418e817a854f03b41474273829219e40e8417b8cf205240bd86d115de250c45281db05920746190881682f705ec18d8149062649720bdc17b0d4a074428789a883a305ec29886d1207a053c33d86a503d2074457e8a67042244e416987170e261be418381310491074634e86a5167605ec0a785310da21a7435286791d6607a489c87170df21d34839903d03a209241088baa83a30fec200843882f7311c368903d0a62053c352817b0d021e9c82a91391d6505ee32f86631525053e44f814982923aa436841498b9600041d0838f1621040e05281530c41019629986d080bf0c74032869d0d4a017c59d85311b52017634e805d0cc622bc283843e80bb247c541805d0a0e18bc21f4067887e1a047fb83c280bf017c032869d0d4a2cec759800104ae1a746ea85110d4a36a483989db17560a9c04581eb0aba08447788d2d083a09242d581431d61019600082f70dee3ae202fc3cf00be0e1c17b82dd05b60474350855320e636a43a48b0f04a2022c0f58cfd0f5241fc0a0405f870e0bdc16e82d115ba25d45a889eb0116019402f811d0792470c67c4065870e25d45a889eb01162b7417b82d104e6017e5cc8b79090a2ab433788d712ea07641888103020e46f4279875d0ece1c743b486ab0dae1bac02f830709820d9c0a4817b03a211740328067029d0e1e17b83cf070e0c7416e811d0d3a36a422884fb0b9e0f3434087a70ebe0f821e6c3cd0b5641fc1c843e1887e24f48de8b2e87a33a5c4db438785ee00041c38cf8879f0bdc32682dd05b6391c00043c396de0f0c5b643cd929a2c945ad8a8316da270c04581150b9e341a1e4c97516a227ac0ec83c9011633f21e4cbc703d627aa1e1ce9713850ec615e8f0e875b17344b843a78de640a414543978d6232aa1c6cb6b0b9a2dd21b7c0491c650d1622f91c6866f0c7434042f18432407c8fe42b39112047c0d49122855f1a9453c41f583ea0aba153d12d04360acc15341299d76392c0948c58855f346c33e42a795ee0d62136c211049a3ce212bd1c71df909467eb8b808483481c761423b873e33e210bc1291af9083641b8dbc841715742cd4201872e20ea0fcc8c91db907de066821683e317fc091884883b32e6408a8aac839345fc31240f79256217c497400581ee00120ddcb330d422d1a0dcc55d0b3245642bb41b1817202ec30741639152100c4288cc0828b058c1f681451fa60f9c7e741639296231c7e883e91f9905161f983e11fc104ce78e8fc30ae63f1a092cff50475045e29785350d22452c36e410397322de43f1897481bb154c030c69d092900ee3508ba88063095c29740238d3a143200ece93050d0006000807d00e201d405b80ed01d602e468f40119f1e3da410f8f2a80030044000803100461a2400e402399ca0b241058241030a3d740e182af11e5007600080dd2362004406e801d002a00a4401877d0762008a00ec0010062018401d801c80c30be40fb899a803b000406e84910cb20bd4324801d0e4608fa01dc0310022000432c888f00760be414090f480630044018904f000203748d885cb000200c4684802d01ba222c430801b002200047b080dd14ca148403082df0205)) (q (ReplayFast.packedGroup 6 0x2e7a58f4f065618fc7a3800b1a8a024c75f80eb01de318479d803501523d2406d82bb012102a60758c6101de3cec0548f4b08aa0cac06880d708f61d546d186b501a6098c133862081af3d2c05d8427085e1eb47a2409380f201647a5832b01260b742ff8c6101da0d7c79d409381523d2c22a85ff18c203b479d829705263d0c79b86650eaa1d1435a80931e920d94215841a81273d2c06880b901f2035c77581d5223608cc131832f02de024a07cc427085e31dc1b58f4481533d4c33e807900b23d2c22a832b01a202dc14c88cd0ea61afc1e281a31d4a393c07c8118801718fc7a38f4f00163d3c7a4807f01ce3afc0748f3b00b23d2c19580a91e6e0a4c16e835f8c3e3d42054c0e901ca02e46d182792235002e0748f3b1e961154195866101ce3afc07280591e96115419580d10eae1d4c39e835f01520f14005872b1d4a0efc259916486bf03a479d80e518c23d2c05d829905263d4c79b8675084a00bc1af82330f2a16342cb467581d23cec1498f3705323d4c072868a8c7f3d3c33a863f1e920dc433d8d4501ca03a479d829905263d4c79b8c770d17026488e8da28cf73d3c7a584550cf61af43ad86650cfb3cec07780ed0c1519ee7a786750c7e3d241b8867b18c203b40758f3b1d7e0a647a98c77084e11ba33dc63f1e9219ec79d80ef0bfe3afa33dc37105323d4c63b84270576034a0a1c1431e9905be0b78ea48c7f3d2c22a867b0eaa1ad431f8f3b01d203bc6a28ebf085611ba31fcf4b052e0a4c7a1867d1a8a10ac31f8c610d1303ac2378ebe8cfb3cdc0728c611ea208f47758279205519ee1958f4b01a211ec2158d4501d2198479d46759e963d3c22a832b0332351407280e901ce3cec3308c6100a63afc7a5845501a21d4c1e281430e563a948b38f4c8ccb0cac3308f4a83333d2c7a784550656034405d80790332393c02a81a30d7e1b243a9877108f610bc7a28547096612dc331d1071e99066605d80b90166066475f80eb1b6218ca330ccad1ea118ce30b8c6081b7318401a80531e7601e47a584550656034405c842b012211ec13182670ea6368c79b83c501b645e4752832f1e85066603c8f4b1e9e11540cc84b30c6602a402984e118c118ce1958f4b01a202ec3a9847b085e10ac7a28f49220e405c7a68409028631820cccf4f033201e47a5845501a24944195805318c22154205862f9e9a04e46eb432b9e960cac7a683ff1ea10cae1ee8f4b01762f643178f5108060fd46308f4501da03940758369220e205479d8d451d7e0f5425984d3098e3d3c2a881991c9e0154330829705320a4c7a18f531e6e167c19586328cc33d2c22a807901a24942319c29720d63d0a317c3dd1e9614747a383df23523d12310d11d1e6d185e31f8f3a88df11bc6eb460b9d7e180663085ff826a375a1e8ccb921790c561e883148bf31a6c79942239ba2303c1118de08bc71504130417d820a0c340df817c8bbf15e43b28fa88b9f0b5c0ab83410e4e1c8482845cb9f7e3b0473a45bb8f960cdc31345af8cda1994556443b887623ec0838a0a88773c0c082892a845f04541ee843b092a16dc1eb802d023a08ba21dce811a862b9476d8e17026a330a0e6c539039a46320f8c1f1041b10ec10644cd899a16bc1f883e9187d16be76c84031879166e419818a8b33185423e40cf838a033a2cac595148e07b44c34595948e277a2c4c001062e48da2bec2d304221e8c89c456b8ac619c42de861b019a0ad41e98d708ad3473440a895a848f171415e8211048e44e2193c341064d152e2a58af88acb0af4292455583da22d438187150ee6178c31b880c8a971a8457a45338a7248fa297c0cd220d14960f48150899b133462245219d662ab2287c91901162642286d1a70a5d142e7af84b71ca5141e00083208a07194480c80ff10391246248912289ff179c5f844fb81da0d6a27cc4e10a2a01d403980b7002e046227bc9bd03d2288a209ce2f082513c63d98624829b07bc2af814d091248c4550872689df17dc9068d9a803f10bc803801e89c70f7c38744e1823a047c00b8c2c889304f422484dd826235fa26cd01b189a13645518139182113666268bd517f513462688e651cce340c39a8e6289ab3cb47c8821f1ed513460968ecd1a423b2439a8eca898b49840a044c19bda31fc0918e5e8973326413742cb8bd61bcc03a82cb051d12b65468bdb027a049c60d4067961a019c57440a3817e028c2568127027a305c1158c14895b33dc26c40a38146049c09e8c268957076c896828689433d5c65482311f910a9e37982a700e912762f69150893336d461f81231c6d125e32c8d4c892b0f641eb80bb1b31124e423806488bb3d1c22e8f4e890f32c474e8cb11a2a3682225c48709250d5e225835689270c7489d4491997a38a2243c6a10d4a121a246c5391055016e32a817907321b143de839321d2192c3228d1b00b63462245d13b0d42121e18b8a5482c7058c6b4426984d23dda236c4970b6e160a22fc6a11491114664286a10d4e2f120bed04302f9112e8558354887f31644608f10887b07b40f5897a8877001c41b826b1bc5107635382b0880b1d4408488ae88031a8456e43fb8d4229621fcc69f17290f9e569869f15ad0e7e1cf869480634594018417ba2ca05ec1f343f3a4ae0f321d7d0d5075e12b21f6c06724850f9e29b83e0824b) (ReplayFast.packedGroup 6 0x166234840e80a7197c2d740418d0a3ae201cc00910323f0201ac04520161a144be8eb8806338ac74881271fe50096229842f07be0032005c3b520124682004cf4b00161bcc0468ebf001200940e381a90286393a012c0251e8e114c005808d1d7e05ac0bf81851bae3a9407a803518c21474091813d1c9e3d340d4803100723d141b080410b4e0efa020c73b0db60552018c08d1d7e06a40cf8f4f212e133c07e803080732f64349804b00120a1422182831b4500d6379800a804b002c3798dd7011a3afc6308123027a393c7a681a909a6047a005c0251c9e002c7a681271bad002e0128e4f001605cc7a24025811a3afc6a1808d1d7e06a40058f450012046400b8dd7004a134c7a6813d0e163182012cd45011a3afc0d480410232009405480d91e8e01640468ebf0352375c01c827d1d4a05c408c80f1005a005c01583511e8606744378f37054a279401a40419ea200240058f4500ee21a2006c0d9120e023a005c00900160f741fb807518c1002e6a2842f06f6023475f80410126002c1a880828017023475f80a918c2014c06c807906a23d0c00582631fb21ad400690ab03221b0414e8275044100360468ebf04c63f643598f4301522f64056829d054609dc7a986931a2e06046eb8f4f001a3a92056cf4301b201e4056400b811a3afc1a88f4301523184029842f01b201e4004800b02d61fac35986bd0eb611f430982cf052202b60b786be8017023475f80a9085e036400480ad0eaa1ad43f5808d1d7e42440058ea4815b11f43098f9881073d0c0418085010e27547528f37088e0c9442040938c6601066a28093002a005c0228eeb1bae3d442b98041044e10bc01e80ad01a23d1c39b840b0716126c7a640d1811a3afc35b87eb02d605c40d38ea4815b10bc01e808d1d7e0edc1b0865d0712163c3998d170e723d3c5ac84bd09661e4c72740ab8da6052a054c45708aa3d4c68b8f4e811b023407340938012402a046cf51011a17fc630862f1e9603848b284b3035e459c83686e11e8e3d147a7845d07c62d642a8873d0eae32b43cd847b1e7618542148f5301563d22046c5ff18c200246eb81391e9a439c8368f451d4a375c84b8f4f0082102c7a58f47023a05b42598b590e7e1bbc0e04041801201d201ac07904b208cc1318f53011a0a8c84040098126002475281a31a8a002e0b88dd6801300240d18d44801319f4005809302d603fc05b816906623cdc1968f43053a00247a781a50572099c01a8c6101d6010475f40359e9600247a7845500161934324864f01a22f640318053006a2f8c3ce8da31e9210bc2818f44812702a400480928153034c75f80ef01d6068c6a280091e9e035c056819901b63d1c0548f4881af03447a5832b00123d3c22a81a31a8a034c75f80eb18c203bc79d811b01ae3d1400585470966039472780fb0f25046e01a876b0eda1ad43ac808d057a11fa069c00b016e034c073ce4f0242375a072c0091e9e02ec25984bd096e198c7a340d7885e15c43f540d381f60462004c29301ce3afc0728d45008200247a28f4b01ca351406b800b01a6039c75f81950fd61acc36c812f02360cb47278cf11d4904be07680e706b5035e0048f4501ce0cac7a5816b052603b40728f3b1a8a10bc3f586bd0eb61e647a9859b06b5002600580d301ce3afc0ca8f4b01a204bc63080ed01ca3cec6a28079052e3d3440a8f4700b2114c02081531bae061c01c80d7011a1acc00486bf1e860a640c58f5282a7039c75f812f18c203946a282971e9a0104206881500161934324832b1ea216cc49881530b1d06560cb81951e86046c727429781ce3afc069800b0c9a192405b8bd9025a35b4727412f80c60a4a073c0d301761f7a06bc00b0c9a192432780b917b2098c133829681a7034c0758ebf01ae3d1c26584db1e9a04b472740d781ae3d140728d451e9610bc2598b590e761ad415d40d381ae3d147a58c61025e3d1c06984cf1e9a1cd40738d4481a712cc06b8f451e9631840978f4716b21cec35a80bb016e02e43958b0b1a8a10bc069412f8996136c097429797da3cda06bc0d71e9a133c7278173a0da050e63081231bad035e0a1817301ae31820b9c4eb0016192432780b3008e05cc272836912de41aa0b9c00b0c92193c07d84db09bd050e05d80b90166050c75f80eb19de18ca0b7c19d03423a9413e8e4e828706f40a184fb18c1039e07280e718c23afc0a1c16f0285002e005829681af04f46eb400b81ca03ac6a28ebf001601060b98dd6801703946a28f4b00163d1421780d71e9a03ac75f855701da3cec19580d10fd61af43ad835f0901002e0208f4701da3cec005832b1e9602ec5ec836908123ab41e984d71ea2167c30f82dc808303946a280d71e9a002c7a580411e8a0cbc213842b0e823d22197cf4b01d63afc0728d4501ae3d3419788aa857703943448d44808303ac75f80e51a8a3d2c21788ab0eae1cdc0208dd681af3d2c06880d71e8e068c6a2829701da03ac79d8ebf05763d142178f510c3e138c197c7550d6a11ba16ec62b16010aee836829780160a4e05d80b9016631843008ebf19de185a069c0b3017602e46778f3b1e96034406982bd09c61d5c39e87df09662d620d1c0e501ce182a0b7c4cf1ce1035e00584cb01ad03e622b859881af367c005c00b01273d3c7a585511d7e03ac63080ef0c2d))) (q (q (ReplayFast.packedGroup 6 0x2b40d781ed021212141f98abc82b706945678c870d0a056c56380ad090a296c0d38a03190e1bd40e38acc834f321c7e2831f159e296c178811a834b321c0e083e7034a068c56741a5956617242c683e7035607042f381d5156601a40d38585034a31620d5c3e703ce000450181ab03c207042f381d50bc6438c2c58b7700960b0a0d5c1ab045e079c11381e2845f07540568925021624940ea80ad03822acc2f785ed0bce267c55e8ad301160dfc23980072386383a113c1c1156634942e48ace83c7075405689250216070455981e30b0a3a6a0f1c1c10bde07860f4899e83ab061464341ab8002280a0c2c1850382179c3fa91d90352056a0c2c1c115a600040c28a030356433c567418595662b4c2eb81c10a262b1c03481850ac6393452d8abd022a11cc66784f91d0d06165598513030907060e083e7035e2b320e0c0011406296c5598acd157a0e042e881ed1f7a0e1a0d5c1ab0382071e52d830b042219b42c688a1158e0454183871f10f202b418981851565070652d87f5015a042418584ef15a106160ad81c1159e296c0c28ac682b7296c56781c7159a1fd45638115042216fc0ea85171ece056c52682b31136396a0eacac7159e296c0c28ab2838f2b3c52d85e706261fd4559846d158e0eec911886283832b3c56985c10b72170c56a8acd06262aca0d7c33715aa06bc50185e914b63f1418f8acf2446046e0b8811a835f296c19b8ad511420c2c0e08ab30ba206ba0e0c685051a2b1c89080ac835f296c9058ad083571a8c56a41a3a19e179c81e91f512b6079c203836903521fd40d141a98ad634920d3cacf158e179c559858503920ef20d2c685156601a403e81e714b6068c567901f19a1068e52d81710fe613ac05685e7239a0dec7e28a0302120cfc909417b873205e407a415b9406267c0a6c80b070d04ae0d185110a2e195c3e784890a6e15d40a68111233a179c0958ef3143208ec8528cf91c16091433b8407050a149c8f286050c063232095c5170e9236a40f591190abe154c288817b20e6022c0ad82d9025633e417a807106f6103447690b92472477c15c859c82b7154c3a49073011614dc2448da903d644642af8345174a1064590837b19f1053628b814d1b520e7467c414d8a2e44643a885750e9214dc28881a520e628640ad83e1029a100456a41a58a2e144477a8751020a05ac2ba87490a6e122435d85530116001a0d1c5171d71067e045817c833b04144b041999a8622241ac419593da0bba0c8c0010895062e45d8c3c830b0eec1174181800247ca0b9cf0b1e2d0126024807080db00ac2ec4013802617a429c919d00da22e40ff40998caa1ec2043c1d51195020663689e103d22922036c5390bd2021c040919d00da14ac04c869282cb0d1c19940e98b2a3c6204cc6430671021e29c85e90102021c29586930cb201b2043c013010214e42f48423010e232c0f18019111a10843168bf1013238c46bc89e48133078c0f080190a72354c67d854d01d221d451388d2810f16c408b40818bd214e434985e90a4619043f280130a7217a484f8444802717a429c8181010e05941648081051e0a2404c80130c51020604385e90a721a4c4268b170302020413c852281030b2432180810bd20a2c1998099125218a2043c1810bd214e42958421010e1a4c32182c91aa60cd419c8c71013205ca043c1810846108429580870bd200ac00b82e11a3a354c19c8c7117d602641478539109a2c5c8134181830214e42f485b10a59060658b806c82e717a4145828f11a6095440e416fa2160c440b74159a34e05620b8c31102db05b418e8a9902da0c243438649062e0bd44fb416d82da1a840b7c31d155905b60b683090fed05b6350831713f9055634f8a8e82a7041c08289f282871a7c51a412f867a266208dc211001103d61da90290bce083c7418375082503c642983c1047a1eba077c64b0afe12ba070c07d054d036e8e68d2512b6013485940ad96c602b420f89ba81af0bc400440ad815a2d8a068c1ab21fd01062b085fd008102b64578a7901a22d7406b8aed0ba202b4510920b16c1035e0568a210ca603445ae81eb16ce098c3428b5314f219bc188811511460b4c2be871116be1c743b48671219e0c1418384eb067a0d0434c820909862b0425f83b7090616d43fe8938815b03445ae8fc5063e00045af86870b7e02b40708a7881a3179c4578a7901a228847e28ff12446036a068c8af01a2035c17288af04c62bb42e480d316bd035e17288af04c6034c4578a7922721c5c37c830b03d22d7c7f880d7049201a457640d38bce195433890cf0ac640f4073895b20c22f8462e856a81a31a145a985e701a2196c3388b5f14f2488c7f880db01a62882068c68516a61a1c18480e716be19ac06840e7a09a179c8fa80e5880e256a068c31f1442034453c405b8d0a0c7c02d40e18ce22d7c7f880d71442036e18f83110011035e3428b530cde034e18580d1822a15f2056c6712446179c5ae85eb111a26ec5b0869114f21a145a98115015239841268ac106ce3c1c0ff40a984fa3964286401f88a6007a049c1eb12fd023e1d68966811b36ac2ca4041849a0b5c1934035808246842b3864d207a00d4342821904420bdc19040838106023466c82351e690236121823718b5020e7cb8c91047a3c4a01ac041006a3aa41d0897d2015) (ReplayFast.packedGroup 6 0x17dc5c44029a19e1fcc014806a834b16040ff40298fe600a486783dd171e1a840d2418383da0e1417587170e321dec2ef417f935a04e40284131826204f46be415d852626b20aac14d012628c20a6c1ed054903867a0869101c100a62c68029028b1fcc035c54b097246a424a8144806307940aa8a8b029a2e22014c031005205743468309209a1a1432386490cb601ac379817f139a1a7c4e7417f82fe0556123815482ff2a2c5cb832f042215f413c810f067a0d04565833502fe1362035c0290d0a413432286470b1a060c270806b038a42d4806807700320e7c2c38219045e1a7c5458b89042216fc19341e5939a263c4e385c50491060e01886850d1a00a42c6818306a6350c051889b043a407c04181f1139a17ec4e74183830e459426c406ba09a19143238685006200a40ae81e5030603b40358359012e07f20c1c4e10b1a1e8403b900b0b0e006410c822f11c6042402c85c50b7e2e2202cce251b2604b46dc4031805205742c6868d061e1bcc122868509c24134323864503ca08bc19c833f06a603b4814818f030e01dc8dc818300b20c2c2e285fb0061016602c8fb4867f1634379824506b242d48dc830b0c0e17142fd8f731e6a087c7cb4339869e0d340c7818722223d72198c9d50f810cbe08481e516ad092610882d30cda15740f6880d0eea1dfc38e86fb0e360c1c1248123112d0c3e014815d0b1a1a1444286910bde0564303830f172e2a3c5c58b930aba20348ac85f6861f0c2c2e285fb1d2233640988ff286172a2c5c48b910b7e07b4185422f972e2a3c5ad8b830b8a08442808f6c83530c3c4a2841680531634014868503521a44911832b045e0b2415980a3065b1bcc3d0828e845f1634014832b03521a443428311045d0cae05c80bb059a2e82188c58d2016006c71a422f83521a4401492450b1a08bc1668311232e105a188c58d005206a4348822f0d1a0d4c8f2422fa4461a140cc80a2835300a42c69215012e00f40d48d8c8427273c2fe89ca835341343238685007a06a400d83c703eb402c46e41a991b243bc4a040298fe606a410981a9003601cc2c6802f0052152c92285b7095207d2109c01b00e61e0c2a541a984261a342c692450a960f5c188853f0f6a23048d48943045e06a4039807d069e294400c8731030e084481c8d3b131d084e2c692450a960f5c188853f0d22084c8a890db04dd084e2c692450a960f5c188824f04250c464268f4108b6084a0aec7f302b9089e147804507c9081e7b78f95043e08a479890b519a905762c6868d063e27d451b8311146a057491182270bce25fc51881d514790576346831f062228d44fa821102ba0d3c44482071eda396c0968ec4840f16fc518853b0ef10576346831f146e41344fa821102ba28041a08f591eaa17242df854b1462081c0f18501143d0576346831f062228d482686450c9227d4108880906660cd48b2815d064e17242df854b1462083c2d08d00864f3db472d81271bc10c46346831f0d3e28da185cf7d22b221f217bc21106160022178c6a1010107de1eb83d9005e07da170c6a1171d0b7616e8b8e85bf0af401042dd8d3e2e32167c3f91639050e0a18a3685970d044ce42c394a244b41aa42bf8d3e242a15dc6a103c508b6379804504590a9e37483d2854b07a44e3429da11a056a14cca11020a24d2149c05108920a4c0938cf4852f39a40918c8a80a301443978235045236ea149c449243100467868f3d044a0042148c21101ad0a2e2688ecf1cd204846f94285850a0a2c75e82371d890a2e112821f1da10a1675a8eb104563aea0c1c691030509e6169918683fb41ac8054027804e00540fe42778d4a056a13ac6a102b5034e2b180d284ab1a9c05641038c8a336a072c5e723ea03940814013802638b20b2cefb02c9091e1858246848b407c25540fb81f60472027c3dd009d07ee1648f3e83eb0f7416f40b383f607d201ec0b30489009601e8024835323043c3807481b715ac1c990610bde476406d41038bce040c8fa81a9072a036a125ce8d14d908ee57686a115e508ce4418a9883a30744056422f80fa0b2a113d01f043a22920f1c05b1d46107c51f41e18c263a9a0bdc671239a036c072904c820740f41c9856a81cf1a140bd86c480b7016c75340d38ce239f42c3405b82e2016c51d889f1482433c4fb80d3015a480c8688a2f01ce283451c888703fe01a42e8811518b213e472540d38206056c66e89f7147a016c51d8981049a227c52080d3145e121433780e71472157c3b087271e0a290a073c671207a179c07390610351034e4fb8a3d00b628ec081898102b6227c5208685141a290c0ab87270ee6092c0698a388207016c51d81031472227c0698a408207025c02d8a3b147a004c4c08903142e022c2b7889f1482433c27581eb03fe040c50690d1015a0afc3d741038702174469f91c31e49016e2c6889f148228f44c0880f03c228e42f38a4313ee488c10880410012056c04b890303c6283402d8313142e040c056808b057e001a0f1c3dd0b9201a42c28c6e83c328f44c089f7148607562df8e9722b23df20e3c2d503de422c38b87110f1a1c9440f8697237506be185852483571a9c0ad41a79cd6323c0918df4834b2bf43428b7c82b7056c1f341a38b9a07b42bd8daf05d5056e643815b034e280c0d28685034643445638ad1159a)) (q (ReplayFast.packedGroup 6 0x78c27a848d22921364851923f069e2bdc81285ed0c1a07fc025813911ce07ac3e5413f8d1a040e18f805703c6040c8a4848d0d1a0c7c29c8029096602a427a90a3247e17b420e804a82071a343798029063e015c0f184f5091a194c4f48e8f248a28f40ff90cf08ee0d4c80686070032097c10c8d3b1306081a050ce231d120484772409f820a2392041c1ed0c12264c3f184f680af1a3418f848d013e015c08181fe80af027c867848d00ae020c01484b3093a028409f85e906760b346c68e3508d2006c0fa413f8d1a44b41a6831f005204fc2598e43023e02146e68f1d1de239241808152827337348e98a588143123402b80830fb600a4042868d063e04e40f488e71be608dc712409f891a015c041802909661a3418f87b5013e028486781451b9a054c2d6843b0776084479381f71de105160f488e71be608d410f8c0b1e2a377209fc609132612d44e841399b9a3c3c47382bd05610286246868d11820d4c01484b309b2047c2998e42813f00a4259868d063e43a403e811d014200a4259868d063e433c80f807d21d2027a098c1db225a0a22042c4f309ea02b202bc48d0d1a0c7c0418e8f061200a42a0865313d212cc0ac8085026207fc08480ad09ea392402b9245022a0d4c4c683b114fd04c60f481ed0e1902160ff84b3010a37348eb8d7d096e373c233812706e60dc40d9412788ce1e5a042c1e903da27444d084bb1379020e29e922a80d712d492c80ac80b3047415980171775015e71c86f308ed012e0ff8d8f1b9a04544c9404585b64812014d0cf005100c634f8066805300c43468309063e00a4185805900ae079c0258211008a409c08e901f00d613640938353052501ae018868d06120c7c014830b00b2015c0f3804b04220114813811d203e2ffc26e8ddc809727d40e28377150d01160ff81e700c608b402289f5038a2a1c3838a8a808b08440968a3112a22e245c3810509dd00c63468059063e015c0ff80290062012c185830912a628cc5448b2b170a0414169818316aa01ac0229029045a0f945c684b106f6068a035c30b0d1a0c7c014805900ae28cc4a98105204e047480f84d906a602fa02bc68d06120c7c014830b009600c402c805701060d3c042806b13ea285451882110b7e04e409f8093061e04c40918e48827f091419341399202001c045897f048a3782035c68d063e00a4185804b0062016402b830901060d3c0428353027225445438b29020a0c34003871701161e144e3828f0d2201aa09cc1ed0b7e04e448b8211025a04c479741398b7e07b40828dd0810b254c5198a8916562e1408281ed000e35f46e1808b060227241228dba81071a3418f80290616012c02c80570106254c5198b85020a07b40fe40838d1a0c2418f80290616012c018805900ae1364031808513ea240450a8a31061e08445778245146a452450f81071f5e020c6d3412d8b7e40da042c68d06120c7c014830b0096016402b84d900c602140e281050422254488085bf11d209245778954810b07f40a681ed048a2a1c1088da71bba020e0968d7e80af0c7c4449165023a350c270802b002e00b410c89e500ae248c480891712a625444ab821103da0d0477640598616413432280852372468402c811f1c86066202cc145209a191404291a10c0e1a3418591b9199a0e84025805906a640340ae8083043a33cc10989c880b305148268645010a4684303830b199a0e8426c900b017203b410d8285163a187409c812d03fa016411b8d82810b1a3418f80290062012c185808521d2047409f817f216a050c16e81f3020a079402c85c5165907ce48b88e9048e25520f2c105000e016404585c5139905fe346831f06160214874811d203e028a09fc68d06160c7c04290e9023a407c2f3813f0147028c050c35309b10216346901f061602141a98d43014102160a2904d0c8a17bc2c186470616021426c9165023e39640658c790a6902162f7864509c20e9c814808506b207cc888923c80630514018810382064132018c30b0d1a0c7c01881ff204e17c408e817f09b2011445983a682ff1a34185831f0062409c08e8309009607941a980a1a16a028a018c04b06160514014868d063e0c240bf8063091a0c3c8a9831106a61f6c0508031171a2e142d688370aa90c460a2830b091a1a34184831f02fe018c187814d09c200a48a9832f006217a43ed80ed06210cbe2d681fc861f27d4519897f246a28c20bfc68d06120c7c185804b03ca00a40bf8353061e459472c805708b2253a0bfc68d06120c7c185804b03ca0cbc6a1817e865f1a34184831f0616012c18781e59136087410c901f043644b4122833b003200ac05c811d201633cc050c9c903ca25fa025c30b028a00a4379832f0096087410c901f043644b400c80b901410cbe826864519b637c48dc8e412315012e34686f300520c7c0259027128e0c2c04fc11d0145012e379830b028a00a4025809f061f1a340aec4d906a6057204fc6f30ca6047408f8017005a02dc065809f07b617c45fc841080971bcc014830f00961312187c6f3082e0512185c68502890a960f681e91365077610e81dd0e850a4e09e8cf682a7054c48a810911ed05fe0bf8460845f25dc4bc83411311028604f90c7014107f66d28dcd025a35f2093cc6b0272049c61b8d43182907164fa8105122d01ae1309215170e) (ReplayFast.packedGroup 6 0x414084838d0146102c65f808e814704ac207406f91820d7202ac2c7205201dc8f640399f3600a402a803906ba44b4004806f09f240a41128eb71c8a04846e0406f883e3e6c343867300aa00e41ae8c0500de44b400482311832181c64f80a30c2a325a051cb8d022a2a92037d12d001216441188607193d00e67cd8039058608fc02a80391f36107c30382c3001201bc2c88231193d01be7cd86870ce600e402a806f0502034460282c30012028c5538b8f04623dc2068cf6311a1028e34382c7007201bc14080a31f36107c30383510c920bd401485170ca6344c41f85ac8147194c41f900080df3e6c16182208073028c02a86870c9219cc0148f9b0ca6107c13180eb00de301416190b500ea0bcc28b840b01a20b041a88113111e181c01c8103055a21940dd41038c0e002408182250dc605cc55341138012409430780390b5a08946e040d181d6402c85a8355065a0a1c0688691222241f2081c5cb1f46359c7dc88711f59028e3798f9b0586088413f823e80ab028c03c8029020601bc7d080eb0d0e19cc6028e7300aa3e6c13182c3216a1bcc03a80091e32380c8bb8d6508163edc0e580f31f563f641b0909c82071a1c3398c051ce63b540908e02814732743438673180a39cc0918e028143057c17740958d4a016a048d23b1d3d012602480a6810b110c0c7407980f21a7403c86a51159004e627801280ff07a4866407b8a26152a03cc085012200a4275865300f601e40b880a1012a428c41f85390146040c28a807f037e041c0ba86e50e2a1b5442b849f0c720ba43fc837f0ff501fe03f80790f761f143e3810908e20dfc25187630865040e08187dd0f761f4459887be820701ec03c81bf020e05d437286d522b6201c0be882c814701ec03c81e310621d3c3e940a18122028405180ac8143024432980a1014702547b140a180f22004413809502fa20fc3e64091863e3f14161889d023620f43508830810b236c35088a681070a740f1405784821262027c5112291012e59d869d1671011e19b8da8806717ac1648490806312c40238d5c805f0c641bc8b988053433c346802f0de6012c1a991e50d1a0c2418f8029229200bc03186f309661384042804f00960d34814907b01da01dc02b80312016006c041803306a60f7405088d907b6386470d895d04c6024415887cb14b216b42dc8bae8123001c70f8899012102860149149005e021402580ed0f72015a041c543024e139c04181031c4e098c0038d8f1c3e384470a8e090546044a025c029229200bc04280570142402c025801b024e3de2025c68d005e028480580190432006c014831f2292021401887a100ee013c259804b0146236482686471281028e014802f2292021402b80a10f71012e25984e10de6028c70c804a814713540d181031c2a12f4096404b8966138437988d9209a187432382b10a5a012c348822681431a34014802f063e4524042804f0de612cc0758d9f0362028430e82b11c4e22645d640a1816e02e43c38339012e0d2a02bc4b309c21bcc8d4807300ea01f4460886b0ba600646cf828b014208640d1821f19d6142a027c02f009e01d44608efe809f028c027868d005e1bcc18f805715de00a48a4808509661384195900b00ee012c00c81390d2205742df85ad031e025c1a7835304be04cc69d822f137e26544e98b3113c5057609c8691005e1a34051832b2016006418f802922920214379805715de12cc270804b0f96063c04b835304be34ec8234139805e0cac805801b005212cc71a40a3805e179c051404f8052452404284b3005e138402781151d15028e8a8832b0f41013e346802f063e013c02bc22d03fd013e346831f00524524042802f0de62bbc4c98f2e806301dc0bf402f8d1a00a42598057229200bc051804f063e00c40d481f302b900c625987b5075609bc2ad8b010b9a00c47ea404fa25a226c09c82190032013c20a8b010f6a1872051c0290966071405181390829028e01484b3005e071405181f503ca05020fac95d11b9028e0e2904d0c8a46e480f80a303e700a4259811f019623720e2d04d0c8a452402b8029096607cc80f81e50bde160c81781c483e71a3401484b300ae4524666902f1bfe047410c815c83cb00a4259868d063e407c0f2402f8d1a00a401785e722a212cc18f80672446028a033c11d056643a2017d14900ae00a42598067218204740fa802f03e507d602b914900ce00a425990c1023a0ecc00c81f38432028a033c4172292015c014868d063e09bc20f81ff09661ed42ad843d1e46019c35080e283cb43a40e2c11d0147028c3464139a19e04e20d9c887037e18220d1c4d51c9212f4793410382a616b410881151cae394c7288cff0e6a3952054c2bf121d020e0818993010602a4304417f8f4233320a2c225117d04fe5ff822517f904e610d80cd0c7904b66c1821f1afd040e8eb81530b5a1f2c108812c81531f8c92640578d1a040c01484b30d1a02a472c831f00ae078c27a848d0ca613641a78353095a14e48518a3d0bda07fc025815d052e076c26081ad13d21f7c117846b08c609946c58c48815300a4346831f00ae078c27a84b30ca614e4054813f027227a47479245147a1a34246831f03fe015c01484d9009605741a78353052e076c25684c1045e093415e8a04827304fc3468539005212cc054831f00ae)))) (q (q (q (ReplayFast.packedGroup 6 0x316084887a80bb1df401480c50a2603a4000805d01b610ec0718c7b04b5038e07c823a81b71df402e8884818b1df401485190efa017429b90a2813f036c692409d800a3a1203dc58d05860bda02ecaff00021a443be805d064602745808005247e48542ad843d0abe05c403d8a1312f627bc07e866902ae0b5c39387290ee61c843828577036a0c0a03dc77d0002156c04f867102e200a416a908b04ba443c38887030e4e1e2c38e807b14da071c4c5407b8ab6157c03d824d02ae18642f2842d15d101ee16a81710efa26bc4d28341018a414403d89a6813f05c404f82d506c609742df8cc714d226ac051c1711ade1c443928156813f028c4f7409d8b120174000809d0b9a045a04ec58900ba0c8c00086910ab6098434f80f480bb048c02e809d162a1a8457e409d8d221df42df85c5021a156a02ec1230d22017458085cd0ab60984093812300ba2c042e6869f0ab617b4348826100022c0450989af126e07a40b8810505de1c5c353870515be02744d4405d8efa048c7cd80010d22001491f92150ab607fc21e805d013e025c0718a1315d229b44d78937033e2c12071c77d000a156c3489215247e0004094854b0fea0eac21d8dc51b4a038c0df80f682531df4002855b025a04a44c588e5096a26a2096c0010d42016a094ce8d0cce1df43388171022a0b4c1c386a1221e1c4456f892d0e061c74010822b060d027e0b8877d14ae27fc5578ab905a6031455886a1030901763be800500021a4490a81ff10d60d4c0a0888d00ba025c0948ab880bb1df400280010d2248540ff886b0ab610f41a9805d23f636fa02ec6910efa48fc90a85ab06a6000402e81f1013e25ea094c0970d42070202ec3530d221df490a923f000a000402e412380021df434888911602001491f92150ab604b40ff843d026219c47cd812910d60d4c62c8dd10246392c02ec199217e09f400b8e0b00b904a63489215000a00040ff80290ca63aec0998359025213e46e881211c9504a6094814100be4822099c69102c504c63be802911222c043489215000a00040ff855b087a04c443e87750f0204b4329813302ba058e1a688c10d9e3c7c0948f350d9a17e20aec35914a2050477f8074826721ac1a98c591e22050411481dd0fda2ad2098c1711e3104b63be80050ab60004509920b14d9049e04b81aa822f0d8c1a4410d8ef22c0207acb1914262ae42b289ae81d3000415d8a12818f02fc09180c7034d039e0ce81e281cb07fc07440c385560aba033c1eb178d001600285e700ce1a140728b9d212611ac3084067800a00a403385190bce15a42a484fe80cf179c7b1400590420434342800500ce030a002c005021a1a1407284fe800b0014061c41f0bce075c1da810d0626438c8d086450d0e07ec1a983090052162c206837b0d0a039491184eb08b2016c05688a123b900161da9029000a0d441a68136800b179c32a883f0bce04341da80cb083e021c0eb83330d0a039407a837b062643a481481e7173a119423485f5089e488c073813307ba00a4275861306ae40940b4830900ae00140a980070186244c53785a913e1030e215850f1c3a15446d940058722064c7ed80050186001c6e980d9025a049c215875b1c3a1e6c6d940c394b216b41a087d9124623e492c8920800b12840ae8d0f000a296448488e70b5a01042b082111246030c47c40059b3a381c0028d86821b00a420f85e7000205cc0eb810d0d06058c098895b039a179c014841f000205cc0eb81630262144c086868306da045a0b1c5e700523d8c28c410d8bce0ed40b18001021a092c2c282c50d0e3e6c10d8221023619cc033815f162a2bf42a282fc82c700a41a6868711a219146a884a70b0504c62f384f1098e026208bc4e904fa045a086c10d0052179c2c2851301ca072432a8693094e204a086c41f0bce00040eb80290caa1464086856318ba256a086c1750bce107c000817309e20ed446882c506a600a434185190b0a19545ce8163102618441cd84650d2605f4220813104fa01a42e4810c82fb0db4817837c82eb179c20f800102e613c42c2865500d220fc2d68e1281cb03948674173803641848ec839316ed045e08b8de90a69057e1708b7c82bb35ac6a3823117d104e60b8879e818719ac16991170e2e1c443c2871d018504ce1b78fe4801b2c24215800c8263015c1c884cd08060fa445d8c06812b0254639827681fb284c1a089fe80bb156c02e80fd005a005c21d83af0a260a6203cc0790d5104b603c90a0824f01e4364411380f21b1a081c07920f103e61c281ed02e2060c31b86390af237dc1e640eda03e04c2075c6a1121d035613d8be1066503462df81b8814725ec50981d5141d02760f482de811f1a9c4fd4077a4ae13b2037c1091ae5017e26491a680ab099c1358ef8806301d40768f89017201cc03e80191e32087c83a8008802b328c03783dd0de600e420f826306ba0b1c02a80772016006400a82f9011e1a442f8818f00be00c4313809c806304ac018408f8de60d74163900b003201dc02a806f07ba00e420f8263011e02767018dad1b8237e40038dfd0baa08942b98fd901aa10bc2c680090cba1af46fd875b0e0203e4702408f8de60d74163900b05f201dc02a806f0072023c100809d0b75023e17c803900be023c78c88b7143607b459f408f8072107c02f82f922c2) (ReplayFast.packedGroup 6 0xc4030819f016901c600588af00b600840058eb9009e0b4c625907301ba042c0b881e9227208d40c18717185607dc6d4874d0f0a080407184390076072410f87ed2231016e75c80538a72069a023c00d008d013e0e880e8808f011c02d40218ea20b6400580211d72013c2f487db03a61fc40388fdd02c9013e8398c4b115e012406e808b1b11008675c87510376002c00080b31b52446401d8053115e312c83981eb0b7e3a5c3ba877f0f021c2401081a701ba022c1c2852904e21774060402180e21a4401d8da918963a5c3bf87090eea1e040f59073115e0b643a38deb0a72012406e894501160e140108d490bea013a059c2d9006a40b40b380b280431e4401040c18416013e01d81c9071e0742005c7f5001636a402782190fea3ae43fa804f0a0e1fd400580c10246002c3fa841f01c90306027800080171fd402785070fea05bc0278bdf001604947db8dfd018204ec64b813d044a3ecc2698fa48183013c435804f12861fd40b78bdf001604945fb8dfd1da60484736827d030e039a005c5e7009e47640058ea923ea083c5f886450ace030405d80cb09e218b44618ddf0232005c0c0400b8016129c426400b809e1fd42f3800b207a46a428392230441002e2bf800b083e0004283829521d230e20f5c1eb1895092e0b882ee838b1a8450e40e781ce1a9c0e2406780ce04120e3c3851b5106ee44981ba8387071c35081cc829f053c04b40cf8386033a0f7c53b026106760f790e50339081e10381af0945011e023810b006109266948156813f00042f7809e845310fc79582291e51091e1238ed91dc6089461f4247848e08a41178c44848f30f41138eda8317089c117818a848b093c0c741f5873a46a40fa84a502ea14fc1d183a921ea09842c082470f8609143ef818f05060502123c95d028103be338856310961d2c09640559092089402a40d581de1a8406a42458a6e14b2120c21d043200145de8b9a847f1a8453b423b8b7e2a1a11cc21d04322a7211bc2291f6d08d60d788ae80bb0ee402e423387be0172117c3e900b908b623c805c84530fac02e422788060172112c3f100b9087e1ff805c843b172402e42198ba2017210bc3f500b9084e1fe805c840f141402e420387760172100c4fd00b907f62eb805c830705c40c141fb8c263ae2095c12b0a3504e63368138803f0f7c00f41d982e235ba06cc31723a1007e06c801e80ab076402a8d4f04ca355a02ac05504d107de0188a8105d904fe38d924a826b2f4c1c8813f026a04846098225182904fe09f823d042d07d625c805c83e70b8c2b6812c83e307fc5e98223036607965fe82311b75077e09981b483b33be469a82671e110756238805c83a7180c312400d8d4200320e8c6a10a410036006890c835700340d5412b801a04aa0e6c00d04a1019e006806681cb003407240e7801a039a0b7c00d02dd00be006802e83930034119403b801a00ea092c00d0249071e00681d8838b003415041c1801a2f3a0ddc00d103506e60068b80832b00344b0410d801a2762082c00d13d503be0068bb281d3003454c40d5801a2f4205ac00d16a101b60068adc80cb00345cc4061801a2eda02dc00d16f1011e0068a54806300344ba4023861a041405a4013a22e422c0ca400d808e0034030810d00ca0e74368820f0a6e03ba006c69d0cf23ae4023800d0ac6179c01891f506f6004c7c183d10685004e298831d0cf2008c02d87a70d4a22bc3af90311705003600680470cf2053c33c8eb9006203a41e187bc801b00340238065203e1b4420f91930d4a056c009869d1755004e298867919123acc1369118801b19e40a786791d72025c0238531063a184c2f3803101d20f744be8065168a208c043806d01aa02cc1a38013089e0ed41a683511aca380c8bb8fb1001a3eda074c0e9006106d669782028363405c570404d97ca01348538e3f092e080a0d7c37f00b906ae0b88291007506a608391bd09e6449a0d3c5e9026104ae095851e822f017408b837f169e00145a041a39f1e3cac1358d74833b07bc1774199817e090c11b906917f9064e4ee898505ce268a04ec09d1a55007604e801c8323027411c4185813a358a057c09d015d00de04e803682ff027471d417d813a223a0bac09d0e4505ce04e843682d3027445e4163813a077a001c09d0005057604e91948267027480c4131813a1a4a096c09d0ca104a6337876e824f153c5434123862a122a086c28d08623ae204ac1ed09ed01863688031821a0004023805d0062413c29886790d4a1d440e887e080b71a7403086808063011c20f85e70002075c0188563207a47d401390e9040a074c0058f7f1cfa18942d2809d00ba22043c14031808e107c0008493004e43a4018864b1a3614dc6974031808e179c20f80010926021c8ec84f10a62079c54a810d00ba160c31682b90062035404a850902b6016c34e8a9b13b606bc5d84031813a04341a686930062129c7dd4031821a0174275803107dd045e1f6805c808f19e402340318a6219e4000810d064200c2086c679032101a6034805c81fb02744f440f78706017207ac3850cfe0f32074c5e70d8a05e41cc85c70899038e00091f5207a107c82f40db815a04240f1409d96ca1a3c06d8b650ca6196419086550cb20b240ff86530139036e3298659089502760468bd680bb1df402e809d0ab5)) (q (ReplayFast.packedGroup 6 0x145c005803f102a06c201fc00d235203bc12381ff036601a41c8805703162ff201ec00d007a00a428b8cf9009e46a434184a7094a32bc0ba8261009a05040068029009e002c01e851719f246a42db8caf094e098471f811d0d061294000834d00d200fa01ec00d001600a428b8cf90b6e013c8d48683094a0074000803d017a014c02882b906a6390c1238005036609041144051801a00a428b800119f212940278683007a02f48d480c90436015201ec03d001a00a428b800119f2013c25390a3034a0774005811f2352014400680290a2e000467c84a7214606940ee800d0052145c67c91a9028100f6006804f0052145c67c91a90d06129400087c102ea00f402ac14100a743a40998204807b003402780290d0633e425285172352002c08f803d02ea129c1a9813100a6160409a4053801a33e40148517009e1a0c000817f094a38fc85381f2807b003402780290d0633e425285172352002c0ba811f00020e8c0ff803d00a30d4c09a403d801a013c014868319f2129428b91a90079013e006802919f2145c0b891a9001a33e4014851700163e6c02d85b7009d012e7958c5304263c82020c16319c5007600e8cf8807b05d40a0403782e200e404b401d801a14fc851800d0052129429f85170002002c020868300a200742f785631d1e39f4077912f012e04b40b180af05c500760068051009600a428b853f00823d04341830912da12941bd800103be00f400e80fd02fa110c1d28185031a014c07f812d028200dc2d1806100ca015410c901280cb02c40c9406183fa01a40cd40538f1e002c080872d02c616f200ec00d0052145c71f803d000214fc25280410d06077c028804b1e82002c2f9801d00a6033402ec0030281014e00680290a2e000429f84a500821a0c0ef8051009625b4005800f109605a404d8245050e094c067401da14e027404d8287003a14bc0fc403d801a0144025853f12da485491f8a19007a465c0c7862b0c0618140674051801a00a40208683094a05d4025805300a201742c0885c80bb003402980510052010434184a502ea012c29f85170002077c42e404b808214fc1a9804a80a7003401480410d0612940ba85170a7e3d041a6834f010a05042c0804c80a3003401480410d06129400585170b6e14fc7a081590002019401fcfdb02ea002c028806100a605746378c0f184e0e5c6678cab036a03cc542845303420a7c62c822d020600fc0e5805d00f10196006800b000a07d2030cfdb00a2014c6378c0f184e0e5c6678cab190203cc542845303420a7c116811302061ab410181ce80a708e41178c69194a0c046104051998630746328ca1060208e2027c04f19290106006800b0052145c7cd85b70a7e05640b88f4105860104027c05b1f56089c7d2404180b60102025c18f010a2fba024c00d0cde04541698171005213ac08488790da61c7c0a391150609011e084806f0155010e7cd800c808332546328c1d05fe05b201ac2d5006a0542018c1d905aa093438b825d00fe1e342168d54801b0034005812b229200360fd88af00920424018875101aa0034457804101ba03e4044404181aa003401dc5e90a8204c201ac12f237500be051815a801b0354029800c804f14e4098400d801a0104023803101aa107c01383090ea200ec00380430f522d141ac833d005e013c13c820900a10036018803501aa107c00680d5083e312c45780dd0076001c8e187a9014e02945a280190172096462f831b038d011e06a841f0b56010401d8006808300c401ac0350ea100ee625907301160372013c03101aa107c02381ff01aa00c420f804b008e009c63381710081009e06a841f0062011c01385e7009204c4027807b0076021c5f080df0c4a29d46e44041989644648c980411bc9012e06a841f008e00c482781fe809300c43a8404780621d4406a841f008e07a4625404782e200c42028dc0806b011c018c031006a0a6c0b880351e02146c0e18e6e808307041268274806b0104000803500ce0bd201ac16f18a200d4004404182de0004179806701ae00d60e481ab03a100c645780d5006200d403081cd0a3606e43db80e9083e043418481110082056c2e791188083012c086814f05f601241e48194806b018420f830900024464006810d02b603a4020834102ae19a416b803b0e4e1ca4390878d060608241a1911f105236a2018c0d5006a041c03286a10061019e1e5884a806300c488c841f001a01b429081051b02413c6d4806700ed02268278da880ef02d474f808d0eea022429d872502920632032c0d5006a041c20f86a100620194088853b016a213488c8da900ce01da01ac6a1016600040488501061206fc35080c1079644644258111006a02d40108da8818314840d480648123024435080b38a0200c420f853b0222213405a91191b52019c3d74091883e05ac3508105022202d40458273000d023612680908107127c8d2808280ff01fc0ec407180164094153405b80b608941178c9680b708dc64e4035891e0262010c55f070a03c2006c14f00b6002c0108eb905ca22bc006884d1b52023402380c0801b016c0058021009e02cc006802105ca016c00580710d2222bc01a8da9011a030612587170e321dec3b280f501b900d624780211d72013c17281d7006a02640f380870076092c1998711067a1c7409c40b3820a) (ReplayFast.packedGroup 6 0x1a8401789b080b300049124043847e29c200ac001002a095201dc01100aa000404a4015801a002402a80010d4e1a7c30980290612004427580db15364964169805b170603641bd86851746376400a807d1b6d00e60088a9101f229c201bc10900210086006800102f5006600687670e360024184801105d61b5c3ae871d005213ac08a9253025100560fe8069181d002602180190002015400485ad002201ec0a940098072003402a8171003200246fd8029008600dc01084b3021e12f47008d9f035a36b409b840d0f42005401d8058807305c401084b3180a3612004c00d0052010c0b880370816300c7018243046237bc8968008804300340b88039001a0084000805f16b6019402a8171002226e40f48dc103fe0014471406580aa000400c806680430044084800d00de019402180210d0a057c0b8801100da1a1c01c8e030c8a171466d8a8b16fe27340cf8b2c80db00340b88039001a0084342805502e201b4008406f801a0084342805502e20044002803900db07fc0a68dc080cb003402180210d0a057c0b8801900ca255400289510b7e380a032c00d00421a1400c869f12ad00de032803680cf0fec06d4065a35201d40398df91bfa02ec00d823307aa37ea031c171002205dc05081ed153d01860088055138e47e44d0405d80022d8a02dc00d00220b4c000802909d610d45b140598366370202bc00d002200a427580550002249c4b2894912aa0b5434280f7056210d201bc0691805006600c80370019012e53980f9153d01263428aca807b2aec07c8ac8803305c400686870ce60064167800100322d8c00891f90022056c02486a114c100ee0068cc50d0d0086006800111a10066006800111a20034342803b0d0e016432d800d083e3e6c002801100aa05c416181ff0032057c08d812704763c6200cc00d00aa05c47cd82c30012107c00281ff0022000400c89931e32204453e8a7b0b261644068401980aa07fc0b880110002012408a80951c89004602a80572396003402a81e3002200f400c401180aa078c00088d5001a015451e855f002205c40f1802909d612141c2804b004219bc31d82d105ae281c02d8061121d016e00681710a76025c0b0803922820622010c05513f90046006805502e2078c0008057002200a42758a1f142a016c0028a37146227d41c28a3d0042240429d817312fe025c0aa82491401008608381bf0041015e02b805503c600ec529405b80aa00440a14057801a004402a800100ba015c031805b000a1b1480f8065143e240451a815f13ea041c2e28d2680cb01540f180110002019447f8a25145227cc0df85c5022a08447628d431cb5019602a81e301d601540b881e3037e06a4047405b80aa05c40f180110002016a031c05500ae05c40f1805d002200040bc805b9462288c482805b13f1017602e80550002107c3ed81e302e2235402a80eb00aa15bc0ff8011037e041c03080931b820d4c6d24061837e1a840d489fc80bb004402a800103c605c402e8a351452242c0df81a913f5016e0df81a880af003400880010a3200a200bc05500d208643f381ff1e823162008c00d0d0a01540f1801103aa07140068019248a005c006805502e200a40f180010d0a13ac034804b145a243c52c80f7037e214a025c0550575005e0068055003200148d54011801a005c01480110d0a01a427c8cce802f0034014801109a6132402a81e30d0a08640fe8017007b001422f401780b62914425809880230034342801710d6004402a81e300020064002841f248a07fc1d582f10095006602a8ea6802f004402b800d0d0a11d2008c00d0d0a017c008886b002e01a400e8c0e802f003402a805f0d0a00444358353037a0004034800f007a1f52008c01700ae003402a800103c61a1437988c100fa01cc03a8019017241d414281bf11be068c008822b001e376a02fd1b10019005e20f800d00aa0004342801710d6017415880691811017602a81e0802f003402a868500ae1bcc460807d00e60d6414380172312121c054405b843a07f4525405590420032029c98d0596270a028c063036e066411e8dbe809f0034014804d0d06064402f804f00a208f41c84051837e3692027c1bf17f50136111803f828a079201ec02d17f62f2411890671b4d00b61a98af70c3602fa015c16b037e15bc607802b1b72409c1a98af7217e186c063402b837e36e41a981b6803b0034000831f01b6003418f800107f5003e00681fd04320ac400287ca80170034000831f0612002c527800106120b4c6cd87110e3a003c49f8129041202fa007c00d0612366c38c87650e221c74169802909d618c424f8485124602fc10483030682255a005c91511ee244448c84bb122d0006006803d0052013c3418cf9094a007428b800b0002033457b800f018601042da4001801a00ac657802919f212940278683000600b4253803d0a2e002c04f8e3f023a00040ef91a9026900b60068029009e00ac20f803d0d0633e4253801d0a2e409403892108057003401e8029009e1a0c67c84a7094a007428b8001001600fc8b286cd01f6047408f88890056005c01690e9019202dc065907513ca034c007812d0b6a027430683290bd2111201fc00d19f200a428b804f23521a0c252801d000200fc1a7835315ee0cc4029805c807f003401e8cf90052145c00e8001001a))) (q (q (ReplayFast.packedGroup 6 0x16ac6e1820d00a5000e00680130012000c2418001061200a427580550016036c04140138012005c001864f03b60ccc00e802280170044084800d0016002400b8055000200a4184801109d6456c011876706b21b5c38d81bd005a052c0db823d0025002e0068009001e000c327848303b6082434280150612004401484eb006e127c3b3871b004642341998acb000a002a011d06900a206dc0cc8c00801700340078685002e00240148309002213ac0058023093e1f6c3b3813f0079000e006801700520024341804115ee000a011c00d00120c2401484eb0022003c342801700aa18c4005801515162e2456581bf04f200ac011804704860c946f14043801a00240ed8017000200540148683061201541a9834d20ce064489684830c9e40fc199802100860ac4018804f00c6015a021c00d0002005c0048309002200a427580550592010c00987190eca23aa021c00d001e1a140048309002207b40f48060807f005c0048309002201540008a5901020282010c00d0002003c3428017002202b43508a83129a01ac5ad401b801a002402a801700360d4c010805d000a0b2400e81f08043008401ac0310d42009a018c00d001e1a1400b8015002200044af8b7f00d62a5a013c00d001e1a1400b8015002200044b98aab00d62e5a010c00d00120d4c02a801700220014164810903e1006e0048017003a02fa007c00f0036107c013401b801e107c007803104c214e40068009006200a400785ef0b0a006c02a8001002e00541588309002213ac01080ed009a079c2d481af14e62d0c10e8d268063003400d801500120c24008802909d600c401a82d31abe06bc07b8b3c806b01540008017002a0ac4025801080630034246800e8037003400b801500520044275891d003625940f680f70189006e00a801700d2015400082b1001e17bc1308585181e08744b585390041003e0068017002a004401484eb001e001400d8027006223c448e81e9018900c6006801500120c24008802909d6357c2d482d303d2265a013c00d00aa000400b801500120ac40148309002213ac4a48a7f061a01a438c86af0061006e0068015002e0154007800500020024158802906120044275801b05de1c643578027129201a4018c14b037e02b2013c069001a01540008017002a0024007800505620044184801b05de1c640d786af001a01540008017002a002400282b1061200a42758027166e052c0df893a804f17b4013401b801a0dec0078005002a004400081e703d236dc4e081af1369003e006801700120c24008802909d60154007803b00d206cc023400f803601540ff8001002e00bc00782171b9500be02a81ff0002005c0338dd08037003402a800903fe000400b80290612004400c802f20da22c400d8dd102a61f2c02288e68037006c02a8001002e003c01f8243042a36fa017c0550002005c6e2800f1e49006e02a8001002e2ff40078c588033003400b80090612004401484eb00aa264c01d8d0b0c11005e0068001003249145b1800d002e00a40048019248a03f400a817d00220f3c18484eb2242042417484350e321a843b288eb0c6a00bc07b801b00b100be0068019248a3a3c228401b801a004400a80090612067410c8685172d005e006801902fa00249228015002203f41e785411d1e0c244eb8b9f2242005c3428b7e803300340008011005213ac02a802f0032001420f801b015a036c4e8803901f203140d7868524b22dea00dc01b003218ac00680310022042401780f90032107c0028009061201541a9809714ba1a84388808115b627845e08725006900c60068019083e001401780970d42000401d8009061200445b68ac5138600c45b9401b8032006c31181ee8037003402a8019000a107c0ff802f00520044000862d012e3fe4021835900b6033415a81410de641b4806801b1552012202dc00d06b200243e0841f00523fe402a800503fe004400080cf0c06119410d81410de641b4024cad9021200ec0248053055234dc63a84291a65012669885e11e35010e004834f056e421c8e74019805e000400a80090612004402187670e36006453f810901f2423454f8a5f0092025a00cc0430ece1c6c000801900b602b200cc01100861d9c38d9139002a000400c805b0092270202dd24f00210066006801100861d9c38d913905a600bc00a800100b604240c180191712277434280e100d206bc0ea83ab1965016e00880430ece1c6c00a8001070e2da2021c02f00b6010c02e800d0022016c1698015021246d40c182070d0a2e2202dc00d002a00440008a7f021246d410386851515010e02180498a760982021c00d005e000400a8011012e012402189c1021246d410380598d0a2732024c00d002a00440008ac3021246d402482068087003400891390e321abc3888725002a010c342805d021246d458e404380220004017804302122d8a021c00d00d200440f4801500120c2401484eb0002081c0a58b71037a00d2017c00d0002005401480090d060c2400884eb005e2cdc5918109008623ac8da92130a76120c596868500d21b7c7a08b3d04c226d45a48097008e2afc0c28559049a31f2021c011002a00245398001164604244b4402f801a00140008015002200a4275841f054a010c04b80590212031444b87190eca46d45a5802f165e1a1408b402f8022) (ReplayFast.packedGroup 3 0x760068015006a0b24002800320f640a4007802908161bcc02a80010022036c4e880071b9636ec6e3802f0b26007a00dc00d002a00d416480050d4200fa00ac0150d42006a00ac00d0052000c010800f08161bcc34280550002005400880db0062001c00287db083e274401c81ff1b96371c217802500d62c9a00dc00d001e00a4001840b09f21bcc34280550002005c00a8a59004e001c00287db083e02040ff8d7d1b96371c2ed8024802702b4005c6a1001a003c00080ad0d0a005c0088a83129a12d45ad400386f6005c004801b008600740068009000601743ed80050026076c00b800100460d64019802d0076)) (q (ReplayFast.packedGroup 2 0xa427580c4800f001c01a8005801a000c002841f0031001e0068009002e0154000815300060c24008802909d630ac00940038006002c00e4003801a007400a803505920014004800320f640a41a68353001e00a420586f30d0a004400d8037029a001c6e18dcb1b76371c0178da5032e0a7c2c9836104ad) (ReplayFast.packedGroup 0 0x4009800d006a001400880070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27871 : (runProg 6 (evenMask 217) (s27871,get4 s27871 0) p27871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h84 h91 h94 h96 h104 h109 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27871 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4275,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),Z5331,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1836,(R Z6737 u74 74),Z1836,Z1836⟩,⟨Z2850,(R Z7134 u74 74),Z2850,Z2850⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4570,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R Z5471 u91 91),Z1115,Z1115⟩,⟨Z2056,(R Z6827 u116 116),Z2056,Z2056⟩,⟨(R Z3095 u58 58),(R Z7276 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z431 65),Z4943,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z5690 u112 112),Z1358,Z1358⟩,⟨(R u12 Z2255 12),Z6905,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3527,Z7509,Z3527,Z3527⟩⟩,⟨⟨Z682,(R Z5201 u112 112),Z682,Z682⟩,⟨Z1724,(R Z5800 u112 112),Z1724,Z1724⟩,⟨Z2605,(R Z7041 u74 74),Z2605,Z2605⟩,⟨Z3784,(R Z7673 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4322 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z972 20),(R Z5375 u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u109 Z1899 109),(R Z6759 u104 104),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u64 Z2898 64),(R (R (R Z7165 u74 74) u104 104) u116 116),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z295,(R Z4662 u112 112),Z295,Z295⟩,⟨(R u7 Z1148 7),(R Z5497 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6849,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7308,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4969,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5710 u112 112),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6935,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3575,(R Z7541 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),Z5229,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,(R Z5841 u112 112),Z1754,Z1754⟩,⟨Z2652,(R (R Z7063 u74 74) u104 104),Z2652,Z2652⟩,⟨Z3840,(R Z7746 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4380,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z988 20),(R Z5401 u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1968,Z6789,Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z7203,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4704,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1210 96),(R Z5544 u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2213,Z6866,Z2213,Z2213⟩,⟨Z3384,Z7417,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z563 12),(R Z5014 u112 112),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1566,(R Z5742 u127 127),Z1566,Z1566⟩,⟨(R u126 Z2394 126),Z6958,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3649,(R Z7586 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z782 u32 32),Z5274,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1788,(R (R Z5859 u117 117) u127 127),Z1788,Z1788⟩,⟨Z2671,(R Z7085 u74 74),Z2671,Z2671⟩,⟨(R Z4064 u91 91),(R Z7768 u116 116),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4503,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z5430 u91 91) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2016 71),Z6808,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R Z7236 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4922 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),Z5657,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,(R Z6887 u74 74),Z2237,Z2237⟩,⟨Z3447,(R Z7479 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u109 Z635 109),(R Z5040 u112 112),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1663 1),(R (R Z5770 u112 112) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6995,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,(R Z7616 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z854 65),(R Z5302 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z6717,Z1820,Z1820⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7105 u74 74) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4199,(R (R Z7825 u104 104) u116 116),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4280,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5352,Z917,Z917⟩,⟨Z1848,(R (R Z6743 u74 74) u104 104),Z1848,Z1848⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7141 u74 74),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z247,(R Z4586 u127 127),Z247,Z247⟩,⟨(R Z1124 u94 94),(R Z5476 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6834 u104 104),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z3120 u128 128),Z7287,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4948 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1394,Z5695,Z1394,Z1394⟩,⟨Z2259,Z6918,Z2259,Z2259⟩,⟨Z3534,Z7515,Z3534,Z3534⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z5207 u127 127),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1735,Z5804,Z1735,Z1735⟩,⟨Z2611,(R Z7046 u74 74),Z2611,Z2611⟩,⟨Z3801,(R Z7695 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4332 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z976 20),Z5379,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1925,Z6764,Z1925,Z1925⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7170 u74 74) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4668 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,Z6853,Z2183,Z2183⟩,⟨Z3319,Z7332,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z551 12),Z4991,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5719,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u109 Z2330 109),Z6942,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3594,(R Z7550 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z736 71),(R Z5251 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,(R Z5845 u112 112),Z1758,Z1758⟩,⟨Z2658,(R Z7070 u74 74),Z2658,Z2658⟩,⟨Z3861,Z7751,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4404,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z994 20),(R Z5407 u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1973 u104 104),Z6794,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2957 121),Z7211,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4711 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1223 96),Z5553,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2219,(R Z6872 u116 116),Z2219,Z2219⟩,⟨Z3390,Z7436,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z570 12),Z5018,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u96 Z1582 96),(R Z5747 u117 117),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u109 Z2438 109),Z6963,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3671,Z7591,Z3671,Z3671⟩⟩,⟨⟨Z811,Z5280,Z811,Z811⟩,⟨Z1797,Z5866,Z1797,Z1797⟩,⟨(R u20 Z2676 20),(R Z7089 u74 74),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z4080,(R Z7794 u116 116),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4530,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1082,(R Z5449 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z6813 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z7244,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4928,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5662 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2241,(R Z6891 u74 74),Z2241,Z2241⟩,⟨Z3456,Z7490,Z3456,Z3456⟩⟩,⟨⟨Z646,(R Z5046 u127 127),Z646,Z646⟩,⟨(R u65 Z1689 65),Z5776,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z7003,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,(R (R Z7625 u104 104) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u20 Z875 20),(R Z5311 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1824,Z6722,Z1824,Z1824⟩,⟨(R u126 Z2812 126),(R Z7112 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4232,(R Z7838 u116 116),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4291,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z926 20),Z5361,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1866 u104 104),Z6749,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7148 u74 74),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z270,Z4604,Z270,Z270⟩,⟨Z1129,(R (R Z5488 u91 91) u112 112),Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z6838,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3207 126),(R Z7292 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4952 u91 91),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z5699,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2270,Z6925,Z2270,Z2270⟩,⟨Z3563,(R Z7520 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z705,(R (R Z5215 u91 91) u112 112),Z705,Z705⟩,⟨Z1743,(R Z5811 u117 117),Z1743,Z1743⟩,⟨Z2620,(R Z7050 u74 74),Z2620,Z2620⟩,⟨Z3809,Z7727,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4343 u91 91) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z980 20),Z5384,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6775,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7189,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4676,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5522,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2188 u74 74),Z6857,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3339,Z7398,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z555 12),Z4997,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1490,(R Z5732 u112 112),Z1490,Z1490⟩,⟨(R (R u109 Z2345 109) u125 125),Z6950,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3620,Z7563,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z745 71),(R Z5261 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,(R (R (R Z5849 u112 112) u117 117) u127 127),Z1762,Z1762⟩,⟨(R Z2662 u116 116),(R Z7075 u74 74),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3868,(R Z7757 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,Z4474,Z88,Z88⟩,⟨Z1049,Z5415,Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6800,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7219,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z334,Z4723,Z334,Z334⟩,⟨Z1235,(R (R Z5568 u112 112) u117 117),Z1235,Z1235⟩,⟨Z2223,Z6878,Z2223,Z2223⟩,⟨Z3430,(R Z7442 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z605,Z5023,Z605,Z605⟩,⟨(R u96 Z1640 96),(R Z5752 u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2463,Z6976,Z2463,Z2463⟩,⟨Z3679,(R Z7595 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u1 Z827 1),(R Z5292 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1808,(R Z5872 u127 127),Z1808,Z1808⟩,⟨(R u20 Z2682 20),(R (R Z7093 u74 74) u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z4087,(R Z7808 u104 104),Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4543,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5457 u91 91) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2041,Z6817,Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z7254,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,Z4934,Z387,Z387⟩,⟨Z1316,Z5670,Z1316,Z1316⟩,⟨Z2245,(R Z6895 u74 74),Z2245,Z2245⟩,⟨Z3501,Z7497,Z3501,Z3501⟩⟩,⟨⟨Z657,Z5054,Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5783 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2563,Z7026,Z2563,Z2563⟩,⟨Z3757,(R Z7630 u116 116),Z3757,Z3757⟩⟩,⟨⟨Z895,(R Z5316 u91 91),Z895,Z895⟩,⟨Z1828,(R Z6726 u104 104),Z1828,Z1828⟩,⟨(R u126 Z2818 126),(R Z7120 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4254 u91 91),(R Z7849 u116 116),(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4306,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z5367,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1871,Z6754,Z1871,Z1871⟩,⟨(R u64 Z2886 64),(R (R Z7158 u74 74) u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z289,(R Z4651 u112 112),Z289,Z289⟩,⟨(R u7 Z1139 7),(R (R Z5492 u91 91) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6844,Z2136,Z2136⟩,⟨(R u64 Z3221 64),Z7298,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4959 u91 91) u112 112),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u20 Z1409 20),(R (R Z5704 u117 117) u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6931,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3569,(R Z7529 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z714 7),(R Z5220 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,(R Z5816 u127 127),Z1750,Z1750⟩,⟨Z2634,(R Z7055 u74 74),Z2634,Z2634⟩,⟨Z3825,Z7737,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4356 u91 91) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z984 20),(R Z5397 u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6782,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z7198,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4691 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5531 u127 127),Z1182,Z1182⟩,⟨Z2198,Z6862,Z2198,Z2198⟩,⟨Z3376,Z7405,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z559 12),(R Z5005 u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5736 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6954 u104 104),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3642,(R Z7576 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z751 71),Z5268,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1767,Z5854,Z1767,Z1767⟩,⟨Z2667,(R (R Z7080 u74 74) u116 116),Z2667,Z2667⟩,⟨Z4058,(R Z7762 u104 104),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4490,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R Z5421 u91 91),Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z6804 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7224,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4730 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),Z5575,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,(R Z6883 u116 116),Z2232,Z2232⟩,⟨Z3441,(R Z7469 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z626,(R Z5036 u112 112),Z626,Z626⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5759,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u64 Z2474 64),Z6986,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3692,(R Z7603 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z847 65),(R Z5296 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1816,Z6410,Z1816,Z1816⟩,⟨(R u20 Z2686 20),(R Z7101 u74 74),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z4104,Z7820,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4562 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5466 u91 91) u112 112),Z1108,Z1108⟩,⟨Z2048,Z6822,Z2048,Z2048⟩,⟨Z3071,Z7262,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),Z4938,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5679 u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u12 Z2251 12),(R (R Z6899 u74 74) u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3512,Z7505,Z3512,Z3512⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5194,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5788 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7037 u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3778,Z7637,Z3778,Z3778⟩⟩,⟨⟨Z908,(R Z5321 u91 91),Z908,Z908⟩,⟨Z1832,(R Z6732 u74 74),Z1832,Z1832⟩,⟨Z2827,(R Z7129 u74 74),Z2827,Z2827⟩,Z4267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4276,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u84 84),(R Z5333 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1837,(R Z6738 u74 74),Z1837,Z1837⟩,⟨Z2857,(R (R Z7135 u74 74) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4575 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z5472 u91 91) u127 127),Z1118,Z1118⟩,⟨Z2083,Z6829,Z2083,Z2083⟩,⟨Z3107,Z7279,Z3107,Z3107⟩⟩,⟨⟨(R Z436 u74 74),(R Z4945 u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1363,(R Z5691 u112 112),Z1363,Z1363⟩,⟨Z2256,Z6906,Z2256,Z2256⟩,⟨Z3530,(R Z7510 u116 116),Z3530,Z3530⟩⟩,⟨⟨Z687,Z5203,Z687,Z687⟩,⟨Z1726,(R (R Z5801 u112 112) u127 127),Z1726,Z1726⟩,⟨(R Z2607 u116 116),(R Z7042 u74 74),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3787,Z7675,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4328 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),Z5376,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u109 Z1902 109),Z6760,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2908,(R Z7167 u74 74),Z2908,Z2908⟩⟩,⟨⟨Z296,(R Z4663 u112 112),Z296,Z296⟩,⟨(R u7 Z1149 7),(R (R Z5498 u91 91) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6850,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7314,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4970,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1447,Z5714,Z1447,Z1447⟩,⟨(R u109 Z2323 109),Z6937,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3579,Z7542,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z723 7),Z5232,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R (R Z5842 u112 112) u127 127),Z1755,Z1755⟩,⟨Z2655,(R Z7064 u74 74),Z2655,Z2655⟩,⟨Z3854,Z7747,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4388,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z989 20),(R (R Z5402 u112 112) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1969,Z6790,Z1969,Z1969⟩,⟨(R u121 Z2953 121),Z7204,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4706 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,Z5548,Z1212,Z1212⟩,⟨Z2214,(R Z6867 u116 116),Z2214,Z2214⟩,⟨Z3385,(R Z7418 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z564 12),Z5015,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1574 u32 32),Z5744,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2401,Z6960,Z2401,Z2401⟩,⟨Z3651,Z7588,Z3651,Z3651⟩⟩,⟨⟨(R u96 Z787 96),(R Z5276 u127 127),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1790,Z5860,Z1790,Z1790⟩,⟨Z2672,(R Z7086 u74 74),Z2672,Z2672⟩,⟨Z4068,Z7772,Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z141,(R Z4510 u127 127),Z141,Z141⟩,⟨Z1076,(R Z5443 u91 91),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6809,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z7240,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4923,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u91 91),Z5658,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2238,(R Z6888 u74 74),Z2238,Z2238⟩,⟨Z3449,(R (R Z7481 u104 104) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z5041 u112 112) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u1 Z1666 1),(R Z5771 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z6996 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,Z7622,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z856 65),(R Z5306 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z6718,Z1821,Z1821⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7107 u74 74),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4211,(R Z7828 u116 116),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4286 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z921 20),Z5353,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1853,(R Z6744 u74 74),Z1853,Z1853⟩,⟨(R Z2874 u117 117),(R Z7142 u74 74),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z267,(R Z4594 u112 112),Z267,Z267⟩,⟨(R Z1126 u94 94),(R Z5478 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),Z6835,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3121 u116 116),(R Z7288 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z459,Z4949,Z459,Z459⟩,⟨(R u20 Z1396 20),Z5696,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u12 Z2260 12),Z6919,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3545,Z7516,Z3545,Z3545⟩⟩,⟨⟨(R Z702 u94 94),(R Z5210 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1738,(R Z5806 u127 127),Z1738,Z1738⟩,⟨(R Z2612 u116 116),(R Z7047 u74 74),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3805,Z7708,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4334 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z977 20),Z5380,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1928,Z6767,Z1928,Z1928⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z7172 u74 74) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4670 u112 112) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),(R (R Z5507 u91 91) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2185 u74 74),(R Z6854 u116 116),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3321,Z7335,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z552 12),Z4992,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1484,Z5720,Z1484,Z1484⟩,⟨(R u109 Z2336 109),(R Z6944 u116 116),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3609,(R (R Z7559 u104 104) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z739 71),Z5253,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1759,(R (R Z5846 u112 112) u127 127),Z1759,Z1759⟩,⟨Z2659,(R Z7071 u74 74),Z2659,Z2659⟩,⟨Z3862,(R Z7752 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4408 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5409,Z1023,Z1023⟩,⟨(R Z1974 u104 104),Z6795,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2961 121),(R Z7213 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4715 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,Z5556,Z1224,Z1224⟩,⟨Z2220,(R Z6874 u104 104),Z2220,Z2220⟩,⟨Z3415,Z7437,Z3415,Z3415⟩⟩,⟨⟨(R u12 Z572 12),Z5019,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5749 u117 117) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u109 Z2440 109),Z6965,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3674,(R Z7592 u104 104),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z814 1),(R Z5281 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R Z5868 u127 127),Z1799,Z1799⟩,⟨Z2678,(R (R Z7090 u74 74) u104 104),Z2678,Z2678⟩,⟨Z4082,(R Z7798 u104 104),Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z180,Z4531,Z180,Z180⟩,⟨Z1088,(R Z5452 u91 91),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6814,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R Z7246 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4930 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1312 u58 58),Z5663,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2242,(R Z6892 u74 74),Z2242,Z2242⟩,⟨Z3458,Z7491,Z3458,Z3458⟩⟩,⟨⟨Z652,Z5048,Z652,Z652⟩,⟨(R u65 Z1692 65),Z5777,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z7007 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3752,Z7627,Z3752,Z3752⟩⟩,⟨⟨(R u20 Z877 20),(R Z5312 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1825,Z6723,Z1825,Z1825⟩,⟨(R u126 Z2813 126),(R (R Z7113 u74 74) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4239 u117 117),(R (R Z7844 u104 104) u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4294,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R Z5362 u127 127),Z943,Z943⟩,⟨(R (R Z1867 u104 104) u116 116),Z6750,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2878,(R (R Z7153 u74 74) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z271,Z4616,Z271,Z271⟩,⟨(R u7 Z1132 7),(R (R Z5489 u91 91) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6840,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7293,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4955 u91 91),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u20 Z1403 20),Z5700,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2271,Z6926,Z2271,Z2271⟩,⟨Z3564,Z7521,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),(R Z5216 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R (R Z5813 u117 117) u127 127),Z1744,Z1744⟩,⟨Z2623,(R (R Z7051 u74 74) u116 116),Z2623,Z2623⟩,⟨Z3818,(R Z7728 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4344 u91 91) u112 112),Z35,Z35⟩,⟨(R u20 Z981 20),Z5385,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z1946 u46 46),(R Z6777 u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2941 57),Z7192,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4679 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5525 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z6858 u104 104),Z2189,Z2189⟩,⟨Z3372,Z7399,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z556 12),Z4999,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5733 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6951,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3632,(R Z7564 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z746 71),Z5262,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,(R Z5850 u112 112),Z1763,Z1763⟩,⟨(R Z2663 u116 116),(R Z7076 u74 74),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3875,(R Z7759 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4478,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R Z5416 u127 127),Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R Z6801 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7220,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4726 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R Z5569 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R Z6879 u116 116),Z2224,Z2224⟩,⟨Z3433,(R Z7448 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z620,Z5024,Z620,Z620⟩,⟨(R u96 Z1649 96),(R Z5754 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2464 64),Z6978,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3689,Z7596,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z840 65),(R Z5293 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z6002,Z1813,Z1813⟩,⟨Z2683,(R Z7095 u74 74),Z2683,Z2683⟩,⟨(R Z4095 u112 112),(R (R Z7810 u104 104) u116 116),(R Z4095 u112 112),(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4548,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5461 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2042,Z6818,Z2042,Z2042⟩,⟨(R u121 Z3047 121),(R Z7255 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4935,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),(R Z5671 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u12 Z2246 12),(R (R Z6896 u74 74) u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3503,Z7498,Z3503,Z3503⟩⟩,⟨⟨Z663,(R Z5055 u127 127),Z663,Z663⟩,⟨(R u65 Z1700 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R Z7028 u104 104),Z2576,Z2576⟩,⟨Z3763,(R Z7632 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z897,(R Z5317 u91 91),Z897,Z897⟩,⟨Z1829,Z6727,Z1829,Z1829⟩,⟨(R Z2821 u117 117),(R Z7124 u74 74),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4256 u91 91),(R Z7851 u116 116),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4308,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z5371,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1893 u45 45),Z6755,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u64 Z2887 64),(R Z7159 u74 74),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z290,(R Z4654 u112 112),Z290,Z290⟩,⟨(R u7 Z1141 7),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z6845,Z2151,Z2151⟩,⟨Z3231,Z7300,Z3231,Z3231⟩⟩,⟨⟨(R Z541 u76 76),(R Z4961 u91 91),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u12 Z1410 12),Z5705,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6932,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3570,Z7531,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5221 u91 91) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,(R Z5838 u112 112),Z1751,Z1751⟩,⟨Z2635,(R Z7056 u74 74),Z2635,Z2635⟩,⟨Z3830,Z7738,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4366 u91 91) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z985 20),(R Z5398 u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1955,Z6783,Z1955,Z1955⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7199,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4696 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1183 20),Z5533,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2204,Z6863,Z2204,Z2204⟩,⟨Z3378,(R Z7409 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z560 12),Z5009,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R Z1499 u125 125),(R (R Z5737 u112 112) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6955,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3644,Z7578,Z3644,Z3644⟩⟩,⟨⟨Z754,(R Z5270 u112 112),Z754,Z754⟩,⟨Z1773,Z5855,Z1773,Z1773⟩,⟨Z2668,(R Z7082 u74 74),Z2668,Z2668⟩,⟨Z4059,(R Z7764 u116 116),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4494,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5424 u91 91) u112 112),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),Z6805,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R Z7225 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),(R Z4731 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R Z5576 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,(R Z6884 u74 74),Z2233,Z2233⟩,⟨Z3443,(R Z7472 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u109 Z629 109),(R Z5037 u112 112),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5760 u127 127),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2507,Z6988,Z2507,Z2507⟩,⟨Z3696,Z7608,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5297 u112 112) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z6713 u74 74),Z1817,Z1817⟩,⟨Z2687,(R (R Z7102 u74 74) u104 104),Z2687,Z2687⟩,⟨Z4111,Z7822,Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4563 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R Z5467 u91 91),Z1109,Z1109⟩,⟨Z2052,Z6823,Z2052,Z2052⟩,⟨(R u64 Z3077 64),(R Z7270 u116 116),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4940,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,(R Z5687 u112 112),Z1346,Z1346⟩,⟨(R u12 Z2252 12),(R Z6900 u74 74),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3515,Z7506,Z3515,Z3515⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5196,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,(R Z5796 u112 112),Z1712,Z1712⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7038 u74 74),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3780,(R Z7638 u104 104),Z3780,Z3780⟩⟩,⟨⟨Z910,(R Z5324 u91 91),Z910,Z910⟩,⟨Z1833,(R Z6733 u74 74),Z1833,Z1833⟩,⟨Z2830,(R Z7130 u74 74),Z2830,Z2830⟩,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4278,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,Z5337,Z915,Z915⟩,⟨Z1838,(R Z6739 u74 74),Z1838,Z1838⟩,⟨Z2858,(R Z7136 u74 74),Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4579,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z5474 u91 91) u112 112),Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z6832,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7284 u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),Z4946,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1364,(R (R Z5692 u112 112) u127 127),Z1364,Z1364⟩,⟨(R u12 Z2257 12),Z6913,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3531,Z7512,Z3531,Z3531⟩⟩,⟨⟨Z693,Z5205,Z693,Z693⟩,⟨Z1729,Z5802,Z1729,Z1729⟩,⟨(R Z2608 u116 116),(R Z7043 u74 74),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3789,(R Z7676 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4330 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z974 20),Z5377,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1920 u117 117),Z6761,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z7168 u74 74) u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z297,(R Z4666 u112 112),Z297,Z297⟩,⟨(R u71 Z1158 71),(R Z5500 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,(R Z6851 u104 104),Z2164,Z2164⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7322,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4972 u112 112),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1461,(R Z5716 u127 127),Z1461,Z1461⟩,⟨(R u109 Z2325 109),Z6939,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3589,(R Z7544 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),Z5247,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R (R Z5843 u112 112) u117 117),Z1756,Z1756⟩,⟨Z2656,(R Z7068 u74 74),Z2656,Z2656⟩,⟨Z3858,(R Z7749 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4396 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z990 20),Z5405,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1971 u104 104),(R Z6791 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2955 121),Z7205,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4707 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1217 96),(R Z5550 u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2216,Z6868,Z2216,Z2216⟩,⟨Z3386,(R Z7421 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z566 12),Z5016,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1578 u32 32),Z5745,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2407,Z6961,Z2407,Z2407⟩,⟨Z3663,Z7589,Z3663,Z3663⟩⟩,⟨⟨(R u96 Z798 96),(R Z5278 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1791,(R Z5861 u127 127),Z1791,Z1791⟩,⟨(R u20 Z2673 20),(R Z7087 u74 74),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z4075,(R Z7782 u104 104),Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4514,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1077,(R Z5444 u91 91),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6811,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z7241,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4925,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z5660,Z1288,Z1288⟩,⟨Z2239,(R Z6889 u74 74),Z2239,Z2239⟩,⟨Z3454,Z7483,Z3454,Z3454⟩⟩,⟨⟨(R u109 Z641 109),Z5044,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1672 1),(R Z5772 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z6999 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,(R Z7623 u104 104),Z3713,Z3713⟩⟩,⟨⟨Z859,(R (R Z5309 u117 117) u127 127),Z859,Z859⟩,⟨Z1822,Z6719,Z1822,Z1822⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7108 u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4227 u112 112),(R Z7830 u116 116),(R Z4227 u112 112),(R Z4227 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4287 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z922 20),(R Z5356 u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1859,(R Z6745 u74 74),Z1859,Z1859⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7146 u74 74),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z268,Z4598,Z268,Z268⟩,⟨(R Z1127 u94 94),(R Z5479 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),Z6836,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7289,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z465,Z4950,Z465,Z465⟩,⟨(R u12 Z1397 12),(R Z5697 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2261 12),Z6920,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3547,(R Z7517 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5212 u91 91),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1740,Z5808,Z1740,Z1740⟩,⟨Z2613,(R (R Z7048 u74 74) u104 104),Z2613,Z2613⟩,⟨Z3806,(R Z7723 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4335 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z978 20),(R Z5381 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1931,Z6768,Z1931,Z1931⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7173,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4671 u112 112) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z5508 u91 91) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u74 74),Z6855,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3326,Z7337,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z553 12),(R Z4995 u112 112),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1485,Z5722,Z1485,Z1485⟩,⟨(R (R u109 Z2342 109) u125 125),Z6946,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3611,Z7561,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z740 71),Z5256,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1760,(R (R Z5847 u112 112) u117 117),Z1760,Z1760⟩,⟨(R Z2660 u116 116),(R Z7072 u74 74),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3864,Z7753,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4411,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R Z5411 u127 127),Z1032,Z1032⟩,⟨(R Z1976 u104 104),Z6796,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2962 121),Z7216,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4716 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1228 96),(R Z5566 u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,(R Z6875 u104 104),Z2221,Z2221⟩,⟨Z3425,(R Z7439 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z599,(R Z5020 u127 127),Z599,Z599⟩,⟨(R u96 Z1637 96),Z5750,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6969 u116 116),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3675,Z7593,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z817 1),Z5282,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1802,(R (R Z5870 u117 117) u127 127),Z1802,Z1802⟩,⟨(R u20 Z2679 20),(R Z7091 u74 74),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z4083,Z7799,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4534,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5453 u91 91) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2035,Z6815,Z2035,Z2035⟩,⟨(R u57 Z3033 57),(R Z7252 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4931,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5665 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2243,(R Z6893 u74 74),Z2243,Z2243⟩,⟨Z3471,Z7492,Z3471,Z3471⟩⟩,⟨⟨Z653,(R Z5050 u127 127),Z653,Z653⟩,⟨(R u65 Z1694 65),(R Z5778 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),Z7024,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3754,(R Z7628 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u20 Z879 20),(R Z5313 u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1826,Z6724,Z1826,Z1826⟩,⟨(R u126 Z2815 126),(R Z7114 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4243,(R Z7845 u104 104),Z4243,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4299 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z5364,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6751,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2884,(R Z7154 u74 74),Z2884,Z2884⟩⟩,⟨⟨Z284,(R Z4618 u127 127),Z284,Z284⟩,⟨(R u7 Z1135 7),(R (R (R Z5490 u91 91) u112 112) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6841,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u64 Z3219 64),Z7294,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4956 u91 91),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u12 Z1404 12),(R Z5701 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2276,(R Z6927 u104 104),Z2276,Z2276⟩,⟨Z3566,Z7522,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),(R Z5217 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z5814,Z1746,Z1746⟩,⟨Z2629,(R Z7052 u74 74),Z2629,Z2629⟩,⟨Z3823,Z7729,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4350 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z982 20),Z5387,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6779,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7193,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4683,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5527,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z6859,Z2194,Z2194⟩,⟨Z3373,Z7400,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z557 12),Z5000,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5734 u112 112) u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6952,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3633,(R Z7566 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z748 71),Z5265,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1764,(R (R Z5851 u112 112) u127 127),Z1764,Z1764⟩,⟨(R Z2664 u116 116),(R (R Z7077 u74 74) u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3881,(R Z7760 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4485 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R Z5417 u127 127),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6802,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7222 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4727 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R Z5570 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6880,Z2225,Z2225⟩,⟨Z3437,(R Z7451 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z621 u45 45),Z5026,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5756,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u64 Z2471 64),(R Z6980 u116 116),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3690,Z7601,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5294 u112 112) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z6030 u74 74),Z1814,Z1814⟩,⟨(R u20 Z2684 20),(R Z7096 u74 74),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z4100,(R Z7813 u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4551 u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1103,(R Z5462 u91 91),Z1103,Z1103⟩,⟨Z2044,Z6820,Z2044,Z2044⟩,⟨(R u121 Z3058 121),Z7256,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4936 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5673 u112 112),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u12 Z2249 12),(R Z6897 u74 74),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3505,(R Z7499 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z674 u46 46),(R Z5056 u127 127),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1701 65),Z5786,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7029 u104 104) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3775,Z7635,Z3775,Z3775⟩⟩,⟨⟨Z899,(R Z5318 u91 91),Z899,Z899⟩,⟨Z1830,(R Z6729 u116 116),Z1830,Z1830⟩,⟨Z2825,(R (R Z7126 u74 74) u116 116),Z2825,Z2825⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4310 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R Z5372 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1894,Z6757,Z1894,Z1894⟩,⟨Z2888,(R Z7160 u74 74),Z2888,Z2888⟩⟩,⟨⟨Z291,(R Z4655 u112 112),Z291,Z291⟩,⟨(R u7 Z1143 7),(R Z5494 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6846 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7302 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4963 u91 91),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5706 u127 127),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R Z2292 u76 76),Z6933,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3572,Z7535,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),Z5225,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,(R (R Z5839 u112 112) u117 117),Z1752,Z1752⟩,⟨Z2639,(R Z7059 u74 74),Z2639,Z2639⟩,⟨Z3833,Z7742,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4367 u91 91) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z986 20),(R (R Z5399 u112 112) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1956,Z6786,Z1956,Z1956⟩,⟨(R u121 Z2949 121),(R Z7200 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4698,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1195 20),(R Z5535 u112 112),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2207,(R Z6864 u104 104),Z2207,Z2207⟩,⟨Z3380,Z7412,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z561 12),(R Z5011 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1553,Z5740,Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6956,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3645,(R Z7583 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z758,Z5271,Z758,Z758⟩,⟨Z1779,(R Z5856 u127 127),Z1779,Z1779⟩,⟨Z2669,(R Z7083 u74 74),Z2669,Z2669⟩,⟨Z4060,(R Z7766 u116 116),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4496,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5425 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1995 7),Z6806,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z7227,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4732 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R Z5586 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z6885 u74 74),Z2235,Z2235⟩,⟨Z3445,Z7475,Z3445,Z3445⟩⟩,⟨⟨Z631,(R (R Z5038 u112 112) u117 117),Z631,Z631⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5768 u112 112),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6990 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,Z7612,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z851 65),Z5300,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z6715,Z1818,Z1818⟩,⟨Z2735,(R Z7103 u74 74),Z2735,Z2735⟩,⟨(R Z4119 u127 127),(R Z7823 u104 104),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4564 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z5468 u91 91),Z1112,Z1112⟩,⟨Z2053,(R Z6824 u104 104),Z2053,Z2053⟩,⟨(R u64 Z3088 64),(R Z7273 u104 104),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4941,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,(R Z5688 u112 112),Z1347,Z1347⟩,⟨Z2253,Z6903,Z2253,Z2253⟩,⟨Z3519,(R Z7507 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5198,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1717,(R Z5797 u112 112),Z1717,Z1717⟩,⟨Z2593,(R Z7039 u74 74),Z2593,Z2593⟩,⟨Z3782,Z7639,Z3782,Z3782⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5326 u91 91) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1834,(R Z6734 u74 74),Z1834,Z1834⟩,⟨Z2836,(R (R Z7132 u74 74) u104 104),Z2836,Z2836⟩,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4279,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u84 84),(R Z5339 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1846,(R Z6741 u74 74),Z1846,Z1846⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7139 u74 74),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4584,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5475 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),Z6833,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7285 u104 104) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),Z4947,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1365,Z5693,Z1365,Z1365⟩,⟨(R u12 Z2258 12),(R Z6915 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3533,Z7514,Z3533,Z3533⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5206,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1734,(R Z5803 u117 117),Z1734,Z1734⟩,⟨(R Z2610 u116 116),(R Z7044 u74 74),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3799,(R Z7683 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4331 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z975 20),(R Z5378 u117 117),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1924,(R Z6762 u116 116),Z1924,Z1924⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7169 u74 74),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z298,(R Z4667 u112 112),Z298,Z298⟩,⟨(R u71 Z1161 71),(R (R Z5502 u91 91) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,Z6852,Z2173,Z2173⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7326,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4976,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5718 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u109 Z2326 109),(R Z6941 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3593,Z7548,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z733 71),Z5248,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,(R Z5844 u112 112),Z1757,Z1757⟩,⟨Z2657,(R Z7069 u74 74),Z2657,Z2657⟩,⟨Z3859,Z7750,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4399,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z992 20),Z5406,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1972 u104 104),Z6793,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2956 121),Z7206,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4708 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1222 96),(R Z5552 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2217,(R Z6869 u104 104),Z2217,Z2217⟩,⟨Z3388,Z7428,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z569 12),(R Z5017 u117 117),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u96 Z1581 96),(R Z5746 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2423 u45 45),Z6962,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3670,Z7590,Z3670,Z3670⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5279,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1792,(R Z5862 u127 127),Z1792,Z1792⟩,⟨(R u20 Z2675 20),(R Z7088 u74 74),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z4079,(R Z7792 u116 116),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4520,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1079,(R (R Z5447 u91 91) u112 112),Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6812,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),(R Z7243 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4927,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5661,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2240,(R Z6890 u74 74),Z2240,Z2240⟩,⟨Z3455,(R Z7484 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u109 Z644 109),Z5045,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1675 1),(R (R Z5773 u112 112) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),Z7000,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,(R Z7624 u104 104),Z3715,Z3715⟩⟩,⟨⟨Z864,Z5310,Z864,Z864⟩,⟨Z1823,Z6720,Z1823,Z1823⟩,⟨(R u126 Z2809 126),(R Z7110 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4231,(R Z7834 u104 104),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4288 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z924 20),Z5358,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6746 u74 74) u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2876 u127 127),(R (R Z7147 u74 74) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z269,Z4602,Z269,Z269⟩,⟨(R Z1128 u94 94),(R (R Z5480 u91 91) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6837 u116 116),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u126 Z3204 126),(R Z7290 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,(R Z4951 u127 127),Z493,Z493⟩,⟨Z1398,(R Z5698 u117 117),Z1398,Z1398⟩,⟨(R u12 Z2262 12),Z6923,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3551,Z7518,Z3551,Z3551⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z5213 u91 91),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1741,(R Z5810 u127 127),Z1741,Z1741⟩,⟨Z2619,(R Z7049 u74 74),Z2619,Z2619⟩,⟨Z3808,(R (R Z7725 u104 104) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4342 u91 91) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z979 20),(R Z5383 u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1937,Z6772,Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z7179,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4672 u112 112) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5521,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2187 u74 74),Z6856,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3337,(R Z7393 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z554 12),Z4996,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1487,(R Z5724 u127 127),Z1487,Z1487⟩,⟨(R (R u109 Z2344 109) u125 125),Z6947,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3613,(R Z7562 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R Z5257 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1761,(R (R Z5848 u112 112) u117 117),Z1761,Z1761⟩,⟨(R Z2661 u116 116),(R Z7073 u74 74),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3866,(R Z7754 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4470,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1044,(R (R Z5414 u117 117) u127 127),Z1044,Z1044⟩,⟨Z1977,Z6799,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7217,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4720 u117 117) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1231 u84 84),(R Z5567 u112 112),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2222,(R (R Z6876 u104 104) u116 116),Z2222,Z2222⟩,⟨Z3427,Z7440,Z3427,Z3427⟩⟩,⟨⟨Z602,(R Z5022 u112 112),Z602,Z602⟩,⟨(R u96 Z1638 96),(R Z5751 u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2462 64),Z6975,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3677,Z7594,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z823 1),(R Z5284 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,(R (R Z5871 u117 117) u127 127),Z1805,Z1805⟩,⟨(R u20 Z2681 20),(R Z7092 u74 74),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z4084,(R Z7801 u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4539 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5454 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2036,(R Z6816 u116 116),Z2036,Z2036⟩,⟨(R u57 Z3034 57),Z7253,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4932,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5669,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2244,(R Z6894 u74 74),Z2244,Z2244⟩,⟨Z3472,(R Z7496 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z654,(R (R Z5053 u117 117) u127 127),Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z5782 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z7025 u116 116),Z2560,Z2560⟩,⟨Z3756,Z7629,Z3756,Z3756⟩⟩,⟨⟨Z882,(R Z5315 u91 91),Z882,Z882⟩,⟨Z1827,Z6725,Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R Z7118 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4251 u127 127),(R (R Z7846 u104 104) u116 116),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4303,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5366 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6753,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2885,(R (R Z7156 u74 74) u116 116),Z2885,Z2885⟩⟩,⟨⟨Z288,(R Z4650 u112 112),Z288,Z288⟩,⟨(R u7 Z1137 7),(R (R Z5491 u91 91) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6843 u104 104),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u64 Z3220 64),Z7295,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z519,(R Z4957 u91 91),Z519,Z519⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5702 u117 117),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2282,Z6928,Z2282,Z2282⟩,⟨Z3568,Z7528,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),(R Z5219 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1749,(R Z5815 u127 127),Z1749,Z1749⟩,⟨Z2632,(R Z7054 u74 74),Z2632,Z2632⟩,⟨Z3824,(R Z7732 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4352 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z983 20),(R Z5389 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6780,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z7197 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4688,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5530,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z6861 u116 116),Z2196,Z2196⟩,⟨Z3375,Z7401,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z558 12),(R Z5001 u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5735 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6953,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3635,Z7568,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z749 71),(R Z5267 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R Z5852 u112 112) u127 127),Z1765,Z1765⟩,⟨Z2665,(R Z7078 u74 74),Z2665,Z2665⟩,⟨(R Z3915 u91 91),(R (R Z7761 u104 104) u116 116),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4486 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R Z5419 u91 91),Z1060,Z1060⟩,⟨(R u7 Z1987 7),Z6803,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7223,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4729 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R Z5571 u112 112) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,(R Z6881 u116 116),Z2226,Z2226⟩,⟨Z3439,(R Z7466 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R Z625 u45 45),(R Z5028 u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5758,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2472,Z6985,Z2472,Z2472⟩,⟨Z3691,Z7602,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z845 65),(R Z5295 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z6362,Z1815,Z1815⟩,⟨(R u20 Z2685 20),(R Z7097 u74 74),(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z4102,(R Z7818 u104 104),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4554,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1106,(R (R Z5463 u91 91) u127 127),Z1106,Z1106⟩,⟨Z2047,Z6821,Z2047,Z2047⟩,⟨(R (R Z3069 u91 91) u127 127),Z7261,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4937 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5678,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2250,(R Z6898 u74 74),Z2250,Z2250⟩,⟨Z3509,Z7504,Z3509,Z3509⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5193 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5787 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7032 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3776,Z7636,Z3776,Z3776⟩⟩,⟨⟨Z907,(R (R Z5320 u91 91) u112 112),Z907,Z907⟩,⟨Z1831,(R Z6731 u74 74),Z1831,Z1831⟩,⟨Z2826,(R Z7128 u74 74),Z2826,Z2826⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4316 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),Z5373,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1897 u45 45),Z6758,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2897,(R (R Z7163 u74 74) u104 104),Z2897,Z2897⟩⟩,⟨⟨Z294,(R (R Z4659 u112 112) u117 117),Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z5496 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6847,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7303,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4965 u91 91) u127 127),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u96 Z1433 96),(R Z5707 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6934,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3574,(R Z7537 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z720 7),(R Z5228 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R Z5840 u112 112),Z1753,Z1753⟩,⟨Z2651,(R Z7061 u74 74),Z2651,Z2651⟩,⟨Z3837,(R Z7743 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4376,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z987 20),(R Z5400 u112 112),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1957,(R Z6788 u104 104),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z7202,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4702,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1206 u32 32),Z5539,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2212,Z6865,Z2212,Z2212⟩,⟨Z3382,Z7413,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z562 12),Z5012,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1564,Z5741,Z1564,Z1564⟩,⟨(R u126 Z2393 126),(R Z6957 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3647,Z7584,Z3647,Z3647⟩⟩,⟨⟨(R u12 Z771 12),Z5272,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1787,(R Z5858 u117 117),Z1787,Z1787⟩,⟨(R u20 Z2670 20),(R Z7084 u74 74),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨(R Z4063 u91 91),Z7767,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4502,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5428 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1996 7),Z6807,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z7234,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4921,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5656 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,(R Z6886 u74 74),Z2236,Z2236⟩,⟨Z3446,(R Z7477 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u109 Z632 109),(R Z5039 u112 112),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1659,(R Z5769 u112 112),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6993,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,Z7614,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z853 65),Z5301,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,Z6716,Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7104 u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4191,(R Z7824 u104 104),Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4566,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5470 u91 91),Z1114,Z1114⟩,⟨Z2055,Z6825,Z2055,Z2055⟩,⟨(R u64 Z3089 64),Z7275,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4942,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,(R (R Z5689 u112 112) u117 117),Z1349,Z1349⟩,⟨Z2254,Z6904,Z2254,Z2254⟩,⟨Z3524,Z7508,Z3524,Z3524⟩⟩,⟨⟨Z680,Z5199,Z680,Z680⟩,⟨Z1723,(R Z5799 u112 112),Z1723,Z1723⟩,⟨Z2596,(R Z7040 u74 74),Z2596,Z2596⟩,⟨Z3783,(R Z7641 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R Z912 u84 84),Z5328,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1835,(R Z6735 u74 74),Z1835,Z1835⟩,⟨Z2848,(R Z7133 u74 74),Z2848,Z2848⟩,Z4274⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27871 ok27871)
