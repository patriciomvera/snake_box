import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s15096 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 999917875538673700) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 106115221553312) (lf 130857655943338) (lf 123158724870216)) (node (lf 116558232961156) (lf 129207314800843) (lf 1040507) (lf 8043735284817523802176)) (node (lf 1008911880453062800) (lf 1117015867454554312) (lf 3490125) (lf 139652607492186)) (node (lf 11879702695) (lf 15772475619) (lf 8412670146501176623132) (lf 12349423658))) (node (node (node (lf 42334217805837) (lf 936856486981271620) (lf 42334217805837) (lf 42334217805837)) (lf 55530505183301) (lf 140203773452495) (lf 1736788)) (node (lf 120409073885339) (lf 13758931085) (lf 140204243271870) (lf 9371927884122838220872)) (node (lf 827429) (lf 122610245066907) (lf 3490145) (lf 139653412798566)) (node (lf 105564995960976) (lf 127558718603428) (lf 9150422824656682041388) (lf 14497120324))) (node (node (lf 1695903) (lf 7822338331541218279556) (lf 679987) (lf 128658162139236)) (node (lf 10805813389) (lf 1008921229322191048) (lf 3408153) (lf 9150593979034708475980)) (node (lf 7046832165) (lf 6510338139) (lf 3408249) (lf 96766955749396)) (node (lf 34638576050203) (lf 128108608413863) (lf 9371900847131911159852) (lf 130857453863016))) (node (node (lf 14161191059) (lf 119310502125765) (lf 17114800375) (lf 9150503897146556252218)) (node (lf 12819095703) (lf 186922681647124) (lf 3473717) (lf 136353669906516)) (node (lf 26941055131685) (lf 193520556818464) (lf 3408255) (lf 90170691190816)) (node (lf 140200686117023) (lf 128108608659657) (lf 116560715481146) (lf 999917874464931860)))) (node (node (node (node (lf 1335443) (lf 1071957877524906022) (lf 1335443) (lf 1335443)) (lf 13356277955) (lf 7315742765) (lf 136352864600136)) (node (lf 10604437650) (lf 44535388921925) (lf 1007725) (lf 8412697187890150195264)) (node (lf 11208532131) (lf 136354476007624) (lf 3424597) (lf 126458870415456)) (node (lf 12819226795) (lf 1876069) (lf 9371927859933582409756) (lf 12752191550))) (node (node (node (lf 95118293082253) (lf 1071965575314260038) (lf 95118293082253) (lf 95118293082253)) (lf 97926681079912863791333380) (lf 1076488969238724782) (lf 125358956118106)) (node (lf 981886983952629915) (lf 14027448523) (lf 3162371) (lf 136352864600136)) (node (lf 94569074278532) (lf 1843419) (lf 3457381) (lf 84671790792716)) (node (lf 12550824099) (lf 61029942616135) (lf 109962706092076) (lf 14497136710))) (node (node (lf 3288473613) (lf 8412670172896167501956) (lf 2023603) (lf 128658296356966)) (node (lf 2080595991) (lf 1008921229187940496) (lf 3244315) (lf 128656551526476)) (node (lf 129204361732267) (lf 8523620447) (lf 3539321) (lf 122055723565076)) (node (lf 105015911276699) (lf 8781695141208057757862) (lf 8634085127377715462188) (lf 909828289194442764))) (node (node (lf 12013756563) (lf 128107668971721) (lf 206716307161192) (lf 8634058113476532584506)) (node (lf 4362346525) (lf 119311307530437) (lf 3391803) (lf 8634085152666482901082)) (node (lf 95119232770189) (lf 123710025113761) (lf 8633850931400998748188) (lf 127554087092256)) (node (lf 1144019321196232862) (lf 128108541542600) (lf 128655343566906) (lf 999900282413105174)))) (node (node (node (node (lf 1409392645) (lf 882806693443436586) (lf 1409392645) (lf 1409392645)) (lf 13624729795) (lf 1957999) (lf 125358016593996)) (node (lf 2214780949) (lf 59928820162629) (lf 14093884496544902529118) (lf 125357211287616)) (node (lf 11476983971) (lf 50033349713947) (lf 3359067) (lf 136354475212896)) (node (lf 16040583343) (lf 13134568226422340206660) (lf 9150638988642703196188) (lf 13960151120))) (node (node (node (lf 918820095555379332) (lf 1071978769453793374) (lf 918820095555379332) (lf 918820095555379332)) (lf 125907840344261) (lf 974947) (lf 136354072559706)) (node (lf 15944730714125) (lf 13893198023) (lf 3514795) (lf 116561923440716)) (node (lf 11678310562) (lf 1843413) (lf 3457387) (lf 111060070252556)) (node (lf 20669939732) (lf 131407277777123) (lf 8633995055385167888428) (lf 127556905664586))) (node (node (lf 10805715085) (lf 126457663258823) (lf 135255098540210) (lf 1917034)) (node (lf 6375858207) (lf 745555) (lf 3326241) (lf 8412697198885266473044)) (node (lf 129204361715875) (lf 140202699612367) (lf 3391869) (lf 12349259798)) (node (lf 104466155389082) (lf 1908841) (lf 125355869110316) (lf 972859992816402452))) (node (node (lf 5704425491) (lf 1044953874766045382) (lf 136905775456473) (lf 7822320312737077985344)) (node (lf 106113677910173) (lf 14564368533) (lf 3522881) (lf 125358956118106)) (node (lf 96768634470540) (lf 1013431976446263456) (lf 1277980) (lf 14496858148)) (node (lf 175926222913568) (lf 61030076801099) (lf 112163071557696) (lf 891813892027105312)))) (node (node (node (node (lf 13221601413) (lf 936849889374634032) (lf 13221601413) (lf 13221601413)) (lf 15235375299) (lf 131407411994831) (lf 136353133035596)) (node (lf 10404224882845128286226) (lf 14027432139) (lf 140204310388927) (lf 8634031099575349706824)) (node (lf 15235113123) (lf 12765696388194831515674) (lf 3318163) (lf 9371999957110039068772)) (node (lf 106114751783085) (lf 128108474425509) (lf 123156845821996) (lf 15973417070))) (node (node (node (lf 1302673) (lf 8781695128555888640080) (lf 1302673) (lf 1302673)) (lf 125908377247941) (lf 1007699) (lf 128657893703776)) (node (lf 10805813403) (lf 16040714439) (lf 3293453) (lf 119860458373196)) (node (lf 126455515504802) (lf 1745053) (lf 3359091) (lf 84672327663636)) (node (lf 16644571321) (lf 131407277777095) (lf 8043735273822407524396) (lf 14899937374))) (node (node (lf 14027202705) (lf 57729259987013) (lf 991351) (lf 7822284280641524072506)) (node (lf 14966595743) (lf 14698569875) (lf 3309873) (lf 125358553464916)) (node (lf 1053937981860438178) (lf 1144037465621381278) (lf 3506557) (lf 12349292570)) (node (lf 106115691405487) (lf 8121032805) (lf 128654404042796) (lf 118759605043220))) (node (node (lf 5704491029) (lf 12175328513094859710530) (lf 136905708339416) (lf 8412634137495366893632)) (node (lf 123708011454609) (lf 6375923735) (lf 3408201) (lf 128657491050586)) (node (lf 7449485359) (lf 15504023779) (lf 9150422815860589019164) (lf 12349390886)) (node (lf 106115288670369) (lf 109412288167125515646877738) (lf 128655746220096) (lf 999900283352629284))))) (node (node (node (node (node (lf 1204357) (lf 891813892429758502) (lf 1204357) (lf 1204357)) (lf 4765294659) (lf 129207784521898) (lf 125357748158536)) (node (lf 954848892909928580) (lf 129207314768067) (lf 1007723) (lf 8412670166292385923136)) (node (lf 2886000675) (lf 123159866671304) (lf 3342673) (lf 8486529217773582450784)) (node (lf 12819243183) (lf 15772442819) (lf 8486457122796149047324) (lf 12349472816))) (node (node (node (lf 9887652997286160605188) (lf 118760410644548) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 55531042054213) (lf 140203773452463) (lf 136353669906516)) (node (lf 120409073868947) (lf 1695823) (lf 140204243140798) (lf 9371954905720602493000)) (node (lf 6778363941) (lf 122610245001371) (lf 3514795) (lf 139653681234026)) (node (lf 105564995944592) (lf 1044961022799544484) (lf 7527136367765052981292) (lf 122058944790596))) (node (node (lf 1695919) (lf 8412634141899923931268) (lf 13651140118577370775602) (lf 1867876)) (node (lf 10537312397) (lf 8265082710607389065360) (lf 3490073) (lf 8634103159368411021388)) (node (lf 1400875) (lf 53332690034767) (lf 3424633) (lf 12349243412)) (node (lf 11585104751532957909034) (lf 131407143297191) (lf 8412697176895033917484) (lf 828759097855049740))) (node (node (lf 10403111059) (lf 128106595147973) (lf 16712130791) (lf 8634031091878768312378)) (node (lf 14966579351) (lf 1531270608053633044) (lf 3506485) (lf 139652204838996)) (node (lf 11068532859376786292772) (lf 193520556703776) (lf 6862963500321660567580) (lf 91270202834976)) (node (lf 140200551866527) (lf 136904835915977) (lf 123157785346106) (lf 828747003898052630)))) (node (node (node (node (lf 1597587) (lf 7674737338654227218470) (lf 1597587) (lf 1597587)) (lf 13624713411) (lf 7315693645) (lf 116561923440716)) (node (lf 10604437650) (lf 44535388921869) (lf 25502367852) (lf 119859653066816)) (node (lf 11476967587) (lf 1117015867454554312) (lf 3473749) (lf 9371981940512506298464)) (node (lf 16040452267) (lf 59930162520101) (lf 9371954881531346681884) (lf 13154844740))) (node (node (node (lf 112711552868493) (lf 936859785516154954) (lf 112711552868493) (lf 112711552868493)) (lf 125907571876035) (lf 1144045712696787118) (lf 126458467762266)) (node (lf 1286173) (lf 14027448519) (lf 3227907) (lf 139651399532616)) (node (lf 125355869642914) (lf 1794261) (lf 3506533) (lf 87970325725196)) (node (lf 12550824083) (lf 61029942616103) (lf 7822338316140471222316) (lf 122059079008326))) (node (node (lf 5435957261) (lf 6912811079) (lf 1859795) (lf 1884262)) (node (lf 6375596059) (lf 1728595) (lf 3277083) (lf 9150639015030982262860)) (node (lf 129204227498147) (lf 8523604059) (lf 3187075) (lf 127553281785876)) (node (lf 102816351084699) (lf 9076843046387410583718) (lf 123156845821996) (lf 936849886958714892))) (node (node (lf 14161240211) (lf 972891882211819716) (lf 206716307161192) (lf 123157785346106)) (node (lf 6509830173) (lf 14295916741) (lf 3350935) (lf 123159932829786)) (node (lf 97318390243469) (lf 15101272225) (lf 94568469331996) (lf 91270471270436)) (node (lf 1581121) (lf 136355080093896) (lf 1523770) (lf 1071957876451164182)))) (node (node (node (node (lf 4630618117) (lf 936849888971980842) (lf 4630618117) (lf 4630618117)) (lf 14161600707) (lf 69826438324327) (lf 126457528238156)) (node (lf 18790744084) (lf 44535388872717) (lf 14093884496544902529086) (lf 9371999937318829768768)) (node (lf 12013854883) (lf 12765696389844703002698) (lf 3391835) (lf 139653010145376)) (node (lf 1450033) (lf 13134568226422340206628) (lf 136349911810076) (lf 1769656))) (node (node (node (lf 918828891648401540) (lf 1071984267011932264) (lf 918828891648401540) (lf 918828891648401540)) (lf 125908377215173) (lf 974931) (lf 139652607492186)) (node (lf 18143888187405) (lf 14966972619) (lf 3383707) (lf 9150539935839179931724)) (node (lf 126455515504802) (lf 1843405) (lf 3285391) (lf 114358605185036)) (node (lf 169328146415636) (lf 128108608643271) (lf 112161729380396) (lf 14497218640))) (node (node (lf 11879456909) (lf 126457663250626) (lf 2023543) (lf 136355146301546)) (node (lf 10805829787) (lf 14295916739) (lf 3195179) (lf 123159530176596)) (node (lf 129205167055019) (lf 1144037465621479630) (lf 3416479) (lf 14496743446)) (node (lf 102816283967642) (lf 7047274597) (lf 9150611975841031946284) (lf 828752501322055700))) (node (node (lf 237589) (lf 1044953874766045380) (lf 136905775456441) (lf 8412616123096857378880)) (node (lf 123708011454623) (lf 119311307415701) (lf 3547567) (lf 9371972930014716657754)) (node (lf 95119165653132) (lf 6913040483) (lf 136349911810076) (lf 127554355527716)) (node (lf 106115691389105) (lf 61030076604459) (lf 119859653066816) (lf 999900283084193824)))) (node (node (node (node (lf 11074183301) (lf 118760007991358) (lf 11074183301) (lf 11074183301)) (lf 1613893) (lf 131407411994799) (lf 139651667968076)) (node (lf 10404368998033204142098) (lf 13758980293) (lf 140204310257855) (lf 8265123239698251857992)) (node (lf 1351717) (lf 14967070923) (lf 3375457) (lf 136354743648356)) (node (lf 106114751766673) (lf 125909316706469) (lf 125355869110316) (lf 108864805060676))) (node (node (lf 1433745) (lf 125907840311429) (lf 1007667) (lf 1835104)) (node (lf 10537361557) (lf 16040845519) (lf 3162383) (lf 9150566957436944203852)) (node (lf 3288653861) (lf 1679517) (lf 3391859) (lf 87970862596116)) (node (lf 2031801) (lf 131407277777063) (lf 8486457131592242069548) (lf 15571026024))) (node (node (lf 1812111379) (lf 57729796874311) (lf 8523800679) (lf 8043699252721969889338)) (node (lf 10671579287) (lf 981901281160872082) (lf 3375413) (lf 126458065109076)) (node (lf 1053944578930204834) (lf 1144036915530023070) (lf 3539325) (lf 107762474844186)) (node (lf 106115691405471) (lf 7047258185) (lf 9150638997438796218412) (lf 999900282278887444))) (node (node (lf 5704425477) (lf 129206375243971) (lf 136905708339384) (lf 8633995066380284166208)) (node (lf 1008894837821505680) (lf 136904298930389) (lf 3244363) (lf 9150639022727563657306)) (node (lf 3154468903) (lf 15772459235) (lf 9371783744745506291740) (lf 14496874534)) (node (lf 106115624272048) (lf 131407411765419) (lf 1572928) (lf 1071957877390688292))))) (node (node (node (node (node (lf 1335429) (lf 936849888703545382) (lf 1335429) (lf 1335429)) (lf 5033730115) (lf 7315742821) (lf 128656283091016)) (node (lf 116558702747780) (lf 981897982156300482) (lf 1007707) (lf 8634031095177303195712)) (node (lf 3422871587) (lf 136354476007636) (lf 3375445) (lf 125359358771296)) (node (lf 16040468655) (lf 15772442787) (lf 116558702215196) (lf 14496956464))) (node (node (node (lf 9887797112474236461060) (lf 999907981276201030) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 55531042086981) (lf 1144045712696983758) (lf 139652204838996)) (node (lf 837756402579759250) (lf 6376005711) (lf 140203706269886) (lf 126457259802696)) (node (lf 125905692565667) (lf 120410684874907) (lf 3391845) (lf 114361558327376)) (node (lf 1466419) (lf 125909249589412) (lf 7822284272944942678060) (lf 127556503011396))) (node (node (lf 113261375897744) (lf 8412670170696942895236) (lf 2023651) (lf 136354743648356)) (node (lf 720662262378037388) (lf 1008921229322190992) (lf 3522841) (lf 125358016593996)) (node (lf 58827831877675) (lf 69825498701915) (lf 3449251) (lf 108861583835156)) (node (lf 11585104749883086422042) (lf 9076870068535266394310) (lf 8634058105779951190060) (lf 882806691430170636))) (node (node (lf 12013723795) (lf 128107668906183) (lf 17114783975) (lf 116560715481146)) (node (lf 14966841503) (lf 186922681532436) (lf 3522869) (lf 8412724223781565628506)) (node (lf 97318390292645) (lf 15101321377) (lf 7822194192156302082076) (lf 12349341728)) (node (lf 864796144299262110) (lf 136904835899593) (lf 125356808634426) (lf 828750302432985110)))) (node (node (node (node (lf 1597603) (lf 8560226090190170095654) (lf 1597603) (lf 1597603)) (lf 14161584323) (lf 7315693613) (lf 119860458373196)) (node (lf 1237138) (lf 59928551710789) (lf 2089087) (lf 9371927879724791709760)) (node (lf 12013838499) (lf 1794139) (lf 3490133) (lf 128657893703776)) (node (lf 12819226791) (lf 59930430971973) (lf 125354795368476) (lf 13289062470))) (node (node (node (lf 95118293049477) (lf 127557845844072) (lf 95118293049477) (lf 95118293049477)) (lf 125907840311491) (lf 1144045712428351662) (lf 128657491050586)) (node (lf 18143888236565) (lf 14966989007) (lf 3318163) (lf 8265096220299510841420)) (node (lf 125355399856260) (lf 1794253) (lf 3539301) (lf 12349177868)) (node (lf 102266595197074) (lf 57731273252903) (lf 8265060173910305767468) (lf 127556637229126))) (node (node (lf 5436088337) (lf 113263121064130) (lf 1859763) (lf 136354877866086)) (node (lf 4228112407) (lf 696403) (lf 3375389) (lf 136353133035596)) (node (lf 129205167038635) (lf 140202833862863) (lf 3219847) (lf 90170020102166)) (node (lf 104466155454634) (lf 9076870068535266164902) (lf 9150593961442522431532) (lf 118759604977676))) (node (node (lf 7748434236364146507923) (lf 1044949476249747652) (lf 25233924214) (lf 125356808634426)) (node (lf 6510092321) (lf 117112149942421) (lf 3408193) (lf 9150593986731289870426)) (node (lf 96768634470564) (lf 15101206689) (lf 9150359765465805717532) (lf 96768029491236)) (node (lf 175926223028272) (lf 136355080077512) (lf 136351925076026) (lf 999900282681540634)))) (node (node (node (node (lf 4630683653) (lf 118759605223466) (lf 4630683653) (lf 4630683653)) (lf 15235342531) (lf 13503516619794991923246) (lf 128656551526476)) (node (lf 1269787) (lf 12249124497688531386436) (lf 14093884496544902398014) (lf 136352327729216)) (node (lf 15235080355) (lf 12765696389844703002650) (lf 3440987) (lf 126459138850916)) (node (lf 4362477613) (lf 13134568224772871192612) (lf 109962706092076) (lf 14899675230))) (node (node (node (lf 918828892453732493) (lf 8560226107782356140102) (lf 918828892453732493) (lf 918828892453732493)) (lf 117111478853765) (lf 974899) (lf 125359358771296)) (node (lf 1279039888305635348) (lf 16040714443) (lf 3178765) (lf 8412697194487219961932)) (node (lf 15436406946) (lf 1843357) (lf 3309935) (lf 14496661516)) (node (lf 20669825044) (lf 128108608643239) (lf 9150503889449974857772) (lf 122059750096976))) (node (node (lf 11879587985) (lf 1646665) (lf 8523817079) (lf 2031736)) (node (lf 10805829783) (lf 14295916691) (lf 3309867) (lf 9150593983432754987092)) (node (lf 129205167022243) (lf 1008928926708908190) (lf 3441021) (lf 127553416003606)) (node (lf 1564735) (lf 8121032807) (lf 9371972904725949218860) (lf 972867689397911572))) (node (node (lf 5704491029) (lf 1663051) (lf 136905775325369) (lf 109964048269376)) (node (lf 106113677893777) (lf 14295802005) (lf 3178821) (lf 126458467762266)) (node (lf 96768634421388) (lf 7181475939) (lf 8633913981795782049820) (lf 130852890460196)) (node (lf 106115691389089) (lf 109412288176133265261609034) (lf 123158187999296) (lf 828759099465662500)))) (node (node (node (node (lf 13221666949) (lf 999903583229689918) (lf 13221666949) (lf 13221666949)) (lf 46734412128323) (lf 140203773485263) (lf 126458065109076)) (node (lf 102815008792731) (lf 112713566560397) (lf 140203773386943) (lf 8412697192288196706376)) (node (lf 3020202019) (lf 14698569931) (lf 3408225) (lf 139653278580836)) (node (lf 105564995961004) (lf 128108474179749) (lf 1409068) (lf 111063828348996))) (node (node (lf 1695889) (lf 125908377182341) (lf 811091) (lf 136354475212896)) (node (lf 10537361549) (lf 53331750395977) (lf 3211535) (lf 8634085144969901506636)) (node (lf 7046750245) (lf 1008926177527169180) (lf 3252619) (lf 90169885884436)) (node (lf 16644571321) (lf 135805324288199) (lf 8634031084182186917932) (lf 127558247841886))) (node (node (lf 10134659219) (lf 57729796874309) (lf 1040503) (lf 8265060181606887161914)) (node (lf 12819095707) (lf 1744981) (lf 3391797) (lf 128657088397396)) (node (lf 1053944579064422562) (lf 53332689952801) (lf 3359103) (lf 114359544709146)) (node (lf 140200686117051) (lf 8121032777) (lf 136350985551916) (lf 1071957876316946452))) (node (node (lf 85771907383428) (lf 129207314784459) (lf 136905708208312) (lf 112163071557696)) (node (lf 1008911880453079196) (lf 136903762026697) (lf 3293515) (lf 9371999951612480929882)) (node (lf 4228243495) (lf 15369789635) (lf 7527172387765978988572) (lf 127554489745446)) (node (lf 106115624272032) (lf 130857656139978) (lf 112163608428616) (lf 972885282657959972))))) (node (node (node (node (node (lf 1597573) (lf 1044936279760633894) (lf 1597573) (lf 1597573)) (lf 5033746499) (lf 7315742797) (lf 1638472)) (node (lf 1237015) (lf 1053955576194228418) (lf 1007675) (lf 116561118134336)) (node (lf 6644097059) (lf 136354006204616) (lf 3391829) (lf 9371972933313251541088)) (node (lf 11745452199) (lf 8634112179769926238370) (lf 8265123215508996046876) (lf 127555160834096))) (node (node (node (lf 9887797121270329483268) (lf 1044943977549987910) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 46734412128261) (lf 1144045712696983726) (lf 123159932829786)) (node (lf 981871590655615122) (lf 7449731147) (lf 1148553160883421374) (lf 128656283091016)) (node (lf 125905692565637) (lf 999919527894007962) (lf 3424613) (lf 81373255860236)) (node (lf 483379) (lf 127558718357668) (lf 8633941012189639344172) (lf 114362497499206))) (node (node (lf 1187857) (lf 8412670172895966150788) (lf 2023635) (lf 139653278580836)) (node (lf 6375612447) (lf 1008921229322158224) (lf 3162395) (lf 9371972922318135263308)) (node (lf 10994736874783114616866) (lf 53332690034719) (lf 3506553) (lf 14496727060)) (node (lf 105015911276715) (lf 9076870068535266394278) (lf 119858310889516) (lf 891813890684928012))) (node (node (lf 14161207443) (lf 128107668906181) (lf 2039929) (lf 9371900854828492554298)) (node (lf 1318945) (lf 14564368595) (lf 3359035) (lf 8486511200076538052698)) (node (lf 97318390292621) (lf 123710025179297) (lf 8486276978811053899804) (lf 14496825376)) (node (lf 1144019871287591070) (lf 136355080093924) (lf 126456320278586) (lf 118759605059606)))) (node (node (node (node (lf 106663500726404) (lf 8781587019075087368230) (lf 106663500726404) (lf 106663500726404)) (lf 15235326147) (lf 7315497005) (lf 123158993305676)) (node (lf 1294487) (lf 42336231399437) (lf 69826438225983) (lf 8634103152771341254720)) (node (lf 15235063971) (lf 52232909840411) (lf 3539285) (lf 9150639026026098540640)) (node (lf 16040452263) (lf 59930162274341) (lf 126454307012636) (lf 13557497930))) (node (node (node (lf 112711552835717) (lf 1044957171689521246) (lf 112711552835717) (lf 112711552835717)) (lf 125908377182403) (lf 1007735) (lf 1785946)) (node (lf 18143888236557) (lf 16040730831) (lf 3449251) (lf 8634031101774372962380)) (node (lf 125355869642884) (lf 1794205) (lf 3359083) (lf 107761535320076)) (node (lf 20669939748) (lf 61029808136231) (lf 8412634126500250615852) (lf 114362765934666))) (node (node (lf 5436219409) (lf 126457260597442) (lf 1728691) (lf 139653412798566)) (node (lf 6375596055) (lf 6107603027) (lf 3440925) (lf 139651667968076)) (node (lf 102816082649251) (lf 140202833862815) (lf 3375485) (lf 91269531746326)) (node (lf 104466155454618) (lf 9076870067985174806694) (lf 8634103141776224976940) (lf 999900281742016524))) (node (node (lf 1220629) (lf 1044953874296258756) (lf 25233924200) (lf 126456320278586)) (node (lf 87046201075363972919820304) (lf 14564368581) (lf 3440961) (lf 8634103167064992415834)) (node (lf 792728653582860428) (lf 123709622460577) (lf 102265050841116) (lf 12349374500)) (node (lf 175926223028256) (lf 1925227) (lf 139650460008506) (lf 972867690203217952)))) (node (node (node (node (lf 11074117765) (lf 999900283755282474) (lf 11074117765) (lf 11074117765)) (lf 14161633475) (lf 140203773485287) (lf 1671244)) (node (lf 50031738724379) (lf 114912724082885) (lf 140204310388959) (lf 8043735289215570313288)) (node (lf 12013887651) (lf 12765696389844702937114) (lf 3490139) (lf 128658162139236)) (node (lf 11215908654132681342992) (lf 128108474425541) (lf 112161729380396) (lf 15570763880))) (node (node (node (lf 1216014783430770704) (lf 8781587036667273412678) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 125907571875973) (lf 1007715) (lf 126458870415456)) (node (lf 1279039888305635340) (lf 14966972615) (lf 3260685) (lf 8634058123372137234508)) (node (lf 15436464295) (lf 1745101) (lf 3482023) (lf 82473304375316)) (node (lf 1573049) (lf 135805726957799) (lf 9371864818334892130348) (lf 127557308317776))) (node (node (lf 14027071633) (lf 44535120453701) (lf 8121147495) (lf 2080894)) (node (lf 12819112095) (lf 14698569923) (lf 3457325) (lf 8634103163766457532500)) (node (lf 837765199746654370) (lf 1144037465621479582) (lf 3473789) (lf 87971265249306)) (node (lf 69823350956091) (lf 7047274569) (lf 126455380754476) (lf 855785094202769428))) (node (node (lf 696341) (lf 58829979623499) (lf 136904835801273) (lf 8265060184905422045248)) (node (lf 123708011454621) (lf 972894631594852500) (lf 3227973) (lf 9371981937213971415130)) (node (lf 3288719399) (lf 7181492323) (lf 102265050841116) (lf 96768163708966)) (node (lf 106115691323553) (lf 109412288176133265261609002) (lf 126456722931776) (lf 891813892295540772)))) (node (node (node (node (lf 13221798021) (lf 909834889216999492) (lf 13221798021) (lf 13221798021)) (lf 46734412161093) (lf 140203773485231) (lf 128657088397396)) (node (lf 102814874558611) (lf 14027432133) (lf 140204243271902) (lf 8634058121173113978952)) (node (lf 368677) (lf 122610245066955) (lf 3440993) (lf 136354877866086)) (node (lf 97318457409680) (lf 127558718603460) (lf 136350985551916) (lf 114362363281476))) (node (node (lf 1433759) (lf 8412670172896167502018) (lf 811059) (lf 139653010145376)) (node (lf 10805813397) (lf 101553310987325458780586000) (lf 3293455) (lf 123158993305676)) (node (lf 7046832167) (lf 1826911) (lf 3375481) (lf 91269397528596)) (node (lf 1531963) (lf 135805324288167) (lf 116559775957036) (lf 130856782774366))) (node (node (lf 12013707411) (lf 12101532530700077023300) (lf 974951) (lf 112162668904506)) (node (lf 14966579355) (lf 186922681647172) (lf 3424565) (lf 9150639019429028773972)) (node (lf 1417261) (lf 193520556818512) (lf 3383707) (lf 127553684439066)) (node (lf 140200686117039) (lf 136904835916005) (lf 112162668904506) (lf 972891878654083092))) (node (node (lf 116558702747794) (lf 129206509461699) (lf 136904768684216) (lf 9371864829330008408128)) (node (lf 1008911880453079184) (lf 136904298930377) (lf 3457357) (lf 136354072559706)) (node (lf 11879702699) (lf 15369789603) (lf 9150503880653881835548) (lf 130853024677926)) (node (lf 106115624206496) (lf 130857656139946) (lf 119860189937736) (lf 972891879727824932))))))
set_option maxRecDepth 524288 in
private def p15096 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10d448c493186f224c2478c3a1073e007c478493986f605241ff4937868a0c4a11bc22b046e003a45cc003117124d6490884c9267118c23d493187c20e7a01bc17b006d24be0d68450925b036c1b0492b8a1a0b7a494c2771075249e1aa84a4924b15042578898924706c4490c4e50a9211b2270c52909c1247e2a084af1099247603b891b859e0b8248cc2e1122f06c448ac4e50a1d0ec61d884509227121c2794911868a0c52487c4b105c123be47782de8a9f120420484130a9d243608b811908a1242e41d83410a2614741b0490986b2241e01c82c480b30164162490580aa240e06c804492030ae412848ff82fe059447ec10b02ad23ee06b818303ee07922aec55d0a7d23e61ba839488fb06dc23e48f78036020206dc5210aa900ae0cd802b02e1018e06d80630115068e1fb81d502860732019c053006506760d1803b033923d628288f3908612421b9c3730725021616682e080ff0214001807e849306cc21f8394847f08fc003824891e3082c12048ef8a1a1552476c5070a4a0e4421e82de91d714e429783f8841b112c1d0839f003e083412048e984720e92473c14d03a523961bd83fc91c708cc1cf48e1868a0c5a46fc45508d907be0ea81ee91bb05341ff48db891610bc23648d9829a073246bc8a308d9235645385158a2a150c23648d3859e0c62468c0510089233e0018128919b0824130824c9197006401848b781b2015c45b48c987020ff2011c17b0206008a013c04b00260a4c01348c1870a23021c3c30d06a908561c38450842708541098450918f0b3c18948c5883a127a461c37b073d076e0ed804490db0394436486f856e094a436c19110ad21a615b82508abf0dec201455b87020f2a2acc2b70499070e0d381c28aaf213426d81c28aa70a4c0124551841209022a5c00d048515160c8842c8a7b082412944b98556094a0a3c52710da01f41cc806108a211cc0dd4023804612e40a3420f841e0834228453780ae0b0a29ac2cf043e0b7a259c481096514c619c886e8a4f006c43443f989060fe21fbc48307ed0fd624183f4862f121418b4313890a0c4a248c4810921070e24381c28633121418c4315890a0c520e2c4870389124e24084928a47151429344f38aa61542000c53d000100de2a580368953152c25444f189e613c2272c4f309c9131627984c48a43148c29045178a46145a286c5230a19140629185008a5f14dc29844ff8a6e13fa294c5370a51110e2af84428a07157c29744eb89d6140a28cc5190a69122e2ad848a8aab156424545518aa2122a29cc557091512ae2aa848a888714e4221400189560002254c4a90001229e24288a6892b120424a488f88c6223a436c01b10d92176108885c91830e0c00744d789c214dc26b48bf81aa023a45ec0d906ce03ea45dc36701b20d62263c4b50a96131a45cc00b048d0c4618884be916f0ab402244ad895a009a45ac05501f522ce01e8043033d0dbe1b782c6897700e401f819e806f12ec01b453b8aa614ec22148b1803601f2457c0e3011513de29e84f6915b042c0b8405d80ba0222256c4ad006d22ae00b81691153042c09448a785a20d0418a44e986821c1a0d0c03f034107c60ca81f089ab154c27441a18072068225cc4d50a3212e2452c181026111ae23588a3891615042a985509143017404644b18962143244fc1811129227616483609137115423545138aa6144a2a1c5450a85141e2a985069133069c0d8449588ba0d2424a484d834e06ba2aec55f0aba13ba269c2af008902260708088825f051c01b812f09a51376070808e89b306bc26e846a897f110c245884d0a7112ce2598494895b12ec2a584b4832f00dc25f8197095a13622a6c017025114ce0c68130899714cc26544bd82160572097c54d097904ae0958005025d225e0c68895821204c2422c84508d1224e104824e9123001c00681288a9f116c24984b38aba12cc273c54f0915136e26d84e6822b044c08a8450911f0bf4446c3e308f1222e17088898a1a11b4258c4b10a8d1446075836089df115428844dd8a8212be2a984dc83db150c25784ef03d9221e0c981ec90c3141c2a9851c8a23120424a44db8abe136a26fc1b10916218426f45098a8a1422266c5110abe1332442c4610941220e02b8200898712c426148818abe144243fc1cf03a206a40ac44cf899e21f62a284de90f7002400583868a3f06240ab435f86be0b262a185450a3d0b06160803d059121e616682de90ef000c005824090eb073c0e9810b10e706240ac487183ba073a437c33101fa03ec06b81fa90db017c03e435784220d5a337c3d50cdd21ae3d9825b0f5121a603e80090259219e01c803d06a9219615b80e306a90ef601e804101f50ece1d983bd08a1218e245852710c315142aa485f821a043c228485d8562093242dc4610551216623c846304a5215e15d8044820303641aa40fd820200e407e485588c211f2429c18508590d5e158828486a703641b280fa852f082c14b42a986ae01041a94297852e0aa41424851891607b42a8855309d9213e2428277080e0c4c2458511109b157c2a7484b8222055a424c46b07261504292c5530a49211e24282770631211629f88438abe1572420c45908d901ae03580a685ab0f7423742d385a60b54007483f88da20f621a81ae827304440c38138907712141a082d10625) (q (ReplayFast.packedGroup 6 0x87c28682df0866235a113c6170bb20b3c24281bf122223bc2aa848b0a82089c10f821d0a1a145c27286050b2a0b84423884f00e20d1c04c84c9107e16b608e80008a6b1ba42d685348c1f0ce431045358aaa143430786010a6a189a1afc35f08d91c3e387840f080e16f2387c6af081216aa376c9e710ea0e920acc6c113ca1bb4423870e829f21cc002800d029e09040ac49ef859e211a4f6c005001a0902488c50709e6121421c848313da0b7a46dc11b074d1ba624284830dd11bf64f388750741145613b85148d7b120c37e443591b613940d7843b086a235a2e4c2cf122116b62e48407081216b22e4c6bd081e17224f6c6b7043e1a7a4f5c6dd081216fa4f4c2df0a1e14342728547107d187622b861c93cf11341bf887293cb1bb416786d48d97002416d86ca93c727740e648e188c207744e68885057623841aa49e185660ad44d5499f812a0cfc4cf49df857604024eec1a90356003a4e8c1cf089227424cfc99f1399276e0ee81fc93b312142738881114d1bee24284830df5275e31886190ca627561a0884e93a71214241862c91b7152446d48e181be23824e8c1dd10fe07440c584a0939f010c1aa49cd83ba128a4e5c27707f11b2e0d4837f08a117662ec8407081216ca2edc6f90812171a2dac5db080e10242da45db8bb6103c36546b98bb2101c35c49c9881216724e3c0f503fd27160d281ae9373047c0d743cb87960f1c15c824c91c300fc072887e87f3120c27388810a7214bc1a288e1126e025421e843307f212cc0a189b8938720ec38049c190be04a237ec481090a1bf2477c48511dd192622b8648937f046c1bc896d87a20e8a364c3490a211766364840f0bb1245e4b6891691e71c5c20685d8816721242a0843f0165138621a88f286e713841b949bd837607f2439c1d310e6073a4ddc095137307540e84987889a0732445c01d048513be4c384ee82b3222c0ac41ed83da11a2495c92b0a5526664cc8468936f01dc170488b86fe222a4dac4e5107926ce209845b092123be16788ee931b01dc4c648638246218a48bc1dd12c90b9648b82e4910f075444340db81da036a0f8c4f103e10c961928450936315544d7c50d098d26b648b84c69357118424f49a991e60e522ddc4830b5616ec20389a88b03085c2c049a98a7214bc36145af880a16ba361c37708260fd22d8c6c3081a102c2d846c38b9e103c36145af8812101c2d749a7802e00c2296c52b0a5a139428689a70365263648c898c934f110417149a580f224644ca49a3823606ba4d0c12106e5267e224887091d7101c475499d869224b24b2c9650945266e0e981cd01ba029a431c48306ea10144318392805f00bc0b849998a82144c41d499788c60f3a4cac3cd08d90fb61f683a6932705fc0ae49458016001c04044db89060ddc22b89448387136c0e149918a1a14aa4bfc465079d086610c820b073d046608c810b0741145622a851512fd263e1188930931b11b44c5c541036312bc28381b09313110417042c780ae0b1a393c72708dd25b60ee896c930f075404a81ce878b0f7c1bc83c490d70f7c4354985834a073a1e2c4630789260e20986a49303104c38448eb86ee23aa1e6c3cd0a8125fe16789368fb70b343ed497d800e04b24bdc19b02e903fe01f80fe9117042c1d247db80f21f6a3eec23107491f6e22c888a847708ec09383a48faf1f5c3ee848f0fb51b862c980790dc125e6069804491d7120c4754977890213cc2a0889a92eb1504234497380f225c61728915922a06d24b7c111030e05724b6c4a5094611944aa496b88c2128a0d8c2e1088206c2451c8a308dd105622c88d6854f0a9c20a4909855a2422089c1130269252e06f894a91f3101447c484b830e212a4b4c2bb031601124b3c2b71199259622481cc92c70f7c23c83c7078a063415b88cd112a0e8a4b0c1dd0941257e0c0813692bb0024001812c92b7042409a4959850a157a4abc37b0741255615a818b07f610a24a9c01b01052116422871708161b22422c407080a1b12213c455108a124214fc29f058110962128043084d25460a6816c8723102c1c8494f85de0c2a4a6c2cf05bd25262a082cf1291036e06d836292970c8c05349498a0e0b7a4a3c2db08a1026e00a809a8f8f1e343c582570f211e9e3e3879b0f4e09743d647c78f8e1e9412b87b68f8f096c3e3486b86f20e7a399c86b0f7515762ae889a8887118423c41078f5e0a3c3994105820e0414221494588d2110c29f47c784b21e7a3c3c375080a0e4a3bec37907411d5e3c3877c87db0fb41f5837907490f3625781b487930f3422283c8804b00943e3473988de12c625888788e5707240d6472988aa1242393c541016712bc0d740b182422132057c0b10e761c9c0578738816302cc39580b10ead02ce05980ad0e51250e230847a928304ec3c248f389c206ba3a8c0910ea1146e479851a8f0f04ec3c3455380ee131c48a889889f70de41e544c780ee021204dc04b019602c41878553098e026a169c007001a0b4c17b44f789ee13ea49fc041007a03fa14ec29d0a33082c142409b80b602c404d44fd822a04c220ac279082a146427e458184321142266c07300ee160205bc315099a02da49ec465093d12e613784b904e50926111824905c610f4220839509c206c2124c50b0a1e14a42728248927710fc0d949198866) (ReplayFast.packedGroup 6 0x124408d83168923073420ac49908a10c5e0d28317018a01bc0d94317812a072418b833f12c90a561e88295039a0694393440587e20dec0a683ff08060ad420281e3883e01140f183f8880b119c0dc8339017a07442a283e106021e4a05ec09d017a01140c2817087e305341bd840307fe0ad41f881db03a202740228199017a05c20edc1d903b50fe604e81d087e300a40cd8170862b115432b4295807600e40f341f189c20e4a06dc5410a7e144c42184ef062901c619c80db03e201c41f885cf09060a521f8c0db00e207c41f84295852a10521f8c7170906102420a40db83e201c406d871a86eb1034091843483e307c41ba86390906101420a437581b61c420f8c071052a0dd41978435024607c420a43758c420cbc06d8631059e0cec4eb40db81b618ea188c96b03de0d520b0c9810e25036e03881610c8201c40b0832f01b6191c22e86bd06720fc41a4831106e90fc619d85ae86230fe4279856109220fc418843758b861b4420489b082c301c40b084b3065e0dd424a833b0b6112561ba862d090213cc2b08345092a07542738881114e145c04a887f02fe07fc073892c86eb120420283750c5e0c441fc44b381b601c419783390d7a0a5425586330a1224743124161865e01c419d81610b2a036c31484b30c22272c32044b38d8e16ac38c416180e20cec06d832f02c2165425f84b28623139c44084f30ac2117424a88a70a360c4225fc6bd0a0512ce35e8501096612fc4e585a6897f13cc24584e70ac213944408123092a229c0ea8095138a073a259c3450cf60dd422e82d10966276425f851b83aa02544c2416180e20cec06d832f0d7a1a2c38085950692058228bc8a713761252280c67f0d1a16ac34943478956137c2848988852b23cc20484050ba1092628d836083e3121424185c483df221415d896a81b70cec06d41a385660d5206dc34700e209240f780db06721b5a06dc1ef034601c4301859503e2036c30841f18906165433c85550a2e24a4197868883df09240d180710b2a07bc14a85010a4607c421b843b0a6a088419785c5024626a229ac6af06561ada291c3390d09140624285f903e307c430a429586721a620f7c24900e2165414a81ef090612ac29185f1044223e409183390b490a5603881a304920a5419c832f0d2d0a562ca829503df120c27984ed01da24b419f81ef12d50a5629a84830b2a155428085f1057a088413b82948a6b0ce43384249834601c42ca832f049214d42f9869d0dde1ad406dc2bd0906036a29ac595090a14d430881f10c0514d633c86730a6a1a3a124c5950a9e17cc2d6869f0b8a01dc09182488b5b120c30685ff03e30af406d41a3868e068c0388595065e1be424181f0834701c42a781a308860bf430f860b090a165413b86088b570b444ea41a3890a16541e883390b561a140d185bc8b5712142d5850389e6147428145ab8d06218c2d2454f8a9e16562d785b08a9f0b3c24285550a1a26da281c0ed09ff0d041b044f58426094a094c39f003e04a2249c3e5088511fe22c88d488b70104161441386f2258a1fbc0430316249a1fac2bb06a90dde033808c8627119425041f18b8e1a2c0d1c0ed03e2122a0b0c0ed125901ee181847e80e30cbc038816111c201ea0b0c32f00e2068c19d863b067205840db894282c30f941ef85d90ca218bc0b086870cfa14d433a41618c2e09dc1bb81610b7e0c4c2d443778db61a94189c2cf09fd058613b848309ce140c2aa8517091613941bb88eb07ea10444d58885067e07541898851088205840d741a3865e01ee03d863b067219441fb83790676068c319837903461af42ec85550a2e1b3c13b89c283471af431785d90aaa145c27a809503450fde328863b0676195c35e85d90672139c28184f30ac2165437a845b08260ddc24983f703aa050c0e880950a9d16561fc834504ee26cc309454f8aaa145c279856109ea18ac1a489b289eb0fe42e482770c15068e24584e50dfa0e840d289a280f70cbc038833b0ca20f7c1f2863b067201ec0d285d90906122c27289b90b3901ee0d1809500f5068e24185d90aaa145c0d184f50d9e27bc38044f589ea17020d1c4830aaa145c2ca81a30a9d165627a85bb0b5609dc2dc454f8b92171a0d1c48309ce140c2aa85170346172437a44f58dc6120c273850303461b6a254c009001a0b6a1a3c11d01422382113c0771359056600686ca829f00f41ac411d83ba274203dc14f03a501c6197833b023a1bfc11382cf0df616d42aa850d11de0b84038807b0ca6056416789d682b3086c16785b506721bec255887d0aaa145c05581bf0d8217340ac821d109e025406586ed013206940d785ad0991089e19c86fb0b6a155428b86d50dbe24a4359411d8676047435c862d0906105208ec33b044e1654167848504aa17642aa84ab11de143428b887d0a86086c170807100f604741a382cf108e11b4237883f137e19221d1c3790745047610d83890b2e04741a3c09513ce20fc1a3846e823b234c102822909ea12a408e883e8347153c20983770345165619c870f0b2a181430f8277090a18262aa85171075181619c86b08b2b0ce436943198626267c18c42278676089a29ac2cf04ee13fe10f82bd05be0a5427f850a844f02ac3078535044e18c42da86cd11de087c3044347823625b2113c617044e1ae44e985ff0aaa))) (q (ReplayFast.packedGroup 6 0xb5c007435b89420d6a267c37b099e1c52041c95301060e923e0c2a111951e7e35e82b511b91dfe00b812c8e1b1c141a4871c85e70bcc03f4707829a05c20b0c1610e19173e1f483e704ca21522a7c34b0e0d13e641985cf100d1036250854f09450f4e0a685c686e7103420585b28163048405883d306e5097e43c84f904bd1dde38083ce8eeb255c11883ea8ee7249416a445788ae0f54234476f87c21df236ec6dd080e1ac23b6c2310d6d1dae15a82848cdb197c205866c899f106c46440b5812e01cc26780b48d43199403c857684c70e9413183a08d3b163436c87db0e351a6e224844f07f502260328088828b10240a240bd87b202f21fbc03f07ed0f0e1e1869c8c670adc45d44f7870213da0a3c01b028d0fde0ef83f686471a841a4869a83470c8c0d1418d831a04da27dc2250c650c862278447139a0c8443841cb81ea0802017c1cb005e27721e2c89d1081063e23183c509f61df40c788948ecf09cc29e82708ecb0f8c499476386f223a22dcc0750b711d8620b88c88e2b100c1fe818b085919ce38a84a28a73077438a89cc8a5304841c9c539091614a4272867307251d5e48f88de8ea309a41604729877607c21a6c465069a108424f471984620e9a38ac1fd03f6153c250470f8f3e0a2c3ce4701842609322c1c0730b051bfe23284a28dfb010448346fb829a028c009899a84930d14124429d880605cc15a829c8df305340b946f58a4a12bc49d83928ddf069c26c46898f821a243bf46ed83ba07ba21bc43710911bae005800700f91ba603b80730b091b9e15989028dbf0d2437346d78dd60d2438041a381be068a36ac3f107fd19a633487a8854f11144714207840e0a9a368c155046e230a365c2cd044a0b7a360c0f10172023c1be435981ca0d6235ec14d080509f613e84028d73109421682b508051a7e0bf869e8d6f0dec1d2436f80ae0abc1b746b5839e0572359c49f088a0ff21fdc90d02b90f1e1c083fb078d0dbe134836e8d3f05940cf469d831e0ae421440678116019403343b786720c0a1d8c3b7076119a63d082570f6517de24186688b6f103420585b68bcf17dc0eb85e68d330cec03f4669890a121c3344697803e091a041c01d01051a4e15c82528d1f1e5c3bc813d0edd1a360e980dd0399160e03b85828047008c3cb468b825204aa344c13d0ee91a1e3b0813d0ec51a163a0874b027e1cfa13cc2790d0e1a143b6868784f2050409e87768d0b04fc3b5468388c611e233fc3d902420f3444d467d801a002c0d6464186f2190233dc3d90c3d028e1bd800b029a06ac46e855f03a60ad405182848cf305344a8867582e600c602980308a8b0ad42a24673887e06ba091c40d024519c61c083fe817b048405e465381a622d22aac1dd03de25ac442855513b519261c0841707fd155e0d385568c8304441e7463983ba07ea091c123016518ce47689748c5b0f3c08a85328a9700142a5461f824202ca209c885082626aa2a7c2bb0a9d185615d82b31191140606f850089ef119420b83c684f31d5c3b940ef86ba03ba114c3450e510816102827909ee08a2192c32503a5184e0a681d1039a1134034894b0805183e21284290576128a304c18b02b9156e29a84a2885710ac2ad842c8c071814301459b8242047c2cd460587aa0f6438a46038e360f4c38f45ff921a055a2fcc30d014d17ce00185f281c7038c04745f38016090a0f1c00d0016078a158c379030f0f7c1d041118222061c09842118562084412941f1831e04da059c0b3086207c2059c0b308d1178e15982848967007c25944b18962237a2e7c3af0756209a052c0d30149173608a81348b93094c00681348b8f0dec1ff44f98a0e13e22e2c38111b9170e13a83fc8b8302443b445bb8ef20ebc3c645b9921e11a22dac8dd029a261a2d8c2331261104e23184128b5f066c0cc80448b5b118424f819112d516ae23284230941169e00e824089a7015c26944cf899e22622cac0f90a6915860d38073124515560fd854f830a241229ac1e103be0112291c17502e606640ae451b805225ea28bc3ff10960f3a284c4ef033d0df6223844900d908be1be822f073d058e1bf8125074105160a281628a071d943a887428a0303940e744ef82fe06141ff445b8072116a202c37b07421014273c01f073d1386085815a825311340868128897f002446744b38416003a24ac7470ea602443b344918312057210bc217050904ee09d876e88fb047c426406780ce1142202c37b080622a41d0413b82761e0a161c2ad05850fc60c78132852b0af41b1413b82761de20f1c1ad041d020600e808080bf017c03084508047008c3c141c9834e178a05ec91f1135011e22c8468804704fc3bc4013865e0cd41bd814d07fe100c15a833b050a085c105839f074a003414a83f101560fbc05e841f03c612440988039008e00a40b8805900aa0ce40e483e508fa11dc31d815f080a1f2c40288131042004c011447d889211f2202c617062f0af430341c9834a046c37f81c9018a01bc16881b309c614341708622839307241aa8964817b0cd41bd814d07fe100c15a833b050a082c1cf83f1067202f443583e106020c5a05ec42d0a8a00ec05e81d0862f06e43c94295866a0dec0a6840307fe0ad4142820b074a0fc41cf83d10236085c13a8405005205c402a829508de150425785130c5e) (q (ReplayFast.packedGroup 6 0x8cc35b89290bca19420e2c617125211bc2a084d50b52119c1f6823d0cea0cc431d81c5065618bc24288a2838b050c26d86510ae2181c0a682950bd6069c3b980ad038916a619882c11252248c4a085cb0b5216cc15e8467114606ec39245cb8662172a4a0c11f086924f60d385ea927700cc47243c7878e0faa14ec14d053919e61a78044803319e400c86f88603099c180435787720d5c472492b93921942494c3d112ae0d1a35ac7a704da181a0adc49102fe1ad20abc15702b51ac635883a08d47105c2e346958d46181a218c38108610b6616c8694924f0f4427b8604878f0dec2328417078e10c2358c7dd07d508b611683ec8067107c20e8044802f005c019440f8d62103c2df490d921a06222d5c1df0b55249620b81110ce1248e2ce840f0c2d0f1e2e388e507c204441e347758eea1ada326c40b0c2d117e22f864c8b1704d4353858a923f0a14472491d87a2230c1a348c5807e01040f088c486270fdc47e41e5882e19c43b4831302920792363c6c709ed246e15a849e8bc7100c1fe841f11f9129e467820b0abd07961a781e486b7178c24f415782ae147c01f8043083e0d6c253465b87fe10041c1828481bb02a406e80df09450b26164865a920b09fc38dc41d07f91afe382840b0d7d1bce10789468bab125c2f183fc8b6f16dc2ea46c7909619222eac6c7081e17520f3c1cd0d1a079a2e0c5c10e95075e2ef81d70be11b36366871a8dbf00ec01e842c8d5b1b7c35646cd88161b3233ac67502d913a627486f2819f033c3f6470b84f6100a37bc3730ba2103c36246df8dbe0d0437b46ad8dbe1c2a122c2b3093d088e12287b28443088411186ac905309ec2af4245920a0912404c65d084a1a223d8c30f0f611ece3d087b304ba1eea3aac2b9093d17062e087548d4f044439485c68cbb197435347358f421cd414987b29007200c1d583ad1051200e40183a9101120b635c83fe8c2320b4308450980aa142248ac18b02ad244646083fe921f1e9c3034533914a14cc0ff49078ef625043b8490584121cca398c03b007e03ea351c24d0cd10c8e398832306821a8a3c0c7910f2e09743c54713858219a21acc2f9105107a60f483588daf21a448089aa8d83137407184a28d570f7c499465d93061aaa304c2bd0d990d66389834b0dad07a61a086d681cb03941ac804303d10b1602b82c485ab0614214425f843e092c12f42c98682197214ac29505920b522f2c48309b6228a1c7c5e10bca0e3c2ef443d887a0b8a261c4490c12071c250440788ce0faa1f9c78f0f320fcc3c040e98ca20d1c2fd840708de151c261857101d201cc04944078d82101c19d86168d830d1c360482782e6264c0ba46c18906228a26dc4070c2d0bb616684da81df10bc07740c7809a031a030c2ed00c112261f282a6838f071c41340bf817e0bc403f429d853a0ffa21bc0bf0d81063e1ef818e81df122421b40c7818e03ba3bbc4470eed091e00e824692070d1c235482d8446182a2dcc305105910e6243842f0872120c2ba85b90cc523e60ee870e8bd3121c24185e8868f0d1c37fc3390dfd00ce0b5803281ab023c26e80d503f91bfe4c686208db7077437f43478fe2238c40285b1100a238c36d86210ae2185c3288079080e120c1a347f38fe618821eac3d50b1d20161ec8642855b0ab415788048db7263c36d47f38fb615c23f8c3d50c951f963f987f105f21f92372c3490dc923ce42685e4864f0a1c19345e78bce193a36fc34b0dbd1f2e3e5816c91df01e417248ed80a205c2475c1bb0a71238e1ee86068483078c12048e181ee01c246fc03f139d2356349886f093d233e2e3855f083a0a120c0c1390301232e35081b48db70f5436d87db0b1d23262d780f903fd220e11c839e8e471204241872280c30184040472187aa1c820c0c133030205b2415c1fd00aa067a410c03b00860b12352c3dd07aa1a9240fc05911060b1236ac1390da90fc609983f112711f2e4d381708253113409483a08dcb153c372414f8072053a3bfc16d0efe05c206dc34b05a2036c42047c986721b62211c4230842011234ec4670d391f160dd882c8e630d2c191443188622322387c60f094110362328538813b02742d740a181ea03c4080896901420742147c1f708190a2e14782898e1e0a2c14487c48e1f207c14987c8820f1c3c083828905261cc2147c7cb10560a3c410421583c606b410a48c5869e10a4252489d8946277c250487f8376080243ec67d0e011dde225844f0eed0fd60ee89cd07ea128243ac915098d21ce46088dc89f70d041e2443190ba0f3a1c8c30308850e3e11284fb086210cc4958390871b0e3c1c687268313057430481890941145e1c08516839719cc0f0883f0b5e072a10bc447042e0c7c462486d829a261c35e431b86362392431c3eb0741214620b85c4909f0cac1814769882e24f2387c70f0e5d026e3a187590e5a1e2c3c7809b0f291a1e343876890930c3414247fb890a12aa27dc40b09f51fde3fb83af0ff5211e20b897e83a705540e9483f8a6a19ca419c3fd0806062c2ff482783121a6a40cc0e309ba25aa409c91b02362452403c231073d1f0e1f282fd08f1162e1bf81090741161e43686e707f9013e2c3834b0b15012602487cb009e1f0a024c04900962062402c49f03d11776228831f863e0acc10b42d9832a177216bc45105b2) (ReplayFast.packedGroup 6 0x220a37ac459133101a6034872a855b010415646f180ca0232161c0570585117e22c845e8bab11142ea422384aa088a050c0f701410d5e1ab84f6855b010c156469b80722322349c2ff10a9087e10f860687470f7c1d1443d8dde19aa015c02b08791a4619d806a84c3105c232896104c11a2611589308d07271c0ff80d9084519f637387608c2b028c00c461388aa1b4a008c0110e921cdc17c87448023004400a872e8bff1f1c30345d1806621ca298c11b0a6116ee119891c8b1f0adc3aa455190aa07d44b5452d87be1a0a291c111112e05b228bc8bf09ba07fa273c4e70741143644888a912b113e6448828489b7200c27c41db83b6073215ec2bd0c2d098620b85ab0ed21194130435f88ce1dd40e242d983ba0d7a141c76d0389028e1bd86bd024a049c0518283001d08a61678228831f0de41cf88cd031d098e20b843084c30de435185170c2a212c2ff88fd04c61dda121c01f04860bf434b41bd8b761e620cec86b0562063c00f8550825f21ac091c261031d02ce09580b30ba206f409740b3833a0b64090812301661bdc19b898d0b7d048e16c819d024511f619984b0833b201416c412f833a04bc26d42d9833a0b64095847d037a1fd227ac30504d5058e13c8163027513be09b846509f9138e349867d09e90ebe4068839075e20d21b4c80f075a20da161c369058513061958864884b0cdc16043d792d60c121d3c4c10125060644884bf05b5058e23b890681d70cec11c86e9067608e403f83a1088a0e9c3be895702c613bc19984e303020a840cc852311f2255c212868f0d121a440fc873b0e960f5c0b080eb0b1d13be1d0877d088a112c2e681b70d1d138e15081748727277434d402f89de1f2a015c8d9029a16d44368613072611240e8802b056a156c429802e887b05342da886d0c26245c15a86df10a61f2a0d9c1b30a5a138c1ca850d08790d6641883590fd51b961ce823e8dbb224435b406d8896113403646d58f520954127800b011a1d4a2e9c5690c85151618682a888fb048423e44f38cd2181a23ec11f0ba508b6233822d0389106e24589b508d5070e0e18898853b0dec11d814d11ba1af441489e313ba1514279841a80330dec009814d0d6e0a7413e8018830f0de40c383cb88c60f7c23c837910d6063c104847d07951a464ab88088ce3118437689cd0ce221ac4b3818e8ce307741af84a1139a135c16a803b031607fc0b880c106a5135e387835f80260d7a218c671022210c223ec895008623320a2c11f028a135c23e412f825e1a42367c127024a003a364c051134d1afe1cc895c8d6715a4074468d8f1e1e541878758813b077404e835e882b239c22686bc83cf08cc35b406b865a0dec1e9814d04760e4c4f189dd0322239c34681e700d61052357c87d049908a62a0853f0a26210c11446a98952217a274c6e509d1035e06b80d912d503fe49f86df01fe10b2109c21311a9179604683770006002c2f246a78e0219a233fc867058504fe3dd877b027e1e122c0c5810509111e17b844708f119d60c681f1110919b64348901093d0abe157842c847308e41d34531866e07120cac531040105ee15484250cba0c8c418412f832a1742081c10302f604ba30fc61f03f9198e1bf812507490b4e37582d28cbf23b43e54649858a09aa185c6e1061601fc3ef464786f620b2084c1090da9187e45a81fa8c13021443086c8811712044ce406780ce21ec04545e5866e090c17b45c58e22182435440ad815a229a110c7ef0ffe1ff4400835d044109ee13d800e8ad30f642b445bd8676146a2dbc6e7123515a628d833b0ad1033e15b82b90949032606480cf0fc5032606480cb0fd1027604e87068ad303bc1484561801a25f2292c649022213da0f3c14d03cd146e3f98351866e0d42243c569047a16f2114c229090e24da279c14d11b21e7c01581da899f0ccc1a8441b829a171420d81e68987002c05340ef823603ba258c1c506a2190a171c22505c5122646c888712a10d46326867a83cb21440f2428186a20a04359445580ee21d208bc11709850e0e1c1890487270e0c38542bb89121f0a050c2bb01410dce02184ce85230a440e2837308ce0d1c3018925124d0dce1b9812101df03bc3268392884f16bc0b64373838a190a1afc14d0c262592148c291038a2012148c35f052219ec20586ce86bf0a440e2871c8523109c19c837308aa120414885b708d50a462b081c50e0a1b1422a86d912ee1c341af829109610dce2138339038a0dcc213851b108a158444d85410a4a187c2f2889b0a821204279461f8a36071436286d90e2e1c1428a832f0de1146e4a886f90a3600b404e81db0f3e1134460809f11cd179609087870dea01dc3574561866a109e0e284270ac225dc2dbc40b0bc915864bb84550cda15842c644278c3e0dcc22a848108d6071435f8845069215742db84268c3f0cc430f86e90cfd13ce20584f28c3f07144c686d88bcb02f432f409d829a21b40e885b5056a02722dbc1d5082216d21b9c1c5100a07142f283730b6e187a1b9c1c506e6179632386f712ed0dce1b989768b9706ec0fd45c38cfa16022d9c6e90fb116a636e88a289b7047c3fa44878822170a241c4870906198a26ac73103fd020e02f8082838b1bfc0e243c789b619421abc37b06ae211a14ac6a7078d08f603c8919131611a20e2c7f3038a)))) (q (q (ReplayFast.packedGroup 6 0x1c2209ac3d107d6043408d86bb087904363ee81c481df11840778339060a1e4a077c46108ca1c7c071819900aa03bc0868165077a25e4080881d102e1fb40e085ec821f1de42328445073e04d406784db092e043a09ac1010a7a043e41783ad1049038e23084650c060f9c071882f019e0402086c46108ca11141d283a107d608cc3ee833c81df112432981ce81c71184232860307ce20bc24b84da813b273428083f48053077404e814d12ca16d401481d101be00ca06dc91d1145006600c811b035e069419b80d98c2a1bea017c14d053a00ba05ac0770da5021e12b8606810315a404383510b7a0dd4420854101b202042d180b50b4902062de85690be2144c359851b0ad2102c05a89130cb20cbc040868081b30d4404385bd0ad219dc05a86d2810311fc040883a810f146c19c8086817b119c059408787b2021a05ac45911121b2a043c087081619ea043c0870b7a11bc2a085070712182c1c788791226069c1c64087810e16f4237854909e20dd42cb86b308ce214422f85bd0d66146c077814d12a21be4244819300a600b40d581ed0ba207541fc40878b7a186c2de83750b2e021c4bb851b065e11bc2a484f10a8216f405a8727034a036c30640b589020c542de86b302360e2c24481a50a760b3430540878a3616f42b4861b03ae157419780bd0591020604a8275082901860ec84d480bf278c26181d080b322b40ba404f801a0e140a5803187fe1dac201401f816a15fa00ec48b09be13940d381b5023e168200bc0c10401001606c885680070014231847900060f0434c86ad09fe0b04296801d047e13ca001c05f000a1a6400e852d08c6000c4ae812b011a016400b88ab0efe1aa419786c90929000e001805f0f261ab400284ff08c611e434c816303f2007c1bb80630de2023404780e30d82031405783b1001601043dc804f08620c9a00fc79300be1c2a001c05f0f26000c046870a80071e4c00e86ad000a058c0fc869909fe0b04296823f08c611e4001800b0062007c19782a90f7213a419181210441017e00e807f0186016600e80050a5a13fc34c86ad058208fc39a87a10c2217f2002c01d0d5a1a64002805907ca017c36980770c021d1c4a285a700c1017e00283d100b20f943258699003a181c3108617057a097a02cc699000a0f44325864300be193402c405f803a188202cc9a1135e14aa002c01d0d5a1a64221805f000a021c25c8279021a043c4848059055609bc45c80810f720be40f4832f0dd1043e3c986990d5a007402f8005010e12e4086827104e60824123870a810f08fc16087b30c0d00162ac8135026e0014410822304e2181a02fc479088a0e844ad805f010e04363568699011e145c02080590ecd021e356801d0886021c03f832f055207a43dc405f8d321ab430382c10d2d007619c801c803f181c3488668803b00743c9805f003e04fc239839d025a043408782eb08a104fe00e805f08f2118c4ad82f5027e25740468086827f017c15d847908c61ab414f81118d2e181a043c793027e125202fc01d00be11e42238445073e149a02fc01d0f2611cc04383990222017c45841118f2611cc043801d07321a64356811105a60184296814706560bdc1bb84950e620ef42a882850e2a10b432e83230f7d021e34c86ad003a044416981470656149c17b85e5089e12541de85510d9214dc0438285020e0c8c3f080730af9044616984ff0576149c4ae808d092a0ef41298648810f0ef429b86a680c314b41278712803b00741a98793028e0cac356869900c20bdc2258377074a1c2c24a811103f2197c2cd87d500e6013c4004061828e0cac1a986eb003a1ab434c87710242021c03082bb049e0b042794061828e0cac1a9877102421ab403040878a5a018627487b8803b0bd43c9869900c217240fc801d046a00c40a3832b06a61ab43858063114202bc3dc804f809e0d242c4401d803a1a6403085c906a6051c19582f50d5a021a00ec7930d3201842e4846309fe11e41cb801d0e1517264af88a50a5a13fc2a540618f261ab434c8517120e172423980610a5a13fc00e854b0cfe04c2030c6ad0b9a04dc030867f8e6212522e4c6ad08f2118c0c684d5026d15662e48463078211e21cbc37711421bc42f2839708a10d4e0a38793088625ac4d581f30e52241a0a3c6ad0d320cac42d82a911be11e40a385590cea0f0427784ff0c0e0bac33f8668828f1ab4195885b08f2219c3c9835301c6051c24a4559920e156437587248ab31ab41958793055207cc34c83110dfa07bc2ac872505ea09ac34a47258f26038c38545598e4a1562356c331066a01fc35642f98f520be43e8472b8dd21a1236ac73f027a1cf22e4c1370086172234cc3370d320cec356c6e90e8d092e088895f02d9021e3c9890703f21ee43568323092a092c04386d4842711841094725856e21bc1f188588d330cdc34c47118dd21cf209fc1f9027d1c2e24a81f9120d044e09c8113031a07320d9c121081608940d946978e66224c3d944b98ac21a5c25c470792ba23da35dc1fb02ca0732330c18d12be07ea05ac6bb016a198236fc347083516261a085888d230ee42ac89aa8a530f944a1402f86f60ffc32386df005d13fe231888c815b02b427f428793c20a1a14ec29d05b21a4203ec40b0a51007600e86eb00fa222c1cb805e89270bfc24946ff86f6) (q (ReplayFast.packedGroup 6 0x3262e980a7036600442228465016e0fdc25e822307fa04940b2818104f6003c1c184670c5e08440b481430236057c0f581bb0a2e007440f81d5093601243ca8783029603241ac834302f106062e9844508ca02dc233801103660fdc25e822307fa002c0c08337050a06ec01e81948303174c2228465016e037c1ce8467002206cc1fb84bd052a088c1fe8211067a0a6427a40df8ba6029c008844508ca02dc0d983f7097a088c1fe8125073e0a5c259829b013a0cf417782a702210276233843710fd00460d9846703ba02740dd8010816f119c35881c4813b174c05381dd005206cc4e6889d07ea027446f886703fe037c22684d703a205941c9869f0d1208b2053c5d3014e0cec0c08185066e0d1c05b81cd0fba07220e6c5d306f2029c19d8181066e02dc1a381cc838f1f6c2f04185814e0cdc08d80b703020d1c053833b038d060605b85d3030209841af41818ba60dec13080a7047605ee08d84590441029e05385d30366071405b817b06f6178c10b85c310be055c467417b816e06cc2fb85d90309042e25f86a9030224ba05bc209014f174c12281c51122029c2e98245038a114c22281b308ce06ec10089db11fe233c2fb817a814f02dc07985d3048a071407b8453088a11240d98891097e029c438862f090a05ec47e84e1021624540ef81ec82f7233c0bd8902848b0ccc05b4221809611a205bc0b70ba6088423281b306be0c4c11185c684770f4411ac8070d49088e24c8467016102de0ee80b6819b18bc24280cc8443114c110892b11ad08860d989d28413119c47541f783f200720f6c5d50949065e0f681fa82f305e40cb41f3809e0e0c00741ed83ee07e400e828e83d30d342d581dd0db61a6c33c41d98b5e066c1a7855a83af03d443f41cd8872228c4f587db08b211a42a084af039a15d42048562839b069c4dc84870aca0bb42b341c98872119c0e3811b07da086c451873913d5071e21c892b0dbd06ce19781b28383119c3e241b386560ca42338305065601fc23381b303761f620d9c32b0dd106c636981c900ee0b920ccc36907560ea44054193838617b20c2c347114505ae1bd816a82ff10ec11384828037006c4e0417d89ce22a20bdc0310bb105ae0a6879f0d7a0a74192858082cf21344654165824e08ec0e24163825612c20a2c41b085e10ec26c40af86f6114437986dd05b5020e1bc83a508ca0a3c0b180af0942127c0f9808305ea0bac1988503098218b2041c08310ee22bc28140af88ca0de41478163038a0374158841702ca051404180af0b2505162328379051e0e940c982b105ea02bc0a24165882e0de41d283a1022e209c1d882eb13d9058e232837911d20e9414d87610326086c1d083d1056216ac0b3816502c5059e232837911d2020c06e80ae82cb040c0b941638bee0514451846f0bb625244f541458ada15e40a28590822f059408b816282cb11341d283a10892113c00184770ce20bbc33981e102ca0a8414d817502e616bc38d890c82cb21dc4f681ac82c7113443141178562058c0b28117037610320b2c163089e16ac277816508420ac4224816d033606ec41f4165889a112425083cf093e071c0f082b7084d058e2248262803f0a2c00f415d82ce005a0a5c5570cd5051e1128121081606cc21f8441072a2644171413f92b6092a09ac6630d6e124208ec68b0399043e23b87c682070fec254815c80570bec001402983ba00a4428802a8203170c14240ef80ee06c205fc3050fb101ee4a1893308f611143cb807b0402066c0cc864b12be1de41d5868f0d3e1ae43cc407b92661984011847b0f2e03bc2228933128606640cd869f0d7219843bc807b07561e6203dc933000611ec07784450332250c0cd869f105a0dac03d80bf0c9d01ee4a1807b066e0cac17782c10f0205ea05fc47b0006066c077836b02021114499894303321a7c35c81f700060bf41b580bf0fae160c19781e90f29040642d832f117903be49986610d1d038e30382c70f4d03460f0819b0a6a00cc1ff8401088a0912067c31b0949033649188a2816f1184058c1bb003b00440fe81fb08c2114c224832d06560cbc00e86550522046c35d809788da012e2a084af006f24f40d7401d88c2015422984450892067c491850902fe07342f489030dc2007201ac71f0c8a02c42f64011802207f4013c0f700430dac198807f0b65004631d809708ca198401081fd03f611942308779006a15a407380b700220d1c494891d0d4a059411884a6802322fc0af833f094a039c230846508a6111423485470a42033c1f5810d02ca05ac1ce802707ae099405f836306721e2400882a5077a03440be82d507de1cb402584ad02060a4c4084027917e057c07387e706c6208c3e6881b102a03341528027009600dc25a40cf873e16e41778792816f13ec3144097804207ec19f84a5030a20aa01ac631068218f2010c46508c219843bc810f03fa039c0fd80e301de167c08f8035004204ac3fc8101092e033c3fb403588aa188a010c461021e07f40fd84650cc2038c2cf80e70c620b4402a83370c320ce42b9803500421f3c05b8101092e0acc04a809711ca04742f6410f83fa039c1e2863a81df1184232871f0c6e13ec31540e381de039c07183c50c4d038e077856901ce119427d810f01c61c0a087c0e701de13ec230846508a611142248135021e) (ReplayFast.packedGroup 6 0x250c01482c3004e21a40108035073a17fa01ac4610cea0a3c09d40338042000c0148367004e035c230800503ea07e423b88850e1e19d40c58731006a030413c8461073600cc10681710d16114201ac00300520d9c01381f503de11dc43480e280670cac18840218052009c0018005004221a416186070066043c3d3403388c2000c2a5823f0be60ba410a4021800600a41b3802708c219d401081f508ee22140f784e30066158412182c504d900ce230828f04f1008601380030cea0014014836705fa250c13282670ea21184147813b0ac20a1c0fd81df093a12f41f98055004100a6001896b03ea250c47d85ad004e035c2308005026e00a401983e505fa1a4c07d80c1065e040c0b8812b027500ce4b581f5005223ec0ca896b03ea250c01385ad026e23ec01986e5027500ce4d5846112d607d44a180030052156c15c836f0bfd00a64d585ad004e001401e8428804f035c23080030b56009c4d5896b084223ec0fa804512861d94355805707760ee430387c703c6090c09d40278b5611840138131116e00a4250841303ea250c3b283c10c0e152c3e340298b56009c45b8461051e000c44a800512de0d9c19f80d701ce108439483c311a20d540b7832b0bb20e440bf826d043624b40d840278006035c2308033110a108c1478683005211dc013888f00fe1caa014c0d70052108a019c00306ce07d4019876501ae000c1db80fa806707d4014c7650006009e1b3884f10cd001600284650b560e043b48417094207740fa8029007a009c3b280330d5e265a019c761063e13ba014c7690b5619f2002c005005200cc0cb81dd003a1b3401a4033837600a6002800308c200cc29c8675051e11dc014812b04f100ce028841f01ae1184001800503e20a3c269803308ee09e420f80d7083a2344095856112ba016412181ad04261ad2019c0d700a200cc07a841f09a6118414781f1083a2344001800512860fa413382fd00fe04ec095895d0cbe02940fd8955093a026c3c84051800600141f78885135619d40ef88fb03ea0d9c45b894307d2173c133805113c20ef402ac77901820a2c3c181770f1e1e643c681bd040d0146001888503be00140fa894307d20bf42e7867501ae011407a802180fe1d0c0de8582800b0144230800511ca22144d589e103ba0c6c080400580a2118414780d700060014010837b083a107c468805500be15540ee847712ae139c454811c80bf0084002805101ae1184147841f083a234402a841d06f61184001830306560b9c080883280ab118400182c105b205d40938055118611dc33685fe80ab0bbc120405180420014160837b003a1c7c2e283eb12ae0e7c08488930036014407880f50065014600e830b05de044200dc199075d001601080e7003a001401d80f500aa006c2e388e50b16050c13a801f037618f4028813b0c7223f2028c1bb05b207ec0ea805f0656242c317401f910a07d4294401b800a015c028805501ea00e4010837b00360b6402c817107e2050c4aa801f0c3e06ec1f2800305760e7c179872a803f039c00e81d503ea14a402f832b0466007a02fc01d0dc2064a00dc00500aa03d401e802106f6007402f81dd031a07d424c85290b2601cc09d88910bc60a14041832b003602fa041c44f063a160202fc37b004e0f944b58461025217742024027803a1952002c027083a107c0198535000a035c05884a2804f00841bd805f004e22144d581df0b0d017e47282d912721b9c24f84a501be14d41c183bd018210dc3678174804f008401382810a6a033a013c8e50b8e0dec1fb86e7094a245c0fa851f062604640f383a506021e4a010c021092606ec013402181e603e401988e506f60cc41b288f113560faa00ec0a70ba6004423e8127066a06cc00e8021010607740f481ff118a066c34f805e810700741a3801102f611f2010c01108ce06ec19a8020803b029c2e9801108fa049c1988335066606cc23382d9013a0db41b580f301f21b2404180a9037601fc06a801d06fa07cc29a409d88ce06ec053801108fa07f4100819b0d3e0342041c5d30022029c16c837b066606cc0af81d9020205c4472818b0106128c0ff869b0009020e2ca849d06e100460a58125014e066c008869f01a20d1c06440118ba6029c0a5809d002204940f085af055a163c0d981c506760374041846707da09ac19b83048107174c0e2833b014e066c0d987c1046205cc0418117016e0d7c1bf815a824b052c00885d3014e04940e2816d02ea0a8409a412588ce049443f415f883a0e0c1ad871a824b174c0538125029607840ef809d002207d40af801701ea072c0b885b7127606220afc5d3014e052c29181b301920f4448e834709ee0e6c352823b0b760cf2064c46f0a8212bc064414b813a06cc233889d1379037e47d81f6813b174c2328445013a247405b811b08a60044110409d8ba6029c2228465016e02740cd869f0366086c06f822b046208cc31788cf090a0d1c23785410a0e25342d440df8ba6111423280b7073a119c352894f0381027623385cb0ba6111404e849907fe0d1c23784650a8212bc05b80c98236004401b409d8ba6111423280b7023600440d9814307ee12f411183fd04ea037c1e8862f013a068c25281d50dea052a04ec1b308ce174c0538011088a119405b83f7097a0594064833b0b9602740f981d70a69))) (q (ReplayFast.packedGroup 6 0x86c00a855f11ca0dcc38a88ab055e0a8c0838204802701bc00b801900420154242806b0026007414184bf06760ce411b840f01b5005e00b80b90031005e00c80170676006404f8485061a008400e806b002600c436883d10672103c45140178042007403582830032004c02a8044800301bc1868019004201ac009801d050606fc0558029129a086c48e80470a82144c46988c7012a032c02d80990992132c000833b0062005c45580c4802f004c19d889101fe24fc48f400180d6086c48e80470a7e00a422c84b700d6008410d88c3002a0b3c2428035003a0a0c1bd8109003202ac23381bb0ef21e4c082826904ca000400b8049043a080c01240458a9a031201ac021003a01ac1418019002622cc1bd833b065e00a427c8714803b01ac00c80290042119c1bd8013006a020c1f586470b8e139c0c889e28033006405187f28033006419887f2803301ac01080450fe616ec0238541095e006400e84b10236011c2a084af109a151c29085130fe60b74035832b0c5e06d406480ad0cd500be39087570cdd0076010806b06f601140178283100e0cdc08d83d1053a0074196862f0666011c2a084af109a19ac06782290cc900be014846707d6008403586ff003a255c08d860707ba011401480470a8212bc0178166808b01440958073008a047c02f846700fe13340dd87d2808b0114039c0bf00a301cc08f8079003a0cdc05185bb00a101e60148079019a025c390407980e6047c02385710cae150404b84af066e06d403c8620812f00a43f8892312ed01ce010802900e60d7c2eb856b066e046c22b80af079901ce258811b0052175c2b584570a8212bc03981b48087010c053402980be00a43214035912208b2014c0a50042026c08d8381131e16c41f08689003a0c5404b802109ce046c4ee80d90069008604e802100520cdc0e2811b0141026e3b7809a813b008404e833b038a046c1e380d0813b18841a3809c81a30d1c0a240cf8af61f6c33340c98aee03242c2402181a2035406783310041033e06780d500be163401483471136151c290870d0a21035619a805f0e2e020402f870500be034419d86c50a2a1f22068c02900be1c72067c05f0e09033648e823111c50326298884c8183181c31982c30f8d02fe19b8162817b001445d40b785fe000a059c3b5077e1142058c6850282225c39e40af80f216fa054c75b061e1e72053c15303b5029623380a303760c1c3c940a38662119c0dd83090f2502861a3846f0a8212bc41e8723078e11aa04dc06b038a026c3b184070471027611e8570813701ac310846707da086c494873881030cbc3174075865618ba035c64300bf133c040404b8672012a018c37b0abe00c4105827f000e143435b4011802214e202cc00310d6048c0c34033800619c41e9803308320f7c0c7404f80ea1822019c013005d007e1818002803b00a402f804b003a007c0e3856e803f01641af811b034e1fc4393401d803a055400881a902d60dec0ac827d006500761bd8011009e157c00e84e7073e086410d89dd08b21144165846d0a82141c16f8620803b0f441bd804b003e007404e810d013601ac051833c8137046c22c84690a8212bc00884bf013502762338294809f01640a6808308b205341bd8011013a139c1cf88070da2086c0d5845105ae0b2c027862e813b0dec086811b00220f4425f846f0a8212bc04dc035035e0cb40d280ae81070dec233835f07d605f202cc01100be00a420b86a311ca016442e864080b30f8429240558352074a027c46d0a82150c28382df081e1fea025c33b065e0074025804f08ce02cc014801100aa0f44066405586f6230c4ab84e70252101425f88a912220c9420e833b0a31013e014801d08ce004c42883e70c0a06e43cb404b865e00a402a805900be0cec0e2804f0262046c1ab8083009611bc236891d0866086c4f440838cca187449a405f803e0204321405988ce0074059802906f60154008805907a224a448e86c711fa078c11a88ce80b31884237862f0a82141c4a6802904361adc008837b021501560148011083e015402c85c702a2055a02cc01d0052107c05e80558086052419d865a803f0cd400f40458b7e1f6c2b5401f8666007c019c0550961007e00f80218a361a7200fc01d005207941af811b003e13942a484570c95007e42681b5035e1a840d2829d01b100460088333008a007c019801108a6016401083350a3612c408d892111e50166022801f00220ca4229846d0a861bdc25584850c5d015608d8034808b004419a804480a3248c0a24045803e00cc310846508a611240e2811b006a071408d80d9134a0f54377856e806b248c21a4033803e00a600e80e88023188400f8081005200443ed862f065e15c2008c01101d2114c22484850066071408d846d0a8212bc42688d70bd603644914033859e114c23685410a0e144c16f8705090a114c46b86c5051a20ea014c01f004e0b3c229846d0a82141c1708079067615c2013c32d0c5d0086222844911b2126446e401f88c21952002c00308c2035c00281dd0a72273444281f906ce007c17e83f501420c8439884ef08c214e403f800308ee1caa00fc461000a2734001836701ae007c19583f4803f000c230853908ee0e42002c00300520d9c01380d708c2001401080330a52007c0fa860f06220cbc39840338066) (q (ReplayFast.packedGroup 6 0x3c3c8401986760032007c617062e18ea006c00d001e0bc43c9400f800a006428140058f26003c19a807f0e861e4c0078004800314a4000400380060682011c8190001008600185e6803f11c4000401d88c6000200dc2fd0001006600180fc802f0f8c0004015800617ea009c47b0001004600185f4801f0bec0004007800606da002c3350dd1000e0008011002602dc0078005000611d423b80070236048400f8017003a005432188ef0cae255c158893d03ba1bb401e8960800f003c00386e9002225c400e401184360064008801d000e003c37480850036143c0ff84c501ce024a00dc001000a001c007807f000611dc3a580b10e810046000800f000e227c4af83a3003a1ba40084019803a0004002800f000e01fc00184770dd2006c08d8007001e1ba443a40178002004c05b863a802b003c02785708027007400c800f000e1ba400a8013002e204c01340138002001400a800308ee006400f8007001e1ba403f8013027e006c08d8973043e185a00ac01f000e003c00286e90c86008400a401f801e15c200cc00f000e1ba400c801d003e15ac08f8970803f25cc08f859c803b001c31040198002000c003800f000a007c374802300fe11dc00e874b11220f2c00c824f0e89008e000821b003e000c002847711b5007e2cd812b003b001c007807f0e21003e19a833b0002185c003801d0a161414287852f110213943108077028e226432185eb001e00cc02c83c70ca2192c0408277059e1b0c18c8656803b001c2638620801f0004001800508ee11d403888c306f6255c0408129041e139c25f800e802f0004002800308ee1c6407540138002001c0ce8001025e000a008c8750242190a002c007000a003603f86e90e8500160008011001a0cec002400d800e1884000801101ee001c0018303000200343b28013000211ec224801101ea044c03d88e1002e067c011401380020cec1f280770c2e051c321400d8676185c49e8007002203dc00f800100220034208801d01ce004c23d84530492020200fc2270da5004e00083d1003a1204003801101ee039c00f83e500fa004c36c401f800e0c5c1b1851d0102141c01c8620801b003400ec0070dc6154c2f7401381de14743828361068a0202006c00100260044001800d0eca198445f826501ee007407280470f2a0d24384401d802203dc3c480810a8a012c3ca4013800224cc009813900f611ec2228007002203dc073801d0da6007c0458624803f0ffc4f5401d8aa617aa009c77901020004499801101ee1514009801d068219aa00ec0070682154c3694013905e20c41d5864a801b000400880f700190046000801f0002004401280b7067607f41008183000e12ec459819f00a603140408945070e212434640118002004c100819b000601ec238883f13c2001c00886c104ce0f9419d81fd03aa140c00e806f01860a2438381730286070c2ef4013800201ec1f2800308e21d940fe80290026140c07080668053000405b80810a8a000c03d826503fa02ac02e87e5000202dc2a2800304ce0f9400381eb003a1e543c5835d009a031c15286d30a9e134411280288027000410080250eca07f40c180c502ba00b441684dd0025009603180bb0a0500761e882690039007e0038003066a0c0a00ec0010f2211dc3db401b8daa1d2a00ac0010156001c03f800308ee1d2a006c01f000f000400182ef000201d4003802f000611dc19c82fd005600342a280150bfe2174128824f0082002c2fc868c802b000400182fd00561092006c00100060bf4003802f08ee00ac36b83e90bfe0cdc02240078002000c003844508c611d403d839f0cc204ac3474007800200ac00182fd06720b9c03a8337000e00c41de8731017a001427e800d003a006c02a400d90ba093401a800b0075001e0008003066e0b9c01582fd006e0b04000800305fa243c000802500060bc417e824d0e020034003822f0de204b400a40258002000c178807506720bf4020808f121e217415b80350bf2002c127886b12ba005200dc42b0792006c024401d80ae0074012879a80af1e9404387ac806f04542994035806a015c02d80370eb9016e00e80a880af1ed400e87a280ab1e8c3da80870f55014603b80ef074d012e2478358809318dc1a4864e808f1e4c13281bc808b000415d82c08087117447a8084807b183c16a80608073087c4a6402f800600ac01783370ea100be01e83e3000600bc19b8477000a03042ff885d007200ac19c8075032a194c346403d80060bbc00182f1000611dc1f185ff03fa0b9c1d980890a0500e60018477005600f401c83390c3d00f601e83e3000611dc0158463008614e40a7802f0bfe21743808075035201a4346404387c6118c001847705de00f435785fe805313ac014403b81a617e201bc7af061e1ed2007c00f02aa244420182b5109100d63de87b10ebd00c602b845b01f500be17780028053095415f402584b6181a010c3db0c0d007612e86068033096430340178076010a00ac6870b821b54048874d027a1d3a009c06d1181000632a806b00320cec0e2811b00260004014802f00d6006419d81c5008e1504257811b000200da009c04b0031000600c804b00320cd40d9862f004201ac0008459003a0a0c08d89948003004c014802100d621042a08507003a0a0c1bd825507de017c000894d04ea) (ReplayFast.packedGroup 3 0x700020ddc047808d007e00240328005000602cc09940038002023c04680050f2600041bb8065003e114400186bf02750016000808d00ca002c004808f008200fc26e802300c6004c00e8133085a094c0e784db00421e22000c00f0002007400b80128003005400780010f26006c3104001800a003c00680190f26006c3698011016a0004309855301de089c246811b023e19ac27681a5008616642448160801b0014007800d004a00041a5808080031e4c00d8613024218fc0008634804b005400787930036188400cc0ed00a1003e00280190582)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15096 : (runProg 6 (evenMask 217) (s15096,get4 s15096 0) p15096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h27 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h107 h110 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u12 := (R (R (R (R (R Z4810 u27 27) u56 56) u76 76) u91 91) u120 120)
  have u20 := (R (R (R (R (R Z5099 u27 27) u56 56) u84 84) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5478 u27 27) u56 56) u91 91) u107 107) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s15096 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7561 u44 44),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R Z1658 u94 94) u128 128),(R (R Z2769 u118 118) u125 125),(R (R Z5447 u27 27) u91 91)⟩,⟨(R (R Z490 u76 76) u90 90),Z1911,(R u62 (R u57 Z3125 57) 62),Z5609⟩,⟨(R Z810 u76 76),(R Z2289 u107 107),Z3677,(R (R Z5836 u56 56) u120 120)⟩,⟨(R u71 Z1161 71),(R u121 Z2544 121),Z5015,(R (R (R Z6819 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨Z267,(R Z7743 u28 28),Z267,Z267⟩,Z1724,Z2868,(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120)⟩,⟨Z635,(R u110 Z1968 110),(R (R Z3259 u125 125) u128 128),Z5686⟩,⟨(R u26 (R u20 Z879 20) 26),Z2334,Z3762,(R (R Z5867 u56 56) u120 120)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z2608 u118 118) u122 122),Z5233,(R (R (R Z6859 u4 4) u44 44) u68 68)⟩⟩,⟨⟨(R u71 Z331 71),Z1760,(R u57 Z2947 57),(R (R Z5495 u27 27) u91 91)⟩,⟨(R u110 Z693 110),(R Z2077 u120 120),Z3433,Z5736⟩,⟨(R u20 Z983 20),(R u43 Z2402 43),Z3859,(R (R Z6737 u4 4) u68 68)⟩,⟨Z1461,Z2649,Z5276,(R (R Z6883 u4 4) u68 68)⟩⟩,⟨⟨(R u65 Z422 65),Z1846,(R u121 Z3045 121),Z5540⟩,⟨(R u71 Z748 71),(R (R (R Z2159 u44 44) u46 46) u58 58),Z3568,(R (R Z5786 u56 56) u120 120)⟩,⟨Z1077,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3882,(R (R Z6779 u4 4) u68 68)⟩,⟨Z1589,Z2695,(R (R Z5421 u27 27) u91 91),(R Z7167 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7596 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z1689 65),(R u62 Z2781 62),(R (R Z5452 u27 27) u91 91)⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z1925,(R u62 Z3181 62),Z5626⟩,⟨(R u65 Z840 65),(R (R Z2293 u76 76) u107 107),Z3710,(R (R Z5844 u56 56) u120 120)⟩,⟨(R u71 Z1169 71),Z2560,Z5035,(R (R (R Z6839 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨Z287,(R Z7753 u28 28),Z287,Z287⟩,Z1735,(R Z2874 u120 120),(R (R Z5482 u27 27) u91 91)⟩,⟨(R Z649 u69 69),(R u71 Z2007 71),Z3317,(R (R Z5705 u56 56) u120 120)⟩,⟨(R (R Z911 u84 84) u90 90),(R u126 (R u110 Z2377 110) 126),Z3780,(R (R Z6715 u4 4) u68 68)⟩,⟨(R u121 Z1279 121),Z2619,(R (R Z5255 u56 56) u120 120),(R (R (R Z6865 u4 4) u44 44) u68 68)⟩⟩,⟨⟨(R u7 Z337 7),Z1764,(R u121 Z2957 121),(R (R Z5499 u27 27) u91 91)⟩,⟨(R u7 Z716 7),(R Z2082 u120 120),Z3445,(R (R Z5747 u56 56) u120 120)⟩,⟨Z1053,(R u43 Z2407 43),Z3864,(R (R Z6745 u4 4) u68 68)⟩,⟨Z1485,Z2662,Z5294,(R Z6995 u28 28)⟩⟩,⟨⟨(R u65 Z430 65),Z1861,(R (R (R Z3092 u44 44) u58 58) u64 64),Z5562⟩,⟨(R u12 Z770 12),Z2164,Z3591,Z5819⟩,⟨Z1108,Z2489,Z4933,(R (R Z6791 u4 4) u68 68)⟩,⟨(R Z1605 u91 91),(R (R Z2715 u84 84) u120 120),(R (R Z5427 u27 27) u91 91),(R Z7254 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7644 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z1698 65),Z2825,(R (R Z5458 u27 27) u91 91)⟩,⟨(R u12 Z547 12),Z1936,(R Z3232 u64 64),(R (R Z5640 u56 56) u120 120)⟩,⟨(R u65 Z849 65),Z2313,Z3733,(R (R Z5850 u56 56) u120 120)⟩,⟨(R u71 Z1175 71),(R Z2581 u58 58),Z5052,(R (R (R Z6843 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7767 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1750,(R u57 Z2939 57),(R (R Z5486 u27 27) u91 91)⟩,⟨Z657,(R u71 Z2016 71),Z3337,(R (R Z5714 u56 56) u120 120)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u126 (R u110 Z2386 110) 126),Z3806,(R (R Z6725 u4 4) u68 68)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2640,Z5264,(R (R Z6872 u4 4) u68 68)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1816 u67 67) u107 107),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R (R Z5503 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u7 Z725 7),(R u57 (R u43 Z2095 43) 57),Z3475,Z5762⟩,⟨Z1062,Z2441,Z3874,(R (R (R Z6754 u4 4) u28 28) u68 68)⟩,⟨(R (R Z1497 u94 94) u125 125),Z2666,(R (R Z5300 u56 56) u120 120),(R Z7049 u44 44)⟩⟩,⟨⟨(R u26 Z450 26),(R Z1869 u68 68),Z3105,Z5588⟩,⟨Z787,(R u110 Z2175 110),Z3619,(R (R Z5825 u56 56) u120 120)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z2505 u128 128),(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120),(R (R (R Z6802 u4 4) u44 44) u68 68)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z2731,(R (R Z5432 u27 27) u91 91),(R Z7446 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7692 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z1704 65),Z2863,(R (R Z5462 u27 27) u91 91)⟩,⟨(R Z620 u5 5),(R u110 Z1952 110),Z3255,Z5668⟩,⟨(R u65 Z856 65),(R Z2320 u46 46),Z3756,Z5859⟩,⟨Z1210,Z2590,(R (R Z5215 u27 27) u91 91),(R (R (R Z6847 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7848,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1755,(R u57 Z2943 57),(R (R Z5490 u27 27) u91 91)⟩,⟨(R u110 Z682 110),(R u71 Z2022 71),Z3378,(R (R Z5729 u56 56) u120 120)⟩,⟨(R (R Z969 u67 67) u91 91),(R u126 (R u110 Z2393 110) 126),Z3833,(R (R Z6732 u4 4) u68 68)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2645,Z5269,(R (R (R Z6878 u4 4) u44 44) u68 68)⟩⟩,⟨⟨(R u71 Z370 71),Z1821,(R u57 (R u43 Z3021 43) 57),Z5511⟩,⟨(R u71 Z740 71),(R u121 Z2128 121),Z3550,(R (R Z5776 u56 56) u120 120)⟩,⟨(R Z1072 u69 69),(R Z2452 u107 107),Z3878,(R (R (R Z6769 u4 4) u28 28) u68 68)⟩,⟨Z1581,(R u20 Z2681 20),(R (R Z5307 u56 56) u120 120),(R (R Z7133 u28 28) u44 44)⟩⟩,⟨⟨(R u26 Z459 26),(R Z1894 u5 5),(R (R Z3118 u122 122) u128 128),Z5602⟩,⟨Z804,(R u43 Z2207 43),Z3653,(R (R Z5832 u56 56) u120 120)⟩,⟨(R u7 Z1139 7),(R u121 Z2535 121),Z4977,(R (R (R Z6808 u4 4) u28 28) u68 68)⟩,⟨Z1649,Z2744,(R (R Z5439 u27 27) u91 91),(R Z7528 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7590 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z1663 1),(R (R Z2770 u118 118) u125 125),(R (R Z5448 u27 27) u91 91)⟩,⟨(R Z491 u90 90),Z1914,(R u62 (R u57 Z3129 57) 62),Z5611⟩,⟨(R u1 Z823 1),(R (R Z2290 u76 76) u107 107),Z3696,Z5838⟩,⟨(R u71 Z1163 71),(R u121 Z2550 121),Z5016,(R (R (R Z6829 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z7744 u28 28) u44 44),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1726,Z2869,(R (R Z5471 u27 27) u91 91)⟩,⟨Z644,Z1977,(R (R Z3260 u125 125) u128 128),Z5692⟩,⟨(R u26 Z882 26),Z2336,Z3763,(R (R Z5870 u56 56) u120 120)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z2610 u122 122),Z5236,(R (R Z6860 u4 4) u68 68)⟩⟩,⟨⟨(R u71 Z332 71),Z1761,(R (R u57 Z2948 57) u58 58),(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u110 Z696 110),Z2078,Z3437,Z5739⟩,⟨Z1023,Z2403,Z3860,(R (R (R Z6738 u4 4) u28 28) u68 68)⟩,⟨(R Z1469 u30 30),Z2658,Z5286,(R Z6982 u28 28)⟩⟩,⟨⟨(R u65 Z424 65),Z1847,(R u121 Z3046 121),Z5547⟩,⟨(R u71 Z749 71),(R (R Z2161 u46 46) u58 58),Z3569,(R (R Z5787 u56 56) u120 120)⟩,⟨(R Z1098 u30 30),(R (R (R Z2480 u44 44) u46 46) u64 64),Z4923,(R (R Z6780 u4 4) u68 68)⟩,⟨Z1595,Z2700,(R (R Z5424 u27 27) u91 91),(R Z7178 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7613,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z1692 65),(R u62 Z2789 62),(R (R Z5454 u27 27) u91 91)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z1928,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z5629 u56 56) u120 120)⟩,⟨(R u65 Z843 65),(R Z2294 u76 76),Z3712,Z5846⟩,⟨(R u71 Z1171 71),Z2567,Z5041,(R (R (R Z6840 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨Z289,(R Z7754 u28 28),Z289,Z289⟩,Z1741,(R Z2875 u120 120),(R (R Z5483 u27 27) u91 91)⟩,⟨Z652,(R u71 Z2010 71),Z3321,(R (R Z5706 u56 56) u120 120)⟩,⟨(R (R Z912 u84 84) u90 90),(R u126 (R u110 Z2380 110) 126),Z3782,(R (R Z6716 u4 4) u68 68)⟩,⟨(R u121 Z1280 121),Z2620,Z5258,(R (R Z6866 u4 4) u68 68)⟩⟩,⟨⟨(R u7 Z338 7),(R u43 Z1773 43),(R u121 Z2961 121),(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u7 Z720 7),Z2083,Z3446,Z5748⟩,⟨Z1056,(R u43 Z2413 43),Z3866,(R (R Z6746 u4 4) u68 68)⟩,⟨Z1490,Z2663,(R (R Z5295 u56 56) u120 120),(R Z6996 u28 28)⟩⟩,⟨⟨(R u65 Z431 65),(R Z1866 u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5569 u56 56) u120 120)⟩,⟨(R u12 Z771 12),(R u110 Z2167 110),Z3613,(R (R Z5820 u56 56) u120 120)⟩,⟨Z1114,(R u110 Z2493 110),(R (R Z4934 u56 56) u120 120),(R (R Z6793 u4 4) u68 68)⟩,⟨Z1606,(R (R Z2717 u84 84) u120 120),(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120),(R Z7256 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7647 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z1700 65),Z2836,(R (R Z5459 u27 27) u91 91)⟩,⟨(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),Z1937,(R Z3233 u64 64),Z5649⟩,⟨(R u65 Z851 65),(R Z2316 u46 46),Z3735,(R (R Z5851 u56 56) u120 120)⟩,⟨Z1182,(R Z2582 u58 58),(R (R Z5054 u56 56) u120 120),(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7768 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1752,(R u57 Z2940 57),(R (R Z5487 u27 27) u91 91)⟩,⟨Z663,(R u71 Z2018 71),Z3341,Z5715⟩,⟨(R (R Z966 u67 67) u84 84),(R u126 (R u110 Z2388 110) 126),Z3823,(R (R Z6726 u4 4) u68 68)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2642,(R (R Z5265 u56 56) u120 120),(R (R (R Z6874 u4 4) u44 44) u68 68)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1817 u67 67) u107 107),Z3018,(R (R Z5504 u27 27) u91 91)⟩,⟨(R u71 Z733 71),(R u121 Z2117 121),Z3519,(R (R Z5771 u56 56) u120 120)⟩,⟨Z1064,(R Z2448 u107 107),Z3875,(R (R (R Z6760 u4 4) u44 44) u68 68)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u20 Z2670 20),Z5301,(R Z7085 u28 28)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z1870 u68 68),Z3106,Z5592⟩,⟨Z794,Z2177,Z3620,Z5827⟩,⟨(R (R Z1127 u94 94) u118 118),(R u57 Z2509 57),(R (R Z4964 u27 27) u91 91),(R (R Z6804 u4 4) u68 68)⟩,⟨Z1637,Z2735,(R (R Z5435 u27 27) u91 91),(R Z7450 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R (R Z7737 u28 28) u44 44),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1712,Z2864,(R (R Z5463 u27 27) u91 91)⟩,⟨(R Z621 u5 5),(R u110 Z1955 110),Z3256,Z5680⟩,⟨Z864,(R u110 Z2323 110),Z3758,(R (R Z5860 u56 56) u120 120)⟩,⟨Z1222,Z2596,(R (R Z5216 u27 27) u91 91),(R (R Z6856 u4 4) u68 68)⟩⟩,⟨⟨(R u71 Z321 71),Z1757,(R u57 Z2944 57),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u110 Z685 110),(R u71 Z2023 71),Z3382,Z5730⟩,⟨(R u20 Z971 20),(R u126 (R u110 Z2394 110) 126),Z3835,(R (R Z6733 u4 4) u68 68)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2646,Z5272,(R (R (R Z6879 u4 4) u44 44) u68 68)⟩⟩,⟨⟨(R u1 Z392 1),Z1824,(R u57 Z3029 57),Z5534⟩,⟨(R u71 Z742 71),(R Z2131 u107 107),Z3563,(R (R Z5780 u56 56) u120 120)⟩,⟨(R Z1074 u69 69),(R Z2453 u107 107),Z3879,(R (R Z6771 u4 4) u68 68)⟩,⟨Z1582,(R u20 Z2682 20),Z5308,(R Z7134 u28 28)⟩⟩,⟨⟨(R u26 Z460 26),Z1903,(R (R Z3119 u122 122) u128 128),Z5604⟩,⟨(R Z806 u76 76),Z2280,Z3665,Z5833⟩,⟨(R u7 Z1141 7),(R u121 Z2538 121),Z4978,(R (R (R Z6814 u4 4) u44 44) u68 68)⟩,⟨(R (R Z1654 u94 94) u128 128),Z2761,(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120),(R Z7530 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7592 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z1666 1),(R u62 Z2777 62),(R (R Z5450 u27 27) u91 91)⟩,⟨(R (R Z492 u76 76) u90 90),(R Z1919 u69 69),(R u62 (R u57 Z3130 57) 62),Z5613⟩,⟨(R u1 Z825 1),(R (R Z2291 u76 76) u107 107),Z3707,(R (R Z5840 u56 56) u120 120)⟩,⟨(R u71 Z1165 71),(R u121 Z2551 121),(R (R Z5018 u56 56) u120 120),(R (R (R Z6835 u4 4) u44 44) u68 68)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z7751 u28 28),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1729,(R Z2872 u120 120),(R (R Z5472 u27 27) u91 91)⟩,⟨(R Z646 u69 69),(R u7 Z1986 7),(R (R Z3261 u125 125) u128 128),(R (R Z5699 u56 56) u120 120)⟩,⟨Z897,Z2339,Z3776,(R Z6551 u28 28)⟩,⟨Z1235,(R (R Z2611 u118 118) u122 122),Z5237,(R (R Z6861 u4 4) u68 68)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1762,(R u121 Z2955 121),(R (R Z5497 u27 27) u91 91)⟩,⟨(R Z699 u94 94),(R Z2080 u120 120),Z3439,(R (R Z5740 u56 56) u120 120)⟩,⟨Z1032,Z2404,Z3861,(R (R Z6741 u4 4) u68 68)⟩,⟨(R Z1472 u30 30),Z2660,Z5288,(R Z6993 u28 28)⟩⟩,⟨⟨(R u65 Z427 65),Z1852,(R u121 Z3055 121),(R (R Z5548 u56 56) u120 120)⟩,⟨(R u71 Z751 71),(R (R (R Z2162 u44 44) u46 46) u58 58),Z3570,Z5817⟩,⟨Z1103,(R u110 Z2484 110),Z4927,(R (R (R Z6783 u4 4) u28 28) u68 68)⟩,⟨(R Z1600 u91 91),Z2706,(R (R Z5425 u27 27) u91 91),(R Z7192 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7625,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z1694 65),(R u62 Z2790 62),(R (R Z5456 u27 27) u91 91)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z1930,Z3211,Z5631⟩,⟨(R u65 Z845 65),Z2295,Z3713,(R (R Z5847 u56 56) u120 120)⟩,⟨(R u71 Z1172 71),Z2572,(R (R Z5044 u56 56) u120 120),(R (R (R Z6841 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨Z290,(R (R Z7764 u28 28) u44 44),Z290,Z290⟩,Z1744,(R Z2876 u120 120),(R (R Z5484 u27 27) u91 91)⟩,⟨Z653,(R u71 Z2012 71),Z3326,Z5710⟩,⟨(R (R Z914 u84 84) u90 90),(R u126 (R u110 Z2382 110) 126),Z3783,(R (R (R Z6721 u4 4) u28 28) u68 68)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2623,Z5261,(R (R Z6867 u4 4) u68 68)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1813 u67 67) u107 107),(R u121 Z2962 121),(R (R Z5501 u27 27) u91 91)⟩,⟨(R u7 Z722 7),(R u57 (R u43 Z2086 43) 57),Z3451,(R (R Z5750 u56 56) u120 120)⟩,⟨Z1058,Z2435,Z3868,(R (R Z6750 u4 4) u68 68)⟩,⟨(R (R Z1495 u94 94) u125 125),Z2664,Z5296,(R (R Z6997 u28 28) u44 44)⟩⟩,⟨⟨Z436,(R Z1867 u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5574 u56 56) u120 120)⟩,⟨(R u12 Z777 12),Z2171,Z3615,Z5821⟩,⟨(R (R Z1124 u94 94) u118 118),(R u110 Z2495 110),Z4935,(R (R Z6795 u4 4) u68 68)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2718 u84 84) u120 120),(R (R Z5429 u27 27) u91 91),(R Z7359 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7648 u28 28) u44 44),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z1701 65),(R Z2848 u56 56),(R (R Z5460 u27 27) u91 91)⟩,⟨Z599,(R Z1945 u46 46),(R Z3234 u64 64),(R (R Z5650 u56 56) u120 120)⟩,⟨(R u65 Z853 65),(R Z2318 u46 46),Z3737,(R (R Z5854 u56 56) u120 120)⟩,⟨(R u20 Z1193 20),(R Z2585 u58 58),(R (R Z5210 u27 27) u91 91),(R (R (R Z6845 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z7825,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1753,(R u57 Z2941 57),(R (R Z5488 u27 27) u91 91)⟩,⟨(R (R Z675 u30 30) u46 46),(R u71 Z2019 71),Z3372,Z5726⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u126 (R u110 Z2390 110) 126),Z3824,(R (R (R Z6727 u4 4) u44 44) u68 68)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2643,Z5266,(R (R Z6875 u4 4) u68 68)⟩⟩,⟨⟨(R u71 Z368 71),Z1818,(R u57 Z3019 57),(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u71 Z736 71),(R u121 Z2119 121),Z3524,Z5772⟩,⟨Z1067,(R Z2449 u107 107),Z3876,(R (R Z6762 u4 4) u68 68)⟩,⟨Z1553,(R u20 Z2675 20),Z5302,(R Z7091 u44 44)⟩⟩,⟨⟨(R u12 Z453 12),Z1871,Z3107,(R (R Z5595 u56 56) u120 120)⟩,⟨Z798,(R u110 Z2180 110),Z3632,(R (R Z5829 u56 56) u120 120)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u57 Z2512 57),Z4975,(R (R Z6805 u4 4) u68 68)⟩,⟨Z1638,Z2740,(R (R Z5436 u27 27) u91 91),(R Z7512 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z7738 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1717,Z2865,(R (R Z5468 u27 27) u91 91)⟩,⟨Z628,Z1957,Z3257,Z5681⟩,⟨(R u26 Z869 26),(R u110 Z2326 110),Z3759,(R (R Z5861 u56 56) u120 120)⟩,⟨(R (R Z1230 u84 84) u120 120),Z2602,(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120),(R (R Z6857 u4 4) u68 68)⟩⟩,⟨⟨(R u71 Z322 71),Z1758,(R u57 Z2945 57),(R (R Z5492 u27 27) u91 91)⟩,⟨(R u110 Z687 110),Z2041,Z3384,Z5734⟩,⟨(R u20 Z974 20),(R u110 Z2396 110),Z3854,(R (R Z6734 u4 4) u68 68)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z2647,Z5273,(R (R Z6881 u4 4) u68 68)⟩⟩,⟨⟨(R u65 Z415 65),Z1830,(R u57 (R u43 Z3030 43) 57),Z5535⟩,⟨(R u71 Z745 71),Z2136,Z3564,(R (R Z5783 u56 56) u120 120)⟩,⟨(R Z1075 u69 69),Z2463,Z3880,(R (R Z6774 u4 4) u68 68)⟩,⟨Z1583,(R u20 Z2686 20),(R (R Z5310 u56 56) u120 120),(R Z7136 u28 28)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z1905,(R (R Z3120 u122 122) u128 128),(R (R Z5605 u56 56) u120 120)⟩,⟨(R Z807 u76 76),Z2282,Z3668,Z5834⟩,⟨(R u7 Z1146 7),(R u121 Z2541 121),Z4991,(R (R Z6816 u4 4) u68 68)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z2766 u118 118) u125 125),(R (R Z5443 u27 27) u91 91),(R Z7542 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z7595 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z1672 1),(R u62 Z2780 62),(R (R (R (R Z5451 u27 27) u56 56) u91 91) u120 120)⟩,⟨Z493,(R Z1920 u69 69),(R u62 (R u57 Z3131 57) 62),(R (R Z5614 u56 56) u120 120)⟩,⟨(R u1 Z827 1),(R (R Z2292 u76 76) u107 107),Z3708,Z5842⟩,⟨(R u71 Z1167 71),Z2556,Z5029,(R (R Z6837 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7752 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1730,(R Z2873 u120 120),(R (R Z5481 u27 27) u91 91)⟩,⟨(R Z647 u69 69),(R u7 Z1993 7),(R Z3263 u125 125),(R (R Z5702 u56 56) u120 120)⟩,⟨Z909,(R Z2347 u125 125),Z3778,(R (R Z6713 u4 4) u68 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z2612 u118 118) u122 122),Z5243,(R (R Z6864 u4 4) u68 68)⟩⟩,⟨⟨Z334,Z1763,(R u121 Z2956 121),(R (R Z5498 u27 27) u91 91)⟩,⟨(R u7 Z714 7),(R Z2081 u120 120),Z3441,Z5742⟩,⟨(R Z1046 u5 5),Z2405,Z3863,(R (R (R Z6744 u4 4) u44 44) u68 68)⟩,⟨Z1484,Z2661,(R (R Z5289 u56 56) u120 120),(R Z6994 u28 28)⟩⟩,⟨⟨(R u65 Z428 65),Z1858,Z3071,Z5550⟩,⟨Z758,(R u110 Z2163 110),Z3589,Z5818⟩,⟨Z1105,Z2487,Z4932,(R (R (R Z6789 u4 4) u44 44) u68 68)⟩,⟨(R Z1604 u91 91),(R (R Z2714 u84 84) u120 120),(R (R Z5426 u27 27) u91 91),(R (R Z7253 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7626,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u65 Z1695 65),(R u62 Z2792 62),(R (R Z5457 u27 27) u91 91)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z1931,Z3231,Z5639⟩,⟨(R u65 Z847 65),Z2310,Z3715,Z5848⟩,⟨(R u71 Z1174 71),Z2579,(R (R Z5048 u56 56) u120 120),(R (R (R Z6842 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨Z292,(R Z7766 u28 28),Z292,Z292⟩,Z1746,(R u57 Z2938 57),(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120)⟩,⟨Z654,(R u71 Z2013 71),Z3333,Z5713⟩,⟨(R (R Z916 u84 84) u90 90),(R u126 (R u110 Z2384 110) 126),Z3801,(R (R Z6723 u4 4) u68 68)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2632,Z5262,(R (R Z6869 u4 4) u68 68)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1815 u67 67) u107 107),(R u121 Z2963 121),(R (R Z5502 u27 27) u91 91)⟩,⟨(R u7 Z723 7),(R u57 Z2089 57),Z3454,(R (R Z5751 u56 56) u120 120)⟩,⟨Z1060,Z2437,Z3873,(R (R Z6751 u4 4) u68 68)⟩,⟨(R (R Z1496 u94 94) u125 125),Z2665,Z5299,(R Z6998 u28 28)⟩⟩,⟨⟨Z440,(R Z1868 u68 68),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z5578 u56 56) u120 120)⟩,⟨Z782,(R u110 Z2173 110),Z3616,Z5824⟩,⟨(R Z1125 u118 118),Z2498,(R (R Z4952 u27 27) u91 91),(R (R (R Z6796 u4 4) u28 28) u68 68)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z2719,(R (R Z5430 u27 27) u91 91),(R Z7407 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7649 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z1703 65),Z2862,(R (R (R (R Z5461 u27 27) u56 56) u91 91) u120 120)⟩,⟨Z609,Z1951,Z3254,Z5664⟩,⟨(R u65 Z854 65),(R Z2319 u46 46),Z3739,(R (R Z5857 u56 56) u120 120)⟩,⟨(R Z1206 u56 56),Z2589,(R (R Z5211 u27 27) u91 91),(R (R (R Z6846 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7826,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1754,(R u57 Z2942 57),(R (R Z5489 u27 27) u91 91)⟩,⟨(R (R Z676 u30 30) u46 46),(R u71 Z2021 71),Z3376,Z5728⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u126 (R u110 Z2391 110) 126),Z3830,(R (R Z6731 u4 4) u68 68)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z2644,Z5267,(R (R Z6876 u4 4) u68 68)⟩⟩,⟨⟨(R u71 Z369 71),Z1819,(R u57 Z3020 57),(R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u71 Z739 71),(R u121 Z2126 121),Z3531,Z5775⟩,⟨(R Z1070 u69 69),(R Z2450 u107 107),Z3877,(R (R Z6764 u4 4) u68 68)⟩,⟨Z1557,(R u20 Z2676 20),(R (R Z5304 u56 56) u120 120),(R Z7128 u28 28)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z1879,Z3117,Z5601⟩,⟨Z800,(R Z2186 u122 122),Z3635,Z5831⟩,⟨(R u7 Z1135 7),(R u57 Z2518 57),(R (R Z4976 u56 56) u120 120),(R (R Z6807 u4 4) u68 68)⟩,⟨Z1640,Z2741,(R (R Z5438 u27 27) u91 91),(R Z7524 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7742 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1723,Z2866,(R (R Z5469 u27 27) u91 91)⟩,⟨Z631,(R u110 Z1961 110),(R (R Z3258 u125 125) u128 128),Z5683⟩,⟨(R u26 (R u20 Z875 20) 26),Z2332,Z3760,(R (R Z5866 u56 56) u120 120)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z2607 u118 118) u122 122),(R (R Z5220 u27 27) u91 91),(R (R Z6858 u4 4) u68 68)⟩⟩,⟨⟨(R u71 Z330 71),Z1759,(R u57 Z2946 57),(R (R Z5493 u27 27) u91 91)⟩,⟨(R u110 Z691 110),Z2052,Z3388,(R (R Z5735 u56 56) u120 120)⟩,⟨(R u20 Z977 20),Z2401,Z3858,(R (R Z6735 u4 4) u68 68)⟩,⟨Z1447,Z2648,(R (R Z5274 u56 56) u120 120),(R (R Z6882 u4 4) u68 68)⟩⟩,⟨⟨(R u65 Z421 65),(R Z1839 u44 44),(R u57 (R u43 Z3032 43) 57),(R (R Z5539 u56 56) u120 120)⟩,⟨(R u71 Z746 71),(R (R (R Z2157 u44 44) u46 46) u58 58),Z3566,Z5784⟩,⟨Z1076,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3881,(R (R Z6777 u4 4) u68 68)⟩,⟨Z1588,Z2694,(R (R Z5420 u27 27) u91 91),(R Z7163 u44 44)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z1909,(R (R Z3123 u122 122) u128 128),Z5607⟩,⟨(R Z809 u76 76),Z2285,Z3675,(R (R Z5835 u56 56) u120 120)⟩,⟨(R u71 Z1158 71),(R u121 Z2542 121),Z5010,(R (R Z6817 u4 4) u68 68)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z2767 u118 118) u125 125),(R (R Z5446 u27 27) u91 91),(R Z7557 u44 44)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15096 ok15096)
