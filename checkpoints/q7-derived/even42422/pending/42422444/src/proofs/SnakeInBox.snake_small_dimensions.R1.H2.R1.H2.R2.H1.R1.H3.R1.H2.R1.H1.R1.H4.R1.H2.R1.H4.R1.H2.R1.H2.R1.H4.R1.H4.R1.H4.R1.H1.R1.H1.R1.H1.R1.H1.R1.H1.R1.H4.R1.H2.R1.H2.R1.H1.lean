import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s33570 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3440993) (lf 548871) (lf 548871)) (node (lf 10994520702000933650442) (lf 105563585773596) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1062970472298815690) (lf 9371972922318135263308) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136355080093896) (lf 8191075027137100775446) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302667) (lf 900805692213133323) (lf 1302667) (lf 1302667)) (node (lf 1532083) (lf 112155958018088) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632852) (lf 136354877866086) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811059) (lf 8781623065464292442182) (lf 811059) (lf 811059))) (node (node (lf 12416458901) (lf 1053944574500093963) (lf 12416458901) (lf 12416458901)) (node (lf 11732696719070832476190) (lf 136347495612468) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1810589) (lf 84672461881366) (lf 1810589) (lf 1810589)) (lf 2089087)) (node (node (lf 35736342749213) (lf 139647037456470) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217785703672605851654) (lf 123158187999296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442787) (lf 111062486171696) (lf 15772442787) (lf 15772442787)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906201741) (lf 8412670146501176623132) (lf 15906201741) (lf 15906201741)) (node (lf 14966989007) (lf 8486511196778003169364) (lf 14966989007) (lf 14966989007)) (node (lf 131407411962059) (lf 8560181050895361425440) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436219409) (lf 10470088732) (lf 5436219409) (lf 5436219409)) (node (lf 16577405095) (lf 704552) (lf 16577405095) (lf 16577405095)) (node (lf 103367511405016791359471638) (lf 16443064362) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 958565)) (node (node (lf 12550643867) (lf 954873081225707592) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 7527136375461634375738) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 114359544709146) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 17249067233)) (node (node (lf 12953329821) (lf 1117019160485757030) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874311) (lf 8265096218100487585864) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041039229092) (lf 122058542137406) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440955))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 9150593952646429409308) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1026943867054456918) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906676941) (lf 8781587019075087368230) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 139646432772107) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 1008908577555300404) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762026697) (lf 134705745166440) (lf 136903762026697) (lf 136903762026697)) (lf 17114783975)) (node (node (lf 86322065875085) (lf 13691314252) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545760) (lf 12482953274) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025212121) (lf 93469494558756) (lf 123710025212121) (lf 123710025212121)) (lf 3350935)) (node (node (lf 12013838499) (lf 864776894657396764) (lf 12013838499) (lf 12013838499)) (node (lf 127557846040777) (lf 8486529204579442917448) (lf 127557846040777) (lf 127557846040777)) (node (lf 128108608643239) (lf 130855843250256) (lf 128108608643239) (lf 128108608643239)) (lf 3211591))) (node (node (node (lf 112709673787525) (lf 3539327) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452263) (lf 139646432870440) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 125359358771296) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452495) (lf 1071965575314260038) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295474325) (lf 425995) (lf 14295474325) (lf 14295474325)) (node (lf 12953559227) (lf 1008918473160097844) (lf 12953559227) (lf 12953559227)) (node (lf 122060556353738) (lf 111060070252556) (lf 122060556353738) (lf 122060556353738)) (lf 1007675)) (node (node (lf 2080595991) (lf 14227767307) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 109964048269376) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 111061815083046) (lf 1859683) (lf 1859683)) (lf 3211543)) (node (node (lf 125355399856260) (lf 1035913683047710748) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498665) (lf 936849886958714892) (lf 57731273498665) (lf 57731273498665)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 109961632350236) (lf 12550758563) (lf 12550758563)) (node (lf 1062970472097464460) (lf 9371999943915899535436) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 61030211084363) (lf 8781623039076013375510) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433735) (lf 954848891969896476) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 1144026463994478632) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 139653681234026) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007267) (lf 8781695128555888640080) (lf 2007267) (lf 2007267))) (node (node (lf 101165808402580) (lf 1144016568994218042) (lf 101165808402580) (lf 101165808402580)) (node (lf 140200686117051) (lf 15033172020) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832804045) (lf 10066886678) (lf 14832804045) (lf 14832804045)) (lf 14093884496544902398014)) (node (node (lf 53328528777233) (lf 15033524320) (lf 53328528777233) (lf 53328528777233)) (node (lf 127007083520195) (lf 9150611986836148224064) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930430971973) (lf 12752191550) (lf 59930430971973) (lf 59930430971973)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 15906250893) (lf 9150539909450900865052) (lf 15906250893) (lf 15906250893)) (node (lf 16040714443) (lf 8634103163766457532500) (lf 16040714443) (lf 16040714443)) (node (lf 1071986469458690218) (lf 7305703376888051138596) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879587985) (lf 1144000075715018763) (lf 11879587985) (lf 11879587985)) (node (lf 16577454231) (lf 1117015860944044072) (lf 16577454231) (lf 16577454231)) (node (lf 48934106603593) (lf 2007108) (lf 48934106603593) (lf 48934106603593)) (lf 2007269)) (node (node (lf 6862900449933387776138) (lf 1035937874518523976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187619047604256) (lf 109963645616186) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862863) (lf 93469226123296) (lf 140202833862863) (lf 140202833862863)) (lf 17248821441)) (node (node (lf 123708011454621) (lf 15704612970) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745221) (lf 9150539933640156676168) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 14496235588) (lf 1892455) (lf 1892455)) (lf 3277119))) (node (node (node (lf 221195) (lf 3375485) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 9371972895929856196636) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 1117015860944044118) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438324327) (lf 1044936280029069354) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 29139004465171) (lf 109960223064116) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104749883086422042) (lf 1144016568389681204) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272265) (lf 1103509466550960216) (lf 15101272265) (lf 15101272265)) (lf 13872496543863466164312)) (node (node (lf 88521223348365) (lf 1144026463994478599) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 125356808634426) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 108862657576996) (lf 141302345490641) (lf 141302345490641)) (lf 3195149)) (node (node (lf 15235080355) (lf 1008892084880736284) (lf 15235080355) (lf 15235080355)) (node (lf 13893214411) (lf 126457259802696) (lf 13893214411) (lf 13893214411)) (node (lf 128108608413863) (lf 130856782774366) (lf 128108608413863) (lf 128108608413863)) (lf 3342663))) (node (node (node (lf 10537246853) (lf 112159246352395) (lf 10537246853) (lf 10537246853)) (node (lf 35737416572945) (lf 1008908577555300392) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728707) (lf 128657893703776) (lf 1728707) (lf 1728707)) (node (lf 1076488969238724782) (lf 1071971072872398928) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1237015) (lf 139646432870411) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 1144026463994478644) (lf 12953559197) (lf 12953559197)) (node (lf 122059885199514) (lf 82473304375316) (lf 122059885199514) (lf 122059885199514)) (lf 1711434936395595868)) (node (node (lf 6375596055) (lf 1144030862645379156) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 112163071557696) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 127554489745446) (lf 7181492323) (lf 7181492323)) (lf 3326231)) (node (node (lf 88859811084653856798556166) (lf 7084387479601361141788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 1053954470104973388) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500738633) (lf 828752501322055700) (lf 66527500738633) (lf 66527500738633)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 129205167022243) (lf 8412634117704157593628) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 1008922871206690900) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261609034) (lf 7674611231267590848538) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695919) (lf 1008892084880637959) (lf 1695919) (lf 1695919)) (node (lf 11363716796102272647188) (lf 1053958868151468072) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098999269653364884) (lf 16442818572) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023635)) (node (node (lf 118759605141652) (lf 105562176667712) (lf 118759605141652) (lf 118759605141652)) (node (lf 12819325103) (lf 1117018059967332404) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001999) (lf 118757322850326) (lf 53332690001999) (lf 53332690001999)) (lf 140204310257855)) (node (node (lf 10625756950164884652048) (lf 15301927012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035937878814244998) (lf 9371999937318829768768) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 107598678076773038304280644) (lf 14497022040) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877965000868) (lf 1035913683047989276) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8781650092566125297862) (lf 126458065109076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 828755801064947750) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 9060401192) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675349635222) (lf 15704342568) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426882121) (lf 16443441240) (lf 66526426882121) (lf 66526426882121)) (lf 8121147495)) (node (node (lf 15944730714125) (lf 13422362635) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 112162668904506) (lf 141300197744817) (lf 141300197744817)) (node (lf 1144037465621381278) (lf 10737975328) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3195139)) (node (node (lf 8265006124671624773776) (lf 16643981323) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119311039013063) (lf 13422477384) (lf 119311039013063) (lf 119311039013063)) (node (lf 57731273252903) (lf 118760544075846) (lf 57731273252903) (lf 57731273252903)) (lf 3408193))) (node (node (node (lf 1269899) (lf 3473789) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 9371999917527620468764) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322191048) (lf 1144039658134208598) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826438291535) (lf 104465953226814) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801187861) (lf 116553870114827) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 1144019866924613684) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967087307) (lf 84671790792716) (lf 14967087307) (lf 14967087307)) (lf 141303956185305)) (node (node (lf 8117414157133615939732) (lf 1008922873824018516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 128655343566906) (lf 13624729795) (lf 13624729795)) (node (lf 141302345441489) (lf 127554355527716) (lf 141302345441489) (lf 141302345441489)) (lf 3162383)) (node (node (lf 1351717) (lf 1144000075715117084) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 139651399532616) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266394278) (lf 828747003226963980) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244363))) (node (node (node (lf 7526974222789667537028) (lf 85764591550471) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460881) (lf 918839882200645672) (lf 12953460881) (lf 12953460881)) (node (lf 51132995625029) (lf 126459138850916) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007735) (lf 972881979022803006) (lf 1007735) (lf 1007735))) (node (node (lf 10256777031044682629126) (lf 954865384644313146) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244511) (lf 1035944469373550644) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321693) (lf 12349243412) (lf 6510321693) (lf 6510321693)) (lf 2105533)) (node (node (lf 12819112095) (lf 125351037157383) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 116561118134336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 11409063978) (lf 15504023779) (lf 15504023779)) (lf 3391773)) (node (node (lf 15503581351) (lf 8264979100320919928860) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114947084) (lf 8412724216084984234060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835916005) (lf 891813891221798932) (lf 136904835916005) (lf 136904835916005)) (lf 3424599)))) (node (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 15906250923) (lf 9150503880653881835548) (lf 15906250923) (lf 15906250923)) (node (lf 7449731143) (lf 14227783764) (lf 7449731143) (lf 7449731143)) (node (lf 109412288176132714901618730) (lf 7674755346455666966554) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288473613) (lf 1035913685262712860) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 123151745466408) (lf 12819308711) (lf 12819308711)) (node (lf 48934106488855) (lf 16442982432) (lf 48934106488855) (lf 48934106488855)) (lf 1728691)) (node (node (lf 102815008792731) (lf 12885426187) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551866527) (lf 1144042956669141044) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701855) (lf 12349292570) (lf 69825498701855) (lf 69825498701855)) (lf 1153061708849987774)) (node (node (lf 123705863954589) (lf 1144039658738401380) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453701) (lf 8265060189303468556360) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304034852) (lf 12751241278) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3506485))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 1062952877964951692) (lf 1144000075715493916) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 53331750395921) (lf 9371999948313946046548) (lf 53331750395921) (lf 53331750395921)) (node (lf 1639370194860933196) (lf 1044936279760633894) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 12013707411) (lf 327691) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 864793387331960884) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 1103469879568367636) (lf 66526963769417) (lf 66526963769417)) (lf 7986798679)) (node (node (lf 10478164982626875817996) (lf 954875276826345483) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197695665) (lf 116560715481146) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 118757993938976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3285391)) (node (node (lf 6644080675) (lf 17046790270) (lf 6644080675) (lf 6644080675)) (node (lf 1044953874766045382) (lf 8634085142770878251080) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 108203214782563847118798886) (lf 114362765934666) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567))) (node (node (node (lf 9887580933094851559428) (lf 3383707) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 102258474123304) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 1117021358502264918) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 131407411994831) (lf 130854232637508) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10537312403) (lf 125351036878859) (lf 10537312403) (lf 10537312403)) (node (lf 855787295844221082) (lf 13422362676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967005387) (lf 96766418878476) (lf 14967005387) (lf 14967005387)) (lf 9445854497302812229816)) (node (node (lf 2214846491) (lf 1053958870097805396) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 139650460008506) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005191840) (lf 12349390886) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3293455)) (node (node (lf 55528894308389) (lf 918820090991247388) (lf 55528894308389) (lf 55528894308389)) (node (lf 15772246211) (lf 8412670172889455689804) (lf 15772246211) (lf 15772246211)) (node (lf 9076870067985174806694) (lf 828755799320117260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125))) (node (node (node (lf 1187975) (lf 837755301658050588) (lf 1187975) (lf 1187975)) (node (lf 3557187619) (lf 954873077803057192) (lf 3557187619) (lf 3557187619)) (node (lf 51133264076821) (lf 136354743648356) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007715) (lf 8560226107782356140102) (lf 1007715) (lf 1007715))) (node (node (lf 14563860629) (lf 102260353220619) (lf 14563860629) (lf 14563860629)) (node (lf 69823216705583) (lf 123151745466420) (lf 69823216705583) (lf 69823216705583)) (node (lf 12839366271999003951132) (lf 114359142055956) (lf 12839366271999003951132) (lf 12839366271999003951132)) (lf 1941725)) (node (node (lf 14966579355) (lf 1106006) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 12885606464) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772475619) (lf 12349472816) (lf 15772475619) (lf 15772475619)) (lf 3522845)) (node (node (lf 57727649128487) (lf 7527136358968959959068) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 9150593979034708475980) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129425608) (lf 1071957876316946452) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3318163))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 9371810766343270563868) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990906280989769868) (lf 126457528238156) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136355080077512) (lf 8191102048734865047574) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433739) (lf 918820094950866972) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 1008918473160097832) (lf 1466531) (lf 1466531)) (node (lf 102762974708232082422267924) (lf 139653412798566) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 679987) (lf 8560289158177139441734) (lf 679987) (lf 679987))) (node (node (lf 14563942549) (lf 12483354682) (lf 14563942549) (lf 14563942549)) (node (lf 12953575611) (lf 139646433148980) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 87970996813846) (lf 15101305045) (lf 15101305045)) (lf 69826438225983)) (node (node (lf 53328528793629) (lf 139646433148939) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217821732469624815622) (lf 9150593972437638709312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8634112179769926238370) (lf 114361021104176) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309863))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 11879620749) (lf 8486457122796149047324) (lf 11879620749) (lf 11879620749)) (node (lf 16040730831) (lf 123159530176596) (lf 16040730831) (lf 16040730831)) (node (lf 131407411962027) (lf 8781541979780278698016) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715085) (lf 10469212171) (lf 10805715085) (lf 10805715085)) (node (lf 12819259559) (lf 136347495612456) (lf 12819259559) (lf 12819259559)) (node (lf 103367511432038939215052822) (lf 16443113520) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 958549)) (node (node (lf 10671579283) (lf 109960223178824) (lf 10671579283) (lf 10671579283)) (node (lf 35738356162593) (lf 8412580091001303466042) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321423) (lf 127553684439066) (lf 15101321423) (lf 15101321423)) (lf 17249067201)) (node (node (lf 15100813469) (lf 1144040758250029158) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745223) (lf 8412670170690432434248) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099005867797004452) (lf 13288128580) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3473723))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 9371954881531346681884) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 1035951066443415638) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941733) (lf 8191327237512327004198) (lf 1941733) (lf 1941733))) (node (node (lf 14161240211) (lf 102263641554996) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 1026922976333217844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564368585) (lf 127555697860712) (lf 14564368585) (lf 14564368585)) (lf 2089207)) (node (node (lf 103914386186389) (lf 13690830859) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595480224) (lf 8412724206189379584058) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025212113) (lf 96768029491236) (lf 123710025212113) (lf 123710025212113)) (lf 3449251)) (node (node (lf 15235063971) (lf 918820090991149084) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 125357748158536) (lf 1663051) (lf 1663051)) (node (lf 131407277777095) (lf 122060286967896) (lf 131407277777095) (lf 131407277777095)) (lf 3227975))) (node (node (node (lf 10537279629) (lf 85770966892555) (lf 10537279629) (lf 10537279629)) (node (lf 16040583343) (lf 864793387331960872) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 9150612004428334268512) (lf 1745107) (lf 1745107)) (node (lf 140203773452463) (lf 936859785516154954) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408773) (lf 1138740) (lf 14295408773) (lf 14295408773)) (node (lf 1548475) (lf 1035940071326974004) (lf 1548475) (lf 1548475)) (node (lf 122060556353690) (lf 114358605185036) (lf 122060556353690) (lf 122060556353690)) (lf 1007725)) (node (node (lf 4228112411) (lf 14228217940) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 9150485886046581620800) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 114360350015526) (lf 6913040483) (lf 6913040483)) (lf 3227927)) (node (node (lf 1368103) (lf 10469408796) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 9371900864724097204300) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500755017) (lf 1044936278015803404) (lf 66527500755017) (lf 66527500755017)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 15771984035) (lf 7822338307344378200092) (lf 15771984035) (lf 15771984035)) (node (lf 1062970472298815628) (lf 136353133035596) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 61030211084331) (lf 828750302701420570) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695879) (lf 954848888546885643) (lf 1695879) (lf 1695879)) (node (lf 29140480991253) (lf 116554004594728) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269854716114) (lf 9372063010803357253738) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2007251)) (node (node (lf 118757994446996) (lf 1144016568389681163) (lf 118757994446996) (lf 118757994446996)) (node (lf 12953575599) (lf 1117015860944044084) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 108861718052886) (lf 14832803997) (lf 14832803997)) (lf 141304358953199)) (node (node (lf 53330676293661) (lf 1117015861950873696) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 9371972915721065496640) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930430971941) (lf 1507396) (lf 59930430971941) (lf 59930430971941)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 12684927117) (lf 9371900838335818137628) (lf 12684927117) (lf 12684927117)) (node (lf 14966972615) (lf 125358553464916) (lf 14966972615) (lf 14966972615)) (node (lf 1071986469458493610) (lf 936849888569327652) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027071633) (lf 109960223064104) (lf 14027071633) (lf 14027071633)) (node (lf 855785096216887446) (lf 15301640232) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526426882133) (lf 16443293766) (lf 66526426882133) (lf 66526426882133)) (lf 2007253)) (node (node (lf 1286173) (lf 1053952273028038728) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 7822338323837052616762) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862815) (lf 96767761055776) (lf 140202833862815) (lf 140202833862815)) (lf 1157564758855778496)) (node (node (lf 15100813457) (lf 1117021359509012586) (lf 15100813457) (lf 15100813457)) (node (lf 57730333810761) (lf 9371900862525073948744) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273482311) (lf 14898937924) (lf 57731273482311) (lf 57731273482311)) (lf 3309887))) (node (node (node (lf 352267) (lf 3391869) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 8634112140179386712092) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 1035953265466703958) (lf 114912724066449) (lf 114912724066449)) (node (lf 61030076833871) (lf 7969903260431649685546) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46731190509587) (lf 109955995041803) (lf 46731190509587) (lf 46731190509587)) (node (lf 105016045559963) (lf 918839882200645684) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950553) (lf 1103512766159634536) (lf 16711950553) (lf 16711950553)) (lf 1693419988264583272)) (node (node (lf 103914386137229) (lf 1144026463994478603) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 9150611983537613340730) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 111061680865316) (lf 123710025113761) (lf 123710025113761)) (lf 3244301)) (node (node (lf 12013887651) (lf 1053928081825529884) (lf 12013887651) (lf 12013887651)) (node (lf 129206509478091) (lf 128656283091016) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143526567) (lf 130857453863016) (lf 131407143526567) (lf 131407143526567)) (lf 3408201))) (node (node (node (lf 112710479093893) (lf 116557292929035) (lf 112710479093893) (lf 112710479093893)) (node (lf 1369121227842846736) (lf 1053944574500093992) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728659) (lf 136354475212896) (lf 1728659) (lf 1728659)) (node (lf 1144045712696787118) (lf 999917876880851032) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1252017190627065862) (lf 864793387331960843) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1548445) (lf 116554004594740) (lf 1548445) (lf 1548445)) (node (lf 1810525) (lf 87970862596116) (lf 1810525) (lf 1810525)) (lf 2105589)) (node (node (lf 6375858207) (lf 1144030862041055243) (lf 6375858207) (lf 6375858207)) (node (lf 55530236715013) (lf 9150503900445091135552) (lf 55530236715013) (lf 55530236715013)) (node (lf 6913024067) (lf 130853024677926) (lf 6913024067) (lf 6913024067)) (lf 3195163)) (node (node (lf 10847144907794593103878) (lf 7527109337371195686940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 13690912844) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738601) (lf 8191102047635353419796) (lf 66527500738601) (lf 66527500738601)) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 8486421093999130017820) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 1026937269984608340) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261609002) (lf 7969759136447480545306) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7600842271574581133446) (lf 1008892084880637963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461588500) (lf 14227767336) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1098999269854716052) (lf 16442884116) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 2023603)) (node (node (lf 1269787) (lf 1008911876090232843) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 1144039658134208564) (lf 12819325087) (lf 12819325087)) (node (lf 69825498701911) (lf 122055857782806) (lf 69825498701911) (lf 69825498701911)) (lf 140203773386943)) (node (node (lf 10625756967207516225552) (lf 15301640203) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035941177416278150) (lf 136352327729216) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 107598678076773038304280612) (lf 14899675230) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280492531852) (lf 1053928081825906716) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1712209) (lf 9371981933915436531796) (lf 1712209) (lf 1712209)) (node (lf 7315742821) (lf 828759099599880230) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812127763) (lf 5771689995) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287171734) (lf 16643981352) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332287332425) (lf 16443490398) (lf 53332287332425) (lf 53332287332425)) (lf 8121147479)) (node (node (lf 18143888187405) (lf 13422911560) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 9371864826031473524794) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 108862389141536) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 2617548835) (lf 16644137080) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035271) (lf 1117002666804428872) (lf 128107132035271) (lf 128107132035271)) (node (lf 56631493189671) (lf 122059079008326) (lf 56631493189671) (lf 56631493189671)) (lf 3440961))) (node (node (node (lf 1400971) (lf 3506557) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 136349911810076) (lf 11879702695) (lf 11879702695)) (node (lf 8265082710607389065360) (lf 15435874390) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13503516619794991923246) (lf 111063023042628) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801122309) (lf 9060401204) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 954873077803057204) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967087259) (lf 87970325725196) (lf 14967087259) (lf 14967087259)) (lf 136904835801273)) (node (node (lf 8117414157133615939724) (lf 1026937272333533268) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161600707) (lf 9150639005135377612858) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 130852890460196) (lf 123709622460577) (lf 123709622460577)) (lf 3211535)) (node (node (lf 29139809902627) (lf 837755296490618908) (lf 29139809902627) (lf 29139809902627)) (node (lf 13893198019) (lf 9372062992111659581512) (lf 13893198019) (lf 13893198019)) (node (lf 8781695141208057757862) (lf 7010456379322219577356) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260747))) (node (node (node (lf 647185) (lf 85765396856839) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 954868679756480552) (lf 105564995960976) (lf 105564995960976)) (node (lf 51132995624981) (lf 9371981942711529554020) (lf 51132995624981) (lf 51132995624981)) (node (lf 974947) (lf 999917870841004100) (lf 974947) (lf 974947))) (node (node (lf 1237139) (lf 954865381221548043) (lf 1237139) (lf 1237139)) (node (lf 69823350956091) (lf 14227767348) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 104463537258516) (lf 6241820749) (lf 6241820749)) (lf 2007277)) (node (node (lf 14966595743) (lf 125351037157387) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 9371900858127027437632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 108863060230186) (lf 15772459235) (lf 15772459235)) (lf 3440925)) (node (node (lf 1035923583015338118) (lf 8412553052910864777244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 8486511192379956658252) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608659657) (lf 936849887495585812) (lf 128108608659657) (lf 128108608659657)) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 12684976293) (lf 9371864809538799108124) (lf 12684976293) (lf 12684976293)) (node (lf 7449862223) (lf 1117009263874195540) (lf 7449862223) (lf 7449862223)) (node (lf 131407546245347) (lf 8191102054232423186464) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 5435957261) (lf 1053928081825431559) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 125351037157416) (lf 12819308695) (lf 12819308695)) (node (lf 52232641372183) (lf 10738425888) (lf 52232641372183) (lf 52232641372183)) (lf 1108019663920054450)) (node (node (lf 10671595675) (lf 1116998269764829248) (lf 10671595675) (lf 10671595675)) (node (lf 17114325167) (lf 16643981364) (lf 17114325167) (lf 17114325167)) (node (lf 69825364418639) (lf 10335322138) (lf 69825364418639) (lf 69825364418639)) (lf 1153061708313116862)) (node (node (lf 12953329823) (lf 1144039658134208523) (lf 12953329823) (lf 12953329823)) (node (lf 48933166964805) (lf 112163608428616) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474425509) (lf 108864402407486) (lf 128108474425509) (lf 128108474425509)) (lf 3522869))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 8412724189696705167388) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 136353669906516) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906726117) (lf 8191210143922015158310) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161191059) (lf 1138728) (lf 14161191059) (lf 14161191059)) (node (lf 2039993) (lf 918836583665713204) (lf 2039993) (lf 2039993)) (node (lf 123709622493385) (lf 1103478675661520916) (lf 123709622493385) (lf 123709622493385)) (lf 17114800375)) (node (node (lf 10478164980977407000588) (lf 112155958018059) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197630113) (lf 9371900854828492554298) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517664) (lf 122056528871456) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293443)) (node (node (lf 2886000675) (lf 1144050653854679160) (lf 2886000675) (lf 2886000675)) (node (lf 118761216090310) (lf 123158724870216) (lf 118761216090310) (lf 118761216090310)) (node (lf 108203214755541699262988326) (lf 118761215164496) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178821))) (node (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 116553870114856) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229187940496) (lf 1144042956669141078) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 131407411994799) (lf 936857586492899398) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295408787) (lf 126452897726516) (lf 14295408787) (lf 14295408787)) (node (lf 855787295844155546) (lf 1144024264971190324) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967005339) (lf 12349177868) (lf 14967005339) (lf 14967005339)) (lf 9187586568371679461560)) (node (node (lf 2214846487) (lf 1053958868151468043) (lf 2214846487) (lf 2214846487)) (node (lf 1017928978064261315) (lf 9372062984415078187066) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 9445746397716005126304) (lf 104464745218086) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326223)) (node (node (lf 55528894275589) (lf 954848888547082268) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634004080183119200394) (lf 8486457149184428113996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 7453250294686092181516) (lf 1908841) (lf 1908841)) (lf 3178833))) (node (node (node (lf 1302673) (lf 837755296490422283) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 109956934729768) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 139653278580836) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007699) (lf 8781587036667273412678) (lf 1007699) (lf 1007699))) (node (node (lf 12416458903) (lf 1008908580172857402) (lf 12416458903) (lf 12416458903)) (node (lf 69823216705567) (lf 125351037157428) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843421) (lf 118757188632596) (lf 1843421) (lf 1843421)) (lf 1941693)) (node (node (lf 14966579351) (lf 704523) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 1116998268757917760) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007363) (lf 104465416306736) (lf 15504007363) (lf 15504007363)) (lf 3178785)) (node (node (lf 57727649128485) (lf 7822284264148849655836) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 9371954907919625748556) (lf 130305886871693) (lf 130305886871693)) (node (lf 136355080093924) (lf 7674737328758622568468) (lf 136355080093924) (lf 136355080093924)) (lf 3342687))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 12550791339) (lf 900805693153017884) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697804) (lf 128656551526476) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1925227) (lf 999900282413105174) (lf 1925227) (lf 1925227))) (node (node (lf 1695883) (lf 918820090991050763) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 13690830888) (lf 1466515) (lf 1466515)) (node (lf 102762974726246480931749908) (lf 9372063008604333998182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111830139851395718072385586) (lf 8781650087062056714310) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139157) (lf 12482723851) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405487) (lf 1026943867054456884) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305037) (lf 91269531746326) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902529118)) (node (node (lf 53330676293663) (lf 15033491552) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217821735768159698950) (lf 8486529200181396406336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 118759067680816) (lf 1876069) (lf 1876069)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 15906250917) (lf 8634031075386093895708) (lf 15906250917) (lf 15906250917)) (node (lf 13893198023) (lf 9150593983432754987092) (lf 13893198023) (lf 13893198023)) (node (lf 131407411765419) (lf 828753601907441700) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 1116978478555529244) (lf 11879456909) (lf 11879456909)) (node (lf 12819259543) (lf 139646433148968) (lf 12819259543) (lf 12819259543)) (node (lf 1777753) (lf 2007224) (lf 1777753) (lf 1777753)) (lf 958517)) (node (node (lf 12550660251) (lf 1008916274136809483) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028272) (lf 105565599039546) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114603743) (lf 90170691190816) (lf 17114603743) (lf 17114603743)) (lf 17249018081)) (node (node (lf 106113677893777) (lf 15704580202) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852101) (lf 8634031099575349706824) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099008066820260004) (lf 13556596804) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3506491))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 8486529180390187106332) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1053965465221333078) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941709) (lf 936849888971980842) (lf 1941709) (lf 1941709))) (node (node (lf 7748434236364146507923) (lf 102258474123275) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 1053944574500094004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885013) (lf 130854232694894) (lf 16711885013) (lf 16711885013)) (lf 2023655)) (node (node (lf 103914386186381) (lf 13691347020) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933327044768) (lf 123157785346106) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025179345) (lf 12349374500) (lf 123710025179345) (lf 123710025179345)) (lf 3514795)) (node (node (lf 11476983971) (lf 954848888546983964) (lf 11476983971) (lf 11476983971)) (node (lf 12175202411205714526218) (lf 9150611991234194735176) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777063) (lf 127557845188696) (lf 131407277777063) (lf 131407277777063)) (lf 3260743))) (node (node (node (lf 112710479126669) (lf 102263641554955) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 918836583665713192) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 9371972933313251541088) (lf 14295916739) (lf 14295916739)) (node (lf 1144045712696983758) (lf 972888582535184458) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117108525670533) (lf 136348502523956) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 13690830900) (lf 12685107357) (lf 12685107357)) (node (lf 122060556288154) (lf 122055186694156) (lf 122060556288154) (lf 122060556288154)) (lf 1007709)) (node (node (lf 6375596059) (lf 1117009264881107028) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 7822338327135587500096) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 118758396592166) (lf 7181475939) (lf 7181475939)) (lf 3277079)) (node (node (lf 56627600613411) (lf 1116978477548339228) (lf 56627600613411) (lf 56627600613411)) (node (lf 42336231399437) (lf 1008918473160179788) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500754985) (lf 828747003763834900) (lf 66527500754985) (lf 66527500754985)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 15772115115) (lf 918820091662532636) (lf 15772115115) (lf 15772115115)) (node (lf 5436465223) (lf 139651667968076) (lf 5436465223) (lf 5436465223)) (node (lf 61030076801067) (lf 765696603612069914) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433759) (lf 85770967367708) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703204) (lf 1008922871206674472) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9003002018649834406036) (lf 139654620758136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007219)) (node (node (lf 118759605059732) (lf 900825487650652224) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953575583) (lf 1144037459110920244) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 111060741341206) (lf 14832738461) (lf 14832738461)) (lf 141304358887647)) (node (node (lf 53330676293649) (lf 1144037459110920203) (lf 53330676293649) (lf 53330676293649)) (node (lf 127007486173379) (lf 126456722931776) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139018789) (lf 13289062470) (lf 57731139018789) (lf 57731139018789)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 15906152589) (lf 1008892084881113116) (lf 15906152589) (lf 15906152589)) (node (lf 16040714439) (lf 9150611997831264501844) (lf 16040714439) (lf 16040714439)) (node (lf 1062978719843958954) (lf 1044936279626416164) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14027202705) (lf 116553870016519) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287270054) (lf 1117018059967332392) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287348809) (lf 16443326538) (lf 53332287348809) (lf 53332287348809)) (lf 2023543)) (node (node (lf 18143888236565) (lf 13422362631) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421873) (lf 8265060181606887161914) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114587343) (lf 12349341728) (lf 17114587343) (lf 17114587343)) (lf 3162371)) (node (node (lf 15101075617) (lf 16643981319) (lf 15101075617) (lf 15101075617)) (node (lf 12101532535098593321030) (lf 1026930672914841672) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 61029942616135) (lf 15570108484) (lf 61029942616135) (lf 61029942616135)) (lf 3350935))) (node (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 126454307012636) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 15301640278) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438324303) (lf 8560199070791429079082) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801122323) (lf 112155286732811) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916399583387) (lf 105558888153140) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 81373255860236) (lf 16711885001) (lf 16711885001)) (lf 1693419988264583256)) (node (node (lf 6936696433977169445004) (lf 116557292945492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033746499) (lf 9371972912422530613306) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490593) (lf 114360215797796) (lf 141302345490593) (lf 141302345490593)) (lf 3293453)) (node (node (lf 15235113123) (lf 10469310492) (lf 15235113123) (lf 15235113123)) (node (lf 13758980291) (lf 9150639012831959007304) (lf 13758980291) (lf 13758980291)) (node (lf 131407143297191) (lf 828743704692031500) (lf 131407143297191) (lf 131407143297191)) (lf 3457353))) (node (node (node (lf 13758472325) (lf 1105931) (lf 13758472325) (lf 13758472325)) (node (lf 1369129474381430800) (lf 12482723880) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1744981) (lf 139653010145376) (lf 1744981) (lf 1744981)) (node (lf 1144045712428351662) (lf 1044953873154637912) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10256777031044682629126) (lf 900822189115768890) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 1008922871206674484) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 91269397528596) (lf 6510321749) (lf 6510321749)) (lf 2105581)) (node (node (lf 10805829787) (lf 123154362794070) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 9371864829330008408128) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 96768432144426) (lf 6913024035) (lf 6913024035)) (lf 3277083)) (node (node (lf 11745419427) (lf 7822257242551085383708) (lf 11745419427) (lf 11745419427)) (node (lf 59928820162573) (lf 1117004865827684428) (lf 59928820162573) (lf 59928820162573)) (node (lf 57731139051561) (lf 828759098391920660) (lf 57731139051561) (lf 57731139051561)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 11879669925) (lf 8633995046589074866204) (lf 11879669925) (lf 11879669925)) (node (lf 7449731147) (lf 1035944469373567060) (lf 7449731147) (lf 7449731147)) (node (lf 109412288176133265261412394) (lf 972878684917268506) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187857) (lf 1026906483658555399) (lf 1187857) (lf 1187857)) (node (lf 12819308723) (lf 1117009263874179112) (lf 12819308723) (lf 12819308723)) (node (lf 52232775721031) (lf 16442900502) (lf 52232775721031) (lf 52232775721031)) (lf 1859795)) (node (node (lf 10404098780955983101962) (lf 1026926274868150279) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114325179) (lf 15435874356) (lf 17114325179) (lf 17114325179)) (node (lf 53332690001951) (lf 127553416003606) (lf 53332690001951) (lf 53332690001951)) (lf 1153061708850118878)) (node (node (lf 10805829789) (lf 15301959780) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177349128326) (lf 139650862661696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 107598678058756990325784612) (lf 15570763880) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424565))) (node (node (node (lf 90169886736517) (lf 3252619) (lf 90169886736517) (lf 90169886736517)) (node (lf 1062952877965000844) (lf 10469687324) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 53331750412361) (lf 128657088397396) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315742797) (lf 891813892429758502) (lf 7315742797) (lf 7315742797))) (node (node (lf 5570224147) (lf 327687) (lf 5570224147) (lf 5570224147)) (node (lf 1107989973884518550) (lf 17046683688) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526963769429) (lf 16443572328) (lf 66526963769429) (lf 66526963769429)) (lf 8523800679)) (node (node (lf 51129505521685) (lf 1117002667811340360) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557105825) (lf 8412670162993851039802) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690018385) (lf 111061412429856) (lf 53332690018385) (lf 53332690018385)) (lf 3227907)) (node (node (lf 2885984291) (lf 17046757502) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906183) (lf 1144024264971305032) (lf 128107668906183) (lf 128107668906183)) (node (lf 61029808136231) (lf 127556637229126) (lf 61029808136231) (lf 61029808136231)) (lf 3506497))) (node (node (node (lf 1663115) (lf 3539325) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 139648446742556) (lf 12819243183) (lf 12819243183)) (node (lf 941365585509941392) (lf 1144040757645852758) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13503584176538181550126) (lf 114361557975108) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10182836931262867980292) (lf 5771788299) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816351084699) (lf 109956934729780) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832787659) (lf 91268860657676) (lf 14832787659) (lf 14832787659)) (lf 9445854497302812360920)) (node (node (lf 8117414155484147122316) (lf 1026937269984591883) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 9371999934020294885434) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005191888) (lf 93469628776486) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244303)) (node (node (lf 55528894275619) (lf 864776894657495068) (lf 55528894275619) (lf 55528894275619)) (node (lf 129206509461699) (lf 954875276960628812) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076843046387410583718) (lf 7453178237092054122508) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342667))) (node (node (node (lf 81605370723245044590002182) (lf 85770967089180) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 12885426216) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 128658162139236) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 1071975465952673860) (lf 974931) (lf 974931))) (node (node (lf 1302679) (lf 102260353220615) (lf 1302679) (lf 1302679)) (node (lf 69823350956079) (lf 1117009263874179124) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241820701) (lf 9932668948) (lf 6241820701) (lf 6241820701)) (lf 2007261)) (node (node (lf 10671579287) (lf 125353654517846) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1008911876090413120) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 111062083518506) (lf 15369789635) (lf 15369789635)) (lf 3473693)) (node (node (lf 26940786663461) (lf 8633913981795782049820) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114897932) (lf 8634085144969901506636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915977) (lf 999900282278887444) (lf 136904835915977) (lf 136904835915977)) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 11476967565) (lf 954848888681562140) (lf 11476967565) (lf 11476967565)) (node (lf 14027448523) (lf 1144030862041071700) (lf 14027448523) (lf 14027448523)) (node (lf 131407546245323) (lf 1044936279357980704) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288604689) (lf 1053928083772227612) (lf 3288604689) (lf 3288604689)) (node (lf 16577454265) (lf 126450683002920) (lf 16577454265) (lf 16577454265)) (node (lf 103367511432038939215151174) (lf 16443015204) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007157)) (node (node (lf 102814874558611) (lf 1144019867529101376) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325151) (lf 17046683700) (lf 17114325151) (lf 17114325151)) (node (lf 69825364418591) (lf 108861986488346) (lf 69825364418591) (lf 69825364418591)) (lf 1148553160883421374)) (node (node (lf 15100813471) (lf 15436144742) (lf 15100813471) (lf 15100813471)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132901) (lf 111063425695806) (lf 130307766132901) (lf 130307766132901)) (lf 3359035))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 8634085118581622439964) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 139652204838996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906726093) (lf 7674737338654227218470) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403111059) (lf 136348502523944) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 954865381221548084) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930389) (lf 1103486372243030036) (lf 136904298930389) (lf 136904298930389)) (lf 16712130791)) (node (node (lf 10478164982626875768844) (lf 1008918473160097803) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7121298999747529801888) (lf 1026922976333447226) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12986944728738600452128) (lf 127554087092256) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3318163)) (node (node (lf 11208532131) (lf 1144050654123114616) (lf 11208532131) (lf 11208532131)) (node (lf 127557309112518) (lf 9150593976835685220424) (lf 127557309112518) (lf 127557309112518)) (node (lf 131407277777123) (lf 122059750096976) (lf 131407277777123) (lf 131407277777123)) (lf 3227973))) (node (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040452267) (lf 123151745187880) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 16643981398) (lf 1728595) (lf 1728595)) (node (lf 140203773485263) (lf 999907981276201030) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108525670547) (lf 425991) (lf 117108525670547) (lf 117108525670547)) (node (lf 846779546229620890) (lf 954875276826345524) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14966939803) (lf 9395798028) (lf 14966939803) (lf 14966939803)) (lf 1040507)) (node (node (lf 4228128799) (lf 14227767303) (lf 4228128799) (lf 4228128799)) (node (lf 55530236715075) (lf 900825484362317888) (lf 55530236715075) (lf 55530236715075)) (node (lf 9445746397715736690848) (lf 11140628518) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3178773)) (node (node (lf 15369281699) (lf 1008892084880834588) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 8634031101774372962380) (lf 1679437) (lf 1679437)) (node (lf 66527500755045) (lf 101164465553420) (lf 66527500755045) (lf 66527500755045)) (lf 3244369))) (node (node (node (lf 1433745) (lf 864776894657298443) (lf 1433745) (lf 1433745)) (node (lf 3959840803) (lf 13422362664) (lf 3959840803) (lf 3959840803)) (node (lf 51132995510293) (lf 9372063007504822370404) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007667) (lf 8191327255104513048646) (lf 1007667) (lf 1007667))) (node (node (lf 14563942551) (lf 1026922976333217803) (lf 14563942551) (lf 14563942551)) (node (lf 11732417495893935505438) (lf 126450683002932) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1810645) (lf 122055723565076) (lf 1810645) (lf 1810645)) (lf 1810621)) (node (node (lf 14966841503) (lf 1138774) (lf 14966841503) (lf 14966841503)) (node (lf 56630687948871) (lf 1144019866924793920) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007331) (lf 11811717168) (lf 15504007331) (lf 15504007331)) (lf 3211553)) (node (node (lf 1400875) (lf 8412580074508629049372) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 125358016593996) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541542600) (lf 8191246162823429537812) (lf 128108541542600) (lf 128108541542600)) (lf 3375457))))) (node (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 8265042150715703230492) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 9150639015030982262860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030211084387) (lf 8781541974282720559126) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1302663) (lf 954848888546885639) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 1117004865827602472) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400518164) (lf 136355146301546) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023669) (lf 8781695123058330501190) (lf 2023669) (lf 2023669))) (node (node (lf 14564139169) (lf 1116994971229945914) (lf 14564139169) (lf 14564139169)) (node (lf 106115691405471) (lf 1035951066443415604) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101304989) (lf 12349259798) (lf 15101304989) (lf 15101304989)) (lf 14093884496544902529086)) (node (node (lf 35736342732817) (lf 15033171979) (lf 35736342732817) (lf 35736342732817)) (node (lf 113812943986883) (lf 125357211287616) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731139264549) (lf 127555160834096) (lf 57731139264549) (lf 57731139264549)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 12685025421) (lf 116558702215196) (lf 12685025421) (lf 12685025421)) (node (lf 14966972619) (lf 9371954912317672259668) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458690250) (lf 828759099465662500) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14026940557) (lf 1144000076319801372) (lf 14026940557) (lf 14026940557)) (node (lf 12819161239) (lf 15033172008) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348821) (lf 16443228222) (lf 53332287348821) (lf 53332287348821)) (lf 2040053)) (node (node (lf 12550627475) (lf 1026930675263766600) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028256) (lf 9371810782835944980538) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321375) (lf 91270202834976) (lf 15101321375) (lf 15101321375)) (lf 17249018049)) (node (node (lf 123705863938193) (lf 15704342539) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099008067021611172) (lf 13959299140) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3522875))) (node (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 125354795368476) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 15033172054) (lf 123709085573321) (lf 123709085573321)) (node (lf 1957999) (lf 972878685991010346) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 105557411659787) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 12482723892) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136904298930377) (lf 134705744511044) (lf 136904298930377) (lf 136904298930377)) (lf 2039929)) (node (node (lf 121506572230797) (lf 1117004866834595916) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602263833815416992) (lf 8634103149472806371386) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345490649) (lf 11006410788) (lf 141302345490649) (lf 141302345490649)) (lf 3383707)) (node (node (lf 12013854883) (lf 85767678656540) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 9371972920119112007752) (lf 113813212455107) (lf 113813212455107)) (node (lf 135805324288167) (lf 127558247841886) (lf 135805324288167) (lf 135805324288167)) (lf 3293511))) (node (node (node (lf 13758505101) (lf 105562176487435) (lf 13758505101) (lf 13758505101)) (node (lf 35737416622121) (lf 954865381221548072) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 126458870415456) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 1044949475108126800) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954848892909928580) (lf 139647037456436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581245) (lf 1117004865827602484) (lf 1581245) (lf 1581245)) (node (lf 120960373571738) (lf 127552744914956) (lf 120960373571738) (lf 120960373571738)) (lf 893021)) (node (node (lf 4228112407) (lf 1144030862041055239) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 8633995066380284166208) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806339) (lf 122056931524646) (lf 6778806339) (lf 6778806339)) (lf 3293463)) (node (node (lf 10846892702916925472774) (lf 1144000075715215388) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 51132727140421) (lf 1026932871938097228) (lf 51132727140421) (lf 51132727140421)) (node (lf 57731273269289) (lf 828750302298767380) (lf 57731273269289) (lf 57731273269289)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 129204361715875) (lf 8265060165114212745244) (lf 129204361715875) (lf 129204361715875)) (node (lf 6376005711) (lf 9372062994310682837068) (lf 6376005711) (lf 6376005711)) (node (lf 61030076604459) (lf 7453250302382673575962) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 85767678558219) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703188) (lf 1026937269984591912) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1098997070630109332) (lf 2007163) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2023651)) (node (node (lf 118759605141654) (lf 954868679756480523) (lf 118759605141654) (lf 118759605141654)) (node (lf 17114341567) (lf 15301640244) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 114359276273686) (lf 1826911) (lf 1826911)) (lf 140204310388927)) (node (node (lf 10625612834976808796176) (lf 15301640199) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 927851487757353094) (lf 128655746220096) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 59930162274341) (lf 13960151120) (lf 59930162274341) (lf 59930162274341)) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 846773498378748044) (lf 1026906483659030556) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 16040845519) (lf 9371972926716181774420) (lf 16040845519) (lf 16040845519)) (node (lf 1071985919098699946) (lf 8560181053094384680996) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1543675923) (lf 116557292929064) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287270038) (lf 15435874344) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526963769431) (lf 16443375696) (lf 66526963769431) (lf 66526963769431)) (lf 8523817079)) (node (node (lf 18143888236557) (lf 13422878792) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 8633995063081749282874) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587295) (lf 104464342564896) (lf 17114587295) (lf 17114587295)) (lf 3187075)) (node (node (lf 123708011454609) (lf 16644104312) (lf 123708011454609) (lf 123708011454609)) (node (lf 12101532535098593321028) (lf 1053952271081717832) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 61029942616103) (lf 114362497499206) (lf 61029942616103) (lf 61029942616103)) (lf 3375425))) (node (node (node (lf 1155211) (lf 3441021) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 128653330300956) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 1117018059967332438) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438324271) (lf 1044936280431722544) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004465157) (lf 116557292929076) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015911276715) (lf 12885426228) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454554312) (lf 82472767504396) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1693419988130267224)) (node (node (lf 8117288054694580748428) (lf 116554004594699) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5570617411) (lf 126456320278586) (lf 5570617411) (lf 5570617411)) (node (lf 123709890961617) (lf 118758262374436) (lf 123709890961617) (lf 123709890961617)) (lf 3326221)) (node (node (lf 8338730055520019054755) (lf 1116978477548240924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 136352864600136) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870068535266394310) (lf 6272586616372495335436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195211))) (node (node (node (lf 13758603405) (lf 136348502523915) (lf 13758603405) (lf 13758603405)) (node (lf 12953460911) (lf 1116994970222805032) (lf 12953460911) (lf 12953460911)) (node (lf 48933972369429) (lf 9372063005305799114848) (lf 48933972369429) (lf 48933972369429)) (node (lf 958563) (lf 1071978769453793374) (lf 958563) (lf 958563))) (node (node (lf 1252047977422446598) (lf 918836583665713163) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 35738356244527) (lf 1026937269984591924) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321741) (lf 96766955749396) (lf 6510321741) (lf 6510321741)) (lf 2105565)) (node (node (lf 10805829783) (lf 123151745466379) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 8634031095177303195712) (lf 55531042021381) (lf 55531042021381)) (node (lf 106993846205060452603936802) (lf 12349423658) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3375389)) (node (node (lf 15503515811) (lf 837755298369716252) (lf 15503515811) (lf 15503515811)) (node (lf 100344827939109294114947140) (lf 1144026463994560588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500509225) (lf 855785094202769428) (lf 66527500509225) (lf 66527500509225)) (lf 3408215)))) (node (node (node (node (lf 1335435) (lf 3424615) (lf 1335435) (lf 1335435)) (node (lf 11879669901) (lf 112160655638556) (lf 11879669901) (lf 11879669901)) (node (lf 6375989319) (lf 1053958868151484500) (lf 6375989319) (lf 6375989319)) (node (lf 109412288167125515646877738) (lf 7674701303260138422298) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731789) (lf 1026906483658555403) (lf 2214731789) (lf 2214731789)) (node (lf 12416606375) (lf 1144030862041055272) (lf 12416606375) (lf 12416606375)) (node (lf 52232775720983) (lf 16442933274) (lf 52232775720983) (lf 52232775720983)) (lf 1859763)) (node (node (lf 87421711769747) (lf 12886007872) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551866543) (lf 15704342580) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701903) (lf 87971265249306) (lf 69825498701903) (lf 69825498701903)) (lf 1153061708850118846)) (node (node (lf 106113677910173) (lf 1144039658134208519) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646665) (lf 7822338331533634011208) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 15973417070) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473717))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 1062952877562298508) (lf 1116978477548617756) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 53331750395977) (lf 9150639019429028773972) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693645) (lf 999900283486847014) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 1105960) (lf 10403094675) (lf 10403094675)) (node (lf 1581241) (lf 1144050653250650152) (lf 1581241) (lf 1581241)) (node (lf 66526426865737) (lf 16443621486) (lf 66526426865737) (lf 66526426865737)) (lf 8523800663)) (node (node (lf 10478164982626875818004) (lf 1144024265575612488) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115288670369) (lf 8634031091878768312378) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 114359947362336) (lf 53332689952801) (lf 53332689952801)) (lf 3260675)) (node (node (lf 3422855203) (lf 17046683659) (lf 3422855203) (lf 3422855203)) (node (lf 128107668971721) (lf 8412724213885960978504) (lf 128107668971721) (lf 128107668971721)) (node (lf 108203214782563847118798918) (lf 130855172161606) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522881))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 9372062967922403770396) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 15704342614) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773485287) (lf 122058139484228) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10182981046450943836164) (lf 9328836660) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855787295844221098) (lf 1008916274136809524) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832722075) (lf 93467883945996) (lf 14832722075) (lf 14832722075)) (lf 9445854497302812360888)) (node (node (lf 8117414157133615890572) (lf 1035944471588290644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 136351925076026) (lf 14161633475) (lf 14161633475)) (node (lf 8302034753247350751392) (lf 96768163708966) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260687)) (node (node (lf 29139809902597) (lf 900805692213329948) (lf 29139809902597) (lf 29139809902597)) (node (lf 15772278987) (lf 8265096220299510841420) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 828750301761896460) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391821))) (node (node (node (lf 1187979) (lf 85765396856843) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1116998268757737512) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076869) (lf 9150639028225121796196) (lf 51133264076869) (lf 51133264076869)) (node (lf 974899) (lf 8560199086184591867974) (lf 974899) (lf 974899))) (node (node (lf 12416376981) (lf 102263641784378) (lf 12416376981) (lf 12416376981)) (node (lf 69823350956063) (lf 1144030862041055284) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 108861583835156) (lf 6241755165) (lf 6241755165)) (lf 2007229)) (node (node (lf 12819095707) (lf 126452897726550) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 1026926274868330560) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789603) (lf 114360618450986) (lf 15369789603) (lf 15369789603)) (lf 3490077)) (node (node (lf 57727112241189) (lf 102265050841116) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323595) (lf 123158993305676) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835899593) (lf 1044936278552674324) (lf 136904835899593) (lf 136904835899593)) (lf 3277151)))) (node (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (node (lf 12684976269) (lf 8265096193911231774748) (lf 12684976269) (lf 12684976269)) (node (lf 14027448519) (lf 8412724220483030745172) (lf 14027448519) (lf 14027448519)) (node (lf 131407546245291) (lf 8191246169420499304480) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5436088337) (lf 10469212167) (lf 5436088337) (lf 5436088337)) (node (lf 12416508055) (lf 128649974693928) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038939215151126) (lf 16443031590) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 991349)) (node (node (lf 10537361555) (lf 1144019866924613643) (lf 10537361555) (lf 10537361555)) (node (lf 9371810785588751483038) (lf 1144050653250650164) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 12913153249393488019486) (lf 111061009776666) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 17249067257)) (node (node (lf 10805813393) (lf 15435874315) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852103) (lf 954873077937373256) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008067021611234) (lf 114361960628286) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3391803))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 123155772080156) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 9372062998708729348180) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1941739) (lf 8560226090190170095654) (lf 1941739) (lf 1941739))) (node (node (lf 14161207443) (lf 139647037456424) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 102260353220660) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1103500666968145956) (lf 15101272277) (lf 15101272277)) (lf 2040055)) (node (node (lf 88521223397525) (lf 13690830855) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595545776) (lf 1053944574500323386) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944727638820388896) (lf 91270471270436) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3326211)) (node (node (lf 11476967587) (lf 837755296490520604) (lf 11476967587) (lf 11476967587)) (node (lf 127557845983430) (lf 9371954905720602493000) (lf 127557845983430) (lf 127557845983430)) (node (lf 128108608643271) (lf 127557308317776) (lf 128108608643271) (lf 128108608643271)) (lf 3162439))) (node (node (node (lf 9731940485) (lf 3506559) (lf 9731940485) (lf 9731940485)) (node (lf 12819226791) (lf 426024) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 17046683734) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 1044943977549987910) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537312389) (lf 1105972) (lf 10537312389) (lf 10537312389)) (node (lf 855786745484361882) (lf 112155958018100) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14161633435) (lf 108861046964236) (lf 14161633435) (lf 14161633435)) (lf 1007723)) (node (node (lf 6375612447) (lf 14228185172) (lf 6375612447) (lf 6375612447)) (node (lf 46734412128323) (lf 8265042170506912530496) (lf 46734412128323) (lf 46734412128323)) (node (lf 9445746396616225063072) (lf 108862791794726) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3227925)) (node (node (lf 15369281669) (lf 1026906483658752028) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 116561923440716) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273498697) (lf 909828289194442764) (lf 57731273498697) (lf 57731273498697)) (lf 3342673))) (node (node (node (lf 1695889) (lf 900805696441352220) (lf 1695889) (lf 1695889)) (node (lf 3959840787) (lf 954875276826345512) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632900) (lf 128658296356966) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811091) (lf 8560262136579375169606) (lf 811091) (lf 811091))) (node (node (lf 14564139159) (lf 1035930177937129530) (lf 14564139159) (lf 14564139159)) (node (lf 11732696719620923834398) (lf 704564) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1810637) (lf 127553281785876) (lf 1810637) (lf 1810637)) (lf 1153055660864929980)) (node (node (lf 1318945) (lf 136348502523990) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 8412724209487914467392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442819) (lf 108863462883376) (lf 15772442819) (lf 15772442819)) (lf 3244321)) (node (node (lf 58827831894059) (lf 8633941003393546321948) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 9150611993433217990732) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117020816129425608) (lf 7969930269934786052116) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p33570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7a3dcc8451eb91cb6422872c8f6f1ee43db47a78f721e9a3cdc7b90f351de63dc87789007201440147f3900a1fca3f4c8050fd11f6640287d88eef20143bb48199056208240ac82b10311f3641587cc901f20ac40747f590b21fd23fdc85910351eb642c88148c731eb431c456f8f5a15ba27cc7ad09f11fe63d687fa8fbf1eb43ef473f8ff21cfa413c7f910511fde41387f68e63211c39846e990aa1ba2416c8530dd1209642586e8904721443744809909e1ba2342c8330d091fd641686848c73209431c473f904618e22b7c8090add13e63fa84f880071cfc001473b8e76000a39bc73700051cd639a80028e631cc4001472d8e5a000a3dfc0b300721efa79bc6a51e6d1c2636e87089dbb1a9c76e4ec18d4e3b0275bc0ab1d6d168635485a087b701541ed41f3808207ca109c05304251b5635386d4891b1aac2464071809e01c22cfc6a90b3d169e35485a68b471aa42d145a58d521692249c6ab0925123e355848e89171aac24544918d56124236bc6a70dad1b6e35386da8db31a9c36c412980a204a21c8c04307210e4e02183929d930d447644f918e421bfa7c7c77f031d3e3632086fe9f1715d41ad414f8afe00820a6c14f0dfa05327c4c64504613d163228400872b010c1ca47ab82e614c21a2c7f90f550cf61a286f106791f563d687d48f07000c7a2878281d702bc0754f87846e3e1605282729f0701440bc8f749f03076474e4f7f837a07827bec0f301893dee15b83409eb710ac2ec4757811e3d6a03ac75700e93de6264855e9eef02b420f80929eeb02b47b9c42101251f3e12b82728ea306841a3472f80ea1cbc3a8475980ea1d643fc88290e0619523e0c7c1108e1f3a7b8c05304a2024a7b7c0a51ed53db65578ab10c922ad27b5c04104a6024a7b4c2b501f60ab27b3c07f04e53d96214866a9ec7098c3354f6184ba19aa7afc55308b11d6e3ad80749ebb1d4403a4f5b811a19aa417c84d105e1a127acc2ed05691ea641387a88e67000c03a87330e611e263fc87888edb014c3b64f57812211623dec8350f793d560df82348f931eb43e44f53865e09ca3a9c75300e93d467a3832a9e9f095418f4f4b811a3d2a100c04b04013cf634f8f3c9e9b0bcc192479f909a1e7a7a5c07b04e53d2605482728e9b1e243fc874c9e8f20ec3d947418e821f7a7a2c7f90e753d0e3658f418dd220e4426884a8e8b1d143f44f3f88b614ea79ec6af0d9520ee41e883a9e771d6403a4f398fe6201442f47e3909a1f8a77dc6a504ee0a3a3cecefb0f391c2635b85130e113cde13b828c9e6b108c335485790b2215c7844f338846024a798c6a504ee3cc23c2c20300ea1ccc3c2478f807203aa078c03900ea1e3c0784f31851a07241624f2f90b21e72796c6a5051a3c1c365478d8f0a1e341354749908e1d223c5c78b04d53a7e34286e91d3e20b23a3c7470e113cae42387849e5302641354f278f921d0603a87410eb51d563aa80749e4b01d41c087550f8720d43e14f238e921e36423878c9e43015478fc41d01251f4e3c780748e731ce403a4763906a1d8a3c7c763106a1d5239cc7390ead1cf639e878e8ed7076462047658ed61dea39cc7390eca03aa3dfc16101d51db60df82128ed721143df4733908e1d4a000c1150ed61db439987390ea61f4c03a800107893c763b688270fa53c6e3bd81909e27063c03a8f130ef53c6639e87829e2f216c40ec84d10393c563c180750e7a1d623c5c0750f163c4e42287509e23010412f81bd03e53c3e35787071e1b3a34364474790ae1d1c424c8490dd13a3e3578e8e9e17023c18f4ef18d56142424541c99de21e720e3c1c703921a6a3a2c74510813c263578ef49dd33ba43ce4f0790721e4e42687928e8720ec3a187b306491f6e13283248e5f1cbc3ed843c9e0b05f418f8f03812214c2780c6bf0d4e1c9c15c86d89dff200c3a287b5064d3bf60e180209df71d1c3d74ef98fc621343ff4ef783160c9a77ac6dd0e111e563ca83270e861eca779c8571de321643c84eef851e3b2e3748ecb0f291b3634f86cc906320c43424eed8ee61f9641e87e49dd71aec38b4ee990b220da3f0c49d0fc21fb642c87ec9dcf20f43ca4ea38d123a8a772c63d1dc713fc1e884009dc314e422dc83b107a2002228c45100fe116a76fc6a90b3e1be42454edd8e3e1b5a76dc6a30952117c23f41c1838206fc16e4ed9969e1794536478184d61e04422878a9daf0b8c16e4ed58e463b4e17386fe871f010c1c74ed1904e1d92767c08501160082766c6e9101a3b2e41e884e838707040e1869a9d93010c212838e9d8f0b8c5ab4ec5885e024a761c505080d3b0635e86da9d7f14142054ebd80f2021c0d84ebb8c8a1bfa75cc6a70d761b6275bc54b1d6b108422c4eb384e63ac604681b09d5f095c3364ead8a92150c37f4eab8dd20c94425884d0f613aa6322868b1d4f143417586fe9d4b1a2c751c2e91d43143437f4e9f90b2212274ec69f0d96164c74dc839101721344054e998d16191474bc5050dfd3a5605d80c302a13a4e223844f01253a4634f86af0dba17542ec85db0c8e3a3e36587071d1b20dc745c85910ad2e0e5c18c230956311a5c1c4af096a30625bdc69f0bde12e43674b7588ca119c0104b5f8d3e1b3433b828c96bb2d7425784b116bd2d765ae84b916e92d8e5bd8b83095a2d8a364c69f0d91) (ReplayFast.packedGroup 6 0x436e26586d8a1b317cc2cf50d780aa014428084e4a0c3418429d47378e6e03aa86ac1ad068d434e3f4847ea1a313cc7e650cf8a1a101a6f2c6470e0d37366f38de5025e373285cc4fb2171433641c87931df5432e14790c98f36210c36650c7809e001c029801703c208da862c04f00a608d411786432141430e25d848aa183203c3cb50b785d2013c02890b6a05340a43744ecb9d963cda85fc839217b1e4c79b50bb8aca164a85cc05500a2149427250b78a0e06a40a950af80aa014427e90aea16b1204859c28f21631e6c3f550af88c6139a856c7230e3142ae7df8236a15320643d150a79046203c2c850a59032184a851c235010601dc13950a1800e005c0f0509f9fc2184a84ec6e11009426e2f588baa1171e6c845509988b2101a84bc2771ddd42560d08340a127013c02885072123068c0a9508f809e014407c80fd02993fee7fd8808a11b409423f508b90861b2a844c259038a07ca843c25321054216339867f0939072e0e581cd0d353cee025823d1e75420e0de81f2a1030bac038507f8a6241f603d8456a0f702b422b507981320274669507782ee0b4c09450758d6a1c1a839c0a920e305c4049506f815241b60b98092a0d710b41c942c18dc20b0441750699bc600946fb4b5f864e1ec43d9879310762d7a833c5e9179141962f185dd1785215e42b88369d373a6c3655063a0be024c02882dc8fab1f540015061900620b282fc05304b6024a82ec63d0c51416e3908714a0b315ec82bc6c50d351f4e13882e70c8a019c11a40ef8fa603ba82ac61305da07f416b5053863e0b447d050519dce1eca827c30305020b5a826c50d00de055a825c5590ab6132422a50499636297c2f58b0ea08f411c1a34fc985da3f22823cf750abd41162b18592a087117c2538480a07b117c81e50418a261c2429d903f9006217a81ec4a70e1212043f2885ca0771c9c37f50398a06122a81bc0b7025140d61768708a0674044245503188c63bc2817c463091540b625e9022a057029c22b50298ef204ea813c6a5104540963f4882ca04713f424950218c663f3a80fc7e31016164433f847e87e713cc1b683f2a03b118c248501b85e60b1a80cc4ff00de405e0908154a02b144c257853a9fcf1abc7f350139046206430b50118d2a167a807c7a11dce3bea806c20d1dad402e28784e29ffb12ac7fe8480a01315cc313500783520d02802c4ff07a213827ffc5011ffd400e3bb882ca0031f8c28987ff0a713ffe09084e29ffb1fa442086cc9ff71f942404ff98d5e1b327fbc25b063d3e3627f86a91f193fd607284909fe715dc2ba80209f9713c47e54ff1896a12040638157081605fc219853e9fdf118c2704fed8d2213827f5c2e30dfd3fa635986cd034f3d1c1934199834e06640494fe7894a1b327f2c0d102753f8e2558fcc9fc320644114fdf85da0c9a7eecf2f0edd3f6e10686289fb31ba433886cc9faf212413b8f2f05913f567a086c89fa7083416b4fd184ee0b227e7c04d00963f127e6cf410d991c4638882d89f9701240238139831604e27e4c17f06813f1e41d86cc9f8b159430b40a3809e028c049477d89fe139a02cc18f0efa01627e1c03303c13dce0b980ab1ee53f06099805885fb090419182fc9f7f1aa40f04fbd8af2189a7ddc50702ad3ee6211866882eb05d405e81289f6f1914204455d8992155e2ae86ef0aad3ed602c877d03213ece0b3878e827f02dc0b6813f0251026e04d802907d60172798c63b1e613ec609480c309c1053e2c0814e9f5f10842984fad8a161bfa7d5c6c30e290d561aa83530d350cd619d83350dfd3ea605682729f4f0ccc37f4fa58c7a18b27d1c5730b3d3e8618f8f9d85ca3e727cfc5090dfd3e7614082dc860f0c1c0494f7584aa05f47ba4ec582fa3b127cdc66d0cd63e662bc862c9f2f064402d877d8e921df27cac4f30dd13c3e2178f0e9f270aa4152869a9eef10ac1ca4ec584c63b127aec42b07253cc62b9862c9e3710ac1c74f0f8e26216275cc27705853ace0c88e8f8efe1d8c07547379da21cda116c22d04561bfa5b1c49b01d92d763dc8f1a90b3098c33648559e6e1fd43c8485386920e02428c41f072908ce31f8230845f08cc37d822e909f1c4c298484d9d9a165a425c74b0ec61e3a423c63f04691d3602c874d04052116374883d8f6e0c9a41ac71f1d711e3611e81b50f1a080a159c82d100614e2155c2ab0d260aca000c04d00011d1e36e874690671b74747483181523aca415cb5d16c503ae0ad80ea9053010c7bb48258dc23cc2410c6dd1e1d186636f86188c2b1b7c30a46178dbe185a309c6df0c25184636f86108b2b1a842ca45978d42165a0f3c03b03cd0176023805c8407012c1014115809204521c1c03d07050e0601e838080b3011c02c437f807a0dfa1c2c03d070907ae01d81ea83d300ec0f440ed807203b2077c03901dd0f1602683c480b7011c02d42918d4a0a42147c6a5051d0a4e352829289071a8c24144878d46121a242c6a3090912063518480851b1a9414646cb8d3e1b2a382c6dd0e090b0e37082c285931b8416442c78dc20b1a162c6e105891b3e34f86ce88ff1a8c23f47078dba1c1a2ccc6a10b31164635085908b271a842c9481b907a20c240bc83d102d1fc641e87f0901b20f44064805909a20923ebc84d0fad1dc642687708e6b20d439a475f906a)) (q (ReplayFast.packedGroup 6 0x41dc68c43858086363401f8d070936105c04580890f921fe41c285210b5216d4380866d1b2d03be898804301de041467b4cff8aa233fc37f40efa2620ccc077912919d133fe045807907fe115267ac10522c933be01f8d090732343a1d0c3a122e133a61cb803f192a34241cc839d1a1e34542a785510da637ea077c03f19de03bc0828ce899df0e740828cf481df126c20b815f19fe08ac01b8105199a33bc023809701dd33fe37d8397230a041467f4ceda26201046ac810519d937ee6fd86fea30f004400284bf01cd461636991689bf7022c03c8dfaa30715c42cf5181907e1b3a8bfc51f0ff21da27d3c03f02be05a468144838fc6120a3a0d13706730ce47d3443f8e8210fa8bec105226145ee3cd8292a2f31acc36651778d963c1c14751318666010c01f91311b6244a468851318666010c01f91311a16125c4bc5131892a25e2894c49b12f133ce1cb8cf2866744a402183331b0b36146d88daf1d770e946d14d859b0a36de6dd83991b5136161cf839b1b4d33e642b8f3c866736dc8949131007e152c0878397011601e419984548a9334742a1c2e302510cce6db8cf9225244c4199804319620e8e655839b19510cce8bb85490a860e8c75d8d4f00823594044833322f236121d1d1770a92150c0448043074635243228ead22f635fc199c3331f5145ee02080431abe45e60fa88b687470e5c01f839b074634246d684991d76351c37d9169008235740448079057a22c413981f51af945de0088005002619147df8ead05d6039c8bac463207145ce35d86d4a26339ac4bc51299b6e33e48948545020a364a894ccf9225244c41cc81051b1544c68988cf8a2a3048414082d8a26304146c7512999f2010c0828d8ca1931b0c8984f53811601e41fb84549bfb432477d4dfb88aa19043014db79b6e261267dc677051d33e60218cf919f645446fd4cfb808633e46fe803f19f633f61cb912499f715142a5810a99e7022c03c845499df0104676808900f2092c11f8cf31ea633ba67cccfd007e33a46788db7225233ac0838cfb073e126467c854b12d944a667e803f02fe042c894854522cb454467c5129872e38148b24db7872e022c03c8533128236dc22c8cf89b6f14cc7028db7225145c61ce8da6a25325041cb808b00f244a4082808b00f20e5c4a084591b7545be2b286330b2545b62b885a09b0f361c6b4516b914a062c48d51698c0618042b885a49b37190c30145d78f260a4a2e9c5d70d1e174a4a0c0431282366c6c6516781ae11b42675165899e458e23184fd092145862848490a2bf1abc382515d87a2189a6cdce051b3636de25c84ad12fd366e4a080431b6621b401f8d0b086a10ec0458087006e36c4082810719ee34cc057815b0a621ce402080431abe09341258db70e26366a8acc64500de102a4a0ce05073e0e841cc89af0d9e20e43f1894112be13b476d89789283456421b89410a120e7c1cc8da9020a40728adc2f31e11455e1a683c4a28320e4893c793051943360ec8f36a0a743343674cd3a0a6334c0988d16a0a704cc0968cd09c0b381482991410da6455c89391598732362a8abd053099a24ba8aac7e30ffe454e276853a9df33be424351418576450476ec6bb1db944f6172913c90ff2484068887ea2a3010c67b839919e9453e3218ed4a1c31afc15c90e0a29b190c37f514b88be11fa829cf010d7e02240438041007e0aec36c810f05560ac438f8ebd063e0b3c829514984e635fa8a3c0430082357a8a1c1f51b0944ae860828c9c0b0aec7024e6b808600fc6e18d13093236ca702d12b228639ac0218e5d007e38148a2c49912f1450e045808722861c7c29851438116021c36c86bb0a6145060448087008200fc15586bf05624384140831ea27f1edc4304d8783ea361a826c2eb209944f6280812102a144ee3c9828ea2733b9c4005137811201e4139513585c20d0a899c5010dfd44c6020803f062a0a0415a512b899a0aec895512f80860104896c5710ba944ae0458079225311646c7512780863632892c08b00f21162891c041007e0c3c15550ab8dee42aa17ec15d05f9448634a8699039d447e140911d85c60b6288dc50102ad44661a4839b06fd1f46285848a86e30f141b887bd0fa1445e2e49082a22b19642bc85ce9d431b0c38b416185ca3a82059c161016603b2889c3590d3507ae12281eaa22300cc2d2510f834e1b3a886c143206d442e214862106b20f6a854c7210d621acc356897912fa314c27d85250e321c54176831b063a0c5432386610cae2d040498c57221a1b9c8548463183213d4279910aa15319dc33984e309c2044c1e182c521521842886c4fb0d661a7c886863517d611340d5855aa21b19dc33886730dd221243d387fb058a184408983c309c9442e5f58a35089a44260cc90f8a09f0b8482751079072202c2c8510585c21bfa87bc6c10e293b4e31b90f690a31ca476943c1877e21441e051038d7e17f436a51018d020a4287fc36921fb15942c850fb8cea19dc85a50f98a0e156a856c6c3061e42b287bc3670bd2164287ac6af0d9143ce1b4901ea1e319fc23a8596a07b13b481e50ef87a21022876c57121b143ae3ec8810a1d315cc1038628a1cf0bac322806f0469439625f90229f3301540298f989d971a9476550e38d7a438639386d6a1bf2024773828ca1bb1a7c25c84f11f99) (ReplayFast.packedGroup 6 0x86c6ae8d7d1b5608fc24d8d3102b60274078421b8df61bf4204808700220d14165821a868b031c669814d11120d94441433384d6150c42580d70296016408380ef072e0ccc892854f1f6e33ca199c413015e0e5c0208cfd0a8a0eb46598c99193e328c17ec1690936027411f80f082970bf40a5804d072e022c03c833307f232b41d684588667052c1cb808b00f2114c43484bf075a21ac1b28ca885fb052c024804d008e0e5c04580791922334467084d71ea61164166c5510dfd052e02480470096021c008814b19a2335c166821b85d604a20a5c049009a01e4002843f21020fe468f40d784d6035c0a5804700920ccc21f8d210732346a0a5c0d704d60e1402c814b047e212c2a1810719ba02740ad80ef015e00dc11380ed05fa369c10d83490056343a17ec84b0a86041c66e805904d6052c04e815b081a1da43ae8192843700dc6d38d77069200ac39881b304363532076c76101da1d4a06bc26b070a01640a5823f1096150c0838cdd013a0e84369815b01de02bc1cb803701ae0ccc2a082fd07321da40c98227009635c46cd821d22d10bf61c2823f020e337404e815b015e021c00885471f661d9c3b183450efe0bf40c782bf025604b40948d208a8f369c0158349020e33741c28d9f056e056c057803710ce089c0c9818f0a661ee43bd8d771a1e1d4a2a0c05904d6052c4258543020e3374045808906461d7420c840d082e104c6e08caf1b3e36f46dc87130ef6151c2a0866b0c3a1bfa3aec05904d6052c4258543020e33741918385047e02740ad80ef010e00dc008875d07321da46cc884f032204ac0968d1b025241dc15f8d7103761e2610087891e75213e01b8e8e8ebb041c66e8323070a08fc04e83a10da6056c0578397006e369c6cf8349005621b411387531a1e35dc3dc81910a661d723dcc011025604b483b8d208ebb02bc3dc875d22cd035e135838500b2052c11f884b0a86041c66e809d02b603bc0578037008e009409982270322063c29987690646369c6cf877b0f72016c3ae836501ad1dee04580870832105c6e0884f1b79089e3bf877b0ec61ee4076c37701d901664258543020e09ac0778397044e33741d0815b0da6366c89b91690642088c19980250266025c02c438580820e146ae4227872e337c67f8397020e022c03c845508b2153c2a88645044d33fe65a8ce3873a32a2113c08700221bfc175822705c604a466988a099bf022c04480790da63ea46cd84590c06153c4a0c6a910a1212e425914504d5212e07780c7007e042c1358db704d603bc1cb808b00f2116405785330a96370c0b48417093645fc4a0454384d6150c671405b804a02bc0ad884b00b5150e2a18397011601e47af80ef018e2d8e01f810c928305a45b147f985da0aaa3e4c1690f1d1da629989408a9313fc203454381de031c01f8108887f021c00881450a850eb62a78cfe84d7010c0778397007e32ac6c68d0b015e0eb421f8db10f9234cc0ad80ed0ec61dfc13587691b5e153c2a48097013a337c6bf822719fd15262a78533008600fc685815b195606442a4813319fe337a3b4c533008600fc685815b015e03b43b1877f0ed21fe46558079000a027c0c88549025604cc66f807109f6191437f85471b66103c28f426b808600fc68580ef1b1a0eb43e48d3302b602bc07687630efe0e5c8928daf013e25040c8812b026609ac66f49418a6e2502135c043007e342c0ad80af01da1d9c39e8d1904d635ca68cc09f008600fc685815b015e03b43b1877f0ec23cac0208d5f010e00440258245037603c41008435057e0644094812d1a3909ae02080431abe087410b8d491afe07d411f809d04d5016e099805a9a1f012c0dd873080b7025c02d47c9808610fc0838db0887f010c21f847b1b4510fe06384a5204625321d6c043075a36bc21f8ebb1b6110fe02187c91b1a041c21f84fb1a1d10fe07780431b1a1f241d681071b5e34cc04f803f1a16056c29980370a8e36cc2078eb30f921ca4021803f1a16056c1d68daf0a6601046af80ef011201e4002812b0266337c03883dd2292027c11f803710da10fa687c0ef00861f242998d33075a36bc04f8549195601e400286ff1a1e04ac0998cdf0c8a01c2687c0ef00860eb46d7809f007e342c0ad87c90a6600dc7594549808600fc685815b006e3acc0438043002204ac096854899ef04cc7cb43ad8f9203bc06383ad19ee132c0218db5135e17bc45b4cf799ee00fc08543ad81de00fc3e48cf7018e042c2ed80430866363425286d3075a1f3441f86cf135d33de021803f1a16152c2a98db3092e36c23e4c397011601e422c87c899eb167c676c69509211f260218daf1b1a00fc68587c91b62041c6998ced0a6e2612678c6570bb133b64a089848f93125c25684b11c0a262a077c397011601e4077845900861f24675cd8d19c7362c1cc8d8e99bb010c6988d37073234ca1d0c0430742368c6d783a71b690e861d08dad073236fa3e4d17d22c90e161cc8d628667338c1cc8cdc829735f41cc8d8281df44c4077814b19ea154c0828cea829703bc89880431b1a362c69683990aa6363a077cced0a6644c419983970086057c0778ca519e236346c5841707320d246c7854f070a1f2466d8cff0296461a3e4c74f011601e401b8011008e025c014875b0496091422a8d891ade0f7402d812b025e))) (q (q (ReplayFast.packedGroup 6 0x3fc6286883910821f8c4018ff0a0e71c8487b50678e461c52832c0d12031410e361871c8393072475c503b8dc240a635290969dd30bcc79e8ee91d71406677d8f071e79404e36085d8a0130d642cf41cd839a06fc2d04d719ae221727fec4ab096e2eba7f0c4ab096e2ec27ebc4b51f9f12dc5dd4fc189562bfa7dac1d10b493ece3668d0190721e4c3f18d009f5742c42404fa7815611627c0d1410d9d356e36e8d5a99f7201440488391dce33ec3654f5f831604f27a9c0d114993cee2f891829e4f40942424f1d8da634b278cc64917913c3626683b89dd719246334ebb8c9230c2759c64916292e7e25784b9173d3a3e2eb88389bf711fc24e83990a7137e6828832a9beb17ac7c04def86563d1c3654d8388be360a6f3c00d03c1360622f8d809b8709c411c4dc18d4e40ea6decfd103923cda6dcc8570d9936de1bc85b69b6315a432486189b5f0bcc5a04dab8a2614ea6d2c2f31695368e3598b029b3f1c2481f91529b3b0da476d4d9b8fd2210487a40d7894e03440c580d711113666074849e9b0703446c0c6b31ff935ee225840a9aef1e6c1474d7583be16926b9cdef1bf21c0c6fa4d7190763cf26b7ca5301a230ea6b6cee7051d358e34f86a315e935860b680929ab7201441c8f3c9aab16c41654d4d8dbe404a6a5c2b70555209617988249a831b74402883921e934d625984b5178934be3578e9c9a5309441394d2190721b2268fc0d11a3b121c8588292924300044904cf78d4233da68dc6a519ed34660c581369a2f071412c82129a2303440c58de69a1f0ecc2ec85fa9a1b1aec38c4d0b83162e4a5d9c4b3096a129c5d94d09949e18cc5234d038c6630aa67bc6df0c6633da680c48119ff1a0c1474cfd8dc23f5a67bc565202533ce35180d1205133be36e86af1f9933a67a086ce99cb26943198990958b1b8436f8ac499c312d42538b0096331b7436f8b1899bf12bc7e64cdd961e18cc58b474d81321d320c9c4170325052e2ee814a99b31bcc855421f884241fa02ec63f043d009e013805c99af18cc87f4cd589fe43ba669c5dd20cd334612a9072999f0b9480c48338d3e20ca5e0c5032185219e280886692db14348ac49518c7e43a2444c4ed2085199e3918666910718ec80441e98b8207a2435c71f22e521a638f8eea8ed318fc3b4486782421392427c1211097138c34c82dc8f7f01240258fd08ed3269c3b488e08f7310bc3bdc25d01251da635286df0c62190c4c98fe11f9d1d9e34982d68ec3124406382928ebb17c436b82990ba11d2614082ac8e6312ec8ba4667861e3a82332c01b001207822a9c5730c7616822a7c6990561151e1a483828a8710a412e86250cd107ae0dd81ea8a831c8438c44d78066039a229c45318ea18dc60244538c6a18cc5fe443f8a0612321e2c6b90d661adc64243ad8d8a15c42e743a181a240f21c2cbc520ca2f021a2c1b30496079a199c46309c50bf60bc9036859b15f401042cb8d5e3c34382426b9f560c7a116c63d0afe0f3c31342278cca0244333421f841a08c210dc1a105d21c8c1a041e98d1e1a2434a81c704a607ca0c9c049007a12540b28f27223105a631b859082971ac42b191070d95045608a8951095e253208ac4b5095625b2078c6371d3903be22b83ba804b158c2ee86cb1072202c41786e30b210006012800104d600fc688839b1a1103b62868156804b0094000826b19fa33ba012c0ed0a8a154c01f80010a8609ac0778c951a06344c7d380f101d604540128cce822b105c01f8079000a420421f8d0907ba0fe468083491a1a02c409683c51e3a0452012c03f000203b42a985451a263e9c681853301de009404b81331f6903c637d8ce881db09ac0008cee81af1f8c3ff853e80e71c1474686cc80b71d0c36740599e3207a2000c84b0a8603bc135805901ae000467e8107029603b405785330a8a03c40158cf302b60f741fc805b00e6105c67b8ce480b705a402d8cd882d3056c0578041013a33dc66a82fd19c903c60ad80411aba35f46d5823f013a126c20b80f081db02bc1cb80790082001464c8d271a5608fc07691250a8a34ec0b48417093603c483c83f9210103b67a9808b00f21164075c54f05990006135884b01ae052c02c8543020e03bc0578041006e00040758413069a03b46ae8d311afa08fc0ad809d0e7103b60578041006e00ac0768d271a5634bc11f81671f661ce43b090790e62343c0d98d29043a3492076c02b015e010401b815b01da35ec6ab8fb304961d8439c87311a1e025c0d98d6d19b208746a140ed82b60e7405780c7072e022c03c8041006e02740768d691ab61b4c1918241044e064c0c785330266114c2678cd507fa4072076c09d02b602bc01b823f0e7103ae1cb8041006e34d46b08d811b3a056c04e823f0646089c0c9853322490006135884b01ae052c02c8543020e03bc0578041006e000469a8d611b4a36040ad83490056027411f80ed0e921cc468781b31aea352c10e8fc119c100062a1826b1096035c0a58059020e03bc0578079006e0014209834d06661bc437b86fd043610fc84083dd000200ac116821f0ec203ac3df8d16843f010401b8731043e0b2c0dd81b51a7d0b2e0208d5503663502000c413015e01046ae8d311afa346c0ad809d047e04b4000421b8dfa1bec0a58107015e0e5c0458079008210242298545097e) (ReplayFast.packedGroup 6 0x48ae9158592859b15ec1664f399e72127a6dcc6af1b713f1e3848fc710b91d867738760a52f04848dd443d814210f28c0c80f23011e2611e8788a52b07f43238612a5270b94920451f80ea1fdc28f40ed80d603b2775ceeb18d94a460898150a51f159430951f385761b62895c6df23e542ee89590baa14b208c2b290a4a51b4144147528b8e3e21a42178d0c8897110c225528986aa0e528c1c6a123053a363668e8d0e0d1d762b8875ca50f3a2c6f24cef8d3e33ba800c3c308013b6e25990011db54a162538bb0a50710dc5d352818a1e0bb48a0527f86ca423293ec2bb0dad49ee14c82d6a4f319042cf5277a4ca139a93ad1311c0949ce27784ed15b949c603f8530a4df201442d870499171b7436f8c8a8f77109c1ed478786ca3b6a39ac4f317ed08062778bde836b06d439a878704011cb639687bb06e549b62b885a2a4330fa429c4fe38d663f8a84cc50f0e313b8677086cca0af19d48464ba18d5215c482b4b97972e13bc5d04fcd9fb21e6c146867d0cee3f32613c50d0c8248625decc2709722eaa5d9c04f00aa01dc0429098801f0144007925c973f2ef45d98b9f24d93f3e14382d6977b49bc7e78bbca4df304461284b117412ef65de84a9189149b660d84ad175149ae34f8804a4d312bc56a5267884e10a48e4521d8a164872932c4270a61497e92f8a5ea4c705c40a8526194be17bc56c525f8bca2c52674c69f19d1497616c82db00a60a1a92dc05100a60b6a497c001125d0a1e143828900414966028804f02a9495e2bb81ce9ddf1a947774fd990863f6292ac40924a7029c22c521d88c64872928c25d0e2d493e39183090e31493635482870aee1a6a912c50b244941d621b8bcaa0ab15a4324905520e9492e2f886daa493142c07084c3092547c607091f0a48f129424950c388ba1a0c86152458baa1744216838ea487190487642cb8a2612bc16550c3a1861242912c4c5244948e63529238a483048491fc281062a0b6291ec281062a0b5a91dc4cd1d8148e640287b1065548de2898538a2ab129c8aa52358ae2176c2d152338c821692918c4f109de28528e4c71f239148be25292249adb35b4338867d219548b674e88390d02449a915c677225548a606384a5244f3a3c367522581c2124a911c0c7098a408a910c6a50ee61de477386e90cfa0a3a68cc4f11a31487e25784b9175d48760708490a4371b142be869aa43301ac2054d6d8d3e35b290bc69f1f99485621b8538a4271ac43598c549fab1a7c7ea4def831637ba908c69705ad483e79f86cca05f13f48174d6da326202433b8d6ca41b1b340e88e8ea41712c4620520985020c4416b520789861232901d20309de13c4508520589ee2722901cbf109ee28ea521d20317f613dc521520389de13c450d49dda4062b8427b89dca40713bc27889d8a40313f423191ff8066124278bc64923823c5c83a51fd8d4e0a0435f869aa3f71a9440247438e861b2a8fccee121e90b7e14082de9d3718cc74d90fca3ef09948e651f5a3823c5c8f450d3a1fa20468698810a3e73b3487e51f18342055a8f3c79b23cd47be31b836d211947b60bf8b5ea3d71ac48c951e98c921ad438251e78cee0a328f2c63523a5478e0fe8236a3c31a1c34485cea1bf1a9486f50b3a166121a8efc5130e09476e1bc85e30962476a8eec1250632138c34887189f57117c7d551db8d9a20fc8ecc8150b6d475e0bf8fde9b6f15a43248db68fb70bb43ed5081a102307a8ead0c10525474e36e86af232537ee40187f30fd21adc22f85131bf5474614086c50561367e2898d9ea39f137c34d508d8d4642328dfc2e5024246fa8e6c17f0655472e2f48cd6a3931aec38a519d8d6246728e3c1ad0ab1213e28082e5109d444e1ab9112a2f745ec37451c585c237028e1c4ab096a31028e0c5690c9218428dfc4e3237b1a2c37f51bb85c20a0418182d8a37312d48dbc0d11f652f5e5078bd7141613bc50f4bd789e213dc5eb4a0f89e613b427a8a0ea36b00c403851b3945213dc5f049fb96ca13dc4fd51ad895e2872422c18b10890a4640888130f361fa48d68290a36312d47d951af883a15527d9d0fb1f6528e635786b314710ca63bc87b703160b8c76b82d702260bb409c832900ae099411a51ad8d0612128d5c6350c662ffa8d4c0a700e12df63598b7c8b070d642c14f079e0e1b228d3c0d121f645f28d2c46b024e138a8d1c1d92089468620e83daa33f015c11c519d8bba1b2a8cdc1d9152146663cc879b0fd21ba433d8484a32f0c548cac6c30e3133fe67f8484a3271a947e651558a2645544445025a04a121a8c8c28120b1463e2899060a31b0d4421283daa3171b7c31a8eaa907b20f443047678ece1c628c4c6331009461e2558a2ca30b0c4c16b51838dbe1594319917f9d9a164a68dc8e11a36264a8bece8f0d9945d602a917396ea122a8b8ceb31041459e78386cea2cb036c7be51598a76116c3644ff58a123fd27e3c6af1f8d45261738dc0a28b04fc2ac4c45897212c462251418e3e343289bc001126944c64da89850a2625e2894d1690b4d449634f86a511c9337e3598cdea1ff044c7e850ef896a3fc436750e9896a1b3a861c0c7051d112e2258092a15705fc19350978d4e1c9437f4f519ea21b32840c4af18253f163198fc4a0ff06540495079818e044c0aa50778232054a821c3152085)) (q (ReplayFast.packedGroup 6 0x37269af91310116021c36185310d22138c27e8501022a004400280e709d6236c4c2803f1a960bb415b810902fe14ec3ff87fd0fc63a2c7848e5d1301352e020803f1a9536ce0218db30b6a3722898c6c32261219628580e1240d218e43187bf1ffe21929b5c0b5015e1202077c00112461a4404580790086129408a8ef101dd0b1613b82c4a6d318c42d28998a6cf130c72ec985007e25a444480c701a204240d088a69c6b130c8114d5588be127246dc6c3130a234c04580870a62239c28988db00860adc72e48db930a234c47385130116021c298935f095e236c020803f1c06234c15b8e3491b7355436288daa6cb191c0394d558b6a355249ac4ed008601047218e7d26c6217c4018dfb0a7224d421983baa6c71ab438285b50d8a26829b0c00126b94d7e35f89aea6bb248c2898936a6b726ec289897e9d9b3b340b4520f89da12d49074e3789ea121a71ac043008238d424d8e36a6b3130c8175357808200fc9aac6970d1e0ac29a9c6e104ee1fd29a8c7930dc209dc3fa880509d6430a9a7cd590b6a36329a6c83926971f8c8a553498086010401f86c526561a5c15a4fd385c63f4a8a3c1f5228d4d1e3218ced0b493f6e4c5820d2421262e31f8fda8f0704544b284a7131517362e692e8868b06cc3c18344a5ab01bc96a46118c661842956c50125594a3e319928ea64f19146ba50fd8c6643f202ec2e300b9009e04c802699ab18f466a4d0d8e3e3432967c501259d436e321932696ab1b745aa475d8d7e1c9415d90da804b1a84012473980721ce2202c6bd0eb9100e20286f9080537e66fc8efaa07f14e481f8ef4a04b1a8c812534584e209bc04953398e4213ec99c4d0d8d761c541318d0ca6871b043318716a683034477d478789e61e1a99fc20505b510fe25f843e834f069c365533d8792138299dc25720dd471e25f91c6a67314942ad528da51a4bf299bc18b09e214ea87acc870c6a302a42bc85721e94cd611c823704de084a6e1c0631b854cce027805508114cc6028805509cd3b6e2768eda9f4303cc158400f85ca0144029808101063e84007532f8aea167a996c2e903523eea5ccc17d063d2e5e5cb84ed09e62e62995c6c50ba94ca62778cde9fef3fdc0b8817702a54c9e2bb81dd0b414c9605d8154839b07341095323823e03640aa53218042047492e4f599eb21d0a7bec11d18ab03647be43c5878a3152159c51305654c560899314a63f09dc989531d81c2439298dc4bf1cfd075e0eb8f3696ab1b8436f8b54a63311942484e7380a2014c16e4e718de2055a72cc0df0069395e7398e709ca3394472b87031cb14c5e0be82d8a62b07f480d531385e60b12532ca6509e6299a988cfaf09c939d6276853e9ce739cc3818e74a59f047c967530f8a621392986c25104ae18a2985c6970b3d350634f8d40a61315d42d2530784b6084a982c6950b4924362b9890ca6070bb43cac7950519358e3528d62a6030ab497fc0ff056905be12f81f2822f045c0a8816f01894bf617983269de73bcc79b52fb879a100297cc50108d6047c97c87bb09cd4be628092d109c60f6c08f8ecea5ef046c27152f580024b8c45552f38d8a4bb434d52e3a5c6351205fc2b1017e1a6a978c07d00f60c7a976c28325d94bbe020808925954b8e9718d78921b243431452ed850a0082975cd15093636d2974c26103e53a363578e8c80e71abc03952e789de10dc29f52e58a1e4b42971c1f51ab12f4e08d819502a12efe2878d70977b2f4c5df8bbca5c32cec79b8af6a19f01bc8674cfd8d320ab2637c6a519f92f4e5e98c3f096631ba5dfc4b7096a2efa2abc1a30aad0b0e17982c2a5bf05ec15552dd8a02046c27352db97a210dc60652d98a0e425a05cc0b901761a6a83fc19f20fd4b5e0b8831ea58f4b1c6bc52d58a1a3eda968c50109c14b3615d82ac91f70bcc47d851311ed4b2685f8f3c921b18fc964890d0c7e0bac35492cd1e761cac89952cd8ae618fc31684290cda077c0ee890d0ae618fc316842900aa0224046850107b2008408f846b0a62138a486c5730c7e167c31f85730c5a10a4964884b03be077432385db259a19b4876890ca59700fc043831f0555243631f82eb0a0e425c02a890d226e0f64968490d80aa0f649688001126e243496588eca5a3141c175819900424b4408f92d380c6054a968c5070126046c2938021259f11ac27152cd8c7e15cc31686a905d6141c37f92c903be077404492cca4271b2c79e921298ab1ac462a52cd8a0e01541ec8021023e11ac271854d01b20542965c2f310654b2617582370462018c3e752c783f23562868c69f09564342425c2eb0ae618fc106862925860484280884b05b6098c389817d1f414b16572843715b135c66b8915ea58708348274307860a0c1a960c63f257f141c42852bd85d6018c1388234a5773ffc43392b988d20f6a95bcaff09622b6295ac6af0d423a6c23b8d5a8abb068c2ae4ffd9bea2a4a2aec4490ab92e967fe8ba50962305a959c5651da54ac635792af8d66317a955c1fd25554ab609084e6a5570f0c30b52a98c06173a953c5550abe14a40cc46118aca18422efc5df19014a962f485eb14f94a8e36285d0a5431b7436f8c38973b0db45ce529f8d6e3ce43824b9d86d22e727bcc4491ef1494618b925105ad4a7622684450125337e34f8cdea537038494cc50b0921) (q (ReplayFast.packedGroup 6 0xadc0d0833c91cf13242ab48c38d3e13dc6ad48bf87f240aa263c725098e1b5245ec6a1214922be255934d1ff122ae01f925d017a0082453cab1114b18d4542489d98ee226631b8c0682db05b402880ab1e3d0a8614b82a12511223620b911886ff104c1a6837e90eb18947b0486f8ae618a2431c2b722451e863d087b0866713f419947f9898a20d23e8c4cd10691d0677d85b3a1622222244c2ed21310c063598dfc831f237c01b8301091225e42d984a5130a45e441c879300021d040828107031e24dc45f89a3056e130c4b484ed2372229c89e8001126e0224043831f12124d2479b85f303b226620c7c4a522f220dc745800100860104289870900e60bb4323818f05e64bfc34b82810bb223fa3b2c64321d91d0601b8301091225e4252808b010e14c44c287650a264d943a047658b66041c08284a5130a45e441c8793000202240438041007e24dc45f82b7098625a427691b9114e44f418f8909056a1b8479b869719be07440ec93688e8301042898db31acd063e28986b3094a010c020818f0e8222ac49485d90af215c42b0892b124e18cc6fa47418086010426188af12ae17642bc85710ac225644a98d031be916ce25285b3130a45e441c87e300021d049b389368e8345e441b8e8b008200fc3a045b38112010401f87f9259516ae2bc898a8913122493a897e89130c0404580870a6200dc4c28089008200fc2d980c7020a16ac70289bb05560ac41768699050240f418f89650eca122427145ab860226142d5935a8b670c0404580870a6200dc4c285b300021f4470284cd26b91f4608389bb26b634ec3e882b702b6246c0c6891b226e130c4b2845f09da1adc43784a5117a218c384903f10b6217443087e30fe21edc192826726d61274206873890c7246c02082ed05e64bfc14089068fa300fc68945b3860212944c2803f021205fc93a935b0fa216cc4b247f985020ac23e8c9bb008200fc276853b0ffa3a2c3a0c7f90e1116ae2669360860326d404580870a6226144bc85131cd503be27691b0806f1afc4c28037060212bc0774301806e16ac34889850e820c048b547418b5600dc3a08ebd0d8625fc4c2808b010e010c01f935b0a62380424c8e1e8e8300dc3488301860225fa388d13f25f90c0625287d10f0500de361803684f31a4c34881211ffe0b94388403790ea16ac180874110c638144379125130a1ab401b89bb0dba223413c889912ca133c276845f072e12743f787f30fe21f8c402885f1002452c77a87050a7614e41f482f505ee104439bc18d0e5d16ce261913684f316ac180886310ea22347029137098621d44318e05060216ac3a0808b010e14c413c86c513420df4020803f1c0622344dd88e510de26144b285b305da0bd417b82ab020e041470d8deb031a033439c45b39b3e40f471d817f018e0a74084427990ea218c70283011376239489289851132259422f84ed0dba21bc35680370d8a26841bd85b50b661c1494f885b10be1f8c417880311124dac13c853b01a61cda44cc5ab0602218c7028875226e130c446c08b010e14c470289bb130a1d043488043008224d473e8e4312ca4d8c42f8803266e1f4445248758602218c702897e90c71afc18089850d864d6a3a0c9851236381435d891d0a262442180c5ab060221d44c289110a261b0c48e430191be21d42d58985060213ac27e85010d5a1b3441c879f0f261d048dc894d0a261b0c4b447418a1e218c4464301930a21d446f85ab0d22143c27181130602062c4c2850f0d5a1b3441c879f0f261d04431c5130d221b0c4538fff11324bba3a0c691113a0b143a0430190ea143c4c288df0d5a1b3442187b70b560c9c176830109e2218c44ec69113020bcc3a04863930a21d446f85130d5a1b3441c879f0f26143c020803f0d860aac44c88a68e8322347ff88f686031ab44c286cd10861edc1958841100614fc0508037064e09040b5840f0d22143c41c87710f3e218c271811309c2000404580150e5e0f741ed83011d7a228409c83ed1936464a180c6050d861a4428786ad130a1b3442187b7064e0cac120816b081e028401b88390ee21e7c43180750f521e4c348850f1ffe09040b582ed008200fc15588fb06021d0479b878d1fa1218e7e5886290f313bc4024875930a16ac04580870d8614c448b86c310ea21e444e8d93053a368244ec6c30d5a1b344208803266e229c41c879f0f26010401f82ed0556226645f87418d0e1a447ff85011212138c79b811303a207647e8899905d6190c0fe8741046121e635686cd1082200c99b86c5106e3a2c3478db900e60bcc32388c3113221e48f4898b1139230e3488fff120521d635686cd1082200c99b869111ce21d46dc82f31ffe230a6a5c17f021511860578461093d2606361898091b7048440dc2e505b116ae9af8dc90b561d9408a45ab8b561d946e447a18f3e0b123b2c087007e004415b8d4b060604a40d080e1021116ae6e48113010e1b0c89888db130a4d7c356803f002216ac15b8d4b05da0c0c77a812910b606843cf8109058a031c47b903d11e1063e22f84ed107220dc42087e31d161fb44018dfb1112452c784915f093a14e429d80d10692057420c818e8b5726044b485ab1a95063e04f818f0eca0e022d5c45f0d3e1ab417686c50606268c48486e104ee0b143d0883b0fe2206c36485ab0939) (ReplayFast.packedGroup 6 0x72c10947f78af218942e84521892a223429087f70f894e0621187130a8a14c29bfcb831565373680782c49b4b0bac0318156826304c46e64b899b4a2e2299dc2e323094bde1918ca69eff140497b4d578d523dfa631c0af0e7105260a48aad805e039a54dc11107eb1a9c35583f51536129c2578af495370fd43538d5726750fd635486a707ea4cec2558c6303b22aa21fac6a90d4e1aac25384af07e92a3e5478aad09562a6a963c42d07292eb62558bac9aaf12ac5854d45a112421c11b41f79ab207dc6a2419d833a15626a9d2c71b2935460fb8d529a874c3c04940c1818204a269fcd511aae34fc6a18d579aa207ec0fb8d569a7f07e469f527d8d7e49f2868c2bb0555431627a84f717b53a7e2c38e9e875b19ac1d6509b8d6643424c4d37f215e431484d8d7511c6258c4a289a909e618d44c490b913724e044be4989928a26a431a86df215e258c279898919be25f29c0c4ab23a54dfe27f864526654df622f84ab090144de0689136a6f719042849332a6f3141c7c8509b932a426c8625377809e014c423530f810a020402a8051261d4dd602780530dda1bc411b4e7385c239ca7ccc63f1f313a9e3228ea6908b13c44224f9b9f3618aa946c27725194316041807713664dd49bb827321894dde35f85db0de249f29bac5db21c14dce3209332a6e30a0473942df80a6014418a82de8323014c02882811dad04be0978190a6df02140408530a6db014c02882dea6d30b8416d5367810601dc003801704e607840278053045d42c6360857921614d96139822ea6c717ac0ec8e8f1e7933b62848ced246535de36f863509ee2012409d0fd1d36204c33b8d76a6c30074234877d1a07340c270535d85c6085c12a82dd02ee024a97fc6e7214b17ac852525d89e213b4510522d834248ae070904ca40f0b8c89582091f9d154623190390aa24bea895c021024e4972893c3c90a4613824f8c4ef09ee27c2875c20d0512049c76b4d7580a601547984cf18c8635d2663c20d05c60174624c237014a01c2620c57703ba48ca16ac2d50d35032613d80c9051d3046278880497cb0db487e4aa5954a2bd2580c3cb0c4d2b9e07e82ae954b0db45734a9f90162a0689386810b2904469ae81110d4e3172088c111096a48aa4e3c5a90bf51dae31b893488df3dac2e843f5985a076454a429f949207644e8411182222bfa145c1d9139d04469ae80d1240e1bd43758111138e2c0491684b7096a07645028c111ef23102088d35d0d4e044425a8c5c8223031c37a84a526ba11e423d92070d521bac1fa904d0ed6157c62680c7094a0444085829f26ba11e4237847b240e1a2434386a70d3a07645518a81096e18dc53d828b1ab644ac97f8a9d154a33c454f476b8ed62a621fac6f70dea055c02b86a90dd61a9c5f283f51ef2180c66343f58d52313425286f50dd6157c21986a707ea31045f643f58c6e0fd48758598988324d431b8bea97cb1aa43538c41189224d431b904d17c94d7e340828ca6bb1aac60c535b8d521a9c301533b8d521aac60f8a8d03b22bb298bc1a90ab10a2e2b186b10d96009441c828b1016165202cc7c7036608fc02c52ff8766331a965c563214d2c063538b00a45b1aa49168afa983718cc8954b0196021a9c3558c1b01a228da944ca4101a2309269acc2d1a6a318a93ac4b724e92ede5db8d35174549d625c8c1ea45b0344517522b988e2bfc0d180d11469481e55086a718ba1aa42f58c4ca39f1bd4375844f236306ac2af51af8dea1a2c9984c118d5628b457c80d1182145ce36282b4a2d718fc2bc8628a2cf076496451658a122422804d00907b544fe2bc86570c5144de27a8eee9f5b1aac1758faca263031c77d84a522cd448e3be82fd09c1348680f8d20a233082476b50b18cae173a852c1d91269426632b8666a05710bc99d4fc788c640127bac3d110cd3d8e21784271f79361e0bc93169aa3361c6a84d6983f607d46b44f618df21bec0a94f39837a3f0a78fc4630502049c8b24ebd8d5613f437f4eafa3923dd44344e7d88be1adc3848513094e3ce2735c6f90dfa08d272ec50b22e51f868a5845f0fc1390e8e782dc9c6718fc10682db05ae1a5c26e862c9ba310bc7b141319c6604c46e8478181321e0271dc6410b4d02ee05b80bb09c538ce0998dd099fb1a4467e475b82ba027c3ad4e27844e19a421787189c4b09741094e1f883e0e4a70dce1b1c5a393c0fa8e389c37386c0fd81f71c65386e71381f91c49382e2aa80ab0ab1375e35184f5100936be5bc8daf18bd37466eb812d1ba104c60988e0a9c03380c7008ab29c07380c55585dd155d380e2f285eb18e1380663c85e1190137ae2f68c789b9301f422a4db383863f0a6d0c2e902a5366e0bb82d31f61359e1a68413070134ee03d808f08a9344e1e184e09937140c64d4d0382f204a264dc4bf0abd31de02580491b9d3196321859e980f15c42f885a0937710941a883949347095c7b38eae83d307a484385a49333106c208853890df18ec437498187a21df24b4c4fb0a4a138a4accc2f097e31924a9c523235e138249bc4f5242d24d649a8673245524d691686ca9257034427a8fb292531d148bc485584ee2152493c4f120c124762578fc69237117c2558d9b09011c1635886490e09244634a84e309ce0d643dd49098c7a370247fc30d067923ee1ec84e091ef))))) (q (q (q (ReplayFast.packedGroup 6 0x1232a2bc1d11e6d51561758a52a8a71b0ca28c5250a81513e18d9342a89b3bc434a92329e53044c3d04c1b8d42306a791c1fb05253c1e7838efa804f09040138f231e5133ee34f8cfaa27719dc89d544b8e32200c2879336901b195c7de45e98bd218dc40654498d621794365516d8be645b2a23c2f31e8d511661a863517bd510e0fd8f4ca88302743c2543f8ae24e9a3d0c7a1064d50f62b093a69e8f0c9c7a38f3ca87718d4572543996a218d45985437803a00340735433966218dc5a44011800a0044a19542f8cb63ef23bfd42f0efd50d69d6825f0a9d50ce073810ca8630e14736542f8ec602caa16cb2d09e227aaa15c6e119d150a627784f7147d509e0c592fca7e31a5c9f850bb84ee076485d502989ea03448144bfb97f6286c8df8be2a84b508c59c4e319c622c5aa11c9f701a22b1aa0ec0d1283938c64fa80d1166d092e3198b8e848f092c1238e309a1731ac6858a52904b0744412542192a6382a885d10b09c1507e09692fc9b730bcc6dc51b7948e2c3c61591b718f150760c5928ca017044c805541b8d261a3434c93829a07340c27354058d662ec20acc0db01c60082097c159025d4fde0559404a7031ad49fb4dfb895237ea9b0c17d2701477e35b91dea5f30f349b04e3385c638ca8b3c5eb22cd254e27d8952887b104421e515780364be26e1c2e91b853f9627a8fe4827313c409c44138826455aa07c4c3281d4fe6344941aa77f02b49fc51c78e52471a98bc729262d473e15d93bea24f13ec8934dd18e2637427b7c04f1edd22fe26491ce911b107445f4875885221d200cc4951119003e00c800e878b1b1c1e253d78e424f5a7f7c4fd1fdd31de0238c76a56b18cc95a4d0f9a1e180a7f1c6a31fc54c861729320817f0a1405f533585ce4cd285dc63321753f363528fcc9fb31a7c7ec51998d464662869c63321a5476e35991daa34f13d48d340d789ea035a679c4f519e500963588024a5f3002497c51758a1645d23a6c23d0e99003e003800ea5f713fc97d43c58d5e0f127bcc5051ef12f4e2808bd2a3bb14bc8ee521b8506486a8dfc4f5237135ee28091be80c301846bd477b8c4e18b4216877a9dfb00cc77e412f812e04ba198c6ed0801026604c878a865b0cb419886fe8a9f1a442a7475982d61d62a0dc68f0d2e177aa0cc0e501ba0b32769c5050c8211242004d2189de0db425a8d20901b1a7c4048fd5101a19cc769541790161a7c2778ed30c6e19e440254158a2640fa8f9c4c523e505863228160a7ab499c334520f8ac615b43964f8f8b0a17ea79fc72327a91d7e9cb85a488c33cfc8bc40d5837e3892015c45f0d6612d427686cd241e20e441b88410fc61fb4401937d2296127c23085390056056c06a809f0ebe3e3a883cfd50d9219e48834d9988ba36649d654138bea438aa08c2bb247537ee2768dfaa79b0ba49e6540f81c6123aa06d08905ad073e0f781cea08f202c2b08590a00f1ca428382e9208e401aa05c5051f214a460639290a81315c4919527f89e649fa6adc69f1ab54c5e2839316a80f19147f5514d8d524532a02c42320e1500e9a28342a38f140c8e3523b8bea48eaa00c5f121c1382e70584550aa938de0688e36a7ff11f40a553fd9902192464353fb89fe19041e68408a7f3108c22c478183ea1e029fbc5690c9216e29fac3d10dde1bb4316862b0d2a1c3427053f38d421a8c5d151d58c5a189c12ec25d0cd91e160258784a08b475482253f1855e0ac412f81c6a7df143c19953ed8a06425a9f5c6a31ff54f569ea87189e871a7c7a1524f86124f54927538d8c764e329f4c1d927cd367e2538d9ea7cf1a9441186e9101e1e6c9af85929bcb15843398de50c513fe685f8ff8a7cb218477a53e3895e45e29f0c4a727414f7e1798708a42b13bc90a53dd876e11429edc121063d448e23183d1224612429ecc573273619049c6821d19a94f5e36085290cc21c522eec5dd0d623cb29eac72306820cfc8158716a10b1ae484285baa7a70d541c74d1f89ea347a9e8c4ff08154f3e3949104a79b0adc84a53cb8d821c6283ec08f20f94f260a9802f02a14f1e019803102a94f1640486790b214f0e31f9148a35300bc8d445df86aa0e421c2c3850bbe17a42f18c708bbf177c63c4f7f8a4e3dfa8aec63d22b94ee60ec93b9052534ae25a8fd49a4f16049cd4d259a4a34ac0fa8d26a7833fcc2d151018c7e083417182369b97202c3c991010b2535ae0ec82771e5922f631988bc9aa3372c6a88d6aa77f133435f86daa77b0db40b44e9d8cf23a729ddc2eb02a14ee68608594a76f140c2af53b58ce233a2836c055084e41b29d9c6ed0df60cfa9d8c4491d7d4ebe1708340a75b1a4434c82aea00f1ca41749006a75710ac9cf53a9850249929d3c6430b49499617292649f4718ec7d153a5813a1e2a9d1c4ab2743117c1b684f308fd49967ff92ad1b0e49929cfc17d0a614e7631f820d0c594e6e1e88fa4a7332dd494c50cf8c8a433a9cbc6970d1e0ab2838c26320e14e3e04e938e9ce30ba41a14cd38dde39c21c2c38519a62f3a9cac2270cda10a4316539387964e4631e8fbc838f071c0f9538f84861d52429c40d0732214a9c6c5730b493cce31f82389e2b02b479941eb80963c540f546258c4a38929c5c3db09fe138a9c4d11d04254e1e38a868f0c4d4e16208824f0ea93cce12b8f32a707) (ReplayFast.packedGroup 6 0x2c5c5e68bb9175e12bc6b6486d8002149485c93f710a9218e0d5933890ab149482d484f8dbe2f2a3e7c65721ed1ece27f83d10c7a40142728ea508d604a210dc30f04351e0e29287210ab114de31f86fe892f1b84594437d9dfe14fa0fbc2090a1a01bc0fb83571f6d07de00082e5264200841699324831f00044278fff041251e2086c5790cae18a437690f68217190475f40a9815234a2045c1ef254502260568f6a80f3117c9f54001800224ba021c1f5193d01066968d930a6e363a01fc1890e7100de31f8628800300dc0008863031d00de00082b70219005635585031f21004e1729150800b190c7d64001916e004c0028001002a07843e782bb011201e402082730bf634fa00ac7cf125e245c0458089002a1b0c01b84c90cda042c45b88df133a26d44bc85e5007e19244d2886f03fa3ba48018902807f010c01f8d711c12125424b8e068217000415d89ae802b000415d89af0f9e267448b88b7125e010401f94491072210c3c987b711be00540e8828d1e6e0a4c13a8903018e0ad486482ed031e0c9c2648d4a802b24bc45b801511be21b4a2488430f6e20e43c9808900f209cc0fb93a7122e099c1348041007e1a5c15a897905da0c9c0bf810b018e0a3c149827b228e07d4682837d02b61ce20fbc64311be022400984a5098613244af818f271a24ac864821311420bac1184015922e005446f88b7289220e43c986b10bb6010401f87830e860a3417681d1056a190c34b85a4802b22dc020803f0f6621fc15a82ed03ee074400a41f7922e000415d892f03ee259489280411c76154c69f894713560994279918a802b000415d892f03ee1ecc4b287cf13422394892801518ca15842b989ab078225fc36f84c90d72117c0c790c910aa241a458c12128f521fe34b8c648f67010401f87b305da0ad413a869711be168c0e8828d0f36210ca24892f03ee1f3c04480790082255c4bb86b309561b3441c8793051a09cc0e88d3e8f67237c48b892f0f9e010401f87b31ad22674a24883910861e4c3db82931e6e0c9c063890302fe432408584c9031d1ece48b87cf064a1ecc41d944913391f3e49786c50f9e17cc89747cf800221fc36282bb0086010445b89af11be1f3c67294870af23a444da487f916e24bc17693490be6010401f91730502000415d8991135e237c48187cf22ce3394a4389b48f9f264485289ae8f07010401f82750cee3d623a2c4af08c107de02184c3077d0456175806f0c8a08e2087c6371a41021e255892909ea3a02008c6370ac63b32000c001122e23240088087129a1acc08a803f021e042406388cf031e37f486488f0821f05fc4678115006e07da043c92f010e01e401f84c316c6043c07081b0821b010401f84c9021a1e0a008c03f125e132408781a30022010401f810d8a9e40e2000c001021a23943a2898508da1e0e49784c90f9d1d16086803f09da12d43c1817f0212234c06387448f0700fc02082ab05da12d408689171fd2234a086c92f122e00fc3c180c710fe00dc0868109094a05fc46481f7808200fc15582b105da09d41938795221e1ecc0e881f7107645e445848c9800226ba43fc0c709922d8a3c1c46d125e000443f878301de26143e7c03f0f9d1e0e000892f10fe11b401f897f021e00440d187831b211f3e3e7810e90ff129443f8fb309da13244c2487f92fe13244c2818f0e8243244834745a2f21d149be47cf83460042000c041007e153c9ab91fd25de20d4266803f0082153c9ab91fd25de000438f88350d4e022c03c8015119223b43ae84c5130a381449189210e82143c43f91c925a214041758ea70f9e0f6c37f863b0082001400981e125e9521e0218041202715e432b9012a5a7457434a9004a41f15ac9074e09808600fc7044e818956452a704ce81093638220d2c1a525a55216140900ca49f0b84184925b249d506e30185d4a333096ca0d5033965210dc5984f27a1121d2267ac6410a1233d236ad199051e19f43418f26898317dc26086d50dda1bbc81951f38d7e47ca952c50b09253b7e347869109823b7a70ec577037a16826b0c0511ac104ce6f181331c3937ae6f592a5178617bc5554deb979e37ac5594dd5808e01346ea5483895630f232ac41104861952a40c2e305ad376e0258047009a376aa3fcb7509213c961a4803d08323c92247c159091d4d0e3909342a8fb1a6ca3cc46b28f151ee0d18507277551e62348020a76319149d85477895612d454c5475949e18d450b444188221102a39cfa901224ff29fbc7210a8215649fb8554a8e3135c2d252958df61bb43188315247a4a5438b546fa73a10a44c552058062078238dc4ef240909ae03d807d0a4a09ac38d546da68230aa5adc6dd0dc22d6aa35cb8318d631742538c3aa8d33184626851318f5519e31b8c6ea8cb31b46468b1d237e30f2975cb611412062c5dd4dc7a5d6371aa31c63f0b02082c314546185c6083442354298d4a13d4068917a9dd73bac63447b9a852285c2788bf685a3014c3dc40c182ee0b44060545f80f6023c22c545d8afe16040ac50bfa17e1b227cfc6ab1f3d516e17082d6a36746cc27a84f314312c0e58184ab15ed50c62ff9430a8b313ec29184e4a0571c5c81587188eab012c11e8754a7fb02b422c47c1a7fa32321bfc4130f820dfa801c20d10dd123668c84f120050bf626d82fd09a6)) (q (ReplayFast.packedGroup 6 0x4e925d1cbad174521fe43f8baa825b04b49be50f787b2189a86ac2eb219301bc28681529d3f3a7c76550b58f6e3fa2738c729035239c283fc1fd1bc941c639490d4a0df13cc6ad4f21835242dc79093168cb7196432d8092a0db196488a84251f79418e11a81c32409417e14081792239416e2788f42833b14ac0ce502b8a4a42b27f6c30f0cce0adc757833c804b0094503c933124f0c3c173886a916f031c923486b8d860adc78a44619c4e1c5a012cfed004a281c2308a0909e222dc5dd4461924e281c43585db004a1c7c230849717862b6453e905b27d1281e56c8bcf178611841718a07214a29f2758d1b1012511860128fff179e2f0c4938fed1d62009450492eb17762ec427884af08c13dc613b91769d633ac401249a59ee21c52230c49719be11844c889a5202f143c7e34eb18a061c84231902312d214948a2492796c200947588bc320561c7c82d84bd1fda1a842528497202e4bac4938bbaa0b718c44d282e31f3d40ae5e18eb1004a1aac24b9017097e2f3c5d88bbb09e2337c3188991134a0b8c106850927ea1bfa09ad053026a443a80bcfed14113ac601284c5094a37ac5e18b29179e1b3c41c879315b2433453e422d8cae08b41c790b09ca701f47584de18d82195c38e4ddf8232352a6eec6c325290f866f08ddf07c20f7c6ee4ddf9ca60fac6ef4de19bc2398c1f28e54a00f0744801c0c71fd13ffe38f91f29ff70c6c9a14ff58d763dc48e44e919fea3a424a3c3d1128d3fce07092a49fdb0094231929b00493fa682691f70229248e17589229f0f3e1c1184fbb9d9a066404980a71f753f5e0bb926292ff141c4bf4fcf8d663d0a493c92725022112000c00128fd0b4600082d09ac300046b04fb1800251f27c1c00128f13dce000924e9ee300049fb448f8002123a7b5c00128b93bf60008efc9eb300048154159800205623bdc0010ef53cfe00094189e4300048034f1580023cfa787c00127813bfe000906c9d9b000488442cd80020b32762c0011e413abe0008f149d2700048384e9180024e62740c00126b9397600092069c1700049794e09800244aa703c0011fe5350e0008d429c0b00047574d9b800239726b4c0011f9d352e00093449a5300049904d21800241fa183c001060d3416000929c99cb0004976444b8002112a143c001050d33460009174978b00047b84bb5800241ba5d7c00120bd2ea60009062973b000466840a38002028a0ccc00103312e5e0008f7296eb000476249b580023e0a049c001012526860008e9280430004010497980022dd24a9c113091900965d3802527e6254c4d08979178628245dd8ad9136a26444d5c2e3135526d60688497105a1fa44448bb093431d744d0495393421c7c353802527e6125c4da8161172e2f0c4d2895317352d8e9f48a7c936b009417289a125b22d8c35385070e3e501c4da4b63862a48f430f8868936b14944339267257526be0a7898a934326844d78bcf14122eec8df8ad8935f2ec401289a117860b944da89af140f26ac4c849b589da2eea4d7c9a1173e2f3c359849723262b624d5c20d2479269631b8b9a934300944cec7210a4a465a4c8c63317952616292900492ff000439092a692ef14944b492b909c9257e068874092433fb442a4025974e248427f802502d224849f9895f12ee25e45e18bbb25d62d8450484ff092e191456c80d11762117c253888901ae3fec3f584330c661de45e5813d07a2015c203497989ea13b45034977924200944b2c71f0d4e3a9a4afc0250d76248427f84cb10d924be7d884e4924300949f9849717862e9c5cd892109e624bc4a9cbbb10121f949f08bb0925f1c7c2658952804b00945e746758c8a3b520b6c00100de41344b692d502da0552012cba7004a1c8c33a850f0a4a14b42978bbb1fae2ec427686b3061e37ac000893322b205fc17394028ceb42b4012cba70cea009428785251762117c3598deb177613b47eb84970d923f548ac863125d60bac0378ff0804b50146f58ba716522f0c33a892f177613b47eb84971faa18c43198bcb07a24014406845d004a2f224abc32503fa24de13290e6925f24bc00090a90e422d8449984970d8621542a082ed04c60c7494e933902fe443c1c293d70f9e44245e58a090c6624da4a9c4fb0a4a254a33ac675174d254e4368e0b0d22254a33acbc327e6125c5cd8bcf124213cc40487e527462ec20b4c6452291043e279836d021e19cc33a881102d125361098e2504b61c5a484c2e90a1a24224a3c63d101924be2558bb09253068c82649238c8a01bc11b402595b21ac413b8f2d0b1e0092317c5790cae18ba490c6371785245e10692112739241e8888490892f1b7424b8bd09207240c1698980920718f41e8939b0c5615e478748dfa00a3dd434a88fa90ff12ac5da484f885e14c224bc84f092e129446f887f17764a145d348f185ca44ca24bc87f174e23c4949849691f713fc1e8939b1b361392478c6e50cfa19ec5048ad901a242d2476cba9173a2f12472c00128f223ec01048df89f61c84292886d0d224014a10462189f6149434a868f09c2188442a48d385ca405a43fc46309fa21fc24848cf824e244243fc87f1193131481748b78d7613f425e886c829f00040a7487f90fe228623184bf207121fe00090af018e21fca2e849708c61aac36182810d3521fe37286df0dc6) (q (ReplayFast.packedGroup 6 0x47042878d1294f334a42418a790bca4bcc6188c830dba380c31886411806426c6294e038d5e179458a85e3090626242ed8c53095645e44958843149a1edc6fe850703462e347018b4f05ca04848d893c9018e0364703912ca4c3031c89e512da41a168253cca790bc634a424185db099244b42ba83c0a25b120c93086310c8244b2930d271090544b68f2912c94f3120c3218a7921da120a53cc48314f24ae2923c92b1399479654984ab154146e653f84f71389461e27989c2a25b44b452f4a798c8218c4930912d14f212dc549512d950a2ad454984f323a540d62f28c829a534bcc2f184831a5212942ed929d07813c3e9a491b89a534bcc2f184831a52130c32192f49d1b130c2454d298906176c7d191e503a24bcc24189890bb63a342f28c6719062c5461886af12561b349238a4d106e3a2c86d81df253a34a481a8c529d1b4bcc78782ed1d193c3e24185db25e6178c78791870b3e47940e893490c6244b28f2c4830bb64bcc71d855326924d5c1768e8d0bca31fc6018c8323ca2c52746cab51eda3a329abc4830bb64bcc2f18f0f2697168c8c3c6970d1e15d498083c09e1f4bcc78781bd03e602448c385e30bb60ef49798483072a4a7600e800d0c863082922c1f304a608c2787c4830bb64bcc4c4924502de002c00d8f0ea48b120c2ed8e3b0aa6168c2d386972539461e9799089230e0a5c14c9245210e420c2f792f303a24d24a4090e7248e46e68dc8a92a6934ca42f28c3109da319a922d2f30906176c922529d8df618c49798bf321120b5c1e2929ca30f4bcc24185db248a06f40f9807d0122461c22b5329954e13b454952478bca2d3c58a8ff91905461e2ed84830c824bcc93c81df230d46e65538a5f23722732922ce3b0b4615dc0f985ef80fa024422b45e38bc629f42f28bc88bc717bc2f18aaea46b51dc923512d9f9a33bc5304c658ae2319270ed23509050eb62b886c5248a0e3c0f883ac811715c43628e1d011610b489652b9a572120a979c4830ae2176c63252b98ae249c62ed859e9d27056421f4c4380124bcc2ed932f0d5226242cf86950d1e3a4a610c9890bb6381c2cf4bf397e64ae427684ef0bca29fa5f9cc2124e213cc2f28bf295332a6499484af18412a6625a84ab1886179454c534583e64e5a974c1f325d225429a1c6f12819308661085e515194ca660a85e515152cee3708b3aa64b0adc18692ed81ea0aaa8c3c9890bb64bb40798e06943f461c50f532183164b9a98bd1b504694bd62ed932f1312167c34a8577091d4bb634b92eca5e7176c2d352ed8d1e0ac497682aea5df144c99b52ed9c3a05ba975c07f011e06c2295c6c3063a14ac38c52d989ee33ba95dc4f314254ae627684ef17b5122699b84891ded46c68d8801290f318dc43c52b19f0613a2953c4fb0dfd2f6627b8bd8968f1b845a351f185d247c2952d3ad038d307e2798c1ea547065c1a0529d96aa485a90fc4bf035a4eda5dcd21f17714a5623184fd1a0602dc27352858d2a1382938c4ed09e62a0a03dc07b24e14a0635584630d35498e35589791c1549769a5885aa49f138437a869aa48f2a2c2578a8c97f72fec57452118636024a903c3110626024a8fbc509091614248c9c46502b2124a892c53102f2139a53dc231240a08d253cca7b095629e2749cefd0921174e1c585d29d230f0c7f744d181c23a42241c6c709a237ac89290490bd62a848eb8483139a360c3988a928b0f4f5c7fd8eb0890717ac0d191930bd61a7c255845f1d26120c8bc86e5018e20e42c3913d14d920f641e8706a3af42a495844838d9a45f486588390b1a1a0c24145878f2609dc79b8587105d46c68eb913c9d2745e441c87e31d2542b6856842f0ccd44963638deb224a13442f58aa723624d6454951b18d8e46fc824512589a217ac55389cd224a2a82015c5130055449626886c7224a412210dc2b70435449625786b30d9a20e43f185eb224a464e9248a92a24b12bc2768e93a29616242c68fcc92ff06ac74944d18d8e37ac4bf84d1189a1cc452386c7185612ac27a91b69d631324390819d13423ac2436c4fb10d9414618193ae9b0713d46c14fa1850a3e82791cf3720a23d324bfc6c712fe38024d2c721134925fe4c484d11e463fec363897f1bd53c8e62684d10d8e37ac6fe8aab18f62e1c58784d103464c7461584ab22f220e442187930f6e380c5a48013227a0bb40638f230649380ea218ff89bfb0adc2648f209bc3149499c8541063a26824bfc7210a0e13244bf819d134113466308b0f1556380c8928989189a1acc257919327c62d2441c82771bfa1e4c14680c703a207ec2688b8705d6464c5a486e1034221ac8268c7b17fa24748a2932905da191c22993cd11ee45ac10b8cd289a30bac9f188430f6e20dc7458b490dc212bc35993df1ea20c947f48c7b02fe0bb45fe93290c62114c4068de109a213740a8519385020b94090923f103631ec176891ca3170bb400951758cc61984049486b861e21aa8acc0dd0001454627784ed17b145261798e8ca24b31843638deb26b244925a3c6df168d451e0798020a28b144c2578072a25f144c3a2512b99ca1a6a892d25d148e30ac8dc8b0ea23b30ac892911d18c1449692e84f51475447636384b5236d3f6e1718fdaa22b0bb46f2511197961594884cdf514f92eb61838d6882db14340b64bab8486) (ReplayFast.packedGroup 6 0x3e7aa46c69706b5522e7ae906b239125de27d8976a9131adc6db54878be2438a78ccf1917a151fe21b8c0a9e3b095c3344d399e3a34e2a3ec501229951ee2b4864923d212542db545982420b9428392ad28b23e0c0cc93c8a51f14ac36184fb133a149442a892f08520f6c4bb801d0251400636188548c232074800861090c714ac9eb8ffb1a0a218c049441585024be467242cda0b20b347054371822a248c128938286973f14947834b082a0dc256dc02515b551e635984af1fa9507e98f941f1df52dee31b8d5a88b712e4973845b16f551de9bd8ced2466036c0718e069fe33fc49a3545d8d9635ae41c883b101635aa851c053009e428a3c1c4fb0f05514633f8484a88714040908910a87733b46208ff183be0002789c45f1fe110e621c8f12a843014c0278236a6a315949a8916ea83313bc7a145558892141439085250aa92bae61784ab18a106d681086111f8a09240da4ad595aa12dc2588aea95ab2b542558ad2a81b47b42588b9aa80730642588ba696bb02745ae53f789e63032805c8390d3e278c6bb8ae497474cdc8058d188bc7178c5d153f5957a13b456053f381821a6a9f0c9bb077541ce2929072a78b1b7c34f9188a2d319048b48e3aa7830bac03790eea76f190497d53af930e3f2c45153a3822a02a449140dd81ca037470353998d2215029c5c4f119d14db636f8ce8a6bb07f4491535393ba20129a8c1d12359448610491209d9b42e4766505f8626417a0cec7210339435e3529352831f435c0c7410f896a043a0d2c2e70349110605084409d3b19c474e455189f61542060c6930181487e394921e91a71404469491785c6245a76fc5f71dbd4be627f92f8a2af00748ab4bc7804a2f1a295c7210a554aae2ba92789bab01246ea5199859e466292dc46522c1448e3529350a1df13b48774ff189da3fc23c0c23f0f01427e36f909e9ad71a849e2434580760d12194c4f1065117ae2f58d6a9a5713b46954e81809e3a0245ec6df11793a763718e9c8a4313fc8914417882e14822a8c6ed0aa138269b68e08998f18fc66348aba4b622aa765c6e11d95243631f890c9cbb4db472e4d69a4b635a28d6c92325564b522b3c35d0ace164250fca1f096a46b22d0c6410b414d5e9c5840081831a64060896896db280c27b8b6c8133011c04c534b8d3e159474d84710fe921fe43f84b1096e30725d4c45908050c6636f92a10956316a18bc319062e2ea2918c48319d128f69188a3d09ee2fd28acc72b1d79310e4c485db0a164cbc621915900414d2637686f1046140d681a8ab49d9b14949eb872120e6198c7665317934e40844c945e598a61794550530b8e5206b47bc486d8d8221b297ad14b14694aee25a8c690c6a2fda8f5c0c722c543168f590c52575276e97a89db09e6276297ac4f509ee2b72979d2f3144a13cc50a52f389ea13dc5ee52e981a24df295cc9cd0bca2932958c4f7148d4a762578afea4e749cc51384f1184549ce27684f5147d49c6615925f89563132922cb09096a2bca8f6cbeb0c6a315a610cc2117be13dc51344938066124a8e1c9791d19454609292b0a10304945ec84e50d32361a5ecc12509cd28465088bd8983f470c8404bf1a2a2307c5f84bd997b228828f5d0c51445270e4e1863513952bb69398aed09e62b828dccc0109e630ba8c3d187145613cc50d518789ea13dc5f149fb93f613d427989f88e371c6c54184f11385284627a84f314211d6620d8758975b0b845d64a3da46228f28a4d1b909ea461a5c6c4fb171944b698b8230a21713d406890b29fb31b1c5cf4b8d8d1e2e327bbcb9b09ee2822787c0c7087d3a462878e909d6319147cf40c18a4a03042a04e038d5e1c1a6f0c6a90c82502a632c6e10dbe2d42610c4f509e6285a3bec67b08fd048e7c181230ef9178e25884b71825120e04593590906176c63285e2971b1a54292910b10a90ee6175914c86871acc3588afc81af4224922408b811626241dc81d101ae0bb4187831b06864bcc2f1925f171a1b0c4368de1094a47b25afd4250525229e033840686870d0c04580d7061e0bb41dc81d10906176c5c1864325e6497c5c6934918422d7c7e6817f1c0603648268fa3114d380e92f8f0f0bca314c6188d831499319e54985e518610d0e1a183b885431b0c43640d781161b0ca2883b925e6497c1a185e303a2022c36184830d52176c54c93490c86436c9858c211d622e347e680f31c060abc15a80910542422484392e9114e439c1de8f0f086617946298c671862035c5264eb19312249a1a1c1df090506be6a581af05ce0d0a70ed43b162d2fce3598aea953b00c401981568aa734840ab43b98116120c2ed85531c3a178c92f8e3b225a0bb41878b8d153a0c744c4831b13421b0c26483b8934b3ac429489a4877326242ed85a30b4e0ee42ba86f91eee269254ec8a715322fcc7e68fd90f6e0c940fd8a9315621b7c8f58fe3153944b670e85e30906022c2ed85530d86169c37684610e2e09849a54e03a1060ad25c6ca750bca2e32453cd290bca229a694cc7f0c6a300a689cac7163a45245674a79818e000239ac28120a90f06321885084030f041008c22878313b439a43ad8dba1b7c644408b8bb634a453c808b0bc612ec5e084650781022e2418a791a52022c2ed8fa28117190c28189890bb643b49978c43075a022c4bc8e929907)))) (q (q (ReplayFast.packedGroup 6 0x1b7c59b48f78632120c9c68a0d141e27bc5068c1511ee1acc94794e319d2537437086df13e9283e36182e3062a48f410284610e422e0c5068c15141e287436f8fe2943b2c5ca6e8a4e941f4db46a44a0da51e283a4f7c4ab13de28c437086df167d27be94792ba91ef50ac4f7431989061a7c1e286cb107220fc41b88151d1623dc506938d288a287418c92f3218a51ec8c34a0d91ee0f1424186cb107212ac9c694e9063213cc27a8a0c91ef120c9c68c1511ed287650e8bd51aee305a6a4cb1729ba28ca6a0c45f21ad27be4f794dd157d340615a93071e9e08c260ac6e71a012bf69c6928e94633d0c35986b115fa28c4a6d8c1486331a7c4028d5b063123de61093b51faa350436f8b1925425374528475f81223c2a37dc6611a9107a6a7c926d03d1169e39194f283d31bec9c6875f060623dc32182b70b4e16940f4868f0aee3e8499a804f29c123de3af8303271a4d1a3afc643056e1beca7a88f68df753e493694f926b21d7c18783c50df62f5c9c683030906520c5eb94d4a68f190c17394fd046142b634a93f093871bbc9a3475fa9f24d6437d8b8329f24e344e1926d215a199c3618723056e389c78e875e938753e493686fb17ae4e34241869f13862d541e286c91072340440249c3856e413c8449397274d1beea7c87310df64e3418789c309063084a41d4e91ab6520aa74d445095647b237dd4f90df653a24e1d4f90e62190ca7c916d271a120c4e18303061e2d54a7b86b11a5253c2a7bcc2129ab2d547ea8d01a88a387468093b381a251d24e1c9c329f21bee39482b7035a0d0437d916d29ed270ea7c84c927661ca49c684830c860b9ca6a82311a2e2f348a684eb138553f69d38577260d270e5aa94f1288a38744e180d11a0153ee252902ea3e3142c8f84d01a88a340470e53f7a7ee30f2a7cc6c729d553de1a086fb29eb16942d381e9272d53ce3618460a9e330846744e259a2e38942ec54ef871e17629d9c30f29d1073e14181ce8ea30ba415b87508ebf4ecc130875ea9db0c0c9834035806a0082a75c643225141c615b9070a9d306b415b833c835f1ca41878667215a14ac0d7865e9e2b0c3c3618f1494c3356c53054e789de356a83ad07518d1539655384ef1509538e5628aed1e85037628593a701ba4d1aa70c6430aee381c0349334a9bf18d464454dd81a2340687d8d010d91536e0688cfaa71712d49c554d9a13a2af2a6bc7b919d149b62f9926c891f130c24754d58c861aa427d93cea9a71a7c4028d4124d31b7c6044af9885e220a56bcad7097249a256bcaf909622b5aa68c179012547561e8915d23aa108c20054cf986230641bc8ba68efb1df440241eda11207b47c354cd80c601a432d90f6a9971bfc0ab81a30e5549ee844927aa99313dc4e052a78e524a9aa16c4fb09c527c64f8942ca98f3ea426f90cea98b1b8459c54c38896102aa60cdc515614dde7038fb0a6cb01dc041827326ed04362bc810d0d3518be029804f00ee020c9b2410d821a136431752c79aea197a8d5c31d24211f562a28d050a830c6c2a046619abe07d46bf45d38cc2174a209c9bb258e18aa1a6c34d0faa104a32fc65f0cba024a44ed1ab113952e6a5c8aaa929b072c4a64d4f980618dc63845558be6353a25dc4bb0aa952fe4d0855e8e1b0f4427f898109ca1a54386915ca97b18dc5ef401186da0042a5dc637166152e631b8a84946f290451484a7146d3096612836d17f152de32b863f21ed218e85c900110c6195c94754b59a0a3b0aa59cc870c6631e2a58ca5309e231aa8cfd113081131f6132919e97ff343433448ed97fe23b2426c6a110992e265c48c7ca95f2c8c5a1818b13e536866d08c0a934b13244d24b538dc21b7c5a94cc78cba189a017ccc7005e4402a56cc610c6e2fdaa55c429125d43de62c8053029e43dc010540398b612ac61c4fe19fc2500aa41d48318bd312e35986b11895528685794a0a95319cc8bf54a788663b929f0d3e108014e665b884ab16f1261659884f3167123ee2928621130a23ec9cc54a5968a13b459c40739332145c03953a588364e92a51c6370dd122668d58898a5971a8496554a1829e4a02a4fc50f0c8e4b4a8f7c4f323dd10c61e58430a92b03ac2a283f709c1186e2c0861aa91b381c2d251078ce2441a93ad2eb1f4d186e0a7861b00a63162878c46907b2139a75dcc3d1d7630d2846c699291940966248c789a6b208c812908d101e43c2311c07d00fe19b230dc227029e188c30d808329292ede5db92751a6949be36e926ea93b0d441c391d4989318dc6054c2d989208c25ffd49d185a0d941b48bfea93b0d9c1b48be0a9371c9436c517f8d4245faa4cc01d09fa0f64681549797ee12d45ef54958afe3164767866ca4ef0f3c7d24dbf884e18aa6d4d27709c536861b68c3a86771bbc19d8da09b4f1b845a643c7878e0d6a5d4c22f047218fc9c143ab809e015403b808517510ea66df8da907520eac6d34dbf9b5236b41d28dbe9b8b18cc5554dbb954e10dc5424da99b5236ec1d38dc4a0cf10b483354939d9241ac44154919de24dec4bc4f199e322f2a9cac5090811450e28188509abb357c1cd8d5c9cd34e543144d4f9d92170c4414c598c5218ac02a814e979b35948a18d4e974b2e9462c8c3709522f32731c2a5021139166c78d95074e362a307ce691cc6183c722548f8c82) (ReplayFast.packedGroup 6 0x277441c8a5d021e2774570836d1ad52a0e2b2912294bb427455d4a118c6e2b923b3c20d1c661d9a4c7c2e126e221aa21cd02b00e50f564f98b35167a12aca6e4073890610e403983d51036429455a481b8c6e303221cc073018a31ea039c07307aa031421c8f7d1036539c70d8a8490370f54039843910362d148b38aa6887303145fe898f087201cc40d8f3d1082200c41c879307aa03147858b48931f206c0628c60887301cc40d86af0dba0f5406284391efa263c6d18d2b1505263e0628f7d0d5e1b74a0c86dd1e7a20e457e8b7b25fe2a3221cc81b018a2fc46308bfd0d5e30ac25a8d5b28d2313477083e9115d01ce50880730342038489e4073818a284452e881b07aa01cc2298f3d1072068421c8a8503b249846e5443988a63cf441c86af0dba2bf421c85651ff910e679e88390dba2bf461a4073818a2ff40628bf1064230ac0958f3d1082200c3578c611326263ca3484b519f235c429d8ee100e6093c0ae843894bb18fc02e91011b86013c0348a5d060e51bc34b814f023a403240dca11263a3cf441c880b0dba0f5440d8d7b165a36dc57e8dde9b6f2a4c8b381d922de2cda6bdc0c5165a114c6a4cbfd1ab613cc6154b2d94224b0406286c71af5206e50890b70352141c394881b227a04847b080df034a08a40c78e710a460c1a541cb2d22ce2a0a57ec4f31b6d28461ea80c51a9239645088f2715fa3df631b8e1b29713c9e79e8841100620e43c992031ab62ff4a5694331e173bec0639023098651a44e18bc29cb335241ea80c51cb23c2c57ecd5b15fa1c6a785d2c308a53a465eb8637292e285ca6e8bde9cb31abc36e80c5240639647a180c508a600be01791629cb3480c35786dd1e8652b452391bf1855377e542916703b245bc5974db78c6e47ea6a4c72907aa0b9c06281ad1b6e28448e3850f19f20bb47bd4a11942235246ef8e1ba2ce2cc2508cf3d10721e4c5088d5b286651b45234ddfa97234a26dbc729035a31526d1cb2b22ce29fa6a4c6371a5342948a48d5a99a30db457b43d587aa2c7262ac2b720a12c1e3558d4895db368c7a143d5818a1b1c8248d29018a36dc62a83d5162e33745768ae51e7a20e440592b324922b621eac3d515c92bb65768d5a87ab31546948db7018a3a441ea8b070c8e2c248a28afe960f1aac285863f065a0ce4137946323e2085c314916b26892976106891726d23f6c2148dde87ab18fc7d693750c6e370c17382310472081c105806912f20f54323887525ca35c21ead4e712f21aac3638a5d19a216a42bc92630d8a3ef4583869b07aa0a5c1518093032e0cf2668d0890bf60adc70d4b07960e1b142bc85d90ba23ef476483b519a131566948db71e7a20e440580c515ca39643558d49162e4acc62a4e599e7a20e44058f0b1cb22c5a785c6c71af64b0274ac63f041a262c99d865b1cd136de6db8ae513ba2dea748cb09021e2bca6dbcdb70d56352458b900b1e7939665f28af29b6f276c5bd8ae49af70adc6fe8d6d8c0633026a4c63f228534a60628b0e9a033a74a548f4298ab1cc456c4c4586da2bca60bc36d0b31305697f89da95fb356c85289dc938712e490a481b824235ec317850f0d1a33e4176881a8efb014402a84e48c5f0ba489940c5a87e0312244c2eb28f90c666dd8a7c83d313cc25b83650ef9031618c80c5274e15dc34b8695271a1b0c24489c2818b2bf418c82eb0c8603140f486c70e5618bc0f683b9274e15dc34786970d2a4e3417586430912381c0798c55056a051c983823695fb0c649d3869503220a042448f7d1c0d270e35491570a024cc49bb49a9894a0a8208bd0a91e85031618c80c5271a068c08b47b98e421c547dc90f8822f4004a29933906363ee202dc2ed04ca016a062c31905d6190c9c6850703d2424c06281ed274e15dc34786970d2a0bac32184891c0e036407981171a0112260348e5883db07b406b40c58a0e068c06293a71c0e037c24440c585ca0a0408e80d901e63a54062448985ca4eec0ab811d00d2381a18ccc171352120c244938d0632352451e8c6519d10c663dc86c306320b7c1408463250249342ba8b3e93532bf43dc4489a71a0c6460a8c45271a120c3678841100618c43dc86c3063207a42d286950aee15d44d48945091205644e149a98dce18d4a3a8c69171e26a40c5848f20ea14fa244c8430f6e2104401947516d212245fb4c45863218c425f9305207130560f486311a5230523dcc7b9182f12948178318982b503431a91ed09622f2a3dcd38d0632120c3678839182e305462287b903d218c4694c5a50c5e1a542bb8575091d311618c8c1703d24e3424186cf1082200c6228d291a931b7ca6b4d29962e28f462dd1eb1ad9311631a94df171e47b4a3a92ef18d11ee63dc94d2982f0c643988c15982a303460a8319271a120c3678839103a20dc7458c17180a300c3828e912381305e60a938d1a5230142b4864923da476c5cd4c15a71a120c36788390d3e30546448d7714a930561e2938d0d8e120c367883f102a305467784f7149e3ddc51a8db7149930563189128977331145dc4b3f82b2458a518cb3115ca507c50b4a1d818e4392507c531273e4b7a506c6c305c60c54793923c91ef1b7436f8c5a8efb1a7c3be88390d9219c482b477d8fc61df218cc483063223dc9c689f5288a28c436f8c3493eb4a3c5eb49ef8dc2)) (q (ReplayFast.packedGroup 6 0x7fc24183e30b1e4a3c50d458f8b1e1cc6852890301a229fa2c7c63317ba360c5f443e395ba2c5c36f863307c508f609a81ff090608f43738d2913b508f679e88390fc61e4c6ad8633162e2f7414f8a14826b07fc2418073047a276c4fd863f0a36163c8c3873109ea2caca2982a105da129409a47318dce120c4f58a0b20020a8432b84a514264ffc829458f9e7a210c3db88390f3e1e4c2c784f5283e2caa2c7cf3d106e3a2c35786e50d3e27ac5058277203210e423987f4847b07fc0628203047a146e14091011fa6017459684fb28de148c1eb9284847b120c11e8d2b04ce146c48180d116561b847a186b317a9146e56e8abb0dc20f8e7f18ade84cf27ac4ec8a0b0dc2240c23d8ce8847b120c50b8ae317be2cc460690a901a23dc2101c60503fe120c03986af1e7a210c3db8203050208f413383019fa61f6c02e429f81a20a4c2c78cfe84cf2d9456580d126c629c211ec07313f23f4c02e82ed04ca1d0a101c4831e7a210c3db88390f3e1e4c0ff8073040628c45b28acb20ca2c82101cf3d10861edc41c879313f227ac4ec8f4d25fa3ba48b38f37013a1e320ffc1ff040618dc11e84ef09ee26a44ee90a5139108f610180c50c6e120c6958367004a4d640ffc1ff040608f44ce8bd6847b099c2418637214a07fc1018315050234ac1b68fd3133a2a4436f823c84cf276c31b8483188a34aa101c1ff050218dc10184f704ce0a7c180802f0296120c44d848314a2292c79e86c51072411c94043618d8a15e49404301890618dc49a81db09ee13bc15f836706c20f8c0178301148628f444886af1e7a458c41c80c7103a45dc13d81b486031cc4504429f89ee18dc24189e713ba3cf4231883910160a7c0a5859113c215843629280853f0d9c5e089d684cf30548a44203890601cc0628203053e18dc6ad89e715a234ac1b38adb15da19c436584fd08c640bc8b1883910822f0425280c70ee2200c5d18b0c8407120c53184830c6e356c8528d2b06da2a5a0ffc48304ce07fc3618203060221cc81784a523d6414a180c20304ce0a7e31b827d890629ca101c1ff040627d413384830c6e42940ff82031a560db44f78ce9251e48d20ffc267040618dc241807303fe0a7c13e893509ee075446183010a36226e51c8e9a8a37120c528889b0d5e3ba41799447146633e4419874302be146c1249440918722844f8429f80e6080c13381ff09060a7c27b8b6d13fe27a435783011d350a7e5aa86370906356c5be8f4283ff18dc241829f214a09f427b84f325e6461c4f6888711161abc77482f3288e07fc67c88330e86057c9d2429f8c6e27ec6ad8b2714062dcc5c88be521824d02133c20309062c5c5628267053e230c94789dc918718dc2418da2853f18dc4ed8c1b1e860db45f942678c6e230c5318a5b11422772101c63704ce4294101829f22921c6c4d4c6c3157121ce35589f108c62e349f9429f840618dc13390a5090634ac481836d018e458c2418a670dc233a44d4823d89062a32101c267090618dc4ea893503aa4294302827d09ee13cc101823d06020a7a3a9c5791c150a7e31b90a5047a13dc31f8483018a40bc25286cf107220dc4058e8b0b220a7c21ccee905e641fa180c4f706ce0c0452191eb20310c06231902f22c62f0425280c70602281211ec4f7137d080e8c389ed110e222c3578ee905e6511c3a1823d040633e4419809d1e56106c0af875284fb18dc85284831206031c8b18637090634ac1b68d5b152d099e31f89d50c0a120c52c826704fa10e460a427d890618144ea8a5904ce18dc0628d2b06da0d9c012827d10e61b846d148738906274c4398671158121ce2418f430d662afa13ecabd0dc22fcc7a142678c6e230c5318a5b09d613dc43b887313ce118c79e82f3288e20e44218cf910661e7c3db850f0836057c7a684e304d2099c08987532626406c795827d0405296e3708d5b15d9296631f89d50906298452d8a590873277429580150a4a10e252cc48314b629643708db695831b2c41c884109fa118c81791630ee2200c5e084a5018e2e8c5604a618c6e120c4618a6109ee21dc43989e71e7a0bcca23884319f220cc3db841b02be2eac7a64a618c6e120c5304ab9971a03049404a73a3d6240a52dc63713b634ac1b68a5a94c718dc4ed8d5b19a234aa461c9d311862b224eac07314c618dc24190a513aa2ae427b86e11e861acc5664a6394e601cc53186e1090653246dbc6371b4753ec6744a7380e627ec31b84831a560db45394d7b8c6e35ae1b68d2a9a9f07f41614d2b8d3e51743398671214d17a625c86370bd20d9c8834a5d97ae1a7c41c8a5d29b12b8e5088b0e93c32b8c27b89e099f70344481ccfb0ce219f48bb410d8d82043244cc585113115f6231949882470024091416d85d605b20e7c57d039d23962bf927689833b7c2604553a4b2154a3acc24f0eb1020604091508247020409141f780a607da3bec77d11c9237e48188de84d71c841354bf18d6e50525bdd29327512cb60528e8088730ccc886916280e701cc391830f09064f3421c4a8da46a33a2333c6691c4e10a4217869125a110e603980c50cce52e421c871b131e2a347a186b31541199e0398667018a2cb44c78b7b214a01cc17388e310d52dee2298a112866195c0ec82770bba353a596c07305ce03144ca886a951b1b845364a5d8d3e) (q (ReplayFast.packedGroup 6 0x3847f840a9846e02a411c4d3580de4fea5ffcbff239105be844816f05ad34a637e822b1f6d33d686d802103be38ea670cbb1177639f45e84ae78c86002c0ef806d271a4cd247fc64303be44a2185c2e711fe0cf4565830b15cd0f1e1c683c699bf190c2bb81dd0b49334634a8cf112f1072e0e181ca82d313fc0b44c85971a03047d84c458a0612fc4bc848a985b13d49744c15978218025fdcf5d13760e445fac35309c12fce31d92be97bb1fb42504bd78ae639a25e3cbc70aee49e25eac1ef1f052f1e955815919e92efe6fd885f27bd2eae1748f14972351dc0624b3b879a2cea5c0c0e100012df62fb91ce95a71a8c3528ad296e74fe42cf477b884a1dea5b6c46309fa18ec2b992810afa241c6724b659e021c9c5b28340968729245a18b1296cb03f48684b4381a230ba59dc46925f613fc7d784e09657044c2ccc2e3247d0a461488598964f2adc2f08c8490f31a8443c4b21841a3f4c19482ed161b21843844b0b98d62c162768c3a96034a5c5ad4af5924604541288fa912d92bb60ec918295cf019c0494ae185ce3c5256fc5130d6e1b748c78fc90e8d2b6e5c084ed16e1165e350859695a317049aa4acd8d7e1a9c95282aa959708d411c81bf29d90396072929895930ba418692a293b318f44ec83cf06b52b0663584ef18152afe03e863d11f601941e894b480231a842798010957b0f3c96a4557834601bc867855709ba054a55dc28106062b9c82849d585d206844ea43a197622b645e883a114112ae636e8b3a85671b741594a8da4ba477a539c2811fa5204614089ab05c6494418a84608cf73b2420445979a6a19e433d88110b2d29c621b8eda94cf2c2c6708af494c7303c1b68c3e93f31b0c4fc4a5b89fa296a530c4c51e012976635947f179d072e0e58c2c82f340148ae939b130201ec0bc82d094b7118c6d44a058a5a024a4ebc6ab08c628144eb91912436056252cc2810599196e32d905c94a33acc58b4a4b84161df2521c053009e08d251ec6c519ca4c0415781ef228d1f5629586c30fa928ee03693b094730144029804f1ec208da45bc11f116d28c69838d170559284e048826329dd2816355846325f2486c0ac916091cb142447283cf043a1022501c31d25d927fe8c18b1693f714149989127012527e618a874893eb1e4c3cf889a812f025c7cb49ed8c7a3b0c3138fa500ca0b424f5c11d05b927a634a814f023e26024f0c06f0c7a14344918115040e3ea4205484f93c20b944e48695109d279e08381052099278631e850d05ca27848de89c893c30484386477d8a024b3c3be49df8bb20ed42e849dd8a5a4cf24ecc3892939275e23191608eaf1d5c7578f65219d275606f80ec93a7019466a49c987a24ab2427c50d07a245747ba9081109d26a628683d10236139248bc01f1bcd237e95e83069187144c57f48b7a8c643da44dcefb25220b12448c3b7091521ce31e865f160120864f184f515e51e36410949f10ad1cc631e82e3041a4404036806711ca013c1438d69230a0c5c32f83cb0c550c060e88300824715e431e84ff07aa0f8c1e892f9285e4e449cd820b0042048c32d844b114d163e6848c69237e30d2184c3090ecd146e0ec89ca87c701b466a43d587a24e7448b869511bd0bbe8ae90050c8e2efa133c20d222908f65718d008133031404c8bfd00b7016c0628099047a480c58784831206031c8b18528847b031404c92b1018a0264241853300b6356c11e82ef0d663d0c37083e31206360c06382670d86120c04c80c5133a2ae41ea42679ab6099c4ac902287c72c4c4ce8ac285df120c57d8903018e03448728c12847b120c6ad8a2f14921acc7a186e1133a27ca02dc09900e6031411e82ef170e114c140848301320314017805d1fa6307c02d42ef818a026411e80730dce120c5c382ef07c6291c28d86b30d9620e44208793100614a45a48efb018e52b40c584af25ce38d45e3451b8132031462642ef9e7a20dc74582ef0a361c6ca578b43225e2cf228dcac305e61cc2177ca3b145e4f7c4f9423d847a146c0628452847b031404c82ef1692120c04c80c50b1e26a45898c5104ee1acc11e42ef8d5e120c36582ef013203142c7878d10e61c6c5714873818a02645a4478d906e3a2c41c879f13be27cc3a1d31f22b6044c9f7473195f62474582471b9072210c3c9879f0f6e507a2c7c0c501321b9c294c6c724e246da1eac3d515850bbe03980c501322e1a13ec6dd1b4d099e6ad8c2f19f62c4a101c721027107fe1e181b4827314ac361865f0e2a3a842949210826b0db42424099826a080c04c8139214a1c6c13e413983fe2b9204cc0c508a604d401781ff040604d404c84830272429417786e10e3613f413342ef93e229ca09ccabb13ba2b843708cdf15bd02660ff820307c6285c0ff807316d21b9c0ff813509060314a1994ad127e2fac0c586b327c612bc3a28def107242fc887850f0a2a14443b881d905de0ccc04c811302710f8e0628ae284cf33a445b8902847b28748bb4203914204d60ff8483026a2f5c1018267047a1b7c3198c1b19d24294481847b14fd08f611e8a1484cf276456e8b1715c21b7c319938a847b2f748df8bf4840704d40ff820317f626ac09a8bd703fe120c11e8d2b04ce1cc456e8ae114ba43a211ec135090603147488ae2826b04d411e83e3251e461a1f1c23d026a) (ReplayFast.packedGroup 6 0x6345e7848322c6031c01641c983923bea016c02d031a2f3c48184f111422eea016c02d178606345e78933090608ec8b18c41018e334477884a5244e0d2e0e8916885eb3f84a6e423b831a2f3c3738ba701a23f847d9402d87ba06345e784970b0a00942418bd11e7a20e441b8d2f1d162e9c28482f5177600b47018f090c8e143c11d92d3132108ee0c68bcf0b0a00945e884831e7a20dc74583dd092e20e46978ba70a120bd45dd802d1e12143c701841b0d56191442187b7103a1e7c496893503aa118c8028fef0666450c5d88bcb0786044c5b0851d0aca185c1628327064a061c3c4402d892e06342c28025179e2f442418f3d107234bc5d3881d0f26202c41b86af0d3e0bb411d8bcb1322159474d916f005a430c891834b105e2ca40fe8275290108ee1768b0714e608ea17ac497031a16140128bcf17a2120c79e88371d161abc82d899105ea0bb4539843885eb06345e78e03293e3c220c6cad90eba2eec17a818d17861fe45e88a7d03b20e8417b8bb116523bcc38443a1831a2f0c1d08a0915b229f40ec87f917a21d745dd82f5092e2d84388817f17621c2442d879310f20a4c5cd80c720991c463fc8bd10eba2eec17a8d5f064d0e8609587f90eba2eec17a83a10eba2eec17a818d17861a843fc8bd1092e131478091f316c21bb40c588450e2226445d88b2905022c8239bc2bd09963c8217ac2ed05ea2ca43fc82f716c20a0435f818d178624cc24b82bb0eba1d241578bbb176203a439b86d90db61bc42ed82d7038a21745d391f715b22e6c31b84ef16c521765dd8bd11762144c35b84a708be127c00987f11412200499b47378ff22f4428986b701d206345e18497094a131407e80f9174e117c56c849f23de1fbc5cd8d2f209a282217bc6bf0e4e0ae455d8f0085eb0bb43fc8bd105e62d8456c87270eba2eec9e68a6112be2ec20c6c2bb0d7e1d745dd818d05da2ec417a8b610e4e4f347808a6115b2282455d8ba701a21d0459442f58eba2eec3fc8bd11762144c35b818d05da1afc15d8931125a125c17982f505ee2ca41408749055e03a442e84a5098a2e9c351845f09da127c94f87ef0fe21f8c40288012296454c29c899907d21cda42ec6d924964d0a11dcb6105e62ca20c6cd7f0ff22f443ae8bbb126224b424b8bb10d6e1c2442d87930fc606345b083031e0250045308ad915a62ca42528bc914fa2e9c13b81d708be3384276914b26d620144178bf107d2483a0c6c7f917a21d745dd8bb10e12217c40185130d7e0aec0c686d9094a4cdc5d5418d86421fe45e8875d17762ec4384885f100621743f8885b0fc6144c35b8d7f12621bbc3788d69174e129c6cf8ce1207a13b46aa936b207e4cdc0bf818d030a031c206873914123f5c11d93db02a135a63fc8bd10eba2eec5d8870910c21edc4998327031635a45044d7f8eba2eec35f82bb0ff22f446da8b611afe2ca414082af01d22ec473e88c9174d36d63ae8bbb0ff21c9c9e68a6107430e845d34d7f8eba2eec3fc8bd11afe1e443d792fd284e05fc5048ad917624f7c42d879f0a020bac44d4d7f8eba2eec3fc8bd11d164f7c5d846d78d7a1b5a6afc7af1d161c245d847f98ff22b62688ce051e391d9e171876708c11fe63fc8b291abe2d843ae8d109abf1aec15c8f729a232eec3fc8b2905020c5435d871f23e60aec5d39293106a0abc50480fd01f234424afcba712be28223fccad90e3e009415d8bb10ff22e9c3ae8bbb0e8203445d5c489141129be15c8baa800b1c7c00247119762177638893de84cf00945e88bc315b21abc24186cb1072099c5e485630bba35fc5cd4267804a120c5e886af0d9620e456c893314de15e41338b9b00de357c0e892c90bae2ca40638a7328de51845ce904c88732ca48b38a7c84cf2f0c0128bd10c7e120c35786cb106e3a2c41c8d7f08722ca41338a7288732f0c24b802515fa2e9c31f8bd1087221e45b08b07177535fe31b910894df00945e886af17862b644c891108bbb2f0c0128bd1103a16a42b185dd13223c645e58a6f0c2607449ae45dd978600945e88ad90906357c0e892c90bba175c5948275018e3f4c188816c9abf01bc0128bd10d5e2f0c56c9101165217ac53e4d2f8fc61e4c6eb829f89ea0a7a55bc1d100e529de41c81d1217916862d080c494df120c6974a1384be284a51bd3d70a563fec0494a1f8c6a47023e4c7b70f361e9ca0f47bd83be39723c0c1df03ba0082057c0af0f911d2e50f8a3686e735fc6da81f91abd08fe53b8a6f05e62ada0f3c3990e961ef43e1834910a60dcc2d48f8e836706cc0fa8781047e079a74bc5f10b453a465c38a4703163182740d21b03de448252cd37114b139c679f92989a03120c6804d3389061abc7a14d319a620e746994e598c661a848c1882303a220648d64e3b87a24b5271ac4ff0c7a4752719d00d0d2e4e72472c1dd0c8214244728159287527b63408d4f1bc9272617285010c7a0f444e48f7521021a2c34a8ead13d938a67648e1f0801379e3548de68f6726a43d94e278d4a45ea70dc5c320d535f610382368cc319841cd8d7c9c0b02447b34defa22646826f3c6411d2d19863308e289bbf1afca4d4dcba77e3812336c4230cd9370e2808da89b6f10bc7ad4da7890620ca36bc5f10dad1f8627a87e09b47062c73a4bc199be33445e041cf8412073a6b4ccdf0a16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c494e8cee8a232074405851109064d4458b44bb93c601ac471817f03162c2428287830a4a1f542ad40af815e2c2425d817f097e1e0a25dc6c30975145625f8ef0897702bc584851509764ada28ac0af161242a403586cd10861edc19382ed0a4a1c62057c9e309e2062c57f806b27c61d14421850f0f6e0c9c176919480d71bbc390872316122b3c035929d09061b3c41c88410ee2200c05789e308c647ac5d140afa43a01ae0578721248a2bcc06a8b090de21bb434f88e309064a4c3678ac710721b84402851107a21c3457f811b1e260194035865f13d2189a288c05119b902be390924515e603543918acf16120f7446e88e113c6062c57f86b327c6117c04387451ea220e441b88411086144428a87e30fda200c3db84811b460c9c050824100ea1cbc7688399015d29a60c5910f0d9e0bb4a25884094cf0b9c863886a946314149858d6d10a102be05784a092471434175806f14d2248a1bdc37b0ad616da4ffc505212d274e9a78d96936b074460349578c7e331a3e8c60b0f670bcc6d3478989063f3a3bfc4f31ad51d36282850701311a5e9f389fe8b634d349f141998a8206622c1c2bb0fa115062928540826737dc8348de31c92393c099874c88df38fc74485b51cf10cfe72085b11cf50cd603e825708dd0c2e175911a85a310dc016412f8efe04ba133d24514cd0806353871f02c107de391863d07a2274c3d98ea31d4a189c31692dd05a103560fb927304362c1493981f7040213ac98780d50d161bac15b806f0c8a0ba4564826704de352c1e489b51b85099e565833e81ab13ac9878b0524e607dc94b820100de19144ab82e922660adc06a86950d2e1a3c1b881c31462439c137833b066a26d408f8a9d059a160a06ac4eb24e607dc100864500de0adc9879297160a03544ab8ad30616024404783c90f12099c33d86c525510c2e275927303ee080415b8b05261e191417481a121920c2c08d8d4a960b49cc71d820095b73bfc5cb90ce95a708040b481f783ee0802534c15503fa43fa3abc121290907de0fb8757160a29a23abca690eae13b43738af3214a4ca2534c1f718d607dc5698a6915b52bd640990fd08f24602569d27305022b4c3958ea924c92b4e949927294d31d5c3738ad327ea42945344ad383ee1d5c9398ad30dce2c24852937f10bb09dc36790531f0221744214757a4e601443ab4ad389062c2a55ecefb0f223cbc13b82eb124604540fe8265059237e4089817f2191281e2418cf893eb05fc4fa41f78d4e49cc27582eb040201444b2930f140e048466790c90d7e0a049d182dd122e19949e381f71df9281e939820112ca281a55dc6bf259929f62c981d115e9292e0ee81df26ed282631f82eb047208cc0348a4a82f705ec7d74a07a4e60bac2758adb294a281c2768c6d058a2c22503c2eb15e60b1461e4757985613b463040d581aa095c3ab40d5822a0354873470589d61b9c641870492bf35446888d3e869b00f4026834c926735bc58d405192be413417590c9016e01440378a0912be413417590c9016e01440378a07022a0944175895f2192413405b8a7d1266255c3548121298e4e0a53ec68f14fa4e9a4dac50d219e26d42704a7d92be413417590c9016e01440378a069413281c491495f92ae14349b98d35274601bc28682eb26461e024abc1a100de257c4ab904d05d6432405b8a07a7f61e024c8c7292799257e4ab82eb0c86068482690c9016e2754a46495780aa4b52499d38d1aea2af43c0493183161edc3bc832b18fa3d7a496d30d225921760e887b72005209641280c71df61e443c98f2f0f62255c75c48258a1a01bc175904d02aa05fc79442c585e601bc41287b10f261e7c77d90790589209697e8f4d02fe099486481150226209236ac6a30da91fe6225896c8f13112c86747118fd2514228ec6a917e50e8635286df213e1a0477742f58d4a4272148c0d10521099e5cf84cf286106367ee8fe4822f05f45d7402d85ea06345e78ad907422ca401681d11e6e1e6c42194050d9500b60c6811717a2099c5b08ad9004a00b45048bcf1266031417580dd1bc22e9c5dd8fd901de1b3c06390b510850e8608b8bd1005a4a4c5044267822e281c5e84117805a28240c68bcf04ce045c5b0818d179e3cf441c879307422b640e88f37165200b494b8a088743045c5b08ad9005a28240c68bcf018a0e845949019018e068482643a1831a2f3c0628641005a282428683dd0d52045c5b08f3d107e205441c881d0d5e1c049e78bbb074215842b8857317923c645e585b7228a248c1bf849783fa18621d0c18d179e08ee91980c4822f00b4504811705da0bcc11d4117805a045c299818d179e3cf442187b7126224b44198cf91e8e0c94121841b02be2d7208bc117031a0c84380872b005a2eaa11dc0131651045e0c68bcf005a099c504402d95b204ac0c68bcf126600b45cd809904760e8408b8637178607740ef8c44822f0e8417a812b005a3ddc0c68bcf092e356c08b8bd087430bd40c68bcf025600b404c81d11eee1a7c24b83a108731ba48f38f42874306345e7812b005a02640e882f504762e6c49986370c6a2f0c5e583a113561b0c5b643a1973618d45e58631031a2f3c5e892c916524b0c171915885eb06342418bce847706345e78483031a08ec5e7402d831a2f3c241802d04772e9c27a82f4805b) (ReplayFast.packedGroup 6 0x4ce4800842308aa40040a187f3267209ac47d91a909f6149405d87830e4212fc264904b01ce135c69d80ad001624bc312822e88ab09ac80081430fe64ce447d91a909f642e439091dd1d5e5182135c7f3267209ac3c190b90fa909ae0a187f3267209ac42a842304f109ae99c87830a4a13ec34884e104d6468213cc5410cd22152135c4bf286d050e3f98783267240ac29284fb0c3a1a44343827909c225a420e8143292a187c264866704d61152333c7f3267213ec292869109c21074390870f1b92199a30fc72109f614da30ec7f3267213ec29290b90a82215430f84e112d23dfc0a189a10f7218749bc90970d520e142fc8cb48c3f1fcc99c88550a821494390871921721a2c410814302ee05048998eaf0f72187c42348218d161fcc42a85410a4a13ec27287b90c3a0bac9bc47f989f6149485c84cb1fe91fcea2990010a4a1c848cb852b217213ec0d194ab12fd1e36675802c8e6b23ec33446cd85ce14da02dc3dd00b5193e55b916e8c9b10ac83345b18be63e8a28fc505280d14469868f8489770b8c39a441181a21b521f4c36517610c1e183945a87831bfc34682d685f313d4a6e42a19926327454d8cb0847b0b8c11c934900da0824010409f840a1fe203cc6b70a26117c25386dd0d46463c03c82b3105a49bc3a3815d013e1fcc208824f18c6127a0c0c4830d9502be35483c0810f06040438b170dbe00fc70e8483015e2bcc57284f3248a33a20c0c087162e1b7c01f8e1d090602bc5798ae509e6356c7a190a91639021e057802b0d5218ec0c082e7254e4914584803f010e2c745798ae509e633bc57f86af09e622bc28983e91dc106060438b1d005600fc06288e302962b1c0c08acf015e2bcc2878fc11b71060657f8087163a2b3c471802b007e03140a58ac705e607740ef8f830d5e02bc57984ab123a1b346898b091072191ca16879f262a21ba043c02b007e031435488e3010e13ec39081dd03be0ee43618c84810f00ac01f80c511c6021c0a5c573273a07740ef90eb01970f640104087807e032c37e850115fe278c56386b3015e2bcc370924516122b9427988e30d9a021c90b884107d2200c6d1886b159d032e56386e1015e4914584802b0c762bcc01f8ae509e60314354848315fe1acc06586c91082200c76a8cdf03be2b3c84d83e91b4614e44f1850f0ef9032e057924516122bcc01f8ae509e616c201fc03f27b200aa035c4ff0c82250201fc0af15e63f0427f802b0c821aa436388e3007e032c882806b025904e61708205060a0b6a096c6a909fe19049e791bb209e0c0c0938125040a04b459d8e5c825b1904006806d264e33d4a6185710c01032e015803f09fe1aa436388e3280e01ac3958b1d01960494189911e81970b8c14080cb290208241028d05276e3824036810a81970a042418b1709fe1aa4176831110ae45c4682850f0ae22e849db91a5264e3e0c3c08e80807f120c27f802b0d5200fc4f1812d1612032c58e806b0d8619d45348ace819704b458480af158e120c3678839007e278c4108841100620dc3f687e302720be40658dab15fd032e35780af15e623840c4818315fe117c9be8513228a032c24f89990e7104e624186cf106e3a2c3848afe825b2c5c0578ac709061b3c41c803f13c6208409c88430f6e1f8c3cf84ff005619043548af311ba23842998851159e052c58e8d131b72511c179864d0c9e182c0c38181058e04b428f414ba8a612ec7ef4139962e1b7c918403f80a200ae0578af3161e2bfc25591791072202c3f1881d27422b94241803f00562c5c66e93508057052c584803f00562b3c5878aff015e2bcc255917910721f8c9d08ae50906238c4e48ac703ee2c74035852b157e04e20fbc2f30f19052e01f8b0f15fe02bc57984ab22f220e43f193a115ca120c71d823c807f00ac5678b0f15fe02bc57984ab22f220e43f193a115ca120c420880313c600fc584823d294e368a01fcb0f15fe02bc57984ab22f220e43f188211b3a00b49d08ae5089213241508ee5163a337458c8d32805700ac57f80af15e612ac8bc88390fc6052c584888901aa210440188370fda1acc22f88e113c6032c15b81f7163a144c8a2891d1b56355424f824f0832059c01f41f791c62b82015c0af15e62bfc2558b0f22f220e43f1814b16120c849d08ae502561444427802b03ee2c720a5cb0f15fe02bc57984ab22f220e43f193a115ca120c359872920562c744618ad91b3a0da4373882102961d1458a85790c7a3a9417748c395fe02bc57984ab161e45e441c87e327424c2c572445ba61600b211ec0af15e612d42768b1719ba4db2057c0af15ca228458484ef13d202640e8848308b608f4587445b88b64d64016445b91422c240578ae5090612e44f486cf1082200c4e189e314be116c0c58acf0c861aac27e8ed511862c724f4c8e313d22c3c05780c503ba077c2858b8093d32bfc4508b09095e45e441c80af15ca4924a0b8ad88e8b2c5c2418e9a815f118c94d80ae8e5f0de498d40af8e5e02bc587472f80a21cbc8b189e315fe2c2494e84f1018e120c28486ab11c61acc364883910821dc44018c4119a22e8c5678675163a144c29c8433276e0562397c8e30a2b310466885148e1b044c2adc2ed223d02be057858519ba0f5429040af8a121aac2ad8b1d015e19d4567455b8ab62284584455b93c6)) (q (ReplayFast.packedGroup 6 0x297c53682f51e6e074408c80c52971046652f8ab3090629b442e8a74804f297c0088ab3035e2a9c54991bf139a48d424186cf10721e4c3cf929714da3cdc0e8892300e500460138011013f13347804011835e160c55a8a9314be2a9c53a8011139a062c06886248023009c0089411155d0046013801116fa2aaa008c583156a1b740138a93013e2a1400885db239d027e1758a5f14ea22ec286904d00de0b140aa8a6d0232027c87392091e91160e2c180268773222455040279526297c0d78aa71542009c53a83b9139a034444487eb0f360bdc9a08a6c8773009c53a872715262a8422f802d0d4e06bc06a8a5f0d4a2a9c1dc8ab50dba1adc3fc8dfb150a217c484816123be2ac4536882d04ee181c34243b9804e29d445d8a6e804f2a4c550845f035e2a9c01684b301aa297c01389cd077205fc89e8a6d0dc22efc55a871f10222a1493f84892971204655081af154e2a4c0168bbf156a297c06a802712ca27321dcc1af154e297c54980d5005a2a8401389cd09661a9c4108ab50e3e204442782ed22820ee42878a6d22a644e479b484f94be06bc553837d0f2a36ec13b820114d92046549802d035e2a9c52f80d51542009c4e68821156a12cc45d81d110221ec43da87e310061e1c6ce91531cea2a14555850f0866190461392cf2919208652f81af154e2a8435286b70bba1fe42898a6d0c3e2a12408ca5f035e2a9c19382ed0d4e035454986a50e3e45041dc850f14da454c3708803105a18c41759132804f062c068881111121fac3db87790f360cac1938f5f004e0a4a408c4b309e24c841b28ef8845b196411641bb9aea06ea1bdc6b906f50c1e73983068af718fc6be43c78af60f1a3fcc36514e104d627981348c371a3c30d47f38d56450a3eac5711d2d040e9bd81028f9f4dec5e347b989fe27723c1c2eb14711dfe0438b1a8cb319649c947478c7e533239ac6df26951c3e35a947a8d931aa49bb461b8d1242b214bc29724f5124e2bc861a83ef337c7f841af835e273427d875d15662a8452f8d831526118c25f848a835f06bc24984c9263a1d7455991e51b2106be3ae8ab3005a4c7454984b701762ad424185431072202c3f18aa10f0e2a140d78ab119ae014455541af835e29d40fb89c914d9124e98e8a930a0e22ec17582bb1566120c24986a900a2190c7c88a5f150a031455a84f303a2356c96488a50cc729b40a58ab089270aec5598483263a2a4c5558493150a52e43bf449385762acc241931d14be01bc55581af15660bac54985070346055c0638493156227840e891e5244d124e36f8dc50aca396453e8af508ee46020d7c49314be06bc98e8a9289271d745598493005a297c0d78a93097e2a842588663013251dc3018deb056e39b2331c493005a2a842588a5f035a1ca40e88663156a3fe462a8a6c8cc7297c0d78a93243e12fc28181ad117606747f6449394be06bc54991c7243e108425f85030e1e273445d930b089e2a1404c84f703a2124c8e1801f037e2eb47658a6c835f06bc3ae8ab2835f11b48f2924708da47948eb8aa10e1e198c39482e90a0e06bc55884830d9220e4405881d21362a146f39351155506be3ae81af15651b361b2802c835f1c3c45d8483035e1b3455a906f15091b36241872911760b9c36681af1d321a241778ab48e1f18c427d8669298252e49e18ab309060adc518466989f602ba333c6a5100a3bbc41c82770a8629b417b8ab28cc71b748158ab48c4b4554550462192621faa16ac2bd05a9187e5bd8013109e118c1768051298203543a3461d85e627b221cc69f0871150e2418f3c85730ae45704541a40e29ca295c2750d35149658b86df2311148638f86bb1021115690081e087ef118c8b18cd50a4205044c043b985ca23c409088d304420b6a16ac727212909e60898dcc84d71aa48a7421389b60b520ddc14b27190666a588d0b03322e4c91c8b1a83331b7437086df191a2d5c4d58c86828740bc9149162826738147a580ad1f522f14904412f9be61b4c6ff41038a1250ea060cc8d05e62e4a05dc0bb10c604ba05dc0bb025e149439093cb27ae1b0485c819901820a5473140c1825e42e4766886d0faa03040978ecd017641cc33185250e421f3c9e593d70d8242e44bb8def02ee1bdc7dd40c1817604bc36090b927ae066429290730cc61c849e584fb09ca05dc22a40bb825e149443690b909f602ec09980c11fde1384081810501f2037c0a141038ae2190ca3840c1825e04cc2b886a909f6149405d87210f9e21b43608103097e4ce40dd80c128e20fdc6f741bb89f604cc39083b882671fe409790730cc6149439087cf279621b436090b909f614ac8cb8a370266341405389a1171a4a3c08280f901be050c2708ec92342007c109941b2342007c1518cd91bdd050e5ea854e82671494390812f27964f5c83990b912fe4ce2097c7f920021fcc99c826b0f061494264812f011a34ec33489a90e6904be36187f3267242e413585410126029c13c86050a4a1c8438c861f0c3a03048008eaf09f61e0c2648bfb028614cc8cb892f0a860f64423822f0dee1a6c23584df0f020e142fc8f11025e03fc0998e49037638e2097cd2319ce371c68a812f1a79187e3f9933904d61a3c31082788c3b514c80090b902861fcc99c84fb04d6098c22acda5012509ae29284fb083a108c49041438fe6) (q (ReplayFast.packedGroup 6 0x30f461a870f18610eb633383ad0d0a11e4241809929d2074433146858e221a14043471180a253a2342cfe10cce11e4241868508f2120c6ad94028d0b1b7c7a18439078a0744936466781761892331c439010d18965c193590cc6031c23c84a509062ee456b89030c6618940d781d105261e6c42186cb0d662ec425c8c468c3f187c0124663894a408a312c02d0c3f12e4312455785261dfa23cc4790c3e198c05d866709061b1c98e8c190d661b2c41b8e8b0aae2e9461c84492616239c5b7850f22b633e48c58b368aaf1294331866701764c7430f81a309d61a1443f84491ef21bc42ab46858cc6199c2418479263a187c60c86b30d9620dc745883f102a12c4387802d1862490c342927088f3187c252866309d612dc2558bb1089211e4320924327c111e692f8663095602ec2418c5708f211dc23692b510262c0a30fc4830e221d8c30f84f309562fa495a8be68c3f187c57987110c3e49c497f80048ec71c4430f866301762bac3c784ab16064bfc54b47118cc6199c0d1861f017613ac24180c503a21c443b1878f09561acc84592e08f1f30742798bee8ec70b94090828102a6087416e4711818a074433186670346187c2418f3d10721e4c04382931e6e031c89e89848c3f187c333c667094a40bc7f04667894a40bc33384ab0cc602ec61e86670d0a30842558c350e2249c49218c308e23120c32485690d66150c6b8883f092a4762342c6e723ca42940434667894a40bc51a84f51831198ea7d80d48c4b482c01646239df62d1230fc4eb245d181e1478b168b07170c78d91c88afb07d46a3455b8dd221343cd935e8a7b3cdc5a242b3895a0aca24fc573006e2f5c311892c87db2c5c241916e87730bac29b43658986366a184d26707b50b5606381c10bad0b16068820183b20a4c9dc87110f3107060ec8004835f513406241898c6e13bc9f4418387a244948024135901607645404119a5c60012071cd311a79001655080a905ce22ec002886b156900160d78aa7000a273407181890306297c2788011018e22e445a85130d6e046455993e3123a45142578ee1106e4e1486587ed0ec61a0c13d878f093d046608c8169015104660d78aa7000a038c0bf80a905ce297c00880c702322acc39382bd06820bb481e8a611525046635b8099095e4832071c0a914be00144e681af154e13c400880c701c63bec149828f14da074433e82f72586263c5598ab1156a34cc0778dc517222a4a071c011018e06bc55387990fd2038c1dc8a9281c700443cd8843026a0704071811883831e6c05482e714be00144e681af154e13c4352809915661c9c0e094b90dd21b7437086df156a29b41848ab0838302a439382e70c863af209ac011018e00144e681af154e13c43cc8777026e044c09e879b1086200c05482e700660464542813503820fb49f7853c838307443cd8a5f000a27340d78aa709e21a9445d86e91d961b7c3314135802200cc0e881af154e00144e684f114be52e40f08ecb038229b208cc6ab01520b9c52f8005139a06bc55384f10022031c2848675156a1b743338119298245942a18ab282331aac05485090cea2ad432282e718823704a488fe7156502a600289cd035e2a9c00880c714ea062c08c82011a32044c05487930f62156c19340a9800a297c53a80a9026a2ac44e68011018e06bc553818b09e2080409e80571a32044c08c82e3114a53043188293051e07443418677247e447ca3b823912622ad41768a93106204cc3f588611dea120429a8d3684030464054813505c62ac445294c10c62001452f8a75035e2a9c4e6818b0022031c3b987771dce1ed4149832b064e074413282ed28ee08e488f80b7155904d608c80a907aa06eca5c4119800a297c53a81af154e27340c58011018e22ec536928d156a1b0c08c858301c6036c2be8ce52941046652f81af154e00144e68a750316004406380a909e23bec3cc8777027a015c45d8ab1298222949fd8aa10e822a4c6208158815306bc5538a5f000a27342788011018e02a481d8a6c815329d40d78aa7000a273400880c714be13c49108d1902261a940548ab10dbe156c42240a994be00144e68011018e06bc5538a75031613c4910813d00ae346408982e3041a403488082db04ea07449814005815200149498a6c815302a455a820129722aac36e81af29ca2a1400880c714be1a94777882d0d061fa409a8118840302a40028a6d10962ac44528643156a1b740d782e529ca00440638a5f0d4a3bbc69988231092202413a8ab310323a2c7739055052626d45574005835e02a4a728011018e297c3708277040229d477d8eef0f2252e44528f2f1562001455a8d4f121900161628ab3015206bca728011018e297c13b86e1154e3bbca5c80050b05080652f81af01522a1400880c7154e0ba40708a9301de2acc16a82bd05da2a84253903d11122ad43f388351dba1f3426685db005a0d946dd83ae815306bc5538a5f0022031c05480e1152608045364583952608063a08aa08153297c00880c7035e02a406a8a93058a2acc1008ab50b0643ec3528aa71542144c30f4583835e2a9c2538aa0858b297c00880c7035e2a9c077811981c22a4a054c0e10021009e37680a919a500468b181af01aa297c0088ab31526009c53a8aa7237e273491a84830d9e210c3db91b11566120c36788390f26) (ReplayFast.packedGroup 6 0x1aec38f8309168a0b8c91f923d062a0a044d5919709b6084c10286851576172c230430993621c7c8f9877502760fa418488eb11e63f2c06887730fca222447c43098eea13c43b489b10e3e1a9c1718feb247e134c8cb418d9d7a3ac4408876882771dd412d89b1027606341e9898d205a031c18443d381762c249118486831b04ec024804707a602ec584818d18450f4e12d8049008e25ac1e987a50eee3f9447443d384b610da09dc25b027626c4024804b1f961dbc79787bf058e0bb41e988d111d21de67e58779100e450428788d5094e4cda1e9c25b13623ffc474413b936205cc1f48049008e1e2443e84f1118e1efc3d287771fca04ec911890e84b70fa412d8918831b06343df425b87a6096c36e804900961dd42788fcb0ede1de4797901b0fce250c40989050376264a409c6a129451f9e024804b07a61dd47e5876f1e5e406c12d83d512091dd60b988a287e313ec84b43d393621d744c3425b934e096c1f483d307e21dd23d1c0490096241480d89188eeb012402588c52036231a1f8c3d304b61efc48243d384b6013402587a3103240846d8899f11c224144c989b10092012c3218c0703a236f212dc3f107a6269c171825b128626c43ba8173009a012c451898709ee13ec67b914d13251dd6392898684b705cc40886dd0faa228c026804b1f961dd43bc881904b51f5631a894287e30fa448c43d387d224644d884ff05c6191484b83f108d611a41e943f18e020fc43ea89b109fe0b8c32290970512049c6c38da88fab26c427f82e30c8a425c38083d309fe0f345ec8b3a87e326c427f82e30c8a425c8d284e1079a0f4e4d88173008a013402588a3130e269c9d784f10eea33dc40c89931b621e041f8417393620fa43ae817284b7185c33786e882e7096c17580450092011c025850102e6048446987571baa054c6e78209040a1f548ab8d2101be0f4c76747d58a020bac0908153079234820b9d22502e50c2624388e882e703540b9825b19aa05cc4d38051009a012c68d417385d61a9c0b980d506121c7c3b491328613140412d82eb0092011c02589191042373c7fb8dd3136e0bcc48241738a02096c1758309104214040a9833302e6296a184c4630d4e011c02586bb0e3e14dc4a68c771bb61374184871922260a546ec425b85d61a9c024804d009601bc3f3825b0e3e1f54280913304421da44708e0f01aa2234708901d1c1a031c1f3848711dd1fe6024804b127223cca3388d087330e6401647d584b61f9c175923e886f1efc47443f18faa267a12dc7e700de261c48c8943136e0fc4016843704b60bb4179911f12090fc64c389b71232012402588130fce01bc28089b7128601a4022804d0eae063c8ab89a70a1e0a1c31a91f508d2267c27385f50ff1096e03785011062018c0348049009a012c70c8e111c2e087410b825b07e2063c213817d1a850fc61f88b99141120c6446907d26211f9e3f3871f104320844c3449389264e72410c0490096048448c89b71027241480d82f312f61e9c58643f189de01240268047009624644db89a7120a18d480d83f10fb21e923f3c141028e0bac35386ff22c61f9a3fcd18d111a3c323f3c0d50ed10fa61f489b10f9b132c780478f8c7e083446f4487a01e1efa1f4c049008e1e3c4d886a70e4e3c043e683e916121334262896f124a03546118769238a18bc27f8893127a3f94776878687d31f3478087270d4e0fa43f391c50c5e13fc24388a9110a133444787f91101121e28084fd11150fa61708f01094a1c9c2788769238a3af427f88130d4a0fa44b58939057a253c56f86350c6e256c0dd895487d313c478084a50092011c0688fe50ee61f942438889099a0fa449d48139e0223a446888cd099a23543fc88ca8f9b1c9c35387cd130e2414409896109fa4f0a409c4ed0092011c47087690f7e18bc3d288a30eee3f92408c4f109de22123e6c8110092012c4c388a3120a269c27888e118de18d43e648118e4e1a9c1749133130e24143b488e109de1efc4a187a30c82206498b478f8f1e26c23f3c76909de1f360b489428f1f011415c4789923e02ec489452f9412081c031852f14091d8e175850114122a743be46238c462c2200bc05300aa020c0428f9a800f001c00b4711a0c608c2333cf550471005e00b8d750ccd0a1e010828722311c3e8ff81e08d0b253418a87168ccf1be40f094208cc72ed40a9462599d219f4312453d8a7a2c22312c28d010d178ea59805121e916760de920488f301f47ab43ad83b2178482240358412085c01a43438b3a17f20d5cd5d1ac9064e0c48bea830f2e747ac4057a9f6015a09ec1ab089a326a02bc187095630d402b8625030e12ac09e84790c661e2202bc625030e12ac09e805708f230a41d68788830f061c02b862508f2120c0c98c57075a0d0c2f1897515f63d0c21c866718950d0e33188d715aa3d0c8c183430ccf07443a685868cc7306c576890308f62a2a0c9c05708f2120c62b8193075a356a0c9c19316050eb6319927083272bac60e8633183611ec48141878c4a02ec47b413d81764a8202bc6850c4a11e42418fe123ae199c1d6844926163b4c32092431d7e4e641e180570d96021c41c883f106e1dc43c987e3103a20547458663183228d462b8c5f18a603447f285690c9236c49c085b723d204f467f8245030e064a331c4830956)))) (q (q (ReplayFast.packedGroup 6 0xa040c886a919be3ec231dc5f12021174e2e981df287d174e14085d30ae21b140c886a91f611866777868327d5185e8578b3e8be711947c545e18ba633420c9c6c50ae214ac0c981910d520a047d885d383ba073a2d9d44505f251d20c9c19300a216ca0c9c087030220e43c98193018a07442e5cf371661064e043818110721e4c06281d11e6e064c3b287e316722d043c3802c8b67064c043818110721e4c2d980c503a2150a2d9c6410ae23ed40c98087030216c641c87930a873cdc5af4193810e15c4362818110721e4c11d81d1051a09d494041818302120c36785430326015c35886b32152314c6268c470b6212e45d841938a86120c3678057094a060435886b30ce21b1c8548c53010e51ac4be8c470cae518c8fb81931541150e2418f3d255e0602295c1df264e031221cc4390ce219f479645178972308a01fc03f0e5901e601f807889a700fc79244cf807e1d6224fc03f271d121e01f875a868b00fc1a24467807e1cca21bc03f0e71000e01f800280eb00fc03a43f3807e1cea1e9c03f0f150e7e2178713273d0d668198b4486a33344245410da27e1bcc08643298bf6027c2fe4321a52a458a184c75d01a90b26491879d1fd10b1e34190ee852b0d441ac85d884b70e7c016418d873600b20b9d2330bf5052e7d58622827736141dd802c825b16cc14940f188425342026c5e12345012e063892280931a8c7ca40479fa60834176832927c9011628b86511ae100fe023813b007e20e40c086b3009a01240258045135623e445989730c322352022c13b007e20e40224047827600fc41c81810d66150c4c1804d0c7604ec01f883903021ac44cf857921b204ec01f88390302501409d803f10720604854813b007e20e424186cf09720604359896e807f00fc026813b008e26ac022c543008a0602023c03f0f3e04ec0c086b311aa1efc47c40458d66260a01fc8e10f3e1efc482803f07aa013201fc04d0f2600fc09d81bb05c618fc41b8e8b008a1d5c75e809903a24804146868104ea19dc8068fd3024e0bb4a5089af0e16191c7018483133603c44a5403f8f3e0134096803f1272172c1ea88f2807f04b4023803f009a0f541e892d507a5011e024879f0ee2013402388cd0f7e3f944778757110900fe01f813a825b05cc1ee879f025a013409d80c501321d5c269412d831a1e7c026812d008a012402588d90d5215cc0ef81dd02963e0c462901b11d20b24361852a831b0634024879f0ee2013402387bf1fca096c2698757112d096e0268045029624120c6c3dd0f3e013409d804512aa031446887bf029623ca0b9c7d707e60f74026818d12d605cc06a89ab0ff1063609d84830fae0fcc31b879f009a04b4024804b203623cc6ad84f70eae222a0b9c0bb12d50136026813b0906269c0b99020809b269c09d8483009a05ce40f883b02e501360c6813b0906013402589931286031431a81d10c2e1a0402b8f8111c1063609d812d0642063412d899f0d8a264c4db85710a8620e43cf87a3050204ec028928112f6228c4b08d83007d096e026804b1b6226da0c6c0490096096c41c879f031a0bb418a82c7120906364c9818d133e096c41c881d0f3e1dc4096804d0096119c1848569052a185c32386351d42250c390843688cf264c0c6899f04b620e440e879f0ee204b4026804b134e1a142b486171bba0b8c31a8015128610de02893ae852b01340258436839b0824668418d84b620e43cf813b008a121c18a84d3031a2e840e68b9108ce127a0e6c13b06360c5402b86c7017603543b482950532073426785d319be4c1a2e9c049009a012c72584df1c2507362b8813b0906013402585f324f2174c0e690091c990a5609d805709061b1c0258295099e17cc0e68e48852b01240268e6509be38520c6c25b10721e7c09d8487062a134c02b84830d8e012c0c682952332391c72480bb0be6133a243c25b1072121c0c686ba890f096c41c84870d771e7c3b886858092011c4b088e11fca1efc45180131209121e09d8045090e03cc4c98ba11722127e2328780890f1aac022917303de118c82c8b3e831b04ec02b825b10721e7c2418049009609d414084d3172207447c082c9118904b609d812d0906150c0c686cf11d2246424392c300ad063609d8483025a24640c690990d961ac44cf44878d0a127c354813b025a150c24189190d8e012402588c112161b3c2438dbd2892129406381d105ce190c4cf9023254e45b45de4685827604b42a189190d764b0c3b7868511d11dbe0968919027642648ce899e8d0b0124025868511811aee09d812d03191a16485861983b236f224fc13b025a120c24f86b312e5127e365813a825b246441c879f103a04b424f45cb8f7e23421f9c04d008e18dc1f943d38f3e1dc402480470f7e0f4a269c8d90f7e23f224fc13b0d8e4c5c96189050f7e1dfa096c49f107220743c98771258646ec47089a7025a074426981211145134e024804d008e012c7f2828d0526258434080c70c2e040c3ea412d82761b1c02280c5131e04b224fc90510721e7c3df8087027510de2b4861887d308341ea849e87a73f9443d4309962e1efc480425b82760636241817380ae1b3a09dc25b061223a4184813b136205cc1f480bb0e3e21dc46288c716120b8c7e5818b031a1ddc46887b51fbe1de2184c25b136e04ec4d886a70176) (ReplayFast.packedGroup 6 0xd605d8011004a16141198181107203542c786df034e466c58b40258466120c2a48035004a112c04340258d8e1dfc119818110861edc05d80070d862dc401a8c2303160c9c195824104ca0bb441f881510721e4c41b8483004a032461a80a91862258c4ae856904d21ac414b8b391e6e075c17890d703a607d42dc85bb0c960d3c23342978d520a041718a0d0b320a5c15a812701f6292c69240358022021c51380110d861aa40c088371072009432184cf062a0a0416f82e3141a166428b9481052e082415a812701ee292c3648099001a00d411e451785c649443b344cf8f26133c0e885a30ac227dc526834d1469133e79b89f68897015c17c42338a5e4e340e88087030220e43c9801105263cdc4d59424804b064c1198025089616540c088390176035434f85250b2a060442187b71082200c41c8483017608cc01285170b52035400386c30b96308c5b885e90ca2062c99b8ef714d214fc37686ef086610ec5ef895d186a133c30846518176004424180d5144a2bb44e245cb8b2a060441c87e31016120c05d8233004a145c00880d51b3a0be48e58a328b2b02ec11980250a2e004406a8483030220e440587e30b9619441b4847f0cfe16540e889470131194605d848301aa308c2f4894717bd172e11980250897004405d86c70a2e03548db4233830220e43c980bb0022112c04c81d10b9603544d582330dc616bc2d6423381aa340411945cb8022112c04c81d10176114c0c0883901aa1a7c2bdc805034f1b8c36f81a7162d112e008852f030220e43c985cb089615ea2e5c0bb002214bc0c088390a92163e06a86c70d3e2014319858f0efd15ee370867d0dbe2b14718828e8a9302ec241801107e1112e2a4831505025204102859905be112c26e904288971914092844b22ea019c9e84549862a0a04a4082050b320b7c2bd8549232e1bbc09285ca8c4b015c49545cb8c8a112c45391748a930c541409481040a0b7c322905f089645d403385488af70c541409481040a0b7c32290431d42417c377844b080114be0c088390f2602ec0038011223a021c05489ab0873076486694250bad0fc660f808280a7014c02a8fa4858f2c245a294ad05e900469498011000e0b1c5b8818110861edc41c8793010e2ce479b90071df50b1e363877f0c4a004431e818110721e7c3c980bb058e07441f88b450096188a1f8c0bb0c4a004431e82c703a203bc06382eb00de41341f894210af6348422e87b887e3120c9e042c7830220e43c9853d030220e43c98483051a0bac03782c6802300441f881d10d8e1dfc0c088390f26172a1f8c52f030220e43c980bb0022074429e862509061b0c08782330d5215cc6ba81df03ba021c14682751f6108ce0c088390f26120c06a83f10ca210e456140118a5e02ec00386250302210c3db80d5018a19c400886510c6252b4571863701de2e1c4ca8233018e09948e686848ca31b8432840118ce21b84062818110721e4c34f8805295a2b8c79b801117f91a16175850117a636940ab93bb0cbe01a445b4011818a1a7c4028ae301de031c0ec80108ce303145a28b310906043c5a4452f8176308ca62867084670bac119852f1e6519c60c088390f261b1c3bf8b391e6e07440628bdf10f230aa312c181107202ec06a80070d3e19c40288625019e27bc34246258ce2014406281d1030220e43c9848301760354949853d08de12d431246718176001c949866e8a2f12dc28b466f8d8e1854338877f090630ac5c38b490cde3182338c61509061b1c63286510efe092c3198c3518d22d44337c4b510b919460c0883901aa49aa30ac1811072120c06a869f08a618544028d2b0dc21b7c4f7836d165d18565a3880488df387479b9438841f083c62c42d399022974228860105a611ba2d1c6c7018a05cc2d14613896e0be22e9c69f1e8206022d7cae31e6e52ea2d6c09903a21e4c34f880507e32b8c187cf371691020e523808705f230aa003c00701061914533408385ce086c0038099214221aa003c2b7061e064c173826b15c2001c37e87230d861184041886a869b1ae46a0433f8f261b8479b935285a70cfc2d785ad1c7906c61718e5325d635840d8831305b1069e2418438819f0a040dd82e30322190c40e85d3034e07f41048205019e166488f82ed05a6455ca2183f124ca0d3461a43f18d521a4452593a6869b5164a228ebb07861852169d2a1069a0b4c1f894451d76358c33888051b4e461a169cb7101aa308c3098635100a19bc169461397b62f8c50586b50c92062c41e434da5422c5c97986ba85a7207440286130d4a2bc43248af6819f033c0628121034e0b4c10485d3037619c417182810d7e0aec0b78748819f048409381a7041207f42e982810376064435481d103be292c7038f830d5a1afc36186511ac64a840c0848300ae20fc41b88151d16033c61c8b1725e651148e940cf903a1e4c3678add14fe2f6c5f18a0b22fa15a49c081e50c9236c406480cf069a16da367c81d0c6a35dc6748a2b0e0a288a0d3c281037606443548b7129023b5c1768121024e1b3c0ef8a4b09ae381c356829d0552194424181a702fe0422367d48105c6190c11882371c0a2cb235dc6a50d0b5114402467197c230dc6b18d77145119462e9881d0ca21a4435f86c317c230dc6408d63187e4a8431a8a1f100a0f0c95691b28ca3)) (q (ReplayFast.packedGroup 6 0x1bac38c90b1062e345a06cc3b10032176c35486890d0e1a9c06c40ad876200642ed86a90d121a1c35380ad01b3173c70040ad8a8a0ec402c80191312176c05980610d1a1bdc379936104c202ac05690b1047208c405381c501e24e22056c4210dea1a2c79a8183043d02ae07d801880b300642ed86a90d121a1c3538270803302b400c83b71969006635386a9196a271c0568cb5076632ac65480b3193a32c40308ca301561aa434486870d4e036464f8d0f04c600640fa805880330e5c2a38d6700320fd46568cb3089e05f476240d981560a6465240ad8d521a9c3018cb4815702ac65a83b726b502ae0598c9d021a0e5c07b80d90b5201846588ca3196a329c655803d19520d2400281f5193e171465b841907021f0c0558cb302d61c0c0568533082d02ae0308ca30156127c64c854b015902ae21080b30dea1aac379815d02ce058c64c8c95192e02ac2a580bd09ba115c15081490811043607b86a90d4e04343018cc8821b0e8c01640f7996a1aa435383b30c05036665a86a90d4e17ea059c10d01ee02cc2ed80d90d521a2434386a71c0217541d886a70d56120c61d8ca908f632c2086c0f7018e02cc2ed80d9194a018437a86a90dee1a9c35586f3037a355c2ce904914f609642418c3b01a20c3454e8553020e107c1df410180c207e465140f781661aa43538e01194a0364059810d07620444649810101ee1a2434385db0ba2262437a86eb0d4e1aac658814102521564a3541418d0e1a3415a41298dea1bac131817d297e0e7a088c6a91e72324a086c5db00c21a2434386a7077e175408281070532120c15b8cbb197232f41918b9281f71aa416f40b381b202cc1d98cb4816703641cb8ca500c21aa435386ab194632ac6548cb506920edc2fd8cb10b5202cc64a80f7192611ec07d82b70536326497b8b7081671aa433280610dee1aac379849902220e0c64987c51f86135c76886670166050464b40d9805a4d6c06c86a9083e245c1c740a5952a0db45434061814a018435486a71bd632d206cccb519c632aa052d35b00c346bc65282b703361bd43758f4b021a094c03084c9297d0186052810d04a61a9c2ed86f50d521a2437b86eb0d561bcc06a85fb04e6171406c8c9d042a355c314806108a6329414c83c10c2a091206cc2531f0a38147d4841103a21a9c13286a901b204a4812819882531bd4379840b0131036612986f50dee03642a9410d814a04a40f586870dea269408686ab0d4e094412b946b197d095e0568cb084a309940f581290d0e1bd44d280a51f0a1a9c35485fb0d5603540088fa90d1a1a7437983b52602102c80982ed062a43d45a98eab1725043635580d500221a9c2ed86a90d1a1bdc0e882150bf60434a59923d048b1aa4353869d16a61ba434b879b16223cdc5a541eb814a04a47d4819b0d521a9c2fd82730b52025445f807b04a2085464c8c9f196632bc650815f0076103c12281ea84a332740948273117e1a9c05286a90bf63e1470286890d0e02b465889df0cd64404343868d25e20ab498082b501ee0a82094c6f70d1a095412882d704ae1a1c37587170d121bcc98680911e96066c05285db0dea1aa435386ab0d1617ec68785d913be157c1c480d50a620ad407982670cde1854094935684cf095c34386eb04aa1c5c35386f70d1a094416b86890de64c345aa82650d521a74a598b931d562e2416486968337066c7a4825504a61a1c3468f6883370cdc65240ad8d521a9c355826726fe0fd40ec8c1f189d029605280ad033509c62ea8e00833709c41c580a50dea1aa4353868b1c0247840cd8429085e13820cdc19b04e30bc419a86890de64c3413940ad815a0ef2052c2f10d121bcc138930d08963d2c7028093117e20a405286f30752101c4dd81d1042a44fc65a8c8f0d4e1aa482486ab01aa1a2437982650dea1bdc375869d0d162e4c2678b5707820bb475581792049133e3538f231919101e35486a70d0e1bdc3799101046e082c65a8e0116ae1fdc2678ca487531bd435486a70de60ea42039024899f1a1c37585cd05321c5c65386a70181112e37982710d521a1c353838b1c0241b40cd43e984ee3a7a1c5c2b7198109c613882f1890632d2138c3e904e21aa434386a707161934178427187d2066e138819a861b1a9c529419b84de024c186819b0dee1bac7bd44118de64f421f4c6f3066a02b405288bf07d24f448c643e98dea1aa435386f3080e22741d4c6f50de6101c35586a70d5232d48248c3b069e1a9c35486ab01aa001463c946b03b20db42cb434f8d4e302a19ace051e961aa434486870dd61a9c049825504ae0cd438b82f19c021a9c11387c119950b7e3538e0085931a9c0e0877e83df31d43248c7a81b3037c06c82530dee1bcc8518fa91f0a35140f78021194a0414164802d07120eea164c39726b60ea214bc207261a211a134c0c7059105b6063816c84830b8c1f440478502011a08ec06300d229cc1409207201a51bc08e814e84774b145844233a88e05fc179889a834f14ac35480110d8608ec0c981dd0c0225e4997912a815313d420840358ad20d32012c4270f55004605d80d50466120c0c088390f261f8c0128035002202a458b80d1053e240a054c0bb004a060441c80d52789004605d8011004a08cc06a80a90dbe069c28d8b16815302ec00880250b0a08cc0c0858f1071) (q (ReplayFast.packedGroup 6 0x440a0b7c2e30c8a27fc1348e290bf20e1411381ef1d0d03de07b82e30c8a3e7c0c884630aa2079c74940f78d8a0a042298bfd01764a048178c7b2886129425e8a4725b231e2030c061189903766388bfd08a6313463c8483030220e441b881d1d1601844ce84bb18f5018636f8c6109de51e202cc34b05c60a0402c8061072e03746118765186215a45be8c3b0906060400886b1107220fc41b8c3d1d76207440a8e8b10660b2c82a85b705da18d41bf84972901037602c80f71876064c02c8c3105c60a0461d84830302004441c8837187a3aec40e8e8b10664154176944529023b4c0fe83c31b6101861a58059005a03740b78c310ad21d7461d80111d7601820b7c193069230ea06ec34b00b2037432186df050205bc0d5863b174106ae29082271d761afc14082bb299e0ab4730416f81aa0b8c61d848300223f64674872b1f1a511206ec02d00b20bdc61d8193000e30c475d856900c3476c60c40598c86092c02c935900860c0c17b8601265e1ef2021c1df04960e040c88c450322092c1c08cd1050213f402186bf23fa0dc446783348087190c0c882e31d7a0184021872a80b30644125838119a2190c9848059091e190c17b8303261223fc72e40598c864c240c8824b070233441718281000a05bc02c80dd1a7e123c30040dd85021afc260802d055a4b8c69f86d30355016632193090322092c1c08cd11c0a0164290837107b647cc3778725224a3fba02cc6432612092c70283951e3a0994140838105c605bc0c88cd101ba0164a4740dd800a190c06290f505a62f0406e819885a71804169895f002a1f021c5c2e324123e1a1c0c64305c60a041c0434b85c60a0463a8c350c86092c1a5838183ba082492b904f03d90d2e0c88cd10716040c9ac8371018e321c3bf834b07010e2e125864305c60e2c26093ed18fe315c016837905021afc1568c0508a241d415d8e5a87170644643877f018a07440ef8381018e13f478f931900410e06747818086e31314778424b83220a042f08ba082db06441b88633070205b44648c3482db06441b8863305c618c41c089ff18d20bdc12586e7057648ec016836909662c5c1c48a4f21ce045410281d102da34721c4c6e70c62347c0688e370707074431043818c6616140c8837105c652cc0c088390f260e0c61a8011070204540e8806f0a1a18c42ab80c7209a068416b43838322118c0f384d113ad0e063198a4f030220e42c286e31a5e33721b8c65914e65184033920686ab191428281c2869f17042e3817c835706ac5e686fb0cc20e6c2be43498c863cea025cf371df6074402540198032467a19cc0190e21072e00c81ca84270064109433780320ee219ac01914950cb600c8a58838f00640e3431780321d4a186c0190a6d0bc600c862e85bf006495342d78032532a166c01912990b2600c9112855b00642ef42a180322ea214dc01922650a6600c937884e700641b8427180320b32136c019257d09a600c940a84cf006433a426380323ec2130c0191f25096600c938282c300640b042578032501a128c0190659092600c93d2848b00649e742118032382a107c0191c8507ee00c8db283f3006475340bf803202fa05cc019017107ae00c919083cf006490d41cd80323faa075c01901d5071600c83388387006442841bf80320d520d7c01920b1067600c8ed4833700640e1419780323ab20c2c0190dfd05f600c869a82d704949c441678c7e0644539820d0a822dd46df4165a27645f20b1c67b083e494a0a4c555292505060a1877e825300643948ea6823b0f5c57c4111823a4402086cf3d10861edc41b8e8b10721e7c98f8ee9288e456c7a687b302ca092404e841b0f090406172819720ed03fe1348abc81f70da401640f78bee1afc26340f180ba0b8c106910124123e1206cc483035e44c467640b38032147a056c6c31ee502ae74c843e814318cc25d409b8b0208449cd401b897e47dc2c0801b0016141431e8721033a04f4439865f041e024a030c46305c6190c75e805909fa06ec48881271c0e503c47f4059a2c2310402c857502b101661408ba1008649e460a872a8087006417182810d8648f40e6869a80470e940164019800a008c05685a900b2006435486890d4e1aac379804303a202ac6478c9f194a328401d8101196a180c65480611956170c1da86291962015c3bf8c3b296611ec23b8e2680c332bc0508375081a214c1dd87c301fe041c3aa8c9502b63262011c06119460064059821d000a06fc7df80230d5202b402c86a7195e327c6488ca90202026c1f58cb50e9e079c30187df19560e5c21e85c3196d02ce02c8005008702ac0218c9c815b1aa435385fb1c0232d202cc0610dee1bcc02c90890462018435486f70de606f453d4059815a01642e48cb4815b02ac02c85a900321aa43538cb50b8a180c65b8caf04860e5c655840d0142323c34e8ca90776214c26984a50f8e1f0c39e88270fba09b432a8653087a110431a83e70a32061483040ab80c2328a02cc0611946006465786f50d521bcc00281fb193a16742058c9119520fac241834e80330184059801900b2328c6588c9d01ee07ec35486a70d562a3a02cc0190d521a9c6f580190bb602cc03086890d0e1a3437b86f30d160ec402c80ad01b2108c05582390462029c0788875249d03de64e858d195103c6343868d0dee) (ReplayFast.packedGroup 6 0x48ad92fd1e9a1ecc30e850f02fe0994323859328c607443b1809881031b840c088430f6e20dc74588390f2600042c2869f16d2456c97e8f4d0f66201420d809d02be090c49f83d3219a2b8a01ec6e10072060441d80010b0a1a7c229803d01021abc0588c051012120c0c08839101643f41b1836f22de1abc41b80010e6a06dc13f8b690302210c3db88371d16456c97e8f4d0f66106c04e815f048624fc23340b1830220e41b68afd0e8902060008011090600e40408c09014313cc6bd40818002004424181811072202c01c858508a61b843c9869f21fa2f94402847d1df62ba201ec0010b0a114c0c088390f26202c01e808103a23cdc1f64081830220e404c80af162e035417a403d830220e440584830002193a01cc00117be0004008818110861edc41b8e8b107220744058483007200f43ab8c35187a45bc05081d118621b140e7828103220bac28092970242004ca21826316e20bb485593c8807b0004a5e8011030220e434f8ab9100a2bcc8528a650906060441c87930f3e00e40088ab910f2308c0578b71000252f434f880515e6429417584eb04662a5a01cc001013207442418e9d030220e4000869f0c6e1dac1b840018072004400080f1024600b4043818110721f8c3c984830b0a1a7c04080b1007a18cc1cf8d08816300440c0883b0d3e12dc95088090c6630d2040c03905a900f687992a1100900e62848039024600f40438181107202040e891eb0bad0206322803905c60a040c881230906161436380b0800300e414082e30322048c04384830c8a161436386e7126a07440008081016308e47c4806d041225e41458ef1016206bc08281b481631914171823900da3e24104828b03220562040c00109d600e4091803d8c8a073417181910d8e00f40368067042e05e41cb8400807b4e54205841d206203ac9fe400180720354000808709061b9c49a81d105020b8c0c880f1024600b4322803d04120814040823900da019c7c1912713f6481c0b54081840a00441718645042e3afc0758445089a065c79a9207186a322425b83691cad00f632284eb01aa09141c54001810e120c373893503a213ac01c828105c6048c016818110861edc41c881d101619148e5800101aa09145b8803d29021f6c118403d89d6035432282e3032207f410482051f8a0f0c7a28409032e341403680808003060441c881d0dce021c241893503a2191401c84eb039a0a04171819102461614363803d016210240368179041225e40008ef101b6041413881b58bf236520bcc281247a413c90491851a0a1caa058c64507860fe48f18fc4807b1914200840b00da019c1cb403981e2048c0168087030220dc3f68839103a1e4c405848309fe0a7c3738567126a07440ed81790aca46b405881d522c60c848618057018e0f0c147867704f606d401c803d094223d20eac0b102f2060441c880b024600b48e58b38816305e40c08839103a0a7c3738565010e120c49a81d1101646b4091802d239607540ed856725fe1e7c3c9884307ba3bec0639163002203541aa8b7107460e6c77d80c901624c7c51543a38746259a1cdc0d50a66000c27c871b152d05e6043829f09061b9c49a818110724bfc37280f10f3e1e4c0bc83a5030220e43c98087073647ac77d439b81e22d420bcc04b02f10a7e1cd829f01e2315a1cdc181278a20e214fc29f030220e43f18123005a367425880f1010e1b8c62d89ee853f03c40c08839053e49ac3198b50853f060441c8793010e3cdc0ec80f10b0a530417a40f18b0a03c41c08cd500da0782145c50926660002078c39b01e20fdc1cd89e1073603c41cd8605010e0044091802d030220e43f1879309060ea41b4829f026a2a7c4e889c110e20a2c4df43a996e22ce40088087030220e43c984831e6e43340ea8a97115a04321d1c7c9110d0e6e09186c70b0a180c0438483056e070471641238246070404341238746048c03686450b0a0e6c10692c3013607841c5439b830220e404385d70f263cdc1cd93592849048e09183a2874b2a4469789ca82470e9432293590022005c1cd93b107c60f541c08122874b0e8c96193590736021c0c088390f2610e400243a387364d64043818110721f8c3c9880b090600140ec916f149e0e7e14f8c3487374d6416ac0110d8e0b5482681a10a1a0bac037864505ad0b56043818105aa20e21cbc64525f639741e4920682f307645354123824605e21c7c4490a0a0f3c20041c787c6098a0bcc4ff082a3e0c4c0900502f2060c0ba8f050d1e02440e382b48703082c693437f8e5607e21b8c9db10090a7e14f84f519f50d2e31b8c1685170754086422585162792057c7290a0e0ba439b931d1bfa02bc094834b11da01cc838822503090d2e0578dfd0e6e37ac3018dac815f141c05740a583a201cc63c8aa503b202921a4c4a908b50cd625284c3264200b2169cecb0597074407f41ab833607820b7c6a5109103de2418d7080c30d2c02c8c2b189a4d6401680f718e20de435c856900c214243228e2901ba318436f846316f6291c0b78c790bf20e148ed90dd0c8e07bc30490430b32137473b416f98e20bdc290816f044e07bca348e231d0a4bac3d5416f82fe48ac74840f78502118c0f381af0c2d018606e845317fa232463c848300c103769ac802d189a140c07b8c7106f205bc06e84bd0e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x11b424184b51f1a16ca07bcc69237e122452740cf821e035201fc0cf007e02ac0b58051021e015c3638c3d14aa24ac3bf40cf815605ac06281d1007e3034067802d030220e43f1879300022c7462f8f370f0e01845ac40cfa9be03140e8805713722c747e68bc127ed016602c8086807f02ac334803e80870b9c16f403f81ee00fc04380430dce033c0a094231b022d020a0c4831e7a20e43cf8793268209dc52781791401033e055808701ee120c79e88430f6e20e43cf879300b2033c05580d381a650e2021c0ab010e03dc01f84831e7a210c3db88390f3e1e4c35786dd1e86010c02c84f7019e2cc4069c10f1671033e058941f16e101664fb80b1144d010e35786dd09063d0c79e88390f3e1a7c6eb8a4f140227dc80c931f0f663ba4239860d058100fe05580f709063cf441b8e8b1072207436e80010326016401f8dd7149e12ec526403f8156000402c8087000a03dc2418f3d0326010c1ee883f102a1b9c3128a4f113e2934324938103ca015c51a8fb3291222bc1bd80cd01a600fa021c19109063cf441c87930d5e1b7406281d1008600b45e080cf028230847a141418d8e155c9d9877e808703142418001010e010c02c8c210c2651d46ad40f78156120c0008141018a074407b802d010e4b240da8059032605cc2418f3d106e3a2c41c881d03d2301425d8c02836b02ac06281d10906021c9648f3d10721e4c2378b3103d2037459c40f7890602ac0a080c503a2021c96481730156050406281d10906021c96480f7089e111c32182eb015e428c5e085071e7a20e40b586c700ae06d4140920702ca5204063821d05ad03de055864305d602bc8518bc1028203140e8816b0906064c04392c902e603da0dac98523a503de043805709063cf441c86dd11ce068c2878cf901ee3aec0b280c7227a2cc484d8dae82e7120c79e88390f261b1ca1c855702bf031c458414180a202aa06ec0dd021e02aa06ec0ab018a07440a040ab836a000463a815f02e602ac00080dd00c2000452384f50a5102ae0008b4902be05cc121800109063cf441c87930d8e1a7c523877f046635dc9a08efb0e522ff461580c70155090e2418f3d05ce063c119c0010d8e291c3bf871b170d075638d8b3482e7057c0b980010d8e291c0ea91bf0efd07560b9815f0002291c278816b09063cf442187b71082200c363806118562d24a13805728d22e1c29c9359086600b430182b71c89057e0af929702be06d42418001010e2d240dbcf3d10721e7c3c992c900962ada0dac16b000231ea0afc15f0302210c3db88390f3e1e4c0008b0f170e012c0c7828111b6048417690ab21a9057e0b5800118f6057c22982eb030220e43cf8793090600042808b0f17fa08cc6ad818f09e601820cbc0011a91063e0008b4882f31f441614173800231820b5c01102d6043c06281d10022050624186c7028105ae000801100ae11b42418087189a01843598b4923d63c1a0afc001170d02c679b81d10161048e0b985a0821f4d64363819301e318043e740d9a8c21f6c53940b181b20312000c0010c6e021c8528004814318fc1188511046d0276387807281030f5c4ab403d835e0c5a009ce7102f900060008013007a020404c84830302074441c880b22de2da49618c04810300f40098001252e2da201ec03d00022cc4606808722ce001201ec0130002001c5b44013802600045988081090600042c289ab08a6021c49a81d125260262009c03d0002021c04e801317de1acc2f58a88813b000404c8a770301004e009863f010e120c00082eb05322fac5fb86b3095e070485f4013810e00040098585030220e441b8beb08a630143598a8281030004606803d807a120c79e88371d1620e43cf801300022cc43a18086807b1abc0008585007a114c6028565010e37d4002403d89060004009819114e60bb4419864728c6262c34a857f1d262fac48e8bf68073031c16b4013890600e40508013007a00e4000808116621b7431f8181106e3a2c41c880b09060004539820d05da37943ab809903a2164c5088d2f142d02060098011010200f401c818110861edc41c84830002206c599809d050202c46eb8757143502c61808e9c8027004401c80010162004c36e9268802700e408781811072202c000858508a6120c008803d010203c42c8847108fa0354275859303a20264175836306de02c441b881d0f261a7c84981230d5e1fd413a8b3105d6060442187b710722074000812100260b74176831103fa082450394590a1e0f0c0c78fc5279242ac5b3412385d62ccc604894915d20a040908013051e0b74188827b041207fca2c410f8002161422985d281e302c4000858508a6060442187b710721e4c33c86810aca2cbc5b38dd7142a46c406386068163060441c880b09064ef433986790161020601c84830142000403980010906060441c880b007202042c28453007a074474e916f165e4a5c50a9429162d020601c8001007a4b0c241818110722cc4961863f1016043c1a58b4503a21d340e1403d807a18fc04080eb057e060441c8793000216140788ab70b5d03c60c088390d3e4272075c4eb03860352040c6e10072060441c87930022000434f8081103620142798ae91e6e0764544409d80222e52040c0390906028401e800101021b9c5b4863f0302210c3db88371d1620e43cf880b0906) (ReplayFast.packedGroup 6 0xc00a80110482016c04c81d1010e01cc95c804480e7004400183c5007e18fc00a824100b602640e880870a8601cc3cd91a7108612ac2f286ca8107120c043805b013207440a1805b0132074400a8087007e18fc0018011048201cc041921310721e4c79b80ee810700fc31f8003002a0044120805b0132074404390351db22a647fc4073807e18fc00180150022090402d809903a2021c6338011242620e485e8b3880b700fc9ec8014808b16c49094015807e0114008805b26b206040008007002a187c420880318c2291c5c39017266d016e0c088390f2600fc02289ab00b6021a00ac045007e18fc008801505c61c840038087030220e49b38793040604f402dc09928ae063a022c045007e18fc0008181258620e413e805b0fe601cc90185ac80e700fc31f800100061b1c9ac8509005a17fc7148073189a00041bc8c7080e7120c15b8e5e80b7060441c87930002011401f92c304fa20dc24180031896021c31f8605000a1b1c0758f4300b6292444a8a45144228bc4f9834d115e246c79b81d70ad615b405280cd07e60f7439f405b830220e43f187932586120c000805b166a3cdc0e8809906aa0fc202dc001185a4d0459e4045810e0004241804500b6020c5248c2f15d60be202dc18110721f8c043800100e6016c4f98c2d1679016e0c0807310721e4c04380011df64d045a180cf13f901160c08841100620e43c984830002000c6258087007e1814363809d04fa02ac0728b8513fa24545918b771e6e074404c805b26b2034c016882b16fe437402284f10a26451448e8639202a47e4127848681cb06040008087019e1c6c5a440d38a0600fc31f80030d8e4d6401685ff1c5212c439740cf830220e43c98483010e00fc3028005000222544f98f3703a60432055c46d010e000c00086c718e629245a68b8b18a23bec79b80c703a202649ac925b005a17fc1c884b106f2397c73f810712b2062c710409d800231ec041c03f14e60bb4171820d0302210c3db80010c7e369c323946314f609941928b8680a718fc120402b8a0a0912001c0530176064c0298003007e3e6431f8083050a0a0c13a8699030220e43c984fb038600ac14681d101320cdc7bf874705d60a3414781d1018e009a041c0030d32120c0c9803f0af200041778c7a80e700046178b7115de07545104053807e01cc32c80030d32064c04e8053010614240c14083890600043638bb701061b1c14181f90e5627540f0896d27fa0452029c57900a61a644ec83e3062d02760c9803f0d8e00449ac80b080e7000c140818110721e4c0c98001013a01cc0e8830f005502760018281032600040c08839013a02ac13e85ad05d600fc31f86c70e560a6a055c003050202740c088390326000401f8f9905061a640088b490dc216b428587930d3e1b844028ae301ca29e477d409d80060a141418699032600fc00086c709d60354901809d0c7e3eb439580e5296d000e01f80031f3215e43628381038d000e0678003032600040559270819f120c0c980010dce02ac00881972371000e01f85790d8a037400180ab86c200fa001c0010326000c01f85790d8a05f422e818110720044069827d0c7e060441c879f090615e400084fb038633a405580370c8e2d243d98b86815713ec0e1800103fa2b8c5a4827705862e1a001c03f0af21b140c0883903260004055836101aa307c06780dd00060b1a06ec2e3273a08341074003807e15e4362817d08ba060441c87e30f2620dc24181930b521814002800101a61abc2898c1312e22cf457d8be7090211fc0eb90d7019a4b241af81b90005034e0088193000209f43f187930b5200fc30280050d3e265c6178c01169a3144589848108fe09dc0eb86b3019a3cdc1af882f03a6000e2b78002819f00fc0558193030215e4362817d0c7e0d8400880d50002307c23580cf09be13548068839058e0004806827d0c7e210440188371d1620e429d817f18f6457c323946321ee16b417593c8819f20dc74580011f7a191c8af8c7a815700fc2bc86c503264a0405540b18c0608b2055ce3b0002447202cc57900a601f404682070cb500fe06e803e80af4bd4513403f8156064c01f80b100b2413c844830301560adc9cb82ab00ae033c10a833d01fa3642067c6c70246026201fc03f00ae033a01fc059030220e401f80d502d62d5434f80ab100a511457380870f262ce44b18f3703a2064c02c80d30155033e0b580ab007e01640c088390162021c24182f916aa1e4c06a80cf0c8227dc79b81d105ce2b9ca10819301a7168c70382b701e6186a067c69f28ea2012058c05902d600fc05580d5252e2d540c088390f261a7c02880c503a211bc40240598d8e05ac01f80ab0e56190c02c80b101a6033c0c088390d3e201427f81cd16a9034e32180c503a2060441c869f067e15ec27581cd13e102c6363872b091101660c088390f261b1c0b5803f01561dfc02c8b8f01ee18d45928b69016201440878b7080b3060441c8793007e02ac0b580f700b2014406281d108dd01660b580ab007e03dc363877f0302210c3db88390f3e1e4c087805901a6507c0588c3c81a705ac055803f01ee034a087c16b015600fc07b86c70efe11b40b9814101df508c0778b4481ef1b1c3bf872b00020b8c03080f70912043a0b9d46514a9043e31a86c70e56043c7c68bf6821f)) (q (ReplayFast.packedGroup 6 0x3fc0cb80f706da13cc0af86d481b30054029808b01b21b840f690491bd638044c480a90346141c175858701fe03dc1b684f300920b0c3cd87a703b2075c44d40ff8346112486a855d09ba433a06cd0491bd638040f689890dce05ac0c9858b0b1215e49ac80531e6e00543cc824f14761fa4108845d090a031c49481e4815307b482480ff0152044404540a983da033c8248e010d8a176c14082f51a5e04743d880d92852163405440d985021b140f6863102d6064c0b6906d14e62cb406c4111819e034407593410f321fa481d85890246117c24240ff9bd60adc0d48729261606b46fe9051032e03ac035d03b01150056029904903da02ac0ea8123002a079409640599d96022a00ace01002a048c10d80a50d6e071c029845f03da51ac06a90490d8a1a8494b808b04ee01ac02c83e8802b51ac0f68e010596022c1718111032605b42c480ff04ca0052088ce010d8a0b2c045828105ea0354029904903da186406880cf01fe03dc1b691ef058611740e881210a0207ac27184e702221eea17ac6df019a15e406e40ff81fe0dfa165c0d500a6412470086c50dc209dc08e806b00b244dc76582cb019d016632281ed1312176c0b5858900b241b485980c703ca348482640ff81aa014c8248e012526022c08e806b0c8a03fc0e88ecb05df05ac1e8880c80d71b840f686a1032e03dc765880906da07643f2914b00d50b7e047807f010a1dea16bc781274d0b5633482c786aa07b40cb800503c206a41d6877e835328740d487cd03c906a6063932d13220ba40d485070e520b1c1978750858f0d1c114818485871a842ad42c183da07643bf42b3850a001214fc51304da4cda14dc4ff07a2139214bc65d07ae14b49c3402d875e00b2148c37700590a2e21d802c851310d401642858bce00b2141c5ed005909fe1ae802c84fb0e9c016427b86d600b213ac39d005909c61bc802c84db12b401642698d4a3042131c5f50b0506466ba88e4822306440884243894e090a086c46d0219093e31e838e81330b9404c407989da01e2122c7011ed9090e2768a8c84830adc5b2423f8ae21b14001410d81d609b406a40f1891a1c3442240e581a24552043c10d01de03944a982810b32447c806817305da021a075c241047e03c407590af08c6079c25f91f681e3090411f80f101d602ec11f9359005a0784275824517f605e4113824306f2048a122c23f215e458c7b58e34848717e41c28e86848303dc27b80ce847f014c27a80ce81e34d640784233a81215c49bd87810172040a075c0cf09e202aa000c001031603aa000c18b005a17b40009182845b0d9c01640e381c600b2112c19b0e1d07562c281c12091074e3228268805f46d40174099851227aa043c10d01de21140724083810e02740ea808303a6026431b8290841f0acc01642038f261e7c0254001800208920f7c001251107b60008c788183000406041e980022b020f2c001126507860008c8083af000411f41d580022c9a0e9c00114c5071e0008b00837300046b741b7800230920dac00114b9069e0008da08333000444c4197800240920c9c0011891063e0008b5a830700046854181800251520bcc0010f8105ce0008c8a82d70004a59416580023b1a0a1c0011365050600089ac827b00044de41238002317208ec001172504560008be0821f00045f6410d80022daa07bc001181503be0008bf881d700044e740e580022862069c0011481033e0008a52819b000464340c580022aa2055c00118d502960008c8c813b00046074099800230fa045c00116ad021e0008b1e8107000452b407380022a1a035c0011545016e0008a2880a7000461d4045800200fc03594b2807f000487a4039a67e024a013c0010bc500560008c3b172631ac3bf81990712294a008c6412611001e0f78c7080070a040be4001810e000400a8051018a07740e8803f0c7e009c008800318864b22001c03f002a00440008051018a07742b9852b1aea01140018ed900720d9401f863f002a3eb400386c700021cac0288003008a11443008359056e399a01cc0150002014406281dd007e15cc2958d7518890046013808b0022011400a800100a203140e892c91671009e000801500a203140e88007008a2d6479b879b10860044000801500a203140ee803f0c7e001c0018005242651246218c328023060441c87930002005402880c503a20bac01f863f000e1b1c00885070a3a021c486821d00720a4a008c6c70efe060441c80010f26011400a8051018a074429e84b502ca031c0ee803f0ae614ac175800717a61df408e8530800300440038045002a000c00086c71c0231ec5a481b70efd004600a85010002011400a82eb000e000c3638e0118f62d243bf8b8724260bcca2389f51071001e00a8011000e1a5494d4007802a0bac01f863f0022142c00380df00d20a5c0408552800f00fc00a8011000e0bac9b2805300b6000c36386010d8618fc7d6800501c2009c23181aa804f0bac31f80a103da34fc10b802680b718fc3638573034d014e00892490029011600a8757007d0056001803f002a01144d58052808b01cc01f80150ae635d431f86c7034e021c02d809903a201cc022818110721e4c79b8841100600fc016801503ba15cc2958d75188a2d144f884b906b22d0491b8b5880e700fc00a8d7501062f04022c03f0c7e) (q (ReplayFast.packedGroup 6 0x3484963895080d34eec6d28157023e046c96380691106518c065401f807e065c00f807d04ee06ec045401f807e065c2b981430c62045423184fd120e00e423184fd0ae6241c00f932f07b217cc8e1814880fb02ac0cb814300a6118c27e826b023a07dc24580c7051e1e64401833480e3034405d80ab00db1d04091406794f606f49a4405f9d920174200403d8576365415d803d1b1e09f46c5403da4fa1bbc376875d057600f46c6805d82c6114201ec2bb04ea362a019cd8b001b0e646c6400980121afc171871f0a42166491e831527963a8410985bd24f9002600482e3002a005c91e820903fa003c18a859913561b0c9b8828121120ad40798033001a245c0df82c908d2381c1ad400985c6005400b923d041207f400783150b3226ac9b88281001200cc23481ae8067033436f86c301d607443c081ed02d6159445e917f0c8e02a46f5871d09b6123a004c015002e16643618009018608fc0d5401585c64dc417b92c3007a0174019886b002900ce17b82e326e200ca02ec2f705c64dc402e8033931e00ca02ec03d0496413c104845480b7118c387403d856e0bdc181904f040a4b0c2d38179044e365a00ac0170d8a413c10a81d1001e0824181828102e603ac1719071056e0abc079803d03be07b40b580150d2d00f64558469065900ce00b8033024a46ea019c017001e0b8c019807d012209bc1828205060e01741188f89045e1a6437c8071001a0f6c270803d0a6100ce1718017006641c400b80430432413a01ec729035a44d2019c281002e1dfc352800f01d60b8c05286dd2586033406780ab006607b4321803d007e409c134881910b641540f0916d024606d4107403d8c860b8c27f8011229a00f41288d4b28b60f2410b8fb6807b13fc1718239047a019c093846b01260f242734033801e03ac36e877f019a18cc35286e90f3600140ec93e905260a0c9ac81e4806313f4746402f80b62dc42468c22802f0394140900d002e440401780b7006603c2017c0e5002e518410682e3241244040e88a730502403431f80df03da003c075802f053a38147cd84df0336000c2bc8e010efe11541e88083032e1b749f3402f81ca005ca30820d05c648243bf802f1e920422017c0e5002e44040e8946105020b8c539863f01be07b400780eb055204cc771819701ba15e42fd8e0119864f9a00bc0e505020834171920914e618fc00b80df03da003c018877f007a01b402f8197240e00bc0b38e9507ae1a5431584e1084613ec06981b1008100f607280310502403410682e3241218fc00b80f1018602f401e861b1cd103c6140900d041a0b8c904863f002e053c2498e6909be00f2018c0e50502403431f8017024e0a041068a73053a18fc06e814f00620e2a072c0df02d605cc06681ed0d42003c07582bf019e050408e80a51046201440488190ffe3b9c3f2877f019203940dc805301e2389c67f80ab03b603ec0d383630c8a112428281ff0801039608e800f019e048c9ac829f0156118c28181c10ec1037e3bf80e501be0292072c00f0d4a03ac0dd80cd02e6014c07288051092216c3fd800f019e0294a1484bb03a250fc0f040e580a60a040dd800f019e029407f911f290208140918101030603940554101807e0b8c9b88125020103fe0dd811d001e06e401f82e326e20bb4189831101fe0c9c0c181019a0a1414321810b0802019c1e4809281ff02943d887af0f263a2c2ab828f03a219dc383943f02f1037e00786a50dba03ac17181bb019a037c40288490502092c42d87fb20aa078206fc03f11421caca4740498352031c0d1850707ba02ec06f82eb02ae01243188197121a15cc10e85a481bf009c1758049835202ec052811d018e068c28380df02a2044c090808b21ca014c02487a7263e1dfa06fc6dd01760292037c5010286003c045877f05d60a640558027040e048c06f921d00a61d0406393bb02aa0654690806f0cbe065c1eb888281bf140408d80930a5a0f5c942895681a714042758c2303de06dc36a40a181a6143c3a5853880c7140401f811d00c607f4106808b09fa13ec361877f0dde033c04c82ed0e32143c02993410f32200c055946b266d02660f281c880731b0c01c4063807e065c37e80630ae60282031c19703be1b0c01f8f310ae6050c26a83d9007333940be400f85ca490400740258a0214b4331400f8242009428382e521220094057800f0a0e0b94034806301be148c04c8527007102660128507015e003c03480df00c6026206fd2cf09c611a41434099804a148c08b8110804b0b9409080250c8a01bc0b0872b0676290c07f4025824246ec280812105ca1cac0e6809905b60b64110869902a6139c01284e2813302640f681010332140409080a505ca0bb4088820904420b3c0a9815502e204e443384e70a6211a423580de827303341e18f1703c21b1416487bb07b64b3c06fc0df1d9d04460908f9c8203140409082e5041a38cc19b82db00aa0f5c3c7872a81ff143403781010242435409c81a515b6024c1e4886681334a4c94b800f1096033401382e50242140407f914d0a1e1cac29385230a9a4f240a980630126081404c82dd05b60a1c34c86931ba2097c27383c3052a07848fa80a481ff14040908867259e138c02a869506ae0b5a06cc7010116030408e88250efd02a60f690491bd6014c00a80a901b2) (ReplayFast.packedGroup 6 0xbc00d801e8003000404540098d82007c0179359001200ac05880cc80571814017801f0a120004231822504e50026017864505de0022007c013023900260f6800101d61dfc0e080588003048c0178645003e1424009805126b2017c007877f005603340b5804d03da1a8407586df100a1ffc5d980ab04da00240e78deb0c06047402991f71cbe00040838e2080a7004c075801f26b207b46f5811d183600041cc853e809b004c0f686a101d61b7c4048ee71046203c42487ad0aca007c9ac81e1070a4b2c026918304fe09ec08e80ab0246033c42282710d7203241a285ba805700bc00f85090e62026c02d4013803e00ac00f88a10025012e23184fd1fde3d8c892403f803e14249ac86451766458c02f85f302b1009e0528123041e02aa009c0150026190c0098631007e1dfc0f48026807f1914009c01f007e118c00940498986464a01fc03f009213ac3bf8197004f012c02c4013807e004c0da8e8d003d004e00f8027007e0adc009846303ce13f4024870f009638aa009c46309fa1b14228821f20fa22442488fef0666015420e9037027e122c83d8f3f067a0ec400982a32655012e16080048093009c8769129007e009c87685710b3e0adc0da8451004e1e3476485550b86033430780f7043a0f8201fc0270d8a007c2849359007e15c4a04805f056e1e341198c41032211941e38e250fa6116201fc77f003e4d64013922d0092196401f404981d637ac0f680cd15da0012021c09d021e083c077403f8a12118c1e891251f8d00e611692ca806b13f46814027804e0b5401f864303c218041598b73006a00e201fd359003d00e622881b51cf200de1388122806b1f3c00f4027803e009c015c02f0a12099a013c0a5004e03ac36e82c703c238042fd877f03da158c00f8123015600142898189058245fc07b86310a124d6471482711c5e397c74181c50042420c1b940278dba0b1c700877f03da007c0558005031248b407b4021811a3c0a00fc1430042009c170801f10d6029200fc027001e00ac05580d500a61a8c00f86dd105a1fa409181e51111009e3bf808b00a6009c06786e1003e40a2013c08b0dc200ac06a802700a61a8c00f86e90f361e9c025877e8057009c01a80210efe014c320802b0116043409181a91df61e643f4845f0692120201ac0270a0a00843948053006a095c0454035825203ac09181ed0efe117c0d48efb0f321fa498580fb0909009e010805301ee13cc351801f005e029436e86e90f36009c05780ab00f2048a013c77f00a600840679341002a022a010c77f0042033c08e80eb003e06e481d92210116059400b802f03a602ac5958d188043007c08e8027014a00bc010877f001e0b4c04540278efe047438086dd00a61a8c00f800f0116030401380f709e62124416903b1d961fa40e880490069009e412808a804302ec06a401f8072014c01081230efe009c010801f014a1adc01c801701160474179803f032e15cc07b877f0086072477d81fd0f224a1c01b404380920792013c01f002e022c08e80a5015650740134039804200fc0cb8631008606ec045803903a21dfc13b828d0f321fa44018021015603dc00f80a500a61b9c091946b2296144c90c4039804200fc9c68196804f060400f803f0e56033c280830c80430084318802714ce009c01081ed0c66033401c8027023a18c43bf8053017602ac0918741018e0794826820302fe067c3d8806f126e0caa013c0a500c6022c0138021024607b431980cd1c7601a2031c015002d011604580ab023a03640c185dc804f00840f68633019a0f4427f81230d6e014c37186310386014408e80d901160bcc06780270c8e1c1c42d8d2f0efd009e318862b03fa01b2010c04500421b9c31880530246009c05580cf00c6022c0b28015023a1dfc0f28889070604b2031c021004e01140558063024501a6055806380a6018c3bf4045804203340918027008a033c028808b0176029406086b700d21c1c305806d81321dfa034c11d10b621843c9879f0f6e507c3bf4051802e1c84059402180a235d4318805307aa033c045877f09fe15cc99393410f220f44797862d03fa082c7e8811321e2139c235802080c706e43a0402f80c614cc01786e1003e03dc3bf81e90d4a09dc86f8809109207443f28069006b014c091946b2742452c0f686cd271a49b4066803503c101a603185330efe00bc0f4801f0dc209dc8f58eee80c702ec055402f8072022c00a800f01d61dfc00f802f017616640899221019e060c09b402f805e0334063800f0efe03ac35286df003e20b440180f70176033c055811d066a408a017c00f019a0794171923d03fa16640898315001e1dfc352801f01d61b7c05d86e90f3620b440187e90d86021c777802f07421a0467f86471a9a0f941ef871d19e6028201cc9ab0115007e0a18197007e15cc00f808b273a43ac1ec82d6803f1dfc318801f033a140427e80cf00e2014a00fc77f017602ac03e801f00da014a00fc2bf003e018c01f81970ae6050c2318cf1010600e409f90f0803f007c3bf807d00c602ec055803f032e050c034806d01c2014a00fc07d017602ac3bf80cf00da007a03ec063017600fc0cb877f0286031c03e8069019e034400f406985d601a203ec0c7007e065c2b980810efe050c041807d0371020e0318197028607da03ec19f032a)))) (q (q (ReplayFast.packedGroup 6 0x30641368b710316004435f93370ffe200440387930fe2205c3db832706560bb438b802f14e6195c015402f8002176c5798c3515da30ac03085f10057150ca678c3103ea421200ac00d00020aec1368b7103161afc38086b7053e1774289904110021ff459c82ed0fe23a2c14087491b32477c3238fdb007a0d3c75d400f8002004435f8c1905762df48e784cd24762bcc61585db106a1b646188aed187a1bb435c8c350a26003a008c3090001003e0068b71008e2ce417987c927c9003600082bd000a000401a802f013e003c01b80311e02129401582f721c2176c0208039002a0a2c144803f00860a4c77d828f03a22ce45a78b59206619dc00882710a260e4400640438002027c00780371e02129401587970f221e6440a8e8b0fda1fa44448c31299e30f459c86b90a26477c384849d210a128c12682fb016a10da01fc001013e00bc01a8041007e00ac3e680d51e02129402287990fd230640218480802b000404f803f21c200d478084a5002a04ba022c001006a00c417b8efb1681010e000809f001e00c478084a50d06442c36680151be60e645f58df10c82005e27f8e28802b000404f800f002a00aca1b80168073000417b802b0f9a035478084a5184600e4311404180020bdc01587cd01aa005478084a50082308c0a58a2c8083000417b8015146a00ac00a803113ee1d045134035801e00540268a4d00020134017809f006a000417b82e700561f3404f801500621a9478084a50082010c51f8a27284a1adc22f851304e21b7413b8045093a150c3f781d1287a20ba026c03101a200043e6802b184600bc32182e7013e00d40078015006201040218c31299e258c28982f7008a150c0e8804d19be035a026c1d1264a4b8c6a58d8d009710ac6c940458002144c78084a50f2e1e4440a8e8b0fda421438481e305da090201ac00f002a00c401582851ea630c2017c00f065200d2007c001002a00c40159413290e438c2ed8005001e1f3406a8c23147e318407d82c4801f000402290e30bb6521ca09802f005614cc06a80050062003c62680fb0401003e00080310e8204b417b800e805f0004015853301aa001487185db290e00dc0188c3d18561b7401740458002438c2ed9487282600ac0d480d5002a00c400280430dba0114615802f83b24f9c57694bd005e30d2022c001008200ac00281a901aa00c478084a501a2117c52381d901f6090c02b90d30c8e1fac527879b0b56150a021c037002a00c40158c3d01a22952020c02b006228d40688c18807f00043e6800108a20b9c3228dc109fe114201bc03f008200dc168804280830104493804f00aa100c4a240439b1e01060008edd0eba3c041db93dd07560ae201fc001002a00fc3ae8a3e807f0004018875d005602b45a28c2301aa3c0425280d1268200e63cc87e90902117c623401f852e007a014c6b50d6e314a00ac1a1007200dc0148451002900a63e68000802b00041748727068e00541118037068204ac7808035005203e488d4035a1c20002014c0010f1a3b243938e1b00523d7478d8405122d00a61f08d2d1b16336c68380410052056c04b401580020ba43938347002a08a401a401585d2446c0638015007e00041748727068e086401a403f800200dc01c80af08a21e0c1748727068e0d041768031046e18fc7b0811302ee352c3c68dcd085a10941ac83e10c1e2cba01ac0010e4e0bc2018c001013e00d401f80310d9a2b9201fc001057a1f3401a845116124b1472a403980021c9c0fc4037813e000201ac169000100c60158af2801b00343f0402f89fe4f0a016c02d203e1f2a015ca610001009e6e58000803f4954228401b9d6a3d743c6401787221e32009c53109c1003e00281d9169100263ae80018002228400f400180121c0400f800100aa4dbc7f740018002007c0078cdf19a200c2007c01f0002003c66f84fd06a1003e00794eb0001003e00784510002007c0ee8cd10026458c00f4013802600243808017003e038406d81050f1a3b2401a400f802600243808017006d0026004801b001e02aa00dc001003e4dec017813c801f000400f80a50a2a00ba004c5330002007c004800f26f631040818159079a00fa007c02f013900261ee802f0149000600d8197000203ac00f846310ca009a000c001008a02aa000c0130002005c045800f001207b435086dd10923a2c9ef8122804f07b40158283008a03140f6802b0506006c03981ed0c6e0b4427781ed008a000435080268057004c00080170002063c01580eb008a006c00081ed0d42007c0cb81b5105a010c3ec822d0072306c1f781e1019a0f0c31f804a807318dc01c40458002004c00b801f0efe4c74000818f0036065c0f686a101d61ba43db879b019e0294007801b032e00040c7816f1e5e507c045401b8026000400b801b0002004c0528037808a048a00dc001003e1dfc01b80130056005c0c780eb08c63f1c0b5801b011500de01580130002005c00f803705fa03ac284877f08c6408c27380c707a205ac0354037897e007a015d21d003d006e00f82771e1e3bba004c0a50003007c9ac800903c200dc004801f005e4d642fc83850a1219147148e5f0002279c7f94001824600040f6802f0efe002400f93590bf20e1428486451c52397c015801b019a42ec002402b802602ac0c1826d1c42041c73f401b8286) (ReplayFast.packedGroup 6 0x7a006c001062a0014117400b8002018402f8e1b00161e34000800900a6014423c801f08c1002e003800100c2017c70d806b0012014c3808051289e171432b8d5919fa280c4fc82ab059a00ec04980fd012a1e340158d89004e091c0ae800b00620bfc3d48d8d052201d2005c0070002018402f8e1b1b1200ac1918d788007108c03440018022000c003805900160004054807d005e0132000cd2d0006001c02c8001008e00540058d8b001e03ec052400b800e01640008039002600340058021000e03e400180590002011c028878d1d9217249d5854f03f600b40bb84e8805b000c8e8807302310086228847928be0584024400b800e004c00680f90006016400080710b9200ac3c68d8928be025c7d7800a8027000c0038059000203f40ca819f002601c49d685c903e21e3475b84511d8a143427040138026001c02c8001007207e2009c003000e0164000804700a211446c7878d063217242df804d04aa284c48b92e2801b001c02c80510212004c152904d08a21e34124913d0019004e0848013029a001c02c802108a222340bd850d09c9008600380590002000c3c68ec90b9233f40334013821203d4001800700b20004028830b028e004c228878d1d9217242df8cfd09c2008403d8db71a85004e0038059000600041858147007205140c28109211e03d407683ff07f628f43c6838d08d2004a014c46d01f6035401640179bda33340d98de8800b014468b82b123320aaa001c003002e0114002800700b211e40008451007a025c97181f30aee169200bc00700b20004001804127f24e9c2fe4003808a0744003801500b2014425280010b360d0c021837502920e4c70d82ad1eba387c048808f0502363c001804901d203e400b803f047602b41ac80291ae63944a2291ed1e6e11d45ee87908087001c02c8001008a166c028878d08a211e41d59083017e010c03184690f01010e00380590f1a517c23c908300a211441d5804b00924c0467283cd2119000e0288043010e000c024404d80a2001c07e80788097077c022c00700b217f40004043a86a420c2a74041800e01643c6403f98da114496d8d8e803f114427f80530c7a0f4400f40238bfa0182008c057000d002e6838d931af23634191849b0061001e011806f000e108c21683ba800f014401f806f0046013437786ed000e110c9f04007800e01bc04f808d00b6001c0378023009a02346c8806d083e363c29a800b1dd6365a005c06f00460e1c0268051007e1bb4022806d08260b7c106800d272d001e037804b00de0144011803f0dda1bc404186ef000e39bc210842700ba0104008921d08c6002c0e5404180a20104011804300de01fc0368089001a001c73781670842109c026805d08a6023466280b300520354937405d80a200fc3778330800f01440598023009a00a404482ed1dea216c036806f001a01fc02080430bb6364402e93590886001c0b38430800f09140038a511d76076409a847b0bad0176037809f011a0172044c051007e01bc04f80910082008c02186f10dda0234022874919fa4e5c19c82590c4e0f2c02e406f80a201040118089076636340228d9100460134028804101120ecc03780af1b2612544e98c5280df008c026806d00de0262057c08d008a01b4507409980a201040118043009a00fc37886ed008a01b442c825d19fa0ce2044c0990276008c026804501120e5204cc0510046013401f86ef011a01b404c8531027626ec5fa8394804702340114089800a354c9718043122d019e28084e6808b02240228099013e3dba022c04500a200fc37886ed008202340588066808b0144020808d00890226028808d007e01046c886ed0de20224022d089008a008a044c083046e08d404c809f04a6022484391171b1e011405740b3816601b40468d9118da317c2539359187902ce6c8808d00da31b4136806d18bd02c6021802280bb01b402d813b043e364a02dc023009a36346c8849518a6016c6c78535188d016e026806d0bde19b402d8d590b6a365a02dd089210601449a4803e809b011402d4023804602cc6c88e1f0161008e6c8804d007e1bb437780231b1e017405840b39b1e008e6c880231b1502c66c6818d1b1501e615882ab050201e2056c0d5015902be12d8d8c815b08ec7658358807b19042fe4001807a0002006c00d0ebd02ae13180008153003493a40a5801a3a42050c00d1f09027e0068e04813b2594000409b97fe000204cc00d1e95025e0069472811b377c000408b8dae0002043cacd0001020e00690a28103522c000407d801a394a03cc00d25ad01ce0068f4e80e34344000406f801a268a036c835000101ae945800080d347240004063a3fa0002030cedd0001017e434800080b73b040004059899a000202bc4cb0001014e38f800080a31afc000404d8d7a0002024c00d063d011e2f88000808b17d400040438bee0002020c6db000100fe36c800080731b44000403785760002007c00f144d00d605c8aac806300345bc402f800200f42e4878c805700042528d3901c50056262800080230124746400f800a0004007875d1845003e007800d00020aec60c826d16e2062c00886bf15e6005461e871f1dba00ac28787190e2a34348cb82ed16720df413b87a125061e540898bdf03b20a6c27f8c2b09ca17c49ea402b801a00042ed871f15e6)) (q (ReplayFast.packedGroup 4 0x422007c00100c2000c04085c90156014c04589170231003600380150012029c05080a325c6363c084831900ca2ab2002c00100a6001c001808100c202ac1c6800b062a022c48b80150b92356470d806906a616fc1308ec900120c6c1768051000a061c01381091b1e100ca1b823b06b20bac13c8024800b000418d831500a2005c15082eb286d000e006878d0006029c03f80050002002401384510016007c04d84ff00020c6c18a80511f6e08bc26c8258801b1e3400180a70019000e002878d0016000400491ab0036000a006c00b000a0004030802300121e34228803d00a20c6c8418fa1062a003400f876c801b0004030859b0012009c2288007002a01449938781013a39ac07380190152398a002c00100121e3401384510066002c18d8315000e014c045800501f203f41539013001a1db404e8175002208ac09880011a120024003801500c2176c2528a470052003a008c64500a608d41fe8184801b000400580090f1a009c00282a70231001600080090f1a114418a800d002200040308ad100121144003801500a2191404e880d015200140848035045d004600080531a5219144068185000a0ff4735400d8002018456880090f1a1144003801500a210747d381090172003404e84d6801b00043c680110012223400640118012) (q (ReplayFast.packedGroup 1 0x15403b8085075611641f0894480030004030805300a2002c18e831b0006020405585bf0b920e34045801d06a609848d58917001a0014063800f030e) (ReplayFast.packedGroup 0 0x37000e01640048001009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33570 : (runProg 6 (evenMask 217) (s33570,get4 s33570 0) p33570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h68 h76 h84 h86 h90 h91 h98 h107 h109 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33570 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3760,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1044 u22 22),(R (R Z4988 u56 56) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1971 u98 98),Z5742,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7199,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4075,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5139 u84 84) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2159,(R (R Z5866 u56 56) u120 120),Z2159,Z2159⟩,⟨(R u57 Z2946 57),Z7829,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4407,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1579 u27 27),(R (R Z5388 u90 90) u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z6748 u4 4) u68 68),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3211⟩,⟨⟨Z761,(R Z4618 u107 107),Z761,Z761⟩,⟨Z1788,(R (R Z5635 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u121 Z2551 121),(R (R Z6833 u4 4) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1112 86),Z5015,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u71 Z2012 71),Z5769,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2757,Z7472,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4110 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1376 91),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2213,(R (R Z5982 u4 4) u68 68),Z2213,Z2213⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u109 Z635 109),Z4474,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨Z2426,(R (R Z6774 u4 4) u68 68),Z2426,Z2426⟩,(R u126 Z3293 126)⟩,⟨⟨(R u76 Z796 76),Z4702,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1824,Z5665,Z1824,Z1824⟩,⟨Z2608,(R (R Z6853 u4 4) u68 68),Z2608,Z2608⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z5040,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),(R Z5796 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z2815 126),Z7626,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4187 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R Z5333 u90 90),Z1464,Z1464⟩,⟨Z2282,(R Z6562 u28 28),Z2282,Z2282⟩,(R u121 Z3055 121)⟩,⟨⟨Z683,(R (R Z4542 u56 56) u120 120),Z683,Z683⟩,⟨Z1655,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1655,Z1655⟩,⟨Z2481,(R (R Z6794 u4 4) u68 68),Z2481,Z2481⟩,Z3328⟩,⟨⟨(R u65 Z845 65),(R Z4908 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5693,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2643,(R (R Z6877 u4 4) u68 68),Z2643,Z2643⟩,Z3644⟩⟩,⟨⟨⟨Z286,Z3886,Z286,Z286⟩,⟨(R u71 Z1174 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R (R Z5840 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2868,(R Z7753 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1530 126),(R Z5366 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z6725 u4 4) u68 68),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z716 7),(R (R Z4579 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,(R (R Z5595 u56 56) u120 120),Z1718,Z1718⟩,⟨Z2507,(R (R Z6812 u4 4) u68 68),Z2507,Z2507⟩,Z3424⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4947 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,Z5715,Z1928,Z1928⟩,⟨Z2670,(R Z6996 u28 28),Z2670,Z2670⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1054 86),(R (R Z4999 u56 56) u120 120),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R Z1975 u98 98),Z5749,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2722,Z7289,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z328 71),Z4082,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z5147 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2175,(R (R Z5870 u56 56) u120 120),Z2175,Z2175⟩,⟨(R u121 Z2951 121),Z7848,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4418,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1583,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1583,Z1583⟩,⟨(R u126 Z2391 126),(R (R (R Z6756 u4 4) u68 68) u98 98),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z3234 u64 64)⟩,⟨⟨Z773,(R (R Z4664 u56 56) u120 120),Z773,Z773⟩,⟨Z1794,Z5641,Z1794,Z1794⟩,⟨Z2572,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2572,Z2572⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1118 86),Z5019,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u71 Z2019 71),Z5775,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2767 u125 125),Z7515,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4119,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1386 91),(R Z5176 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2244,(R (R (R Z5998 u4 4) u68 68) u98 98),Z2244,Z2244⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z646,Z4494,Z646,Z646⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5529 u56 56) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2435,(R (R Z6781 u4 4) u68 68),Z2435,Z2435⟩,(R u126 Z3306 126)⟩,⟨⟨Z800,(R (R Z4712 u56 56) u120 120),Z800,Z800⟩,⟨Z1832,Z5670,Z1832,Z1832⟩,⟨Z2613,(R (R (R Z6859 u4 4) u68 68) u98 98),Z2613,Z2613⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3873,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z5046,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,(R Z5800 u107 107),Z2067,Z2067⟩,⟨Z2836,(R Z7650 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z446,(R Z4266 u90 90),Z446,Z446⟩,⟨(R Z1472 u30 30),(R Z5339 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u76 Z2286 76),Z6694,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R Z3092 u64 64)⟩,⟨⟨Z689,Z4549,Z689,Z689⟩,⟨(R u1 Z1663 1),(R (R Z5574 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,(R (R Z6799 u4 4) u68 68),Z2488,Z2488⟩,Z3373⟩,⟨⟨(R u65 Z853 65),(R Z4914 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u109 Z1899 109),(R (R Z5699 u56 56) u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2649,(R (R Z6882 u4 4) u68 68),Z2649,Z2649⟩,Z3651⟩⟩,⟨⟨⟨(R u86 Z290 86),Z3931,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1199,(R Z5108 u84 84),Z1199,Z1199⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5847 u56 56) u120 120),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2874 u120 120),(R Z7762 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z493,(R Z4311 u90 90),Z493,Z493⟩,⟨(R u126 Z1542 126),(R Z5372 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z6731 u4 4) u68 68),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4586,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R (R Z5605 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R (R Z6816 u4 4) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3430⟩,⟨⟨Z940,Z4966,Z940,Z940⟩,⟨Z1936,(R Z5721 u107 107),Z1936,Z1936⟩,⟨Z2680,(R Z7085 u28 28),Z2680,Z2680⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1067,Z5006,Z1067,Z1067⟩,⟨(R u7 Z1987 7),(R Z5754 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2740,Z7338,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z332 71),Z4093,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1312 u28 28),(R Z5153 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2187 u98 98),(R (R Z5954 u4 4) u68 68),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4434 u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u91 Z1590 91),(R Z5406 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2406,(R (R Z6760 u4 4) u68 68),Z2406,Z2406⟩,Z3256⟩,⟨⟨(R Z780 u12 12),(R (R Z4682 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1815 u107 107),Z5649,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2581,(R (R (R Z6844 u4 4) u28 28) u68 68),Z2581,Z2581⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1124 86),(R Z5024 u107 107),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2024,(R (R Z5780 u56 56) u120 120),Z2024,Z2024⟩,⟨Z2772,(R Z7568 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4154 u84 84) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1391 91),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2250,(R (R Z6014 u4 4) u68 68),Z2250,Z2250⟩,(R u57 Z3020 57)⟩,⟨⟨Z657,(R (R Z4503 u56 56) u120 120),Z657,Z657⟩,⟨Z1641,(R (R Z5539 u56 56) u120 120),Z1641,Z1641⟩,⟨(R Z2452 u107 107),(R (R (R Z6785 u4 4) u68 68) u98 98),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3319⟩,⟨⟨Z808,(R (R Z4723 u56 56) u120 120),Z808,Z808⟩,⟨Z1849,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1849,Z1849⟩,⟨Z2623,(R (R Z6865 u4 4) u68 68),Z2623,Z2623⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3877,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z5053,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u120 120),(R Z5806 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2842,(R (R Z7733 u28 28) u98 98),Z2842,Z2842⟩⟩,⟨⟨Z459,(R Z4275 u90 90),Z459,Z459⟩,⟨Z1485,(R Z5351 u90 90),Z1485,Z1485⟩,⟨(R u109 Z2323 109),(R (R Z6715 u4 4) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3114⟩,⟨⟨Z701,Z4562,Z701,Z701⟩,⟨(R u65 Z1698 65),(R (R Z5581 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2497,(R (R Z6804 u4 4) u68 68),Z2497,Z2497⟩,Z3382⟩,⟨⟨Z864,(R Z4920 u84 84),Z864,Z864⟩,⟨(R u109 Z1905 109),(R (R Z5706 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2661,(R Z6922 u28 28),Z2661,Z2661⟩,Z3665⟩⟩,⟨⟨⟨Z295,(R Z4049 u84 84),Z295,Z295⟩,⟨(R u86 Z1222 86),(R Z5116 u84 84),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2141,(R (R Z5854 u56 56) u120 120),Z2141,Z2141⟩,⟨(R u57 Z2938 57),(R Z7772 u98 98),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4382,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1556,(R Z5377 u90 90),Z1556,Z1556⟩,⟨(R u62 Z2364 62),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z739 71),(R Z4597 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,(R (R Z5614 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u121 Z2535 121),(R (R (R Z6821 u4 4) u68 68) u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3452⟩,⟨⟨(R u91 Z961 91),Z4972,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1948,Z5732,Z1948,Z1948⟩,⟨Z2694,(R Z7130 u28 28),Z2694,Z2694⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1106 86),Z5010,(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨(R u7 Z1996 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2745,Z7383,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z337 7),Z4102,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1372 91),(R (R Z5158 u84 84) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2198,(R (R Z5970 u4 4) u68 68),Z2198,Z2198⟩,(R u121 Z2963 121)⟩,⟨⟨Z628,(R (R Z4459 u56 56) u120 120),Z628,Z628⟩,⟨Z1595,(R Z5414 u90 90),Z1595,Z1595⟩,⟨Z2411,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2411,Z2411⟩,(R Z3260 u125 125)⟩,⟨⟨Z788,Z4690,Z788,Z788⟩,⟨Z1819,Z5656,Z1819,Z1819⟩,⟨Z2586,(R (R (R Z6848 u4 4) u68 68) u98 98),Z2586,Z2586⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1128 86),(R Z5028 u107 107),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2045,Z5785,Z2045,Z2045⟩,⟨(R (R Z2795 u22 22) u56 56),(R Z7595 u28 28),(R (R Z2795 u22 22) u56 56),(R (R Z2795 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1427 91),(R Z5327 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2259,Z6110,Z2259,Z2259⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z676 u30 30),Z4515,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1650,(R (R Z5548 u56 56) u120 120),Z1650,Z1650⟩,⟨(R Z2475 u64 64),(R (R Z6789 u4 4) u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3324⟩,⟨⟨(R u1 Z821 1),(R (R Z4728 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1865 u98 98),Z5689,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2635,(R (R Z6869 u4 4) u68 68),Z2635,Z2635⟩,Z3620⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3881,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u71 Z1167 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),(R Z5812 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2863,(R (R Z7747 u28 28) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z467 76),(R Z4291 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1496 u125 125),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2332 109),(R (R Z6720 u4 4) u68 68),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3120⟩,⟨⟨(R u7 Z707 7),Z4574,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R (R Z5585 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2503,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2503,Z2503⟩,Z3388⟩,⟨⟨Z879,(R Z4941 u90 90),Z879,Z879⟩,⟨(R u109 Z1914 109),Z5711,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2665,(R Z6972 u28 28),Z2665,Z2665⟩,Z3677⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4066,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1244 57),(R Z5128 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2149,(R (R Z5860 u56 56) u120 120),Z2149,Z2149⟩,⟨(R u57 Z2942 57),Z7825,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4387 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1568,(R (R Z5383 u90 90) u107 107),Z1568,Z1568⟩,⟨(R Z2370 u45 45),(R (R Z6743 u4 4) u68 68),(R Z2370 u45 45),(R Z2370 u45 45)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1773,Z1773⟩,⟨(R u121 Z2544 121),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3458⟩,⟨⟨Z977,Z4980,Z977,Z977⟩,⟨Z1954,Z5736,Z1954,Z1954⟩,⟨(R Z2713 u120 120),(R Z7136 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u22 22),Z4990,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1972 u98 98),(R (R Z5744 u56 56) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7224,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4078,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5141 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2160,(R (R Z5867 u56 56) u120 120),Z2160,Z2160⟩,⟨(R u57 Z2947 57),Z7830,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4410 u56 56) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1580 91),(R (R Z5389 u90 90) u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2386 126),(R (R Z6749 u4 4) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3231⟩,⟨⟨Z762,(R Z4619 u107 107),Z762,Z762⟩,⟨Z1789,Z5636,Z1789,Z1789⟩,⟨Z2556,(R (R Z6834 u4 4) u68 68),Z2556,Z2556⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨(R u86 Z1114 86),Z5016,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u71 Z2013 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2758,Z7473,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4111 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1378 91),(R (R Z5163 u84 84) u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2214,(R (R Z5986 u4 4) u68 68),Z2214,Z2214⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u109 Z638 109),(R Z4478 u107 107),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1614,Z5515,Z1614,Z1614⟩,⟨(R u109 Z2429 109),(R (R Z6777 u4 4) u68 68),(R u109 Z2429 109),(R u109 Z2429 109)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u76 Z797 76),Z4706,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1826,Z5666,Z1826,Z1826⟩,⟨(R Z2610 u98 98),(R (R (R Z6856 u4 4) u68 68) u98 98),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z5041,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,(R Z5797 u107 107),Z2057,Z2057⟩,⟨(R u126 (R u86 Z2816 86) 126),Z7627,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4258 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R Z5334 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u76 Z2283 76),(R Z6563 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z684,(R (R Z4543 u56 56) u120 120),Z684,Z684⟩,⟨Z1656,Z5566,Z1656,Z1656⟩,⟨Z2482,(R (R Z6795 u4 4) u68 68),Z2482,Z2482⟩,Z3333⟩,⟨⟨(R u65 Z847 65),(R Z4910 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R Z5695 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2645,(R (R Z6878 u4 4) u68 68),Z2645,Z2645⟩,Z3645⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3899,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u71 Z1175 71),(R Z5102 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5841,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2869,(R Z7754 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R Z5368 u90 90),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z6726 u4 4) u68 68),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z719 7),(R (R Z4580 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,Z5596,Z1720,Z1720⟩,⟨(R u57 Z2509 57),(R (R Z6813 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3425⟩,⟨⟨Z917,(R (R (R Z4949 u56 56) u90 90) u120 120),Z917,Z917⟩,⟨Z1929,Z5716,Z1929,Z1929⟩,⟨Z2674,(R Z6999 u28 28),Z2674,Z2674⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1056 86),Z5002,(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R Z1976 u98 98),(R (R Z5750 u56 56) u120 120),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2723,(R Z7297 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z329 71),Z4083,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1296,(R (R Z5148 u84 84) u107 107),Z1296,Z1296⟩,⟨(R Z2183 u98 98),Z5871,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4419,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u91 Z1584 91),(R Z5401 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2393 126),(R (R Z6757 u4 4) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3242⟩,⟨⟨Z774,Z4666,Z774,Z774⟩,⟨Z1797,Z5642,Z1797,Z1797⟩,⟨Z2573,(R (R (R (R Z6840 u4 4) u28 28) u68 68) u98 98),Z2573,Z2573⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1119 86),Z5020,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u71 Z2021 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2769 u125 125),(R Z7526 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4142 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1388 91),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2245,(R (R Z6002 u4 4) u68 68),Z2245,Z2245⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z652,Z4498,Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5532,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2437,(R (R Z6782 u4 4) u68 68),Z2437,Z2437⟩,(R Z3315 u120 120)⟩,⟨⟨(R u76 Z802 76),Z4714,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1835,Z5671,Z1835,Z1835⟩,⟨Z2616,(R (R (R Z6860 u4 4) u68 68) u98 98),Z2616,Z2616⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3874,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z5047,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,(R Z5802 u107 107),Z2069,Z2069⟩,⟨Z2837,Z7674,Z2837,Z2837⟩⟩,⟨⟨Z447,(R Z4267 u90 90),Z447,Z447⟩,⟨Z1476,(R Z5341 u90 90),Z1476,Z1476⟩,⟨(R u76 Z2287 76),Z6710,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z695,Z4551,Z695,Z695⟩,⟨(R u1 Z1666 1),Z5575,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,(R (R Z6800 u4 4) u68 68),Z2489,Z2489⟩,Z3375⟩,⟨⟨(R u65 Z854 65),(R Z4917 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1900,(R (R Z5702 u56 56) u120 120),Z1900,Z1900⟩,⟨Z2652,(R (R Z6883 u4 4) u68 68),Z2652,Z2652⟩,Z3653⟩⟩,⟨⟨⟨Z291,Z3935,Z291,Z291⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5111 u84 84),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5850 u56 56) u120 120),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2875 u120 120),(R Z7763 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4371,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u126 (R u86 Z1546 86) 126),(R (R Z5373 u90 90) u107 107),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2348,(R (R Z6733 u4 4) u68 68),Z2348,Z2348⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z725 7),Z4587,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1728,Z5606,Z1728,Z1728⟩,⟨(R u57 Z2521 57),(R (R Z6817 u4 4) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3443⟩,⟨⟨(R Z943 u27 27),Z4968,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1937,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1937,Z1937⟩,⟨Z2681,Z7104,Z2681,Z2681⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,Z5007,Z1075,Z1075⟩,⟨(R u7 Z1990 7),(R Z5755 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2741,Z7339,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z333 71),Z4095,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2188 u98 98),(R (R Z5958 u4 4) u68 68),(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u121 Z2957 121)⟩,⟨⟨Z599,Z4443,Z599,Z599⟩,⟨(R u91 Z1591 91),(R Z5407 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2407,(R (R Z6761 u4 4) u68 68),Z2407,Z2407⟩,Z3257⟩,⟨⟨(R Z783 u12 12),(R (R Z4683 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1816 u107 107),(R (R Z5650 u56 56) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2582,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2582,Z2582⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1125 86),(R Z5025 u107 107),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2030,Z5782,Z2030,Z2030⟩,⟨(R u62 Z2777 62),(R Z7578 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4155 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1392 91),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2253,(R (R Z6018 u4 4) u68 68),Z2253,Z2253⟩,(R u57 Z3021 57)⟩,⟨⟨Z663,(R (R Z4504 u56 56) u120 120),Z663,Z663⟩,⟨Z1643,Z5541,Z1643,Z1643⟩,⟨Z2454,(R (R Z6786 u4 4) u68 68),Z2454,Z2454⟩,Z3320⟩,⟨⟨(R u1 Z814 1),(R (R Z4724 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1850,(R Z5678 u107 107),Z1850,Z1850⟩,⟨Z2629,(R (R Z6866 u4 4) u68 68),Z2629,Z2629⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3878,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2078,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2078,Z2078⟩,⟨(R Z2848 u56 56),(R (R Z7742 u28 28) u98 98),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z460,(R (R Z4278 u90 90) u107 107),Z460,Z460⟩,⟨Z1487,(R Z5353 u90 90),Z1487,Z1487⟩,⟨(R u109 Z2325 109),(R (R Z6716 u4 4) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3117⟩,⟨⟨Z702,Z4566,Z702,Z702⟩,⟨(R u65 Z1700 65),Z5582,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,(R (R Z6805 u4 4) u68 68),Z2498,Z2498⟩,Z3384⟩,⟨⟨Z866,(R Z4938 u90 90),Z866,Z866⟩,⟨(R u109 Z1908 109),Z5707,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2662,Z6923,Z2662,Z2662⟩,Z3666⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4057 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5117 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2143,Z5856,Z2143,Z2143⟩,⟨(R u57 Z2939 57),(R Z7812 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4383,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1557,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1557,Z1557⟩,⟨(R u62 Z2365 62),(R (R Z6739 u4 4) u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z740 71),(R Z4599 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,Z5616,Z1735,Z1735⟩,⟨(R u121 Z2538 121),(R (R Z6822 u4 4) u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3454⟩,⟨⟨(R Z966 u84 84),Z4973,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1949,Z5733,Z1949,Z1949⟩,⟨Z2695,(R Z7132 u28 28),Z2695,Z2695⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1107 86),Z5011,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u7 Z1997 7),(R Z5759 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2746,Z7420,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z338 7),Z4105,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1373 91),(R (R Z5159 u84 84) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2207,(R (R Z5971 u4 4) u68 68),Z2207,Z2207⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u109 Z629 109),Z4462,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u91 Z1597 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2418,(R (R (R Z6771 u4 4) u68 68) u98 98),Z2418,Z2418⟩,(R Z3261 u125 125)⟩,⟨⟨(R u76 Z790 76),Z4691,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1820,(R (R Z5660 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2590,(R (R Z6849 u4 4) u68 68),Z2590,Z2590⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z5036,Z1129,Z1129⟩,⟨Z2048,(R (R Z5786 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u126 Z2803 126),Z7602,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5329 u90 90),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2279,Z6126,Z2279,Z2279⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z677 u30 30),(R Z4519 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1652,Z5550,Z1652,Z1652⟩,⟨(R Z2477 u64 64),(R (R Z6790 u4 4) u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3325⟩,⟨⟨(R u1 Z823 1),Z4730,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z5690 u56 56) u120 120),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2637,(R (R Z6874 u4 4) u68 68),Z2637,Z2637⟩,Z3632⟩⟩,⟨⟨⟨Z269,Z3882,Z269,Z269⟩,⟨(R u71 Z1169 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u120 120),(R Z5813 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2864,(R Z7749 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z470 76),(R Z4294 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1497 u125 125),(R Z5362 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2334 109),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3121⟩,⟨⟨(R u7 Z710 7),Z4575,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1706 u98 98),Z5586,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2504,(R (R Z6809 u4 4) u68 68),Z2504,Z2504⟩,Z3390⟩,⟨⟨Z884,(R Z4942 u90 90),Z884,Z884⟩,⟨Z1920,Z5712,Z1920,Z1920⟩,⟨Z2666,Z6976,Z2666,Z2666⟩,Z3689⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4067,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R (R Z5129 u84 84) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2151,(R (R Z5861 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u57 Z2943 57),Z7826,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4394,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1569,(R (R Z5384 u90 90) u107 107),Z1569,Z1569⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z6744 u4 4) u68 68),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,(R Z5623 u107 107),Z1779,Z1779⟩,⟨(R u121 Z2547 121),(R (R Z6830 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3469⟩,⟨⟨Z983,Z4981,Z983,Z983⟩,⟨Z1960,Z5737,Z1960,Z1960⟩,⟨(R (R Z2714 u84 84) u120 120),Z7153,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1051 86),(R Z4993 u107 107),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1973 u98 98),(R (R Z5747 u56 56) u120 120),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2719,(R Z7254 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z326 71),Z4079,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2161,Z5868,Z2161,Z2161⟩,⟨(R u57 Z2948 57),Z7831,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4411 u56 56) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1581,(R Z5397 u90 90),Z1581,Z1581⟩,⟨(R u126 Z2388 126),(R (R Z6751 u4 4) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z3232 u64 64)⟩,⟨⟨Z768,(R (R Z4662 u56 56) u120 120),Z768,Z768⟩,⟨Z1791,Z5638,Z1791,Z1791⟩,⟨Z2560,(R (R Z6835 u4 4) u68 68),Z2560,Z2560⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1115 86),Z5017,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u71 Z2016 71),Z5772,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2761,(R Z7491 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),Z4114,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1379 91),(R (R Z5164 u84 84) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2242,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2242,Z2242⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u109 Z641 109),Z4487,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5518 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2430 109),(R (R Z6779 u4 4) u68 68),(R u109 Z2430 109),(R u109 Z2430 109)⟩,(R u126 Z3302 126)⟩,⟨⟨Z798,(R (R Z4710 u56 56) u120 120),Z798,Z798⟩,⟨Z1829,Z5668,Z1829,Z1829⟩,⟨(R Z2611 u98 98),(R (R (R Z6857 u4 4) u68 68) u98 98),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3595⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R u7 Z1141 7),Z5042,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z5798 u107 107),Z2058,Z2058⟩,⟨(R u126 (R u86 Z2818 86) 126),(R Z7647 u28 28),(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨Z436,(R Z4259 u90 90),Z436,Z436⟩,⟨(R Z1470 u30 30),(R Z5336 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u76 Z2284 76),(R Z6565 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z686,(R (R Z4544 u56 56) u120 120),Z686,Z686⟩,⟨Z1657,(R (R Z5569 u56 56) u120 120),Z1657,Z1657⟩,⟨Z2485,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2485,Z2485⟩,Z3337⟩,⟨⟨(R u65 Z849 65),(R Z4911 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u45 45),Z5696,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2646,(R (R Z6879 u4 4) u68 68),Z2646,Z2646⟩,Z3647⟩⟩,⟨⟨⟨Z288,Z3919,Z288,Z288⟩,⟨Z1182,(R Z5104 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z5842,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2872 u120 120),(R Z7755 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z484,(R Z4306 u90 90),Z484,Z484⟩,⟨(R u126 Z1536 126),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z6728 u4 4) u68 68),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z720 7),Z4582,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5598,Z1723,Z1723⟩,⟨(R u57 Z2512 57),(R (R Z6814 u4 4) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3427⟩,⟨⟨Z921,(R Z4950 u90 90),Z921,Z921⟩,⟨Z1931,(R Z5718 u107 107),Z1931,Z1931⟩,⟨Z2675,(R Z7058 u28 28),Z2675,Z2675⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1058 86),(R Z5003 u107 107),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u7 Z1984 7),(R (R Z5751 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2732,(R Z7335 u98 98),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z330 71),(R Z4086 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5150 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2185,(R (R Z5872 u56 56) u120 120),Z2185,Z2185⟩,(R u121 Z2953 121)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4422,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u91 Z1585 91),(R Z5402 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2394 126),(R (R Z6758 u4 4) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3245⟩,⟨⟨Z778,Z4671,Z778,Z778⟩,⟨Z1803,(R (R Z5644 u56 56) u120 120),Z1803,Z1803⟩,⟨Z2576,(R (R (R Z6841 u4 4) u28 28) u68 68),Z2576,Z2576⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1121 86),(R Z5022 u107 107),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u71 Z2022 71),Z5777,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2770 u125 125),(R Z7529 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4149 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1389 91),(R Z5181 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2247,(R (R Z6006 u4 4) u68 68),Z2247,Z2247⟩,Z3018⟩,⟨⟨Z653,(R (R Z4501 u56 56) u120 120),Z653,Z653⟩,⟨Z1634,Z5535,Z1634,Z1634⟩,⟨(R u109 Z2441 109),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3317⟩,⟨⟨(R u76 Z803 76),(R (R Z4721 u56 56) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1843 u4 4),(R Z5674 u107 107),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2619,(R (R (R Z6861 u4 4) u68 68) u98 98),Z2619,Z2619⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5048 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2071,Z2071⟩,⟨Z2839,Z7676,Z2839,Z2839⟩⟩,⟨⟨Z450,(R Z4271 u90 90),Z450,Z450⟩,⟨Z1481,(R (R Z5343 u90 90) u107 107),Z1481,Z1481⟩,⟨(R u76 Z2288 76),(R (R Z6713 u4 4) u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z699,(R Z4554 u107 107),Z699,Z699⟩,⟨(R u1 Z1672 1),Z5576,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2490,(R (R Z6801 u4 4) u68 68),Z2490,Z2490⟩,Z3378⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1902 109),Z5703,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2658,(R Z6891 u28 28),Z2658,Z2658⟩,Z3656⟩⟩,⟨⟨⟨(R u86 Z292 86),(R (R Z3963 u56 56) u120 120),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R Z1206 u22 22) u56 56),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2136,(R (R Z5851 u56 56) u120 120),Z2136,Z2136⟩,⟨(R Z2876 u120 120),(R Z7764 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z515 u12 12),Z4374,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,(R Z5375 u90 90),Z1553,Z1553⟩,⟨(R u62 Z2360 62),(R (R Z6735 u4 4) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z733 71),(R Z4594 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,Z5607,Z1729,Z1729⟩,⟨(R u57 Z2522 57),(R (R Z6818 u4 4) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3446⟩,⟨⟨(R u91 Z954 91),Z4969,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1940,(R Z5723 u107 107),Z1940,Z1940⟩,⟨Z2682,(R Z7118 u28 28),Z2682,Z2682⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1103 86),Z5008,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u7 Z1993 7),(R Z5756 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2743,(R Z7358 u28 28),Z2743,Z2743⟩⟩,⟨⟨Z334,Z4097,Z334,Z334⟩,⟨(R u91 Z1368 91),(R Z5155 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2194,(R (R Z5962 u4 4) u68 68),Z2194,Z2194⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z621 u45 45),Z4445,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u91 Z1592 91),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2408,(R (R Z6762 u4 4) u68 68),Z2408,Z2408⟩,(R Z3258 u125 125)⟩,⟨⟨(R u76 Z785 76),(R (R Z4684 u56 56) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1817 u107 107),(R (R Z5651 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2584,(R (R (R Z6846 u4 4) u28 28) u68 68),Z2584,Z2584⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3854,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u86 Z1126 86),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2035,(R (R Z5783 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u62 Z2780 62),(R Z7590 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1393 91),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2254,(R (R Z6022 u4 4) u68 68),Z2254,Z2254⟩,(R u57 Z3029 57)⟩,⟨⟨Z665,Z4506,Z665,Z665⟩,⟨Z1646,Z5545,Z1646,Z1646⟩,⟨Z2459,(R (R Z6787 u4 4) u68 68),Z2459,Z2459⟩,Z3321⟩,⟨⟨(R u1 Z817 1),(R (R Z4726 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1852,(R Z5679 u107 107),Z1852,Z1852⟩,⟨Z2632,(R (R Z6867 u4 4) u68 68),Z2632,Z2632⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3879,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5055 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u120 120),(R Z5810 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2850 u56 56),(R (R Z7743 u28 28) u98 98),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4279 u90 90) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1490,(R (R Z5354 u90 90) u107 107),Z1490,Z1490⟩,⟨(R u109 Z2326 109),(R (R Z6718 u4 4) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3118⟩,⟨⟨Z703,Z4567,Z703,Z703⟩,⟨(R u65 Z1701 65),Z5583,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2501,(R (R Z6806 u4 4) u68 68),Z2501,Z2501⟩,Z3385⟩,⟨⟨Z873,(R Z4939 u90 90),Z873,Z873⟩,⟨Z1909,(R Z5708 u107 107),Z1909,Z1909⟩,⟨Z2663,Z6926,Z2663,Z2663⟩,Z3670⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4058 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1235,Z1235⟩,⟨Z2145,(R (R Z5857 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u57 Z2940 57),(R Z7814 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4385 u107 107),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1562,(R Z5380 u90 90),Z1562,Z1562⟩,⟨(R u62 Z2367 62),(R (R (R Z6740 u4 4) u68 68) u98 98),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z742 71),(R Z4600 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5618 u107 107),Z1765,Z1765⟩,⟨(R u121 Z2541 121),(R (R Z6823 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3455⟩,⟨⟨Z971,Z4975,Z971,Z971⟩,⟨Z1950,Z5734,Z1950,Z1950⟩,⟨Z2700,(R Z7134 u28 28),Z2700,Z2700⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1108 86),(R Z5012 u107 107),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u71 Z2007 71),(R Z5760 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2748,(R Z7451 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z342 7),Z4106,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1374 91),(R (R Z5160 u84 84) u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2210,(R (R Z5974 u4 4) u68 68),Z2210,Z2210⟩,Z2965⟩,⟨⟨Z631,Z4466,Z631,Z631⟩,⟨(R u91 Z1598 91),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2420,(R (R Z6772 u4 4) u68 68),Z2420,Z2420⟩,(R Z3263 u125 125)⟩,⟨⟨(R u76 Z791 76),(R (R Z4698 u56 56) u120 120),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨Z2599,(R (R Z6850 u4 4) u68 68),Z2599,Z2599⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5038,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),(R (R Z5787 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z2806 126),Z7613,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4182 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1439 76),(R Z5330 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2280,Z6134,Z2280,Z2280⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z678 u30 30),Z4527,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1653,(R Z5553 u107 107),Z1653,Z1653⟩,⟨(R Z2478 u64 64),(R (R Z6791 u4 4) u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3326⟩,⟨⟨(R u65 Z840 65),Z4732,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5691,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2640,(R (R Z6875 u4 4) u68 68),Z2640,Z2640⟩,Z3635⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3883,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1171 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2083,Z2083⟩,⟨Z2865,(R Z7751 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z473,(R (R (R Z4301 u56 56) u90 90) u120 120),Z473,Z473⟩,⟨(R Z1498 u125 125),(R Z5363 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2336 109),(R (R (R Z6723 u4 4) u68 68) u98 98),(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z713 7),(R (R Z4577 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1715,(R Z5589 u107 107),Z1715,Z1715⟩,⟨Z2505,(R (R (R Z6810 u4 4) u68 68) u98 98),Z2505,Z2505⟩,Z3412⟩,⟨⟨(R u86 Z897 86),(R Z4945 u90 90),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨Z2668,(R (R Z6993 u28 28) u98 98),Z2668,Z2668⟩,Z3691⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4071,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2154,Z5862,Z2154,Z2154⟩,⟨(R u57 Z2944 57),Z7827,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4399,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1574 u27 27),(R (R Z5385 u90 90) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z6745 u4 4) u68 68),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1782,(R Z5624 u107 107),Z1782,Z1782⟩,⟨(R u121 Z2548 121),(R (R (R Z6831 u4 4) u68 68) u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3470⟩,⟨⟨Z1023,Z4985,Z1023,Z1023⟩,⟨Z1965,(R (R Z5740 u56 56) u120 120),Z1965,Z1965⟩,⟨(R (R Z2715 u84 84) u120 120),Z7155,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1053 86),Z4995,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1974,Z5748,Z1974,Z1974⟩,⟨Z2720,Z7277,Z2720,Z2720⟩⟩,⟨⟨(R u71 Z327 71),Z4081,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R Z5146 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2162,(R (R Z5869 u56 56) u120 120),Z2162,Z2162⟩,⟨(R u121 Z2949 121),Z7832,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4414,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1582,(R Z5398 u90 90),Z1582,Z1582⟩,⟨(R u126 Z2390 126),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z3233 u64 64)⟩,⟨⟨Z772,(R (R Z4663 u56 56) u120 120),Z772,Z772⟩,⟨Z1792,(R (R Z5640 u56 56) u120 120),Z1792,Z1792⟩,⟨Z2564,(R (R Z6837 u4 4) u68 68),Z2564,Z2564⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1116 86),(R (R Z5018 u56 56) u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u71 Z2018 71),Z5773,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2766 u125 125),(R Z7512 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4118,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1384 91),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2243,(R (R Z5994 u4 4) u68 68),Z2243,Z2243⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u109 Z644 109),Z4490,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5520,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2431 109),(R (R Z6780 u4 4) u68 68),(R u109 Z2431 109),(R u109 Z2431 109)⟩,(R u126 Z3303 126)⟩,⟨⟨Z799,(R (R Z4711 u56 56) u120 120),Z799,Z799⟩,⟨Z1830,(R (R Z5669 u56 56) u120 120),Z1830,Z1830⟩,⟨(R Z2612 u98 98),(R (R (R Z6858 u4 4) u68 68) u98 98),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5044 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2061,Z2061⟩,⟨Z2825,(R Z7648 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z440,(R Z4263 u90 90),Z440,Z440⟩,⟨(R Z1471 u30 30),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2285,(R Z6622 u98 98),Z2285,Z2285⟩,Z3071⟩,⟨⟨Z687,Z4546,Z687,Z687⟩,⟨Z1658,Z5573,Z1658,Z1658⟩,⟨Z2486,(R (R (R Z6798 u4 4) u68 68) u98 98),Z2486,Z2486⟩,Z3341⟩,⟨⟨(R u65 Z851 65),(R (R Z4912 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,Z5697,Z1898,Z1898⟩,⟨Z2648,(R (R Z6881 u4 4) u68 68),Z2648,Z2648⟩,Z3649⟩⟩,⟨⟨⟨(R u86 Z289 86),Z3923,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1187,(R Z5105 u84 84),Z1187,Z1187⟩,⟨(R u121 Z2119 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2873 u120 120),(R Z7761 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4310 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 (R u86 Z1541 86) 126),(R Z5371 u90 90),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6729 u4 4) u68 68),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z722 7),Z4585,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z5604,Z1724,Z1724⟩,⟨(R u57 Z2515 57),(R (R Z6815 u4 4) u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3428⟩,⟨⟨(R Z938 u27 27),(R Z4951 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1935,(R Z5719 u107 107),Z1935,Z1935⟩,⟨Z2676,(R Z7072 u28 28),Z2676,Z2676⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1062,Z5005,Z1062,Z1062⟩,⟨(R u7 Z1986 7),Z5752,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2735,Z7337,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),(R Z4087 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5151 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2186 u98 98),(R (R Z5875 u4 4) u68 68),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4431,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u91 Z1586 91),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2401,(R (R Z6759 u4 4) u68 68),Z2401,Z2401⟩,Z3255⟩,⟨⟨(R Z779 u12 12),(R (R Z4681 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1813 u107 107),(R (R Z5647 u56 56) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2579,(R (R (R Z6843 u4 4) u28 28) u68 68),Z2579,Z2579⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1123 86),(R Z5023 u107 107),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u71 Z2023 71),Z5778,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2771 u125 125),Z7550,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4150 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1390 91),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2248,(R (R Z6010 u4 4) u68 68),Z2248,Z2248⟩,(R u57 Z3019 57)⟩,⟨⟨Z654,(R (R Z4502 u56 56) u120 120),Z654,Z654⟩,⟨Z1637,Z5538,Z1637,Z1637⟩,⟨(R u109 Z2443 109),(R (R Z6784 u4 4) u68 68),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3318⟩,⟨⟨Z804,(R (R Z4722 u56 56) u120 120),Z804,Z804⟩,⟨(R Z1844 u4 4),(R Z5676 u107 107),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2620,(R (R Z6864 u4 4) u68 68),Z2620,Z2620⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3876,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5051 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,(R Z5805 u107 107),Z2074,Z2074⟩,⟨Z2840,(R Z7695 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z457,(R Z4274 u90 90),Z457,Z457⟩,⟨Z1484,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1484,Z1484⟩,⟨(R Z2289 u107 107),(R (R Z6714 u4 4) u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z700,(R Z4555 u107 107),Z700,Z700⟩,⟨(R u1 Z1674 1),(R (R Z5578 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2491,(R (R Z6802 u4 4) u68 68),Z2491,Z2491⟩,Z3380⟩,⟨⟨Z859,(R Z4919 u84 84),Z859,Z859⟩,⟨Z1903,(R (R Z5705 u56 56) u120 120),Z1903,Z1903⟩,⟨Z2660,Z6920,Z2660,Z2660⟩,Z3663⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3967,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u86 Z1210 86),(R Z5113 u84 84),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2140,Z5852,Z2140,Z2140⟩,⟨(R u57 Z2935 57),(R Z7767 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4379,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1555,(R Z5376 u90 90),Z1555,Z1555⟩,⟨(R u62 Z2362 62),(R (R Z6737 u4 4) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z736 71),(R Z4595 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,Z5613,Z1732,Z1732⟩,⟨Z2530,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2530,Z2530⟩,Z3451⟩,⟨⟨(R u91 Z958 91),(R Z4970 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1945,(R Z5724 u107 107),Z1945,Z1945⟩,⟨Z2686,(R Z7128 u28 28),Z2686,Z2686⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1105 86),(R (R Z5009 u56 56) u120 120),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u7 Z1995 7),(R Z5757 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2744,Z7365,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z336 7),Z4099,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1369 91),(R Z5156 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2196,(R (R Z5966 u4 4) u68 68),Z2196,Z2196⟩,(R u121 Z2962 121)⟩,⟨⟨Z626,(R (R Z4458 u56 56) u120 120),Z626,Z626⟩,⟨Z1594,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1594,Z1594⟩,⟨Z2409,(R (R Z6764 u4 4) u68 68),Z2409,Z2409⟩,(R Z3259 u125 125)⟩,⟨⟨Z787,Z4689,Z787,Z787⟩,⟨Z1818,Z5653,Z1818,Z1818⟩,⟨Z2585,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2585,Z2585⟩,Z3568⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u86 Z1127 86),(R Z5027 u107 107),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2041,Z5784,Z2041,Z2041⟩,⟨(R u62 Z2789 62),(R Z7594 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5192 u84 84),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2256,(R (R Z6026 u4 4) u68 68),Z2256,Z2256⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z675 u30 30),Z4510,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1649,Z5547,Z1649,Z1649⟩,⟨Z2463,(R (R Z6788 u4 4) u68 68),Z2463,Z2463⟩,Z3323⟩,⟨⟨(R u1 Z819 1),(R (R Z4727 u56 56) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1861,Z5687,Z1861,Z1861⟩,⟨Z2634,(R (R Z6868 u4 4) u68 68),Z2634,Z2634⟩,Z3619⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R u71 Z1165 71),Z5056,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),(R (R (R Z5811 u56 56) u107 107) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2862,(R (R Z7745 u28 28) u98 98),Z2862,Z2862⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4280 u90 90) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1495 u125 125),(R Z5356 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2330 109),(R (R Z6719 u4 4) u68 68),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3119⟩,⟨⟨Z704,Z4570,Z704,Z704⟩,⟨(R u65 Z1703 65),(R (R Z5584 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2502,(R (R Z6807 u4 4) u68 68),Z2502,Z2502⟩,Z3386⟩,⟨⟨Z878,(R Z4940 u90 90),Z878,Z878⟩,⟨(R u109 Z1911 109),Z5710,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2664,(R Z6936 u28 28),Z2664,Z2664⟩,Z3672⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4059 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5125 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2147,Z5858,Z2147,Z2147⟩,⟨(R u57 Z2941 57),Z7821,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4386 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1563,(R Z5381 u90 90),Z1563,Z1563⟩,⟨(R u62 Z2368 62),(R (R Z6741 u4 4) u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z745 71),(R Z4602 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1770,(R Z5619 u107 107),Z1770,Z1770⟩,⟨(R u121 Z2542 121),(R (R Z6824 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3456⟩,⟨⟨Z974,(R (R Z4976 u56 56) u120 120),Z974,Z974⟩,⟨Z1953,(R (R Z5735 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2706,(R Z7135 u28 28),Z2706,Z2706⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1110 86),Z5014,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u71 Z2010 71),Z5768,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2749,Z7471,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4109 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1375 91),(R (R Z5161 u84 84) u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2212,(R (R Z5978 u4 4) u68 68),Z2212,Z2212⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u109 Z632 109),Z4467,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1603,(R Z5417 u90 90),Z1603,Z1603⟩,⟨(R Z2423 u45 45),(R (R Z6773 u4 4) u68 68),(R Z2423 u45 45),(R Z2423 u45 45)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u76 Z795 76),(R (R Z4699 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1823,(R Z5663 u107 107),Z1823,Z1823⟩,⟨(R Z2607 u98 98),(R (R Z6851 u4 4) u68 68),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),Z5788,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u86 Z2807 86) 126),Z7625,(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4186 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R (R Z5331 u90 90) u107 107),Z1447,Z1447⟩,⟨(R u76 Z2281 76),Z6386,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z679,(R (R Z4541 u56 56) u120 120),Z679,Z679⟩,⟨Z1654,(R Z5555 u107 107),Z1654,Z1654⟩,⟨(R Z2480 u64 64),(R (R Z6793 u4 4) u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3327⟩,⟨⟨(R u65 Z843 65),(R Z4907 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5692,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2642,(R (R Z6876 u4 4) u68 68),Z2642,Z2642⟩,Z3642⟩⟩,⟨⟨⟨(R u86 Z285 86),Z3885,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2866,(R Z7752 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1499 u125 125),(R (R Z5364 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2339 109),(R (R Z6724 u4 4) u68 68),(R u109 Z2339 109),(R u109 Z2339 109)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z714 7),(R (R Z4578 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1717,Z5591,Z1717,Z1717⟩,⟨Z2506,(R (R Z6811 u4 4) u68 68),Z2506,Z2506⟩,Z3415⟩,⟨⟨(R u86 Z909 86),(R Z4946 u90 90),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1925,(R (R Z5714 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2669,(R Z6995 u28 28),Z2669,Z2669⟩,Z3696⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4074,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1254 57),(R Z5138 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2157,(R (R Z5863 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u57 Z2945 57),Z7828,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4402,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1578 u27 27),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z6746 u4 4) u68 68),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z758,(R Z4614 u107 107),Z758,Z758⟩,⟨Z1787,Z5632,Z1787,Z1787⟩,⟨(R u121 Z2550 121),(R (R Z6832 u4 4) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3471⟩,⟨⟨Z1038,Z4987,Z1038,Z1038⟩,⟨Z1966,Z5741,Z1966,Z1966⟩,⟨(R Z2716 u84 84),Z7163,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33570 ok33570)
