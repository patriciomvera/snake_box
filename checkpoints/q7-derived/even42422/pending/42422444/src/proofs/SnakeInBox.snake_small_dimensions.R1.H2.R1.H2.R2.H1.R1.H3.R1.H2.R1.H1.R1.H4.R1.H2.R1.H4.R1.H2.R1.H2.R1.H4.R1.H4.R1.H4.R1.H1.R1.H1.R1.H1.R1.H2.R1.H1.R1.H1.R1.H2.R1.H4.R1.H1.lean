import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s33053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85764591550475) (lf 57349) (lf 57349)) (node (lf 94569074278532) (lf 6711328808) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 1116998268758032448) (lf 50033081294923) (lf 50033081294923)) (node (lf 1648378493627121710) (lf 828753600028393480) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 13758603405) (lf 774702701744554008) (lf 13758603405) (lf 13758603405)) (node (lf 6936768500368374268044) (lf 1008900880973873196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933443) (lf 1117009263874310228) (lf 5704933443) (lf 5704933443)) (node (lf 17249018081) (lf 7674593209172499939340) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 8634085116382599184408) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 954868679756480564) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 1103512759985618956) (lf 6241869853) (lf 6241869853)) (node (lf 3408169) (lf 8781559987581718446100) (lf 3408169) (lf 3408169))) (node (node (lf 846764701413228692) (lf 864776897073512476) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 55531042021381) (lf 14227767350) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777123) (lf 134706147819630) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342673) (lf 7674593220167616217120) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 1008900880973791243) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 105559827677224) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 8634058121173113978952) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 7231979435594699227144) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1319053) (lf 9150359763266782461976) (lf 1319053) (lf 1319053)) (node (lf 1450033) (lf 8265060173910305767468) (lf 1450033) (lf 1450033)) (node (lf 6241820741) (lf 1035951066443448416) (lf 6241820741) (lf 6241820741)) (node (lf 3211529) (lf 6124994653782087483412) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 954848888546983964) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244527) (lf 1117004865827602484) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843423) (lf 101165808132128) (lf 1843423) (lf 1843423)) (node (lf 3211569) (lf 828753600967917590) (lf 3211569) (lf 3211569))) (node (node (lf 35736342732825) (lf 8486457122796149047324) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 16643981366) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 6051162634893771505672) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277151) (lf 7453250307880231714852) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 900825483422728199) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 116554944118824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 8634031101774372962380) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 7305577262904345001996) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1053925882802389016) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 8486511174787770613804) (lf 12550824099) (lf 12550824099)) (node (lf 14899789974) (lf 136355146301546) (lf 14899789974) (lf 14899789974)) (node (lf 3326223) (lf 828750302298767380) (lf 3326223) (lf 3326223))) (node (node (lf 828750302635278484) (lf 8633850931400998748188) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115691389089) (lf 1117015860944044084) (lf 106115691389089) (lf 106115691389089)) (node (lf 140752589553824) (lf 1103492970386636836) (lf 140752589553824) (lf 140752589553824)) (node (lf 3359035) (lf 7305631313796454940698) (lf 3359035) (lf 3359035))) (node (node (lf 15100813465) (lf 128653330300956) (lf 15100813465) (lf 15100813465)) (node (lf 5436416071) (lf 8265123232001670463546) (lf 5436416071) (lf 5436416071)) (node (lf 61030076604459) (lf 7674512142180183867400) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 882806693175001126) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205152082650513412) (lf 1053965465221333003) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 15435874344) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 126457528238156) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 7231817308207136849932) (lf 2105533) (lf 2105533))) (node (node (lf 29139004465157) (lf 900803495069286424) (lf 29139004465157) (lf 29139004465157)) (node (lf 16644571321) (lf 6711328820) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 1103496267042521096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 7010510426915794632724) (lf 3391773) (lf 3391773))) (node (node (lf 119859250946194) (lf 954848888547098652) (lf 119859250946194) (lf 119859250946194)) (node (lf 13624713411) (lf 981894675969933366) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 134702523875376) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 7674638252865355120666) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 105557411659816) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614661) (lf 918839883811356736) (lf 114912455614661) (lf 114912455614661)) (node (lf 1062978719843958954) (lf 8781343808202534502408) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3449251) (lf 936857586492899398) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548869) (lf 918820090991050763) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 136347495350312) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291179273090748661770) (lf 136352327729216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040935654) (lf 6494019600652427411464) (lf 16040935654) (lf 16040935654))) (node (node (lf 112711552835717) (lf 1008889885857480728) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 1116987273641377836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 1008926170010091610) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 7674611223571009454092) (lf 3195139) (lf 3195139))) (node (node (lf 10256632912558071889926) (lf 1053925882802765848) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855787295844221082) (lf 12885426228) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820749) (lf 134702523645972) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 6272586621870053474326) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 900805694092541980) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853827) (lf 123152013983798) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777063) (lf 1103509465208782916) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 1044936279357980704) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 116553870114827) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 1008916274136809512) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 123158724870216) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 8781532959386884407304) (lf 1859795) (lf 1859795))) (node (node (lf 1450121) (lf 900803493190074392) (lf 1450121) (lf 1450121)) (node (lf 35737416605737) (lf 112161729380396) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 126458870415456) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3326217) (lf 7305586274501646270484) (lf 3326217) (lf 3326217))) (node (node (lf 88520954929301) (lf 1053928081825529884) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732412989545260630046) (lf 1035944469373550644) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690051105) (lf 1103496268653133856) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326257) (lf 7231916392896497319958) (lf 3326257) (lf 3326257))) (node (node (lf 10625612834976808796184) (lf 981870487385358364) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 98531217785703672605851654) (lf 109963645616186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 8781280757807751200776) (lf 66527500738601) (lf 66527500738601)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 918844280247222279) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 1008926169741606952) (lf 129204227498147) (lf 129204227498147)) (node (lf 936861435992506508) (lf 981896875664425036) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303956185273) (lf 8559955859918876213260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 7527109335172172431384) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703204) (lf 1053936877919043628) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510256153) (lf 1103463281693196296) (lf 6510256153) (lf 6510256153)) (node (lf 3162391) (lf 8191075026037589147668) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 864776894657495068) (lf 1269787) (lf 1269787)) (node (lf 7121298999747529801888) (lf 15704342580) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181492323) (lf 1044925281758674980) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 7453223280784909303834) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 94561624227880) (lf 1335331) (lf 1335331)) (node (lf 4899528713) (lf 9150566947541339553850) (lf 4899528713) (lf 4899528713)) (node (lf 109412288167125515646877738) (lf 6272568599774962565128) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539307) (lf 999900283486847014) (lf 3539307) (lf 3539307)))) (node (node (node (lf 109961364447364) (lf 15435874315) (lf 109961364447364) (lf 109961364447364)) (node (lf 11068262641749675245580) (lf 94561624293420) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396644407632502292552) (lf 981901273710936148) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140753864851644) (lf 8781343810401557757964) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 86321931657363) (lf 918817893578801176) (lf 86321931657363) (lf 86321931657363)) (node (lf 136352328261784) (lf 864793387331960884) (lf 136352328261784) (lf 136352328261784)) (node (lf 104576584825608357357895706) (lf 1103463281961631756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178785) (lf 6494019607249497178132) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 1035913683047727132) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 1117002666804314166) (lf 14161600707) (lf 14161600707)) (node (lf 107598678058756990325784612) (lf 1103492971191943216) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293511) (lf 8191264180520473935898) (lf 3293511) (lf 3293511))) (node (node (lf 29140078338083) (lf 119852807651368) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912455614601) (lf 116561118134336) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742797) (lf 828750301493461000) (lf 7315742797) (lf 7315742797)) (node (lf 3375485) (lf 7305793463174249873470) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 3624206347) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1008908577555300392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 112163608428616) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 7305703361494888349704) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 7379472332187444281368) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 7822284272944942678060) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 1053962166686482522) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 7674638245168773726220) (lf 3293443) (lf 3293443))) (node (node (lf 10201784466) (lf 128653061865496) (lf 10201784466) (lf 10201784466)) (node (lf 12685107373) (lf 109957874253876) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034767) (lf 1103472078725873686) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309867) (lf 6125039690877872898070) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 8043699236229295472668) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 1117015860944044086) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143297191) (lf 1103503968455868496) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 8191237162221244547104) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1409392645) (lf 112155286749195) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 954875276826345512) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939107644646129676) (lf 1117002666804543560) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 991349) (lf 5903624713299868942348) (lf 991349) (lf 991349))) (node (node (lf 1712305) (lf 1008889885857579032) (lf 1712305) (lf 1712305)) (node (lf 1369129474381430824) (lf 8634031084182186917932) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 134154714382484) (lf 136354475212896) (lf 134154714382484) (lf 134154714382484)) (node (lf 3260685) (lf 6272586620770541846548) (lf 3260685) (lf 3260685))) (node (node (lf 101715631349911) (lf 774704901438930972) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356162593) (lf 119853479051316) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321745) (lf 1103475378200330276) (lf 6510321745) (lf 6510321745)) (node (lf 3473717) (lf 7305793441184017317910) (lf 3473717) (lf 3473717))) (node (node (lf 10625756967207516209176) (lf 123155772080156) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 13490512067) (lf 112162668904506) (lf 13490512067) (lf 13490512067)) (node (lf 136355080093896) (lf 6051198663690790535176) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424613) (lf 1044936279626416164) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 1008918473160097803) (lf 73735) (lf 73735)) (node (lf 128654404575394) (lf 1035951066443415592) (lf 128654404575394) (lf 128654404575394)) (node (lf 5436465227) (lf 1008918473428697164) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 7305586270103599759372) (lf 1007723) (lf 1007723))) (node (node (lf 7748434236364146507923) (lf 8486340027006813945880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 128654404042796) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120967241) (lf 1103472077786349576) (lf 8120967241) (lf 8120967241)) (node (lf 3293463) (lf 828752501322055700) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 1008892084880834588) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602264933327044768) (lf 1008908577555300406) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007363) (lf 1103490771497566246) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 7674593216869081333786) (lf 3408193) (lf 3408193))) (node (node (lf 87650737709102135901454371) (lf 981879282806915112) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 44535120437257) (lf 1053944574500438074) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900137643) (lf 7453160220494521352200) (lf 130307900137643) (lf 130307900137643)) (node (lf 3342703) (lf 828759099868315690) (lf 3342703) (lf 3342703)))) (node (node (node (lf 614411) (lf 6346382606463792283672) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 981879282806980652) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513262256791060552) (lf 1008922871475208276) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040845503) (lf 828750301761896460) (lf 16040845503) (lf 16040845503))) (node (node (lf 117108525703317) (lf 8265096191712208519192) (lf 117108525703317) (lf 117108525703317)) (node (lf 32439015923739) (lf 981886979388424244) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 1103473177566429196) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326241) (lf 7305703368091958116372) (lf 3326241) (lf 3326241))) (node (node (lf 10478164980977407000588) (lf 7527109337371195686940) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8338874188302428700867) (lf 1053954470104891446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 134702926594110) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 828752502127362080) (lf 3244363) (lf 3244363))) (node (node (lf 29139809902597) (lf 426024) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595131529) (lf 119859653066816) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 828752500516749320) (lf 7315497005) (lf 7315497005)) (node (lf 3473789) (lf 7674737355146901635140) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 123151745089547) (lf 1204357) (lf 1204357)) (node (lf 15436406946) (lf 1116994970222805032) (lf 15436406946) (lf 15436406946)) (node (lf 128657491845314) (lf 8486457146985404858440) (lf 128657491845314) (lf 128657491845314)) (node (lf 1007667) (lf 882806691161735176) (lf 1007667) (lf 1007667))) (node (node (lf 647199) (lf 774702705502683160) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 8265042159511796252716) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 126458467762266) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 7674737324360576057356) (lf 3449251) (lf 3449251))) (node (node (lf 1677910037) (lf 85765396955164) (lf 1677910037) (lf 1677910037)) (node (lf 12684992669) (lf 981896874993221684) (lf 12684992669) (lf 12684992669)) (node (lf 1576312652513787934) (lf 134702523695130) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3457325) (lf 6272631657866327261206) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 112160655638556) (lf 6375596055) (lf 6375596055)) (node (lf 918844288368394372) (lf 136347495727158) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071983720075411622) (lf 5460866824533992112136) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490139) (lf 7305658340891777351716) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 442379) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331913224) (lf 13690830888) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724082829) (lf 136352864600136) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 6493920523659648335884) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 1116976278525083672) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 8486484153190006341676) (lf 3691421747) (lf 3691421747)) (node (lf 14966907031) (lf 1117021358502264932) (lf 14966907031) (lf 14966907031)) (node (lf 3211535) (lf 7305604288900155785236) (lf 3211535) (lf 3211535))) (node (node (lf 101715094446217) (lf 7527046286976412385308) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926222913568) (lf 123152013983796) (lf 175926222913568) (lf 175926222913568)) (node (lf 140752589668560) (lf 101166076616740) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408183) (lf 6125039693076896153626) (lf 3408183) (lf 3408183))) (node (node (lf 12953329821) (lf 10469802012) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 954865382295502906) (lf 1646665) (lf 1646665)) (node (lf 16644907208) (lf 828743704423596040) (lf 16644907208) (lf 16644907208)) (node (lf 3359079) (lf 828759099599880230) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122313) (lf 14227767307) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 126450683117608) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 893021) (lf 6051225687487578062860) (lf 893021) (lf 893021))) (node (node (lf 46732801122323) (lf 9150449835259330035736) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578646) (lf 105557411676212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549291054011318296) (lf 1103486371437723656) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3244315) (lf 7674584206371291693076) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 1116978477548339228) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 1008911876090232886) (lf 5033730115) (lf 5033730115)) (node (lf 1053968771877191842) (lf 1103478677137915946) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3522881) (lf 7453250302382673575962) (lf 3522881) (lf 3522881))) (node (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 7047094345) (lf 128655343566906) (lf 7047094345) (lf 7047094345)) (node (lf 129207851638955) (lf 6125012661583527231496) (lf 129207851638955) (lf 129207851638955)) (node (lf 3252619) (lf 1044936280431722544) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9887797112474035109892) (lf 702645111464624152) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 97318390243469) (lf 1116987273641361452) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206729) (lf 9150593983432754987092) (lf 15101206729) (lf 15101206729)) (node (lf 15973728446) (lf 828752500785184780) (lf 15973728446) (lf 15973728446))) (node (node (lf 954848893111279762) (lf 9150539907251877609496) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105016045559987) (lf 12482723892) (lf 105016045559987) (lf 105016045559987)) (node (lf 120410617757850) (lf 1103490769752735756) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 7453367392674450538516) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 102265050841116) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 1008922871206674486) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 134704134553680) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 8191093047033168429088) (lf 3211601) (lf 3211601))) (node (node (lf 94569074278532) (lf 109955995058216) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044945627757707400) (lf 123158187999296) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307833036972) (lf 7674584199774221926408) (lf 130307833036972) (lf 130307833036972)) (node (lf 83566373568519) (lf 8560289157077627813956) (lf 83566373568519) (lf 83566373568519)))))) (node (node (node (node (node (lf 90117) (lf 85765396856843) (lf 90117) (lf 90117)) (node (lf 11544076420) (lf 126450682740776) (lf 11544076420) (lf 11544076420)) (node (lf 50032947060803) (lf 126456722931776) (lf 50032947060803) (lf 50032947060803)) (node (lf 1648378493358686254) (lf 7231871349203642138632) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 13758734477) (lf 83566373699608) (lf 13758734477) (lf 13758734477)) (node (lf 8707709976289488486564) (lf 94564711317548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 126458065109076) (lf 5704933395) (lf 5704933395)) (node (lf 17249018049) (lf 6494019602851450667020) (lf 17249018049) (lf 17249018049))) (node (node (lf 30238650343447) (lf 123155503644696) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911211163) (lf 981890277923356724) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 1103472078591655956) (lf 6510321749) (lf 6510321749)) (node (lf 3424553) (lf 8191291198819703324692) (lf 3424553) (lf 3424553))) (node (node (lf 846764701413228684) (lf 105563585773596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 97926090784102505085681668) (lf 1117009263874179126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 1103490773108179006) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342675) (lf 7305703374689027883040) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1597603) (lf 11543085067) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 1035933474257109032) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 119860189937736) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007267) (lf 7305793433487435923464) (lf 2007267) (lf 2007267))) (node (node (lf 1450125) (lf 83566508015640) (lf 1450125) (lf 1450125)) (node (lf 26941189365801) (lf 918828888695078956) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241820693) (lf 1053965465221365856) (lf 6241820693) (lf 6241820693)) (node (lf 3227913) (lf 6272568606372032331796) (lf 3227913) (lf 3227913))) (node (node (lf 2214797333) (lf 981870486713860124) (lf 2214797333) (lf 2214797333)) (node (lf 35738356244511) (lf 981901273039798324) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827035) (lf 134702523744288) (lf 1827035) (lf 1827035)) (node (lf 3244337) (lf 6494019608349008805910) (lf 3244337) (lf 3244337))) (node (node (lf 53328528777241) (lf 116558702215196) (lf 53328528777241) (lf 53328528777241)) (node (lf 43435608825923) (lf 105565599039546) (lf 43435608825923) (lf 43435608825923)) (node (lf 66527500755017) (lf 6272523563778688778248) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 7674611236765148987428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 954868679756480523) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 1053958868151468072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 116561923440716) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 10200989720) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 8634085127377715462188) (lf 12550824083) (lf 12550824083)) (node (lf 122059885166742) (lf 16443179131) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195157) (lf 7231844334202947633172) (lf 3195157) (lf 3195157))) (node (node (lf 828746454143238280) (lf 94568469331996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197744801) (lf 819252) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 909817292937314340) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7453205266386399789082) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454617) (lf 9150638988642703196188) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874311) (lf 981886980059775034) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609034) (lf 5682272789415183171592) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391851) (lf 891813892429758502) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605869319544422404) (lf 15033171979) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 15704342568) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 128656551526476) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 7305604284502109274124) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 8633977029991542095896) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261784) (lf 126450682740788) (lf 136352328261784) (lf 136352328261784)) (node (lf 50033349713947) (lf 1103509461182251016) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 7231871355800711905300) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 981870486713974812) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1008916274136809526) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 1103486374122078256) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211591) (lf 8781442897289941483546) (lf 3211591) (lf 3211591))) (node (node (lf 15235113123) (lf 109955995041832) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 112163071557696) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071985919098699946) (lf 6051252706886319079432) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3539321) (lf 1044943977549987910) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 954848888546885643) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 864793387331960872) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 7822338331533634011208) (lf 120410282221763) (lf 120410282221763)) (node (lf 958563) (lf 7674611221371986198536) (lf 958563) (lf 958563))) (node (node (lf 112711552966797) (lf 83569594925080) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 7822257251347178405932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 8634085152666482901082) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 8560054939110678544396) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856673923078) (lf 10201366552) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 855787295844155546) (lf 918844280247222324) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241820701) (lf 1103489670777962516) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 6493947550754970746902) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 109961632350236) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 1035951066443415606) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608413863) (lf 1103512763743715396) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178841) (lf 7674701306558673305632) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409359877) (lf 119852807651339) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 109957874253864) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 9150593976835685220424) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859763) (lf 7674737322161552801800) (lf 1859763) (lf 1859763))) (node (node (lf 1712265) (lf 918817891967991832) (lf 1712265) (lf 1712265)) (node (lf 11215908654132681343016) (lf 8043735273822407524396) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134154714497220) (lf 9150621011627589025888) (lf 134154714497220) (lf 134154714497220)) (node (lf 3178765) (lf 7674521155976508391444) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 10469310492) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575611) (lf 14227767348) (lf 12953575611) (lf 12953575611)) (node (lf 6510338129) (lf 1103503965234642976) (lf 6510338129) (lf 6510338129)) (node (lf 3375413) (lf 7674638250666331865110) (lf 3375413) (lf 3375413))) (node (node (lf 10625756950164884652056) (lf 119857237147676) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12027736542807803314182) (lf 9150485882748046737466) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731139051561) (lf 5534689829625983565832) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539297) (lf 7305703376888051138596) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 1008916274136809479) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 1053962166686400552) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062963875027697804) (lf 8486484170782192386124) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140754200461544) (lf 8781316788803793485836) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14161207443) (lf 7822257240352062128152) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703188) (lf 11543543852) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120868937) (lf 1103464381204840456) (lf 8120868937) (lf 8120868937)) (node (lf 3211543) (lf 6125057704176870785044) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 918820090991247388) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933595545776) (lf 16643981364) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913024067) (lf 1103478676869480486) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 6494001596149522546714) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 837764092583575592) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 1008908577824047162) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407546245323) (lf 6493929528659879837704) (lf 131407546245323) (lf 131407546245323)) (node (lf 3162479) (lf 1044936279760633894) (lf 3162479) (lf 3162479)))) (node (node (node (lf 106507) (lf 15704342539) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 864785690750517292) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1513254010252525640) (lf 8634058127770183745620) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17248936159) (lf 6051252709085342334988) (lf 17248936159) (lf 17248936159))) (node (node (lf 117108257235091) (lf 112160387203096) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 900822184887795764) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 666609718919331852) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211553) (lf 7674611227969055965204) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 10469425180) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 954875276826345526) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076771388835266596) (lf 1103496269726875696) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 8781587012478017601562) (lf 3342663) (lf 3342663))) (node (node (lf 55528894275619) (lf 123151745187880) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595147913) (lf 9150539929242110165056) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742765) (lf 6125057697579801018376) (lf 7315742765) (lf 7315742765)) (node (lf 3391869) (lf 7674728344649111994430) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 105557411561483) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 102261292744744) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119860459299010) (lf 8043735289215570313288) (lf 119860459299010) (lf 119860459299010)) (node (lf 974899) (lf 7674638242969750470664) (lf 974899) (lf 974899))) (node (node (lf 647179) (lf 7822194189957278826520) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 864785693166534700) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 14630551642) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 8560081960708442816524) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 9150638986443679940632) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 13422362676) (lf 12685107357) (lf 12685107357)) (node (lf 12913153249393756454942) (lf 1103478675795738646) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326251) (lf 828750302432985110) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 8265060165114212745244) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 126450683117622) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071984270166999238) (lf 1103509466014089296) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3359067) (lf 7674737335355692335136) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 116553870131211) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 981896874993221672) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114897932) (lf 126457259802696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958565) (lf 6051198665889813790732) (lf 958565) (lf 958565))) (node (node (lf 936845490254872712) (lf 83569595023384) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 12953460909) (lf 116559775957036) (lf 12953460909) (lf 12953460909)) (node (lf 14967005383) (lf 15435874404) (lf 14967005383) (lf 14967005383)) (node (lf 3293453) (lf 6493947549655459119124) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462601) (lf 6862963500321660567580) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 1053962166686400564) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332555735073) (lf 1103478676735262756) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506485) (lf 7674728322658879438870) (lf 3506485) (lf 3506485))) (node (node (lf 10805813401) (lf 9150593952646429409308) (lf 10805813401) (lf 10805813401)) (node (lf 15503794375) (lf 9150503897146556252218) (lf 15503794375) (lf 15503794375)) (node (lf 16644907238) (lf 6124985639985762959368) (lf 16644907238) (lf 16644907238)) (node (lf 3457381) (lf 8191291207615796346916) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 13690830859) (lf 188423) (lf 188423)) (node (lf 128655344107691) (lf 1053965465221333032) (lf 128655344107691) (lf 128655344107691)) (node (lf 5436465223) (lf 8486511192379956658252) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 7453160222693544607756) (lf 1007707) (lf 1007707))) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 9150638997438796218412) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510157849) (lf 1103473177297993736) (lf 6510157849) (lf 6510157849)) (node (lf 3326231) (lf 7010501419716539875348) (lf 3326231) (lf 3326231))) (node (node (lf 102814874558611) (lf 85768618278940) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602263833815416992) (lf 102261292744758) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007331) (lf 1103492970520854566) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 8781397861293667696666) (lf 3440961) (lf 3440961))) (node (node (lf 11208532131) (lf 1008900880973791272) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 12483067962) (lf 7047028805) (lf 7047028805)) (node (lf 131407411962059) (lf 7674521149379438624776) (lf 131407411962059) (lf 131407411962059)) (node (lf 3482023) (lf 8560081977201117233194) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 702645108377616408) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 1008900880973856812) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556937) (lf 8486511196778003169364) (lf 123709085556937) (lf 123709085556937)) (node (lf 17181819102) (lf 7231844329804901122060) (lf 17181819102) (lf 17181819102))) (node (node (lf 117108257235077) (lf 954846690597830680) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909034) (lf 1008908577555300404) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122060489244874) (lf 765688910721662988) (lf 122060489244874) (lf 122060489244874)) (node (lf 3359011) (lf 7674638249566820237332) (lf 3359011) (lf 3359011))) (node (node (lf 10478164982626875768844) (lf 8043618171436002656284) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1613893) (lf 13690830902) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 134703329247300) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 7305649331493499338784) (lf 3457357) (lf 3457357))) (node (node (lf 55528894308389) (lf 136347495333928) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035209) (lf 9150566950839874437184) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726093) (lf 7231862342004387381256) (lf 15906726093) (lf 15906726093)) (node (lf 3506557) (lf 8560181070686570725444) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 94561490010123) (lf 1335429) (lf 1335429)) (node (lf 15436406946) (lf 900825483422728232) (lf 15436406946) (lf 15436406946)) (node (lf 1679437) (lf 116561655005256) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 891813890416492552) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 8486276976612030644248) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 109962706092076) (lf 4228243495) (lf 4228243495)) (node (lf 5704933397) (lf 128657491050586) (lf 5704933397) (lf 5704933397)) (node (lf 3547567) (lf 5682272796012252938260) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768329) (lf 85765531172892) (lf 18143619768329) (lf 18143619768329)) (node (lf 864795044787617948) (lf 1008918473160097844) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1576312102422429726) (lf 1103509462390210586) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3506477) (lf 6493992586751244533782) (lf 3506477) (lf 3506477))) (node (node (lf 6375858207) (lf 8043735265026314502172) (lf 6375858207) (lf 6375858207)) (node (lf 954873085387358340) (lf 1053968763756265526) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 5534653800828964536328) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 7674593222366639472676) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630814725) (lf 864793387331960843) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1117004865827602472) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 8043735291414593568844) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007253) (lf 828743704692031500) (lf 2007253) (lf 2007253))) (node (node (lf 5570207763) (lf 954846689523843096) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 8634058105779951190060) (lf 3959857203) (lf 3959857203)) (node (lf 14899888326) (lf 16643981412) (lf 14899888326) (lf 14899888326)) (node (lf 3244303) (lf 7674539170375017906196) (lf 3244303) (lf 3244303))) (node (node (lf 101715631349897) (lf 7822194192156302082076) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691421881) (lf 1035951066443415604) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709957996704) (lf 1103486373316771876) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424567) (lf 6272613645666841002010) (lf 3424567) (lf 3424567))) (node (node (lf 15100813469) (lf 1116978477548732444) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453701) (lf 8634031091878768312378) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 7010429355525432049672) (lf 1925227) (lf 1925227)) (node (lf 3408231) (lf 7305703377987562766374) (lf 3408231) (lf 3408231)))) (node (node (node (lf 40134926082057) (lf 1008926169741606923) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131661) (lf 128649974808616) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1053954470105088076) (lf 6375989323) (lf 6375989323)) (node (lf 1711434936395595868) (lf 6125012663782550487052) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 29139004497941) (lf 7822320290746845429784) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 112155286749236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248956157976) (lf 1103489669972656136) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3277083) (lf 6272640663966070390804) (lf 3277083) (lf 3277083))) (node (node (lf 102265051635858) (lf 837755296490635292) (lf 102265051635858) (lf 102265051635858)) (node (lf 5570601027) (lf 12885426230) (lf 5570601027) (lf 5570601027)) (node (lf 57731139264549) (lf 1103489672254357546) (lf 57731139264549) (lf 57731139264549)) (node (lf 3547567) (lf 7674611231267590848538) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1116987273641295912) (lf 11476983971) (lf 11476983971)) (node (lf 5436416009) (lf 136351925076026) (lf 5436416009) (lf 5436416009)) (node (lf 1071986469458690250) (lf 6272586614173472079880) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3375481) (lf 7674728336952530599984) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9887797121270128132100) (lf 8486204919017992585240) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304007577741) (lf 918828887084285996) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329734856) (lf 1035944469373681748) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105593) (lf 7674584201973245181964) (lf 2105593) (lf 2105593))) (node (node (lf 954846693886673028) (lf 119856968712216) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559979) (lf 1116994970222805044) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321755) (lf 1103492968776024076) (lf 6510321755) (lf 6510321755)) (node (lf 3260711) (lf 7674728321559367811092) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186381) (lf 9150422815860589019164) (lf 103914386186381) (lf 103914386186381)) (node (lf 55530505183301) (lf 116554944118838) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 134705074077790) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 6494001599448057430048) (lf 3244369) (lf 3244369))) (node (node (lf 11544076450) (lf 112155286749224) (lf 11544076450) (lf 11544076450)) (node (lf 1044949476249747592) (lf 9150593972437638709312) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 8560027915313891016712) (lf 1957999) (lf 1957999)) (node (lf 83566373568523) (lf 8781695121958818873412) (lf 83566373568523) (lf 83566373568523)))))) (node (node (node (node (node (lf 155653) (lf 85765531074571) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 128649974431784) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 128655746220096) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 7305658325498614562824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049477) (lf 864774695634141208) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 1053936877918666796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12470404363979179180050) (lf 128657088397396) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 17248821441) (lf 828755799320117260) (lf 17248821441) (lf 17248821441))) (node (node (lf 84022336846697872777953286) (lf 9150593950447406153752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 1008911876090232884) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 1103473178103300116) (lf 6510321741) (lf 6510321741)) (node (lf 3457321) (lf 8560226080294565445652) (lf 3457321) (lf 3457321))) (node (node (lf 846763051944411276) (lf 9150449837458353291292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681079912863791333380) (lf 1008926169741606966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 1103509464806129726) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391829) (lf 855785095008075808) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106663500726404) (lf 105557411659787) (lf 106663500726404) (lf 106663500726404)) (node (lf 57727112241189) (lf 12885426216) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 1008916274405441608) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 7674728314962298044424) (lf 2007251) (lf 2007251))) (node (node (lf 1712269) (lf 837753097467363352) (lf 1712269) (lf 1712269)) (node (lf 35737416622125) (lf 8486421102795223040044) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704818709) (lf 15033204832) (lf 5704818709) (lf 5704818709)) (node (lf 3260681) (lf 6493929535256949604372) (lf 3260681) (lf 3260681))) (node (node (lf 1677893641) (lf 1008892084880736284) (lf 1677893641) (lf 1677893641)) (node (lf 35738356211759) (lf 1008922871206674484) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 1103489671583268896) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 7231889371298733047830) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293661) (lf 9150539909450900865052) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 7822320309438543102010) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500754985) (lf 6493884492663606050824) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342687) (lf 8191120070829955956772) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 1008911876090232839) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 14227767336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 9150539935839179931724) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147497) (lf 7674512144379207122956) (lf 8121147497) (lf 8121147497))) (node (node (lf 14161191059) (lf 1116976278525100056) (lf 14161191059) (lf 14161191059)) (node (lf 102266595197074) (lf 123156845821996) (lf 102266595197074) (lf 102266595197074)) (node (lf 6510256201) (lf 134705744666728) (lf 6510256201) (lf 6510256201)) (node (lf 3227925) (lf 7305631310497920057364) (lf 3227925) (lf 3227925))) (node (node (lf 828750302635278472) (lf 9150359765465805717532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115557171361) (lf 136347495727156) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040483) (lf 1103496268921569316) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 7674566195271317061658) (lf 3440955) (lf 3440955))) (node (node (lf 15101075617) (lf 136349911810076) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453641) (lf 8634058113476532584506) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 5903633718300100444168) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441003) (lf 909828290939273254) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205152083657170950) (lf 819207) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59926672416781) (lf 1117021358502264872) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 136353133035596) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 7453178237092054122508) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122309) (lf 109961363914776) (lf 46732801122309) (lf 46732801122309)) (node (lf 16644513944) (lf 442420) (lf 16644513944) (lf 16644513944)) (node (lf 104576584825608357357961290) (lf 1103512759717183496) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490077) (lf 7305658332095684329492) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236565) (lf 1008892084880850972) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1053952271081603126) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280644) (lf 1103489672657010736) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227975) (lf 7453340374375221149722) (lf 3227975) (lf 3227975))) (node (node (lf 8338730055520019054755) (lf 112155286732840) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514274869385) (lf 9150503900445091135552) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 6125039683181291503624) (lf 1941613) (lf 1941613)) (node (lf 3187075) (lf 936859785516154954) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 981870486713761803) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 918836583665713192) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243971) (lf 8043699260418551283784) (lf 129206375243971) (lf 129206375243971)) (node (lf 958547) (lf 828759097586614280) (lf 958547) (lf 958547))) (node (node (lf 918828892453707908) (lf 10200875032) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719403) (lf 8264979109117012951084) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 123159932829786) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 8781415867995595816972) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856606773254) (lf 1116976278525476888) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 846779546229620890) (lf 954873077803057204) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241755165) (lf 1103490770289606676) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 7453178242589612261398) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 9150485866255372320796) (lf 4228128799) (lf 4228128799)) (node (lf 117111747322053) (lf 1053965465221333046) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526599) (lf 1103509465343000646) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227993) (lf 7305793446681575456800) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483101701) (lf 425991) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 1035937872303685672) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 1035937872303915080) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691))) (node (node (lf 1450145) (lf 954846689523826712) (lf 1450145) (lf 1450145)) (node (lf 1369121227842879528) (lf 8265096202707324796972) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134154714497172) (lf 128657893703776) (lf 134154714497172) (lf 134154714497172)) (node (lf 3195149) (lf 6051225691885624573972) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462613) (lf 1116978477548240924) (lf 101715094462613) (lf 101715094462613)) (node (lf 12886466746) (lf 1117009263874179124) (lf 12886466746) (lf 12886466746)) (node (lf 6510338081) (lf 1103509462792863776) (lf 6510338081) (lf 6510338081)) (node (lf 3391797) (lf 8781442895090918227990) (lf 3391797) (lf 3391797))) (node (node (lf 10625756967207516225564) (lf 9150566931048665137180) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12027736546106405347334) (lf 8043699252721969889338) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500509225) (lf 5682263782215928414216) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375461) (lf 7674638258362913259556) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 1008916274136809483) (lf 13221798021) (lf 13221798021)) (node (lf 129205167022243) (lf 14630469672) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062962225558880396) (lf 119860458373196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140754200461496) (lf 6272568601973985820684) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12013756563) (lf 8264979098121896673304) (lf 12013756563) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 1116987273641754668) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5704851481) (lf 1103466580228128776) (lf 5704851481) (lf 5704851481)) (node (lf 3227927) (lf 6272631656766815633428) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 954848888547082268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933595545760) (lf 918836583665713206) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913024035) (lf 134702523793446) (lf 6913024035) (lf 6913024035)) (node (lf 3350935) (lf 828753601236353050) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 864785690750451752) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 123157785346106) (lf 5436416069) (lf 5436416069)) (node (lf 131407546245291) (lf 828744803935240200) (lf 131407546245291) (lf 131407546245291)) (node (lf 3285391) (lf 1071957877524906022) (lf 3285391) (lf 3285391)))) (node (node (node (lf 221195) (lf 16643981323) (lf 221195) (lf 221195)) (node (lf 11068532857727317475340) (lf 918828887084269612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1513262256791076940) (lf 119860995244116) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 17248936127) (lf 6125039685380314759180) (lf 17248936127) (lf 17248936127))) (node (node (lf 117108525670547) (lf 9150503878454858579992) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576115739) (lf 918836583665713204) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066955) (lf 1103472078054785036) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 8781415872393642328084) (lf 3244321) (lf 3244321))) (node (node (lf 10478164982626875818004) (lf 1116978477548355612) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14161633475) (lf 1008918473160097846) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304034852) (lf 1103509463866605616) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162443) (lf 6125057710773940551712) (lf 3162443) (lf 3162443))) (node (node (lf 29140078370853) (lf 6711312424) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035269) (lf 8265123235300205346880) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693645) (lf 6272631650169745866760) (lf 7315693645) (lf 7315693645)) (node (lf 3416479) (lf 8560172060188781084734) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 112155286634507) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1053944574500093992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128656552321218) (lf 8265096218100487585864) (lf 128656552321218) (lf 128656552321218)) (node (lf 1007715) (lf 8560081958509419560968) (lf 1007715) (lf 1007715))) (node (node (lf 647175) (lf 8043555118842196099096) (lf 647175) (lf 647175)) (node (lf 3154468903) (lf 105564659515436) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1117012562409193562) (lf 14698569923) (lf 14698569923)) (node (lf 3326211) (lf 1044936278015803404) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768341) (lf 136349643374616) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559213) (lf 1117002666804314164) (lf 12953559213) (lf 12953559213)) (node (lf 1576312652513886238) (lf 1103509462121775126) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3375405) (lf 7305631311597431685142) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 918820092602056732) (lf 6375596059) (lf 6375596059)) (node (lf 954875284611965122) (lf 128649974808630) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1071984270166999206) (lf 1103509466953613406) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440987) (lf 6494001601647080685604) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 119852807667723) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 1008918473160097832) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912724082885) (lf 128656283091016) (lf 114912724082885) (lf 114912724082885)) (node (lf 958549) (lf 6124985642184786214924) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 1053925882802372632) (lf 1204243) (lf 1204243)) (node (lf 12886352044) (lf 9150539918246993887276) (lf 12886352044) (lf 12886352044)) (node (lf 14967005335) (lf 1117019159478976612) (lf 14967005335) (lf 14967005335)) (node (lf 3326221) (lf 828747003763834900) (lf 3326221) (lf 3326221))) (node (node (lf 88520954912905) (lf 7084324429206577840156) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028256) (lf 14630469684) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510223393) (lf 792723702625468452) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 7674737329858134196246) (lf 3522869) (lf 3522869))) (node (node (lf 106113677893785) (lf 1035913683048103964) (lf 106113677893785) (lf 106113677893785)) (node (lf 15503777987) (lf 8043735281518988918842) (lf 15503777987) (lf 15503777987)) (node (lf 15638249672) (lf 6272559592575707807752) (lf 15638249672) (lf 15638249672)) (node (lf 3506533) (lf 8560226089090658467876) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 1008922871206674439) (lf 319495) (lf 319495)) (node (lf 128655344099490) (lf 15033172008) (lf 128655344099490) (lf 128655344099490)) (node (lf 6376005711) (lf 8634085144969901506636) (lf 6376005711) (lf 6376005711)) (node (lf 1007675) (lf 7674521151578461880332) (lf 1007675) (lf 1007675))) (node (node (lf 29138736029715) (lf 9150422813661565763608) (lf 29138736029715) (lf 29138736029715)) (node (lf 65425170161703) (lf 136350985551916) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120967193) (lf 1103478674856214536) (lf 8120967193) (lf 8120967193)) (node (lf 3162395) (lf 7231862348601457147924) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 1035913683047710748) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 12482723894) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1103496269055787046) (lf 15772442819) (lf 15772442819)) (node (lf 3473729) (lf 6494019610548032061466) (lf 3473729) (lf 3473729))) (node (node (lf 11476967587) (lf 94564711235624) (lf 11476967587) (lf 11476967587)) (node (lf 4899512329) (lf 1116994970223149114) (lf 4899512329) (lf 4899512329)) (node (lf 131407411962027) (lf 8781325793804024987656) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359091) (lf 1044936280029069354) (lf 3359091) (lf 3359091)))) (node (node (node (lf 42334217805837) (lf 7822122132363240767512) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059301) (lf 94564711301164) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432137) (lf 8634085149367948017748) (lf 14027432137) (lf 14027432137)) (node (lf 17181819070) (lf 7305631306099873546252) (lf 17181819070) (lf 17181819070))) (node (node (lf 117108525670533) (lf 8486457120597125791768) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957909018) (lf 102261292744756) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122060489244826) (lf 1103478675124649996) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162407) (lf 8781442893991406600212) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397525) (lf 8264979100320919928860) (lf 88521223397525) (lf 88521223397525)) (node (lf 42336097181763) (lf 1117004865827602486) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273252903) (lf 134703463465030) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 7453223284083444187168) (lf 3490125) (lf 3490125))) (node (node (lf 55528894341157) (lf 102258474139688) (lf 55528894341157) (lf 55528894341157)) (node (lf 936859236700815496) (lf 1008911876358930496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726061) (lf 7305649318299359805448) (lf 15906726061) (lf 15906726061)) (node (lf 3539325) (lf 8560199085085080240196) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 94561624227851) (lf 1597573) (lf 1597573)) (node (lf 1884327) (lf 954868679756480552) (lf 1884327) (lf 1884327)) (node (lf 44535388921925) (lf 9150539933640156676168) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 936849886690279432) (lf 811059) (lf 811059))) (node (node (lf 9961593105864873558022) (lf 8633850929201975492632) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 7449468967) (lf 9150485875051465343020) (lf 7449468967) (lf 7449468967)) (node (lf 51132995625029) (lf 9150639022727563657306) (lf 51132995625029) (lf 51132995625029)) (node (lf 3383707) (lf 5903633724897170210836) (lf 3383707) (lf 3383707))) (node (node (lf 2214797335) (lf 864776894657396764) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 1035940071326974004) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 1103472079396962336) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 828752501456273430) (lf 3522861) (lf 3522861))) (node (node (lf 1318945) (lf 8265096193911231774748) (lf 1318945) (lf 1318945)) (node (lf 954875284410613892) (lf 15435874358) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755045) (lf 5682227753418909384712) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162463) (lf 8560036937906308562980) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000343173) (lf 954865381221548043) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 981901273039798312) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 7010429357724455305228) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 1008889885857595416) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 119858310889516) (lf 3557187603) (lf 3557187603)) (node (lf 14899888278) (lf 128658296356966) (lf 14899888278) (lf 14899888278)) (node (lf 3260687) (lf 6051252713483388846100) (lf 3260687) (lf 3260687))) (node (node (lf 6789122479188201341064) (lf 8043555121041219354652) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691421857) (lf 1053965465221333044) (lf 106115691421857) (lf 106115691421857)) (node (lf 140752589668512) (lf 1103489671851704356) (lf 140752589668512) (lf 140752589668512)) (node (lf 3473719) (lf 828750302701420570) (lf 3473719) (lf 3473719))) (node (node (lf 123708011454621) (lf 126454307012636) (lf 123708011454621) (lf 123708011454621)) (node (lf 4899528773) (lf 116560715481146) (lf 4899528773) (lf 4899528773)) (node (lf 59930565173291) (lf 7231790284410349322248) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457383) (lf 8560081975002093977638) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740061028098481635332) (lf 14630469643) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416811) (lf 819240) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 13691027532) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 6272586616372495335436) (lf 2105589) (lf 2105589))) (node (node (lf 46731190542357) (lf 8043681219631762702360) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184537) (lf 116553870131252) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794139) (lf 1103490769484300296) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 6494001592850987663380) (lf 3326235) (lf 3326235))) (node (node (lf 119857237680274) (lf 900805692213346332) (lf 119857237680274) (lf 119857237680274)) (node (lf 5033746499) (lf 1116998268757737526) (lf 5033746499) (lf 5033746499)) (node (lf 59930162520101) (lf 1103490771766001706) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195205) (lf 8781415875692177211418) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 3624304680) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 109964048269376) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071986469458690218) (lf 6493947543058389352456) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3408249) (lf 936856486981271620) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9887797121271134789642) (lf 85772107743256) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 103915460010125) (lf 954857684640120876) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1053958868151599188) (lf 1728595) (lf 1728595)) (node (lf 2105569) (lf 8560027917512914272268) (lf 2105569) (lf 2105569))) (node (node (lf 954848892909928580) (lf 9150566928849641881624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 900825483422728244) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869909) (lf 909804098797781004) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 7674737328758622568468) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638221) (lf 8043645193033766928412) (lf 103914654638221) (lf 103914654638221)) (node (lf 55531042054213) (lf 1035944469373550646) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 134705745166440) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260753) (lf 828753601639006240) (lf 3260753) (lf 3260753))) (node (node (lf 94569074278532) (lf 116553870131240) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249731208) (lf 1035933474257403968) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1648378493627318318) (lf 8781388844198808289288) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 864774695634010119) (lf 8191291228506517274698) (lf 864774695634010119) (lf 864774695634010119)))))) (node (node (node (node (node (lf 286725) (lf 864776894657298443) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 442408) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 9150639008433912496192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943847) (lf 8560036922513145774088) (lf 16040943847) (lf 16040943847))) (node (node (lf 112710479093893) (lf 900803493189976088) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 11543167020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745107) (lf 136353669906516) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 7453250294686092181516) (lf 3187075) (lf 3187075))) (node (node (lf 10256524826167014998022) (lf 1035911484024848408) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295844221098) (lf 105559827677236) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321693) (lf 1103478675661520916) (lf 6510321693) (lf 6510321693)) (node (lf 3522857) (lf 8781587009179482718228) (lf 3522857) (lf 3522857))) (node (node (lf 846764701413179532) (lf 8265042150715703230492) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 112713432342723) (lf 14630469686) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777095) (lf 1103490773510832196) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424597) (lf 936849888300892192) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 112155286732811) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 1116998268757737512) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 8634085142770878251080) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007219) (lf 8191237149027105013768) (lf 2007219) (lf 2007219))) (node (node (lf 1319049) (lf 864774695634239512) (lf 1319049) (lf 1319049)) (node (lf 35737416622121) (lf 8633995055385167888428) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995510293) (lf 1117015860944076896) (lf 51132995510293) (lf 51132995510293)) (node (lf 3293449) (lf 828744804740546580) (lf 3293449) (lf 3293449))) (node (node (lf 2214797321) (lf 85768618180636) (lf 2214797321) (lf 2214797321)) (node (lf 35738356211743) (lf 116554944118836) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690051153) (lf 1103490771094913056) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309873) (lf 7674611229068567592982) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293657) (lf 8265123215508996046876) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027628456416746422278) (lf 8265042167208377647162) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500738633) (lf 7674476113383164837896) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 8560054952304818077732) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 12885426187) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 1117009263874179112) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697860) (lf 8265123241897275113548) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1693419988264583272) (lf 8191020978444014092300) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10403111059) (lf 7379535382582227583000) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 9150593961442522431532) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967253) (lf 1103458883646619656) (lf 8120967253) (lf 8120967253)) (node (lf 3277077) (lf 7674566191972782178324) (lf 3277077) (lf 3277077))) (node (node (lf 828750302635262088) (lf 837755296490618908) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115288670369) (lf 15435874356) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 1103509463061299236) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 6272631660065350516762) (lf 3473723) (lf 3473723))) (node (node (lf 1008911880453062808) (lf 94561490010152) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7047028807) (lf 119859250413626) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133265261412394) (lf 6124994647185017716744) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457387) (lf 936849888703545382) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13490135177) (lf 819211) (lf 13490135177) (lf 13490135177)) (node (lf 59926403915789) (lf 16643981352) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 8265123246295321624660) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 7674539165976971395084) (lf 1941693) (lf 1941693))) (node (node (lf 83418980732527781374738436) (lf 9150485864056349065240) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261784) (lf 136347495350324) (lf 136352328261784) (lf 136352328261784)) (node (lf 104576584825608357357961242) (lf 666609718516678668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522845) (lf 7674593213570546450452) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236557) (lf 85768618295324) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 13422362678) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 1103490772168654896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260743) (lf 8560172040397571784730) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 116553870114856) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 954868680830386240) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742821) (lf 6493974564656153624584) (lf 7315742821) (lf 7315742821)) (node (lf 3219847) (lf 1044949475108126800) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 10469212171) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 954865381221548072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314784459) (lf 8265060189303468556360) (lf 129207314784459) (lf 129207314784459)) (node (lf 1007735) (lf 7231916385199915925512) (lf 1007735) (lf 1007735))) (node (node (lf 253963) (lf 774702702281457688) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 8633913990591875072044) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 9150593986731289870426) (lf 1794259) (lf 1794259)) (node (lf 3260675) (lf 7305703363693911605260) (lf 3260675) (lf 3260675))) (node (node (lf 10268893331) (lf 126454038577176) (lf 10268893331) (lf 10268893331)) (node (lf 12953559227) (lf 1008916274136809524) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 1103509461987557396) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 7674539171474529533974) (lf 3260715) (lf 3260715))) (node (node (lf 6375612447) (lf 7822338307344378200092) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342661) (lf 15033172022) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008828350631) (lf 1103509465611436106) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277145) (lf 7674728328156437577760) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 425995) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 13422362664) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947084) (lf 13422592072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 134155586912434) (lf 5682263784414951669772) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1712289) (lf 981868287690702872) (lf 1712289) (lf 1712289)) (node (lf 1369129474381430828) (lf 954857685714108460) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098995421161226388) (lf 9150639026026098540640) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244301) (lf 6125012668180596998164) (lf 3244301) (lf 3244301))) (node (node (lf 88520954929289) (lf 774704901304713244) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581121) (lf 1008926169741606964) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 1103473179177041956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 936849887629803542) (lf 3424565) (lf 3424565))) (node (node (lf 10625756967207516225560) (lf 1008892085149630492) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12027736546106338197510) (lf 8486421110491804434490) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915977) (lf 5903624711100845686792) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 8560081973902582349860) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7231862348606289805445) (lf 954875276826345483) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102266125508770) (lf 123152013983784) (lf 102266125508770) (lf 102266125508770)) (node (lf 1062963875027648652) (lf 9150566957436944203852) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905574121656) (lf 6493929530858903093260) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14161240211) (lf 837753100285984792) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461588500) (lf 126455380754476) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120868889) (lf 1103469878763061256) (lf 8120868889) (lf 8120868889)) (node (lf 3277079) (lf 6493992585651732906004) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 981870486713958428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595480224) (lf 954865381221548086) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772475619) (lf 1103489671985922086) (lf 15772475619) (lf 15772475619)) (node (lf 3375425) (lf 7453232287984164061210) (lf 3375425) (lf 3375425))) (node (node (lf 2886000675) (lf 954857684640038952) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 9150593969139103825978) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900334283) (lf 7231799291609604079624) (lf 130307900334283) (lf 130307900334283)) (node (lf 3309935) (lf 7674728331454972461094) (lf 3309935) (lf 3309935)))) (node (node (node (lf 352267) (lf 702645107438092312) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 954857684640104492) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513262256791076936) (lf 9150566961834990714964) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17248805055) (lf 6272613637970259607564) (lf 17248805055) (lf 17248805055))) (node (node (lf 86321931657349) (lf 8043735262827291246616) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638576050203) (lf 954865381221548084) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 738667312957390860) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 7231916391796985692180) (lf 3277089) (lf 3277089))) (node (node (lf 10478164982626875817996) (lf 7379535384781250838556) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235375299) (lf 112156897542198) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103512762401538096) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 6493992592248802672672) (lf 3195211) (lf 3195211))) (node (node (lf 55528357437477) (lf 126450682724392) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455598217) (lf 981890278594658368) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 6493992579054663139336) (lf 7315693613) (lf 7315693613)) (node (lf 3441021) (lf 7674737351848366751806) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870016523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368226) (lf 12482723880) (lf 1368226) (lf 1368226)) (node (lf 128657491853515) (lf 954873078876897352) (lf 128657491853515) (lf 128657491853515)) (node (lf 1007699) (lf 8781442887394336833544) (lf 1007699) (lf 1007699))) (node (node (lf 385055) (lf 8264916047727113371672) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 7822320301741961707564) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 8634112174264247173210) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 7674728317161321299980) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 774704900767809564) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 954875276826345524) (lf 12953559197) (lf 12953559197)) (node (lf 12913153249393756454942) (lf 1103472078994309146) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440941) (lf 7674566193072293806102) (lf 3440941) (lf 3440941))) (node (node (lf 4228112407) (lf 8486421093999130017820) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 819254) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1044962122311188646) (lf 1103512766159634536) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3473755) (lf 828753601907441700) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483200005) (lf 123151745204235) (lf 2483200005) (lf 2483200005)) (node (lf 10920940888539839889416) (lf 112156897542184) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 130306155323595) (lf 9150639012831959007304) (lf 130306155323595) (lf 130306155323595)) (node (lf 958517) (lf 6272559594774731063308) (lf 958517) (lf 958517))) (node (node (lf 1543675923) (lf 10200973336) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 8265123224305089069100) (lf 1466419) (lf 1466419)) (node (lf 14161600663) (lf 15704342628) (lf 14161600663) (lf 14161600663)) (node (lf 3162383) (lf 7231817312605183361044) (lf 3162383) (lf 3162383))) (node (node (lf 101715631349909) (lf 7379472334386467536924) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187619047604256) (lf 1117012562409111604) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944728738600452128) (lf 134702523777060) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359031) (lf 6051252716781923729434) (lf 3359031) (lf 3359031))) (node (node (lf 123705863938201) (lf 1053928081826021404) (lf 123705863938201) (lf 123705863938201)) (node (lf 126457260597442) (lf 8265096210403906191418) (lf 126457260597442) (lf 126457260597442)) (node (lf 136355080093896) (lf 6493920521460625080328) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539301) (lf 828755801064947750) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 1008922871206674443) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1117015860944044072) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 123158993305676) (lf 7449747535) (lf 7449747535)) (node (lf 1007725) (lf 8781325796003048243212) (lf 1007725) (lf 1007725))) (node (node (lf 29139004465171) (lf 105563317338136) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578662) (lf 102258474139700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120770585) (lf 134702523547656) (lf 8120770585) (lf 8120770585)) (node (lf 3195163) (lf 7305649324896429572116) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 10469408796) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 1116994970222805046) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 1103509463195516966) (lf 15772442787) (lf 15772442787)) (node (lf 3506497) (lf 7231889373497756303386) (lf 3506497) (lf 3506497))) (node (node (lf 12013838499) (lf 1053936877918584872) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 126456320278586) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411765419) (lf 5903651732698609958920) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391859) (lf 8560172049193664806954) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9887652997285959254020) (lf 8264843990133075312664) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 95119232770189) (lf 11543150636) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 123159530176596) (lf 15101206733) (lf 15101206733)) (node (lf 17181687998) (lf 7674566187574735667212) (lf 17181687998) (lf 17181687998))) (node (node (lf 702645114753925252) (lf 116558433779736) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104749883086422042) (lf 1053944574500094004) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489179290) (lf 134702523580428) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211559) (lf 7305793440084505690132) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638235) (lf 837755299309240348) (lf 103914654638235) (lf 103914654638235)) (node (lf 55530505150531) (lf 981901273039798326) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 134703731900490) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178833) (lf 7674584212968361459744) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275589) (lf 105557411676200) (lf 55528894275589) (lf 55528894275589)) (node (lf 8560226109437932765320) (lf 8634085138372831739968) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906480301) (lf 7453223270889304653832) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 8191291225207982391364) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335443) (lf 954857684640038923) (lf 1335443) (lf 1335443)) (node (lf 15436406946) (lf 1008911876090232872) (lf 15436406946) (lf 15436406946)) (node (lf 59928820162635) (lf 981894676641169480) (lf 59928820162635) (lf 59928820162635)) (node (lf 679987) (lf 1044936277747367944) (lf 679987) (lf 679987))) (node (node (lf 1155209) (lf 94568200896536) (lf 1155209) (lf 1155209)) (node (lf 7449600047) (lf 8043699245025388494892) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 136354072559706) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 6051207677487115059220) (lf 3178761) (lf 3178761))) (node (node (lf 1677910025) (lf 918820090991149084) (lf 1677910025) (lf 1677910025)) (node (lf 35738356244535) (lf 13690830900) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 1103478676466827296) (lf 15101321435) (lf 15101321435)) (node (lf 3178801) (lf 7674584207470803320854) (lf 3178801) (lf 3178801))) (node (node (lf 35736342749213) (lf 954848889621086236) (lf 35736342749213) (lf 35736342749213)) (node (lf 954875284611965060) (lf 15704342582) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 57731273498697) (lf 5903588682303826657288) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244383) (lf 828755800930730020) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074084997) (lf 12482723851) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 1008922871206674472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 954875277900152908) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 7231790286609372577804) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 83569595039768) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 1008900881242652716) (lf 3959873587) (lf 3959873587)) (node (lf 14094483606) (lf 136354877866086) (lf 14094483606) (lf 14094483606)) (node (lf 3293455) (lf 6125039689778361270292) (lf 3293455) (lf 3293455))) (node (node (lf 720660063086346376) (lf 774704904525938716) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691389105) (lf 15033172020) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564843680) (lf 1103490771363348516) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522871) (lf 7231844337501482516506) (lf 3522871) (lf 3522871))) (node (node (lf 12953329817) (lf 9150620974244193681436) (lf 12953329817) (lf 12953329817)) (node (lf 40136939708425) (lf 9150539925943575281722) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564976683) (lf 7305577260705321746440) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539303) (lf 855785095410728998) (lf 3539303) (lf 3539303)))) (node (node (node (lf 9740205143286557491204) (lf 123152013983755) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 136347495727144) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1117004865827799116) (lf 6375989319) (lf 6375989319)) (node (lf 2105581) (lf 828747003226963980) (lf 2105581) (lf 2105581))) (node (node (lf 46732801155093) (lf 8265042148516679974936) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886417560) (lf 123151745204276) (lf 12886417560) (lf 12886417560)) (node (lf 51133398212635) (lf 1103492968507588616) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375389) (lf 828753600833699860) (lf 3375389) (lf 3375389))) (node (node (lf 119859250954395) (lf 918820090991263772) (lf 119859250954395) (lf 119859250954395)) (node (lf 13356277955) (lf 954873077803057206) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971941) (lf 1103509463463952426) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227973) (lf 7453277323980437848090) (lf 3227973) (lf 3227973))) (node (node (lf 15235080355) (lf 102258474123304) (lf 15235080355) (lf 15235080355)) (node (lf 7047028745) (lf 9150485886046581620800) (lf 7047028745) (lf 7047028745)) (node (lf 1071986469458493610) (lf 7674539163777948139528) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3424633) (lf 1044942878038360132) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11611119757) (lf 9150287705672744402968) (lf 11611119757) (lf 11611119757)) (node (lf 130303739076749) (lf 981879282806997036) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 14227898452) (lf 6107603027) (lf 6107603027)) (node (lf 2105537) (lf 828753600296828940) (lf 2105537) (lf 2105537))) (node (node (lf 954848893111279748) (lf 1008889886126374936) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015911276715) (lf 918839882200645684) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 1103509461450686476) (lf 6241869901) (lf 6241869901)) (node (lf 3326247) (lf 7674755343157132083220) (lf 3326247) (lf 3326247))) (node (node (lf 103914386137229) (lf 8265006121918684200988) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042086981) (lf 1053958868151468086) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118569510) (lf 127555697860712) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293521) (lf 7305658338692754096160) (lf 3293521) (lf 3293521))) (node (node (lf 11074289796) (lf 123151745204264) (lf 11074289796) (lf 11074289796)) (node (lf 1663051) (lf 12885721152) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 6494001586253917896712) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1008889885857349639))))))
set_option maxRecDepth 524288 in
private def p33053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18863ea8620890b1e0c24241d18de6074200bc695002d1a4634880168d1f1a3c00b468b8d16005a8a6c189229943de31b90f68c9718e432544ad8c7612b2258c63b096112ae31d84aa895f18ec257464f8c72193a8aac12d2161454e33e8668a2a304c40884129825242c28a7c1270355453603680b902ca05328a5c55500491a8e35187d90e460ac28a4c7310e331f4c38c510b85220cc4155435180de064c177835102991b6e11082ac86a3091488586da86930d443308348a2771aac36ac7e50da942ee0358261006601da35bc071227614d485d86b6a28f028c144514580420e728a1c0c1004945060f9900ea27f04ac25f470b83a607fa35ec3b3097d027604e86bd0f9a1e8428944e38e16091226fc4e309be405289ec6bd013944ee228809ca19b433403d46c78f9a1b1a89cc331035144de05281868edf1d8434f469780a201c434b912c8ecb1f9c3b746bb813a1adc35d87e50fb21a7c3b2805f00120e9a89ac3d108d144ce87981ae8dfb0b4c37e5131805201ea35fc09d0d7e1e8c3e78602a25f43c4386512d88a201441ae83c50751449e893809ca2571ddc235512980a20f141d651278d7643c403046c18d820272083c0510236041a814c52f20514496878877aa2471adc04e4203840608423ebc7ed0fae1882890c051044600b402e511fa1e21c8a88ec11b044e0a3c37e50d780a200bc1eb805ea17b0cc415850af8a5e11ba37ec051217a1e8c37e820f0022001c85750bd80a21a9c36890d68e971f343a550b7813a42dc0d74689802e027485e86888e231e8c388475f8fb21d7a88dc1d5050d1dae3a6876aa19b433404e5119808a445e13b81f983aa07e235cc6b9013942fe04e90bf029940a604e846f20521ada88ac05100ee017c889d0f10d5d08fe177823ea22301bc11f510f85520ce283ed07d0e051d0e3f68742a21b1b34376510b8f9a1c3a884c7810e9a1ad2883c7110f461aca882c7df0ea51a4e3498780a207191c880c65b0fba1fb43f550ff8e621c163e98704a13b027484e805ea1fb04dc1a750878c7e191c16b822906651d0684387408fbf1f843ef50fb8d7e02723c2c7ed0f0943e631b82bb05951a76199869d0e8143de15d82c8a1eb167480746c38d861f9c35050eb8c6e0aec875470b813a42f438547098fca1c2237cc7d90df143ce37690f18fb21a8a873c055044e439a877c053020d43b608d81a88d1b014c34650eb859241ec17a50e98fee1d02869c70b21a60ab2873c02b00b91ab63f386aca13f427c15650158c42196c80a87d4a14b188485287aca1cb1f9c38550d980aa4362866c6b70fca1aaa37ac26105591a5e3b58693813a1a5c36046878dea1bf434386930d3e1da486650e38d760272866d0cd00c1438604e83a90d76437e3ec8764a1bb1bf43d18768a1b71c9c15650d9839e084286bc05d000a041286ac07705561ab4869c7e70e414346868809c8d9b1f6436650d18d7a40f408250cf87d2164a346c09d0d761a34366810c855f027435f82af0e4f1a4c39350cd80120ea2364c7e50d91432e0f98a76a16b014c85a50c980a600b408d90c780ba027484ed09d0d3d43163e686daa18704cc25f50aba1561bd2860c7e50de91b5e3f386d68ec31f943b050bf8dae42f63f386b8a1771a1c85cc6e9035542de84e86e8a16b02f4859c09d0d761a343668106a16302fc08846cf8d9e1f3437d50af820a0174856c6c921571f9434f50a98dd6429e3f386c2a14b1fdc3ea50a38d261bf23e1c7ed0f85080e37e809d0d261afa0fdc1fb0036080a850c0c702c1427e04e871f213b1f9435b509b83a6085a3f4c7e90cb542661d084be8e7f18ec1c684aa8d371a6c39f507ba0f61d02326c63b0c99425e0ee81df0c5d418618b9060a12b18e42d7864aa12702042275091829605b2847c7dd0e5b1fb439646998fbe1a643a98332a11b0a8419947a78cb614dc3d387eaa11740cc012469d8d3a1d3a0fec04503f942260d38334a10f1a743a78334a10b0cd416c90838e9e1cde3fb87368f4f1fb43d35081834a0cd283fc63b090e03c4256472f8e5e0cd483ec6990ea541ee3fb872aa0f30b2c81ac65b206a1cba83bc2b904160b5a3c3c7e10f0d1e4e3c987f70dbd41d6066862ea0e702bc1a95071809207f2837c7f70f2541b6184830b20d70b0412850698dc6419e3f0872ea0cb007c0108558a0c7078c1285061837202040c1505f8c46406a82ec5f3081e111a82dc1d703aa0c3282cc30d20af0754128427583aa09d4127505586560c22829c4b909660342828c3670825413e1b38418a09b04a405f80f6a0973174632859d18c141265188c450b5230fa823c2ad0dea1f9438f504586220c32821c67f20830c54334503f8ece40f63e686cea0770edc81cc5830c5d40de32d87b1206b1f843f7503383ae07643175031a06217dc2f9856b0a8e2b42818c5f7159540be56a902d86222f6a3cec7e50f3940ae31c864ca0531f943bb502386c2408a813c3e1204b0d7c1db5023886a104a810c5f70c4a407e18c8668a03b189480dc3170cd1406627f8653080a17a427290178cb61e4c80ac7f70fd1404e2e68252a023076c127500f8c62191c2b3900d8fba1ebe3f687aea017194c27f840509d540262c8821ea00f13ec2735005819e0572801c48b091a0092800c655057e0c7c179421f83b6087a7ffc20b0469) (ReplayFast.packedGroup 6 0xf6c02f869f0daa393c7418f551e4605a405c819102993c6e7488f2b1ec23c2e05b8169032243ac36c814c9c9f1c247a58f2d0532393c77a8f2b1e163c6c1af8f63809a00927a5c76d0d921c2405b90ef012e02640c88f63213a091430281cf0ade08647a5509d8b7617048278f5e9deb073412f91109dd336dc7528ef31c723bd47748eb300a20f6c035802908ae0a640c8909c9e5319f43394f0b9c9e3a947948f0b02d246ba930c2b3062a17dc0418286a4bf0a340e682590481497623085710751496e181832ca4b30c0c1275257a0ce1d4a92ac08b030d494e5a5925193e216a45a1524f86a649360588540a49715142b352498e9a1eb2923c6830cd103fe060815a81f303fc00c80f8a48b122439f5243891212aa920c683247f0b7481547c586ce0eda1cfc7b10f890e561ca801d073d48f615c8735059148ee3c487d4a473122425652378bce47fa91ac489095d48ce0458157030948c637987c10b9148be24384aca45b103c8e5522b8e8a419c87c522984964112913c40f09e5489637287d4a4470dcc255522182ae13d290fc0f5095d47f628391fca43b1224279521b82ae486624784f4a42f0c4433451f789fa47da90ad1050669484e07884aca423038c0b8520f8e3a09b2906c7c10de5482e18e8334a413092c2ee52078fd20aec87482f6a40b148c33b520384960c1a900c2bb05ed47fe038806f23f147f6036806b23f706940b751f98a8e17228fbc47f09d547d602a876921be428c871800d042147ce038845d0f5147c60d486eb00ed0ca61778328a3df01240ff51ed8d5a1d8a8f5c23323d30d741e591e7875247963b78060a3c71b2435551e182d601da8efc54f0bb54776212803500f5476e21280350fd9476601783bf0752475e3b7805ea3ab123c27951d3818e056a8e8c5f70899473e2779004a39b04b408851cb891e147427951c9828e04428e3c0c102ea056a8e2c035085201ea8e1c15b02be033c27951c1805a01828a5c557229546fe2c6862ea37b156431750ab8a4214e21b5c36b06d218ba271c06f052e0bbc2714063879615d403190ab042146ee24384aaa373095c0fd51b783964484855820ea36b0f8c1db51b388aa1ea28d8c67d0a4219da8d7c02907a210a402f911300f146b6354878108dd46ae05f812d01ed46a62f985e0a34f420c19950b98d9242e28d2c33f0659468e14c90e2a34313740a8519f8cfe19d28cec4870e7d466e29a8468a33306ac03c86eb8d5a1baa8cbc211002a0ea28cad0a701cd441e0149106a3270aec1795191885201e28c7c69f0d920a128c6c02303fd462e29a81aaa31340cc0ff5187a1de09fe81e868e84fb09fc13e8668a30b0f6c032518380120e9a8c0c28f0ae6411c108517f8f5242e2895c7a9225545f625280e6a2f7058c07e51798f461802363c6c70d1d45de0e78709048a0bac196517585e240528b9d03100c945c6175814ca2df40cc100516da1e201828b5c3db219145a6310872aa2cf0d5c1d451658bea0a0a142c191017a43ba140c2850cce0a028b1c35f07c60e6a8b0c77708d1457e81e90eea2bb17cc33450d3851a434a8add0370ad5456600f8200a2af41bc2725131818a18ba891c2eb065e0cb288ec35f073544562fa8286a20f01dc8838240a1d71b3487750dd86820b7a86ad12f00c1434e869824086cb196c3ac833486c70d941b1862ea19b06543d450c988ae11aa85ec67b205542be33e85210ce540c634f86c921dd401e16487f785ae1fd639b872a8fdf00cc13087ee8fe71bec81e810c8fe343741d447ef80d643523f6c06b2199080e02a82028fd71794818469788b21a5a343c0570d0d1f9e0c590c886a30a5c1a8423f80de08fa3f2c455215d1f8614890bc8fb3118c28d47d380d64452083c18b020d1f460c5911c8f9f01ac89847cb8caa43aa030c05100c10176028805c80c70144031405f80a2017a032c05100c9171e32885c68b9319442e445c58ca217122e1c6510b8513a632984e889cb194c27245698c6615a22b5c6330ad50536036814c841f0154107407b80d601ea120c06f0481053e036814e82a301b40a843ab80ae0eaa1d4c057075101de0358076881301c420443a780ae0e9a1d7c057075d0eb602b83ac842b015410a421180aa0842109c05504250436029810c8213014c084410b80a6042a082c0530209101e038840680f301ac03c407d80d601f2166c63705990b2e31b82ca859f18dc16744a98c6a12a2164c6370591091603782448c8f18c432342f38caa0bca275c65309d5139e32984e68f8f194c80342f78caa0bda17ac65505e9090e03782428adb18cc2b645658c6615922b3c6330acd1cee3f0873a8e071f8438147b18fc21ec23c1c7ed0f051b863f686e08d171f64345478d8fb21e32362c7d90d891ea63f291228edb1f943e5475b8fca1db23acc75b0eb11d263ad87488e6b1d6c39a471d8eb61c72383c75b0e0d1b9e3ad86e68f331ea43cc47898f521e223bac7a90ee91b963d486e48f831f4c3e347bd8fa61ef23b9c7d30ee51ece3e987b28c431fdc31041d18fee07423dcc7f70f811d363fb87b8890b1d3424247cd8e9a1f423d2c74d0f491e463a687908f031d343c047a38f461f3a3d0c7cd0f411e3e3e6878e8ddf1f34377475d8fce1d7232dc7f50cb51f563f9865a8f071fac32d46f38fe2196a34ac7ef0cb5)) (q (ReplayFast.packedGroup 6 0x1727f0c3c907b63f8297bc1cf04054bd62f781f5059e4bce932856ca1b30a5486c51b7844646da978c261213d4bbe37c8210a57f088495f52ed9e3e47a2975c3b90b714ba630982caa5cf1d9c86f903d21c6002c87752e58e621c1411b52e38a8e179c2b34e158c5212fa703ce151c0d4b862a28564a5bf0a6c37e4f418e5a0b3a73ad2df1e8205a473a52df82d6059473152dd881e176a96dc5f70116113a96cc35d080d42d60c890b49baf1cb41644d9f9b3a36bc6cc81671b5936766ce8d9f02d2375a6cec16b02ca367296bc1f50bde15b28f3c015000e479a965c31325954b561e283d11ded36fe6df83bb1b794b4e34f8761074d47b68f68078a3b3448434f820d0f513eee1ab91d89f333e641168fbaa5a3499416452cfa23e0ab2966c2df2179372e6e581191b6d3c4e24384be9b9b04546e64ea79e26046c0908ea69e273b0408b8f128fe71fcc10a4e158442385292ac31924a94b2e0ab8180a5930cac187834ea58f19ec32652c5844e088c7d452c3840600541d752c18d4a1d9c1e283a70012017a95fc28f04051a1e3438210a10b06440c99084a57b0c4418452bb86ae0ef41d352b983964ade14e8210a56b0ea404d8210a56711a48b6d16d0ef51dc63af8770a563162c78c52af887a4ab61b08412a5570a4c87144ef89de0582954c32b1b354a9e84b8216a54b0c4c33452a389c20542950c053033243ea94fc49106de18ba94ec3610096009294dc4f120a14a660cb810ca52f4a1c31752958c7e14843908b810cfa4a542658b66a52b11e429c5293838a11dc29f5291815e14f2947c319251b060c945c187251303040b052878ba60dbc20a47218cfa48bc7b081290e414a1637987c10b851e5e3e08796a5074a0c942887901be267a942c0db01c623ca941c8b312a6037459352818fba1ebc2b2527f8f2605ba820c685208149f601e8068a4f7151c2b25279891e13cc3e284c28ee7103c22644338be201d43798773086549de18c85f701160a1a8a2c019228949d6023808ca4e711f480a517d8c6e45f2938c6830c9549be1d98596a4db1a54935d06705913a161308e848e43121c39041c3838649a623985409d6b3b0475a81671c75499e2b392658f661cc2931c2b901b60b2a8f4c2b90595479675e81671c6545f681a90f6a277151c2b345c7847a171a897c11d1b553a6e74d8e2d02ce3a72875c1b505c9439e014805c8b03160431750bf8f821d1a859c6f30f66159284ec45923d1406690685c49ed73dac323500d8caa1e0a7c8c68503863d8278fc7351e3d3dae34d87e29ec3148429e4f5d857641e27aac48f09f13d4e014805f1ea3444c3e74f4b8c7e0afc1658f2d8fea0b62793c63f057e0c7c8424e6782d605947334f258ca61e0a791c68320553c7e3f1864684cf18dc396878304ce0b3a78dc1e103c618ba78cc1d304313c3e1af91b49e1b15e41d64f0ba4321062784c07108b61ea2780c2331f953bd608f810a9ddb14ac28c4eeb8a5614d47c84ee98606056a751c1d5049d3a262d38c329d07168c2ce8c2e9caf40343234e538a8e15aa727c421083a38fa705d1d7074d378608f8e2c9bbb178c2f984129bb71a0416f902a9bb302bc0508e449bab114c1e291e5075905361a0814d05bd374e02480fa9ba3164410c4dc988fe406201cc03922f9370e82790511b5317cc2ee46c387aa1294361805e9b4f03341808d9b8a460582361c6c301cd1c8629084bc8d6703340b0414d8c5a04c425e84bf026e04ec0898341015e0284056832d0a4619c417582ff06020b0c1608ddd029a1acc7168e4d1b36395472b828d1bb2115c34f876d0c0216ec2e0904f1ca51ace39080310d663c9c6e98f0f051a096c0b487d300ee0f543558f330e120d7c77a8025009a3c7a359c0310d66372478483db02d246bc3e98f2504c20d7c7b18f188d6700c4146825b1b4e090c386871121e21acc70b807702d2370a6d3c25b0b76413c6d38dd50b8237426d3c0311c2e1a8435687cf00ee10840b48f0c8e433a8c7558dab07b60a3412d802900be1a7c3849111039e085c750414d829a369c03587211dd63aec783828d04b6064405e90ef1bbe1b2c22e90e51b523bfa390c06b1bb63ac47768191017a0a4c3904ddb80d60a3412d8ddb1b5a0f6c014805f0d3e1a9c35487090e4e1e0474182171d5d376e0c880bd21de377c365845708a243947808da9848616ec8274da79c6e392c7178e4500de0a340c880bd0e43115c6ef414d816e05343908e8d1d123974149845700da06446ef4721816e01bc1468721032243bc6ef903d0d4a37646d384571b51376601590e71c2e085c7404721851a36747338e690056385c22b869f0eda18042dd85c1209e39920a6ce4f029a3c2c6ed8de1051a096c22b8e0b0e2643943e687210c060ab42b7820b04323762705d111039e085c6ec4ddf80a642ca0a6c031016e382c0a68dde9c9f393c774414d82d2064412d814d227601da774cf0b1ed63d6c774829304b6073c873912f22213ba610b8f509c9f00c405b8e170d3e1a9c35487090d921c9c3c090ef012e064474182171c9d3a0e1138e831eba096c0e791109d0745ac156841b0842096c8288f589c9f3d4c8b5841b084241447a74e1787b6017a709c04d03fd37767748e4f1bba36947098dcb1c2e38240368169017206440298457053242fa727c02b1e36) (q (ReplayFast.packedGroup 6 0x1424281850b13254ef60d283648f6b1ed43db87350f124edc16653bb85420a0a9dcc4c712c90cde3738759034a0c44822830702920c748fd833700e60a8414353b78c3e12a29dac5e90bce31429d9c63d0b4a4bb29d8c1e705914ebe0f9924aa75b167432353ab8e661cd43c4865b0c2e12a29d4c5ed1ec14e9e7fb84a8a74b0d9c20a53a38ca2151c2f393a1a06e159a942c6510a8e179c9424a59a1f20b2c15c8b528b4716b42d18a58a73f400c25584ad06c203b4012539da73a309426b88fea73b134426a88e0a28712ac256836122854e6e0108418a43f0e4c90f5399862a491a9cbc6310c662d128e3d1c70a794e5633d8676a727007c12a5391829248029c7c021003a03ea9c6c0d305954e2e15c82cca7131244012538785420ce28fcc5e723f14e161b9859b24f54e0e0d980faa70319fc339534d8caa3d7631b8f5ca46312a4306c7890f69182e918860b0c1a17243cb84eaa4631fa4918906f26994dfe80b91f6a6fb09540118418a6f7043c0125379898e132c6145169857245a48f45377818e05729bac32b26ad4ba63c186950fba419c9748646a6e74a7c20c53718c3648c29b7c1a502e548ee91d84a88f4f06943d3536d8e560b229b5c11109854d8e0719362a6d300941619367892618ba9b2c49301a14d8e0d29361a3d2495c19c51418a8e16a48a0510586724414323535f8bce2fd29aec01d03fd4d6e1d9933aa6b30acc14553578cfe19da923c639248d4d56900907b21ed4cce39a82caa60727140718c86a603419c8f452ab8b463282918c6512461263626284c713194a8e26284c718614a060ff828a9dd718cc7755233834a05b2903c1db04a947fe12a801f02b547ae06080fca3c3069460451818bce26e2695c52b0a6a34aa831c5e718fd3bae32885e71dd53fde30f82ca9e0719549034eeb8a8e48c2764cf030a5614d477584a51d913c0e7818ff70a5a3e3a57bc6550ca22bda82ac4c5098e2c52781c4a51e0614b47634fa59686179c5a444338a1a10ca7d0c45923d5018e115806289c7064c2714f618b3a4a027a3c06b25553bb622a8eec86530a5c1944f0d845246023aec5f50eb93a2605c93008d2700cc3494e53832a4a8a6a1c1b70a7933f62308f0c99e7167474448618cfa3d8242fc03123c1216e1899232847f0a5c11f47d983361f623e9c0290fa520fe0269332880f114420347c980624c0a38ec5e71ca51c5618790548ba315e4434442f8cf6192a136c5d520c507f633d867482df1434428408d905e18dc2f2807100d601bc42f85f51046219c0fa826d0e3a10bc0468cfd0cb50236217885f10ce20bc3e4806b00e2179403785f5104607d4136871521d221ac41f906f0b76106c03681fd1eb23e840b780450a1e0234274815710b907f6217885f10ce20bc03580710bca01bc2fa882303ea09b438a90e910d620fc38e8637049a07f46a1865a885f217c433882f00d6179403785f5104607d4136871d0c6e17442178cf30cb510be42f85d110ce20bc03580710bca01bc2fa882303ea09b438a90e910d620fc83785bb0cce01b40b7850f09d221742788f4720b607f20b7c07100d617943e4806f104609b438d8775085e119438a90e910d620fc372871d083618dc430885b02de47fc42e86530cb505be036806b00de203c046816f008a14bc7d25353882e10542448361095d4d4632f8672a69f15e4343534d8c3613aa906c15709ed47fe333815709ea18b4186486b80da01bc90048618cbe14e242fc86b105e18dc32885e510ce48348ff485b8f921794038806b00de21842fa882110be07d413687170e2a1c6c833906f0eea10c41b9837f10ae216c25780d3059d216e036807108fa1224275885aa69706f429f520f82ae4cc23e4c8670bca01ac037934b10a617cc435882323fe07d490787c8a69717dc4295349865619d29a3c5a103de17bc9255345803e00640ff46bb8d76000c0078e0aa6870dac1db5341801e0e9a6eecddd0bb94cfe1ab83aaa67b096488551e78bae1822343d1e70d0d4cee247852309754ce62919218a66f19f433b5335809203f2631d335196e17b463153358bd2179c62e5059921623ac1bf88f69d0702c4056853a96230c34137905893132c4460b80e3131130b66188e83185913be06784ee8d9f0f6c29a846e82171b3c085533384de07e2998c48909e942462809090a65f18bc1b1932d8aa60092203c359083a101a995c587076d4ca60ed82509f570c0c063832d02c2123c95484ba9f333e641138faaa64f162410e5325818e0442991c5f30aaa10342ed4917922e4c8c49781f3127d4c8e0f681ef12a5245e48b892703ea24623aec24b05050e0e1e68429006a114c1ab92bb0ec6437c3ae877b07061324234532186ae114c8e286af263f437c1d3531d8bda1592940c63d0a8a4a04323531b8572405298cc5450b3a191c3ee87af0fae195c2b252b78af24ada983c16b260d46660189198a57f072c95f531781a648ba98ac4f102b909d617d8274a627062c6ef53118cfa1502855c67d21554c3e0c5930d816e43ba985c19921dd4c2691c8396a60f098403b5305832e4b7a0bec17d0cd13eae1118faaa60705ac03c5301806205a4073519982d646623e8c2d30fa11a4e130807a88db1a4c23652ff847a400297ec735059d423e323908f05954bee113828f25f31ea46ef869f000a) (ReplayFast.packedGroup 6 0x49ac46e889109922a5a935c50309f6304a46ec1f50c6e237432987d50d2a1e64610c7c70c3e49aa46ec8dd16c2308460982b90ca2525a91ed241297d41ae31c84872376487c217838b287e16d2441c1ef11052cce19581fd0cf6192c2d78608887f529c33d8639254a17949c1906b087e2ccc31b94bb247a2b2c5cb8c9309f6196c39a93cb03da297291ed23d03ea4e160f989d8a47b52eca58850309f631b464d8b87247a4e12a58c6370cb61a5439a87b127962e7c5b393850e3a0df45c04b338bca2ccc59a8b4916862c4c27d86330d2a1ec49c284c5165510fe33d8639254a0c4c0ab94b30c5a13e421f81b3030541ae9c194a70cf618e495285e52982531483594c9296230bc269890aa9932a6ca63c4d3113d52c6a5d81f5296213ec64d8b87295244eaa58c1f50c6e1a5483393cb1186134c5b3513ba796499489d506b8cf618e4952831302ae52cc31682b720d613e4185843f063a060c0c2819d01a652c419a54c5a98218dc33d8639254a17945ff8c05152a2d6c32881f505720b2439887350f66196c38e850306e646ec5f454c383ea4b46968913aa9834e0ca5fcb1309a622da648c6530ca23242a5ec0a7030d52ee3298651193552e684494b1a4ae0b2a9c1d4a727064b3415a842f0b5e055c33d8639254a18240fe830126e652c423a844507e206cc059457b841615eaa58c47529614e0e33d94a706264b34217902b243652d4a5b93830c5a0b0416184bf07ce0ec41f1904f0892021c01253838626507c00d801f270552de0968131030152d61c69436a9670c4ca0f830d0036007c78d8489270552c60408448a95f41fc45954ad885e0b242cd9266a9570dcc8dd48b5a0fe22d29c2d437270a10baa54c59b085d529e31c867b062617e433453a38c664e8aa52c04301f54fa632893e8a947134c60e54a18bf6143ca1d549f892218ba1b8c49107620dc2a4ed06f09cd526e0238184a93313ec6365493a92631daa4bc0df20f152562828503162d524e2848c56a92319443c1548f8a0a310aa46c4c71655522e1d983faa9130ae483c54678766164a9f3c4e726e3143c33b4c3ba7ce30ea272d46709c910c6202842d086214ac12f937109c9521e23f87c6872f006c011839698cf194c3288c8a9877319c28284fb1875319e61e84ff18cd302e60585051829486e291921aa9035204a395485898e132c26788dea90732142f58ab298d7194c3288c6aa90313242668c2aa8ff2e442628b68a8fb13f4646547b857218fc16b54798a0613f46475477991e11fc63c5055a0aa2c545a084c516594156a3b905509a22c32a3bcb0f09962c92a3acb7909962d8aa39c90511ce131447c5471a8c20c1aa37c4fb18dd51b626888a89667194c3288b32a8d70c4ca2d5469a8c20c22a33c50f26e95196243862ea8c7054ca0f546185820b0c01250798c6e41e2a2fc32b0699517627d8c9ea8b706040508184993b194c3288c9ca8b310642265457814a1132836c32b20d9515632f8674a8a70c1c136862ea0171fa4837900a98b70d8420a4aa39546316a7fbcff709cd238e26a84d120fe238aa28cc9b0bd62af2a27c1b9069d4fc607893f0a71b11f430f938ca89b07b4164538da71a12baa25cb8509fe2db2a23c637288d51260f693caa88f1e0ca22c7510671510e0d29441a86605ca677c07519dd50fe01282c1265d50f613082cea87719ec3394ad1996e17bc5685439a01e1f7430e8dd6984f184c9684901895a1cfc0788c2709ae2402a1bc0f1096150d6911856aa86718dc37186e720ce196c30c82caa467141c91954318bde50b2a17c1f503e6274a627cc4f09fe13ec62c4c4f991e1414627542d83ea4f0aa15c5530c5d50a60fa942783e6276a4d6c9ad191e14044d949ad89f6141c4d654258fbe4eb2a11c393089d50860bc84aea83f0944186541da83a25442808b2ea83b13ec283894ea83707d44e8497d92fa13ec4bf5105834a4412a0cc62b060d503683387b1059a50342b55417a80647a2a0ac04b0731504e06991e8a81f0dcc069940ea82307b4527540fa7b21c7249fc5e70bd624faa06c37301a612baa05d267059d5016a0285050a0e2652a04c0d32471501e2868924a80b314428689aea807034c2565401a8022c6c2868950a8031414283894aa7ff12249fec04d009212ba9e1c63727854fee2f485e7187d4fe655584fb15594fde0fa93dea7c718dc5bd93e314f9266e4cd84fb0a0226724cdcc670a0e266a34cc6990c8d395e2f38e5724f54f4e15093d2a7eb07d40f989cca7db142c9f653f3a06e49ea3b4c7a30ed14fc60da8186a7df13f42818c8aa7db13f428189a6a02f18d480b53eb809a0e6a9f4c5eb0fa94f9e27e85090a06311a9f2c01f04a14f8e0fa93a2a7c3188c2c9526d8c6e49b29efc1ed148143d62a2863d21e94f7615c86410c414f6e2f385eb14e92b8e31e8ae29677131c59d508d863a42329ecd265059d4f5e5c893cd158d48f691e87b6a70702040c1938303094f560398172a7a7067419c53d1876612ea9e7c6410c66167488153ad8c7a4eb29e6c1f527970ae416453c9894a1c7297ed2fd0cb54f1e0fa82ce9547179c55153c58c4a19a29e1d23d0cb54f0639a82cc98b7316c2f785ed154d316e56485f118b52a8e2f585e915454efe03a87d50eea10c24c7d3bf2782263c282899ca783141c2868c3ca77f)))) (q (q (ReplayFast.packedGroup 6 0x5549ef5481847a0bca8c8c035232151fe1b08024919b43bc00587a89197233426388caa6f74dec09f547d8b820902a3ac36d08252d7ea3a84d116bd51ce18e872f8e5e0b225afcb5f16c6131c5b452c58056017a46fc8df1be24b147cb545183da08d2706c1ed21ed2a7654e8ac7098a2ad246fd4511c19236e46f88db09aa305246fc4cf098e237a97dc05525f55176a409473294631e2a28c22d04423802a25ce1f1fb2089c7e5543fa006009407684aca86b05840c2542d8116112a781c6371e05509ea3f8b829c1b3ee49628e0ca8370b141b146bb80ae1aeaa06c04b01f544c60619130a8174f5c7dc822b1c194fcea498503291d4fbe31780c9097d4fa60e784e29957295c1058caaa51f01fc0c141bb837601fc94753df892e13d29ebc229046638029e4c5f520854f1e2fa9040a73f07d4a0553538b52276254bca970996133c4484a97952e135c449520fa41e10c2484c47f09fa2422996d2f3059148fe08884bea47b16745a345c984761722910c15709f117261ff85c8a41f19f423b8cb9837615022e1c5470b85167e2cf8cbe9947169c2d48a2e99170dcc7b04c37836e2182544c6810a422a22606c51f24412e3619591b0967b2b540fa8b4a95ff1a140de8540951306ec29e4909a93a1fa2480c68121292256340923e887f0dfc1be8c0c886310c46528431087e225465c84c709aa31f483f89089137131c63f489591362a24568921b112a10c4243907f120213ec64949018ca2227426a88be913b0ae4480489b9512225421884d5295d225659e8431912a32b444d921b113a2a242a385e7112a10c415b862d171a2adc83f8aff112d2e369e38b8e913b10fc44a8cb091372cfc44ac43105860b04316843f112a2a2425684ab01e203d444d88e30712518244dc913004a134c1c48c36912b226c218921b151222742f38651056e18b444a84fb120348f42564895a0fe151c2f393c91129227616182c10c5a41fc26884d5095a12ac45480f5071200923cbc5c30f2e13a244dcb8d11362a2421882b70c5a10fc56a85470bce194431981f5281a517434a489b951210c4160862d0626055c27c889b01ea4e7a44dc4af030a10f49a944319512226c218843f241e22746338c8b195e2b0c2f78487194613fc4808c54a017194427f900a95ff179c328932c913b2a2483f889d0bce1944907889b08622bfc55b889715020ae4996c4d715324674550922f09fe48f6069907895ff2a24243889d0a8e179c328920f113610c40fa8ca3278e2bfc2d3900f184f309c2b34affa89646745b14aaf8c5e22d62a8932c913b10c421f8cb0913710c459f471d871612ba218c71d155e1354218923d09f6194c544889d0bde50b483f88c08e3b179c55784d5086248f427d865328362a2431d871d245e121c83f80f509564cbc1b98f6111351c762f3863303ea1a5483387b1059e1c74455c0d32635227683f889c88632abc26a84c7115610c445a8a88915729bc83f888e8863151c2f38aaf09aa134491e84fb0ca618cc57f907f090e22a425593e9233a0dcc3ba87990d2a22ac3d884310ad52bfea468aae95fb2bfc8ce8afca47b2abc544923d20fe483ca2893d7112b135444a53d7a41e121c31d862f0a864f265c393c783ea0ae416487310f6650d291eca89241e2cd2651c63303ea48f434a4aaf9512121c65184fb0ca610fc5a58aaf0c661a54a14923d8f62419c16782c901a6187491e84aea6370dcc2584ca3887e4c6c6518c9ea6374c6c9178a88a6372a2421f931b278e483e291920ea78f4fcc59b531b887e2a2407882e903f618ec189931b283e0c340f19464a63705d40ab8f7117e6069c47e4f55809a45ba651c31302ae507c0ab8023091e13e464ed06108292e3621f8b4a95a70ffc7aa4aaf8bde179c5694a8995122abc5c68c711672486c6448b89194619443188abf0bd613f4a1f4aaf971a2a242638aaf243631a2557cb2716f618c463e8651155e17ac34a906727be4f2a5c6ca89167b10fc65d4a89a7ae327490d8a8918ce18cc59e8ac314e62adc2f3854709fa11fc540863f26352cf62f78a8927ae486c63393c7167a4fbca168b8ca78f51f42f786330d2a419c3d88b3f03ea4f249e353e3a21211a29ebca8918ed3276544843f195e179c63c921b28f2319c3198b41206a4f5a544d3e3098e4f8c281921b0c6610fc64e94a714f22b4c2f3869520ce509c54454a7887e486c64e93e30a0618cc2f7869520ce529aa13d4272795529e5a593cd174152668379486a7c7486ca598ab3293231aca5394c115ba2dfc9f194c58b5227f2a60c6330d2a419c9e68b2aa97f135447b54b3887e321aa58c59d0b522942a53c5ef0bce2ac2a4bd49d0e55518e1bf837d1821455e8ab87aca87f0ae434a9067289a293a21fc43f194a10fc656843f158a10fc90d8b3f03ea50fc9c18c76a87f07d464685e70ca213f49e18b8ea8370c4c00f9462949328d427f8a48810f021c0c3540f8a062caa9f9c1f3283545660249158a70746eca07922e95a32b442f585e7159548f61b9856aa0d7140c9fc4c218a8e1712599c1f32275237632893f2887f18e4189867b294e4a942f2843f20da4dd40a4815702a6143c9208b3320d648f446e890b099231fa46ed26b2976237461094c6a4d7140ca4c4c2183ea18dc3ea86950f3230842628c6c98d3140c27d8c6891bb) (ReplayFast.packedGroup 6 0x5616020911caaff18ec88e557d934a037c4ac548b898e133c481513798fe16746414a2b8c76267c26389ae91c355f447091370996133ca458a2b1119522eabe86391256038c9294d4393d6038c4924a2b9456166c31c8d432a8928ae6518a2aa26f238431c8a669a87034c33283b31a852386abe863911c216a489b925301be245289bc5a90b5655fc89b948aab0319940d980a3030d522e2cd86392a8a019ca455137aafa16a406986650c72494c07189c5036644daabfc63918712386abe863911c2132c65d48e1aafa166c06986650c7223845a28c3101be038c48689bb2b02350e1fd89898366061a1fdc0a5013e0fea470d57d01a6199431d84c7099e55fc6a184b92b0223846128989036e061c04f813e9a87350cac0c3b32b05350e32e863b11c230946a18988aaff30bc2cd95812afd560e31c9544ab0311e4652557f8cba0fec0538541194955f631d957d18fe18e431d85a9190d55f631d8a44aaf71974abcc479038215023cbc5e9080a13fc3cb42f7847a0bdaabbc5950b320ecc2dc54518bea153c2ee457b8c8215ea87fd0ff28a155d618291cf28a555ce2a795718c0e17729ddc31f20020ccc11d93baaadf142c83c556d8c76407aab5ccb50b310db61b684ed083155a607f84f8aacf07d46135045848e4112ab2c6070b25558e0a587caaac3008c10b555f83e6309aaaec60728754836207920ca9a7181c2ca4fbd891e51d2703c20b29a537ee7de8e071bf53ef67de822704463eba7decf9d045a3ef2a8ac2332a2906b629781acaab70144146913c8fdf0cc414887eeaab3199c0c1555783a647ba88fd523045a447aaaac63b0cd11dc61ac84090ee20e128d5c487245e12ac02591aaa2af13f423f854706fe4c742029156aa9f48bc02584aaa69f17d4125830b060e18ac06693150bc1397e9a7954f1cbd411e1309046aaa7030406284f4aaa319940c0534f82d6397a948c16b02ca396a109c29b04253f66230934e9e7f1904105945e8d3b400418f869c9d8b3b147d88fd904423f2a762cec5045e08947dc4ec59f5208a47cb4539a52214e2739c6350a161e0a730ce6102d205947394e619cc205ac79f4eb99d723902761ce711c693ade75b81671d853ae676281671d7139c675781671d7d397e73881651cbd553e0b48f3caa8b5524aa28a66aa9b297c4f981f513b5552e0f681ef16895526aa4954b14b929a65348ae103da2a0a534c1f303de29a2aa5c59d14c155262d285a91965551e01f916eaa8b32ec2d08cbeaa8716ac65d46eb82d61f2437581b0aa4700b4a91554184660192a9fc02d00bd54f611394ccaa77007c07b5539805201daa9bd13101ed54d681991eeaa670c5c0c1553189e24ab28e1c303238543ce0c5811b21e554be0ed8589043154b628980b509ba0572a95c25b051a0aaaa94cf1b049d447e88f82aaaa4f190c2dc5525852242daa91c22d00b95486352878f09b1547e1ae845907515476014805eaa3707ec6d855178032545aa8cc2bf05e93976037806d1cb9545e0108398a837008c010941aaa2b0a341585513807e07faa88c6810a8132d60ed821681f700f407d4c7b994231ec2638cb4aa1f47d41d4800f002a080a8cdc3c123351da63b485feaa1b014c02a82da84ff0b6ca83805304fd542e20784f8a873147c27a4c27a87218446135439a872191a967d2cf00c15426228846aaa0f0b5c16d819721dd541631684bcaa07540c44b84c711252b1e55a8ac709922282a81c4d5099e2ab2a80c5f3248d53fe80184aaa9fb104427954fb892612faa7cc59107f153de026947ea9eb1a0432551d58a464752343c28f0d0d53ce2fb82b4a9e312cc78d512780a2449aa77d097043553b62c58f0ea9d7117c95d54e988a64aeaa73c45906ba0e9a0f1c253049e078c2ed46c3818e4c521a1c02b0d850cf61a1833d0cd1536ea6d8750a9cb06348795371863a4dc2a71c6a500bd53862a79208a9bf0c7ca6b54dd8bae1052a6dc74329ad536607191e8a9af0aec17a54d58b761822a69c2bf05ad43ce0d490f300bd40de81b931ca71b1cb432a82bb271a1882a2fc2bf063e0b5a901c31124054fb608982e4a41317d4904530780624c1a960c45325810ca60c98328a61f045498753978cfe517a8e8c08b23a1170e2f385c29843179c610534b8d0a4d2a4cdd3ed133549ee2f3927a8ebb0c443ae47738be61dca98cc637272d476602a91d889bf194c26f50878c62421a973c6332631434602990d0a10b06248425177852a45da95bc05325cd1fc62bc87f1256d53461e894cf805e017aa66c6fb0d4a532e02e80070421382e08d92c1078a40f40838013000a382aa22c06d216950f601f908a84cf50f4132c65704ca099ca22543d8f061a543a89067287a0ce2a64c4ff0d2914fe33e853ea98f038c87c54c1a12241a683490f8a42b4854323453f8a3e14faa2fc30f28bd52ce66085e918c94d6603f9358a95f010403454a7a0221662068d461004a03a40a9849301a1523e0d9948e8daf1b5c3505427862e06f40c34c0f88fe12a2605cc0b0a0614246074b5f96be509aa51c489091a0582a4ec31f0e5d4866012815328d1034608780d09d4f14144f24c3d89aa30f2135c23d04d5373628e92189b733a9c6f48dcd1b7107c60f890f6a92709641994fd1890e487a7cfc661030d3a167e88e851f3d523e0b08182a7bf)) (q (ReplayFast.packedGroup 6 0x56618881591a8b091ca384159804a0564a344d4384960c448a3875c9a77148c33942bd857a035c1654d298a0e1e0a692c63b1aca458c6b34d198cba1502688c37f24f5238667188e11b252a761e283d1153930562ce890e953b56646c648e1878a36323e5d23d1685050e65a957681cb567447080d30c4a1f2c54e80e5028635f45bbc3eb097d291e2f68c2681cb039454e87cb0c721894acf84be81cb0394ace813b148e1f2c08988e10c72338c68a802b16ed2a76072959d11c22a7409d95ab19c600ac470959d01ca1f2c31c8a9d148e044c68a8b7780be1a7c364930d1b0a0d041704a4781ca567447083b9153a04ec5238ce307b602bc6c94a9d8c7216e46be47cb81ca56740d987ca948f18e497547cb81ca5674098812f19ae00ac4708d7d10c2044c31c80a1015e33dc6bc83db00be1a7c35086a50ec2429c3c787cb094a3054ac68d7508a60eb4515c56f0b651f2e072959d026204bc66b83db02263a2426c8d190a564ddc6bd84f1097235dca738d748dd718fc78f93ca81cb567408988e101a618e431d8d11028e291c25280e50a4a0b84197957b2b5634b46c4839508361f2c3758cfe81cb291c0728a2b098e2cfa515c63901ca2d2a4c6c9eb167207bc5394279809a46341cd41b180fe061a072ca47094a56740698d11028e044c47086650c72038c170832f01ca061c13c898d00fe18ec0fd8cd11a3a351c69e80a5008e35148b185351a7e06c437792c0931b04fcaa886650c72051c170865d131a56041a7498d83ce18e41708625131a12ec51589bf098e34a4aca8a9c945719943319358937f50bca088abe931b031c95442798cba02942a040e584f256746888a4711c2039443080e3131a28ac0f98d42931b18e429284c7145607cc49640e581a604fc15c8639028e0b8407280e3094a040408986271a4a149426284c7131a28ac6eb873916ee18443208569137e1edc9ad873526ee43dc38a897a96ef0cbc332865d16ed34960718d250c7221844d94d2581a604fc15c8639028e0b8419780e501c6040408986650cba132c31f8f6b16ef0b6418e834f1a4a0acc0fd47cb8cba18e42a09269088616e46c44279948e567468888e10c72034c0a382e1065e039407181130cca197431d87cb069e34ec7c88b5f16ee27fc5c483b904f13e4632e86650c720b84926834e9a77199431c8525098a131c5bb8a09173209e60c381f31a4a09e40fd4d2599a23474a728d3a8f97034c09f810f0c72051c17080e3094a1f2a637c61d05911f2e18e86390c7618947c8832b16be2ddcaa88149255212ecaca8d2913fe2e245a881f30f952dde9dc896c948f56740698d11027e051c47086650c7218ec3128d252a4256bc5238c6f05c227f45bd810f097607cc9fb831d26764aa41958b77296e2d3cab18960a7ef18ec4fe8b7b03e656d2637c63b15b9291e470959d01a634440a3813f1a4a56bc08086390c760b845238b2d0c7e191c3ed873718de1974332834f0c762c9c4f382b32b4a56ca637c63b0c722cb431f831d05b20afc1958aee948f56740698d11027e051c4708d252a4256bc9fb8625097618e431d8a47190207cc08782e10cca56d418e933b25520cac63794b7177e558c4d255b58cca19741a795b3856602c40fd8d450a6a34729fbc2b92b3a034c688813f0c72051c17088e1020218fc32387dd0fb61cb439b82d9063a4f2c9fb865d0cca0d3c31d82b3156556c631c85b2a7ef18ec9fb55af8202199432e86390c7631e46388b2505c22de415c863f1ed60b6418e834f0566121455655219a4a238431d95212b5e31da3dfc69b0f7d56be31c8d292b5e568c69655af9a5218e42968d952b470f9c2dc5521ab3a034c68884b9027d3496ace80d31a2204fc32e853d0a4a18e425c8d250b723444ace811311c2338c6c6802b0792548402f4d25aaf65672688d59d0226238432e86251a22129469295a31afa362409980ab1a2a15046c9930f03161b34376918b02c63054ad6c3e5097d568eace8d11094a1894ad583eb07e2430c6b955a18d9a038c376918a982b18e431d905501c626344d984cb1829349631d86251a4634b469281330082458c25f4d11ab3a238431c86251a22348c6968133097e0fac2dc4d11ab423444ad1959d11c214d4ad681331afa35e41f995aaab5b568c29a88e10c4a12fcad695ab0156364aad6c3eb07d2364aad5c6390b713446ace81132b5656a469b81331a2202dc98786cb214e027c676803102d6039aad5cd1d2b5307ec01f81ff03aa199433195a78152027c14355a18cba02ac2a0559d8c72567409195a105ca348aad0c0a72b4156960f78a6eab4718ec6388a3f03e62c92ad0d59d024a18e41728cd6ab3f0ecc2d9559dab3a18e448a559d8c76567447b544f8566513aacec4c710c2240aab3c76f29cd440688093ac890b17bcab3401786b6121400b559ba14a1592430d0ab015e2182acccd89009a55fa6c8c1cb1a570a3c1084c15982a038c4c34d299a56364469447918f221bc26c8c52d0a6a3642acbc43d073956561f083e71b1128ae31c8a2b137547b6a73842123d9564e31c8b4501c626eaac8cce307c6336a986c1972619563e2a290b2ab1b35f41f18d72ab1702b414548dd8bce237290ac63f24292a7631c863b20aa2a740fa92a399024a8c65355878996561aac4cc252546305aac3c4d118e1) (q (ReplayFast.packedGroup 6 0x84ab03c2292bcd5816a688e3eac071e043f255ff88be57fc7205601a07a041aaffc46308b6392c7218367265557f678d8254a343095420c82eb234157ee71695f9814e57de08e8e30abeb118472555f3842e38d2af8d4eb0a321e843b355ef9b3208cc71e83310522426c719802d223e095c12c8e3703b6402410f82511c8215bc2eb909d1c8557b665a806f1c6d576e14c8e4b051a38e41e595daabd732d471b55e988a20d6420452bb88a61dec86f92baabcf02a471c46ff8dfe1dac99f55e5850209644ec55e3815a38e2af0c2ef02a11fce0cb805305a61ca4871868d0df2004410a4729801600343f943cb8b2239042c48e490796366405580a7015239147188e39051a096411782ad0e5237563c0944e8797164472085891c9200b41e5823100c21a7c3538dd50e4e38e41468259055937560588e451baa114c22b8e410b22392a6eac0b11c8a00b42b795e11baa3902af0c0ad1c62014403785911c960a643f387a91c5a063cab755df8162391422984552ade3902aedc0a91b3202b471880b11c8a576c71a95df2bba0862aefc0a91b3202c472280ad1c62576c71a95e11c82577c10c55e1815a38c40548d990162382c72255df815236640588e45015a38c4aed8e350046046c0c58ce9076e0ee4a81953f1c8e14d434f879d0a315776674845308aa3904a818e46abb701bc08d818b052a088c3f392df08aa115c71e91d71c8d5766089811b224704447165111851a096488f91232221575e3b09009043e39042b78589075a0f2c72455d587be1a7c3bb9541024e38c46ec95d388aa5746295846eab9f0a8423283b9033a02ccae480671c5a4c9465a8e2f1c6a01b40c48055051e55bc814c455205157361dc8e451bb202ac1f38e311b3239240939540ab970c0c2778ce9065a54a478d93c904a957260548e3907d64df47248229045e56cc71a537d814e38c4033811d111941d618184ef19d2572472184f126fa05842ec9074ab93014c2288071227a1bbc08e8535035e0cbc92d55c780220842466c77b0eee1b3446655c587d6162c1db55c3831a0a443d455c180de0a5c87155bf851e02c471c552f851a0a3c1498e371c6a54bc72555bd84b238daaddc0a71bb236641e0822d238156e622b8e4aab6f074c719924d83b638dc0f380a7015602a471c828104b256dc1f583e51c92493411789d4ab6f076c71b82591c8a38c429a802319d20edca81858b0a76392411789d28db7096436d55b588c20eb2ad9d09b1c654bde03792f6ab5f38dcad2d25b1c5d56761138d992b3a567e0558e44ab3b15e423095991b32029c718944f0782557eaaf877aab330a7411383c51fb1559621a8c5aa83f063c13a52bf89e2413a84fc0a71c623c360c595648bff15cc14785fc84eb15cc114828f040601bc036800d1c6e38bc78682110606095c37f82530f9a16ec2ff4203851e015410190fb257e427c0e481cf0f4638cc12b8e370bfe09d492c824f0b760bfca0f55978f461dfaabdce2d2adf12e47235565897238b237ece2d1bc21bf2ab1c22d1c65557e86f83acaaa30f041e48e45290b02ac6cc546b9c7651760998fab879236623f8c7f11c62454409880c71c5e06540c98e471c7a0d04196852128d6071a3f8c189031e06347178e471c7a12d467487f1254e38d23f8c4b91f5638dc7209325026636641e481130fe2475e3388e4a8fe31fc467e800923ad1fc62308579039e01bc14e805519d21fc41d482270446437c3b58e391c661aa4871945d022604c47dd805f1c6238fc0138189031e06347178e471c7a031c25a90331b4e0d8c012545da64a38bc0c480ad1c610ebe2bc835708c20eba915d22b29ad2f1617d8319049d23c61f1932a83630c640d848db8ca22f1243bd45d11b6521426b84d111e121d643a8877098e21faa90c4870979542626784d518e13ad65fa84c717cd397e72f8eb4aa0712cc84b4e9d823e04940938e9c92ff131c58284c701c625fa563d503158d2f1632986551789393e7278efaa9cb539477f84251c895396214841d1c8545b68b693bca89f114c29a83c108dd512e0728d02a84701341ce53f7808e18ec9fb54118ef21d94204540b809603f29fbc3612b2d4ef620e9508a24b0f6c237912500bd4ee60728d08a76f188ca33533381ca3322975c63905c2335a736c439274937fe31c82e11af937ee6ef92b70027004c1d34df19be23ec47e582231c3d37c66fd822b044a37c26fdcf9704623802492cf910c5d2216a05944a90df21bc44281a703462472442ca1f03422492437c889110a06944374def819a056a6f5cdfb1bfe39b46f58dfb1bfe39b46f749e193c24fd45104dff9bf608bc11882251bfd37ae1148deaa5cb006c011839aa553038c9db9078a01717a48055285834a4242934c0e32add479616f864ea03f18cc9424f958bee407a75cc507277939d68f28eac9cd739ac79b81691d7939b6115823304623e526d2c1691cd9368e73a8eb89b43368c9348da104b23692934c25b04be37ba926ce330ac238fa704c1670355368e6d18ded04c238228c6c54f2ac9429e97282cc9f23008c01082c49667179c5994f1fa4f6395c3db861326653a2604183110bee0a2414582470162508c0124dd78cb235ee2d4955e97db141c281899e97830c64a27497592ea2f04283897292eb140427d897492fb25f4283850117d9) (ReplayFast.packedGroup 6 0x55ba11fc3291c62376416a8e4b015a38e422b8245047e38f417d8e35018e38bc03684df04050ca616a8e4b1ca6031c717818909be0ca472182d51c96091417d8e3500aa01b414e80b50042007c89e90fb218a1e8c97b86051c6e16ec8d044df875e390416a8e4b05f638d40638e2f00da032414e80210ade15cc1db8e4920a60ee478783e707d6391c71f8e451b8636621d7c2d51c96091417d8e35018e38bc036829d0af2118426f8e31031247d4961432985aa392c12282fb1c6a031c717829d08ba0ca4720857909be38c40c483ae89bf029c6ec83c11fb23662194c2d51c96117417d8e3500aa031c717806d01920a748298e47032a0ca21d7d5512a1d0b5611f8e3d05f638d402a80c71c5e01b406580c9053a008467486710c5e391c0ca82d51c86116c194c4e1227a1e8428d4245847e38f417d8e3500aa031c717806d0196032414e802119d20b4472482451c8240ec1dc83e307ce0fac71f8e451b3200bc1138e39015a38c40c4947d1b861a7c72387a90ce256e2122c23f1c7a0bec71a8055018e38bc036829d016a00841228e4b0af256742308e39015202b40588d991c6239140c48e3b227a43ec34b91a5218a1e8c72182eb02a2137430285bb0831091601080c70192032c67482fb1c6a0b4472485810e1e08fc71e80551c5e01b414e862f0ce2391c0ca913d0f42091472182d58ba63c2a122c19509c2146a11fc6fb218a0ebc0638e2f063a0bec71a80cb0192007c674823f0ade46fc2c08e411c920b447d58193053a02d401081cf05de4bdc86c815108b21bdc26e8e4321ca10642dd824485a308a41158e390152366211fc6fb218a0ebc0638e2f03260c7417d8e350196032405a8021003e1c3c11f8e431dda1b5c20c8e3709ba578211fc021075e031c717806d053a064c17d8e3500aa0324065870f21f61c4437d874b218a0c7405a801f19ce33a43ec86d71c6e073c1778329047e18bc271815105aa0b442a185eb09bd1f6602a8ce90b7618bc2ea87d89f5738dca9f86d69e1713d420c4eed80aa16ec2eb87d9a7d238da387cce90e1e391c22d8e431e1618ba387cce90972390477684591c851bee1d780c71c5e064c17d8e3500aa01b406580c9053a0084352913d0e1e391c37d84530972390237dc0210192032c1d786a5018e38bc0c9806d053a0bec71a8055227a1bec18e801f19d2391405880ab1c72366411387d91c8211647218eed0ade436471b85d70dad3bb630485d30c5d1f6667491bf2b9a0eda387cce908aa117c7228e41016246fc1db95cd1c710ebe72580c71c5e064c17d8e3500aa01b414e870f1ca644f487187a121be043c3ec8e41075e33f471f83b9295e3eaa3ecc0c71c5e064c01084b91c8e1f6477684dd09c2391472183b708ea4142387ce4b018e38bc0c9831d05f638d402a806d0196032414e80b50042007c674862f0a9e1b5c71b81cf05de1c3c12285c11c86394c89e90c502a2448626e84189ca70324063846308c2391c8298e408e1f01b414e80b50e1e439486286b902a2118422e84dd1c82413c72146d784aa4af4128458f8b1e18ba14ec29d05f7007c10b429d816a008400c8e35053a0a6c14782951c9638f471c8e372b7e391405680a91c623664b0e82eb28c20c0c17d8e2f2c3e2c4471986710c1200b41118e470a5e588406584971c5a106408d8e4322421b5c72956218ade026c674862f237e16047208e49078a42749598e4308364a1ab0fce35052a38dcb0e802100320a74725801f19d217549b4561d9c6a0a3c71c829b1c7a0a5471b801f049e0acc196553f8baa18ba785c5d31e1550463e28d9907b614ac22a953f1c920f8c71f94d128221a7c354879d0f02144c89a84dd08364142a9fd61d2a7e0194719822b1e3238d2b0ec455235950460cc81951c5a38bca08961b82264c92a08c02f0a5611548924dc380a214ac22a87a90eee44d4b08841b20a2137404e41df99d2540c72381df0a56392c0ed8e3700460edca7683b91c7e50446e1848f212d504622b84651c865394b0885c106b25042b0cc18f2051585e22b961581623912b09c22700c1583e3d2876b1c7e0804a748e4084030ee429a82011c8e11540c795e588d2106c238d60b20a10806b0783b90a6a119472483fd08de11c422b841b1c964e9482895e50b76175c2768e331c6e00fc67490331ba2080471a82570452073c869561188ca390ca72845108d15796af2960f87d6583aaf2ce49045e079c15095cf2bca38dab07c19d08ca54b615080b2a16b029c71895e70d6f047402a8071031e115429a828f0d6e1b0485a8ddf02c61e94a968e2eac171374289547d824e017a95bc29928f93c3695b83a68427084cb058e49015621260548e392a5e029c71883671c8601c41af8e3f1c8a1124a7284510a6a0f3423488490eee3c343d4560b84260d9c1af8e3f01561124a728e45079e3042109c0a71c620edc25c8e2d042638d42c8858b1c963924b06959f08ae582ab06c2932bcd582e0c580530a6a0f64b03c8cd08dd084e25c8e2d09660edc2b78ce92c16084c72485872076392c14e94450fe638bc6d38e3c8427582c0558e45014e38c4b038213051e579a109c3b70ade12e4716818b042638f497b94451c6e41d4717560b815639140538e31097238b40c583b70ade115c725932b1c92581c10996098ce238f2109c2d30216))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac72280a71c6218147168453031604741e081df001e37ea086c0a91c7254bc0558e45014e38c43028e2d0316014c22b810d1c820474466944e83bf04741e085fe821b02ac72284570bf602a471c952f014e38c43028e2d03160fac0ef8e3508e201bc038806d1c6e390c71787c50ade1fcc71e9075021911c61f586051c5a11c42c08e4688e302ac72284570c0a38b402980a91c7254bc0538e3103161b043d285fb03be38d4297846d08361a342388e428d1b02a471c80ab1c8a181471680a70d6e38c20efc0ab1c8a162c0ef821a8d0f029c29a8e308c0b38ec0038133022117fe0c58f0c8b6f114c1dd91668b1f33a4a81821a85ab3c6471986a70e4e1a7c38480070b1e38f42db8e2d22a20b540c68e308b6f1a7c384858f1c7a3c6471986a70e4e065c16ac2d50432087caee8e371bb24cf4718458f9e3238cc10c821f0392444471b4531805a51f40308e31045a578a28dc227000e43c403281130222378226fce2d032e1bf2194c3c907aa39047878e3e8427137c72485871c8215bc0558d99016238e405793271c6a089c1478e31024e0ca403286870d4e084c39382b11c8e0cc4b0444df815636640588e391c9238ec05793271c6a089c7188329024e0194353872709be0f9c1f68e411c7e1f8471e86711c8e084c0c7852d2be1137e51685b7110e0b7409f8a1b13c604044fc833105720b2c3208f2c875f3ba4717432987aa0f2471f8e4105f70d7c47842d580a2087c78c8e371c6601bc14b802d218d0a760c78f08848b0f8471f802f07ce39241dc80b108ea38e49d280610b761a7c3b685fe847f118c72580b11c72116c72183e11c7e00bc1dc80610d4a1bbc34f8099015e11d471893a5024e14b42dd85d7035e38dc197833122ee38f2109c45f1c820f9caff42038402391c7188d990236040409f852d111108060588e311b3238e41008e350ce238f41988d990236026caf7909b1c9238cc2c4911f043e56f2100c7d12c1104369c0925a8213175c12a4007847e53ec1008d99021215bc003823f1c5a0a740108ce905f638d41698e3d1c7604340c58191020638c47178341019a033c92d80ad1c6e38e40e782270422430434f82d500c9043611f8e2d000e0bec71a8e3b05a638f41008d99021a04242b78053053a008400c8ce9040638e419f832d28c2084c11582231c9238cc2c185870c5e392c0678e2f00da43ec3d186050b760ad41888b108427008400c823f1c5a001c1698e3d053a04242b7810d1c76080c71c833f065a518497b8e3724b64d92101c23f1c5a001c71d82d31c7a08046cc81090ade0a7405a822704060d04718811b22be5332101c1090406163411f8e2d000e0b4c71e80210032007c674824484070a7408681090ade08046cc822725ee38dc11f8e2d000e0b4c71e8e4b0406084c036832f2b49084e10182b1001a4bbc391420182120ecc100823f0426124c25e410d847e38b40868d992bf204346cc823f1c5a572405582131c8a11547234201847e57ea086c23f040237840864245a6d20cb2100c109003e085c71a822b044e392471c85872c2e392a086c10d013204242b7823f1c5a0a7405a806521de40f4a668e350b160912086c099047e38b405a9030821308fc71680b500420edc0868e4507d236646f08109013243bc85684de821300841db810d1c8a0fa46cc823f1c5a04240c58dd91c61043601083b7077208fc716829d08ca043472382011b32378419480990316065c0c88e311c7a38bc0568e392b9638dc1d783e31c7e5344354878108d6106c94d94e489c700bc8b6846b1c86106c94d43af9b320ee46738ceb1c92550411986a70d521c9c3c09515055a11bc23585f10a620d92194c021047e08046cc8de1076e0ee471680b521de042481e84570d4a392c19494d100ca38d471f822b11e23922100c021076e0ee411f8e2d016a029c1f295f91c6238fc0c5853521de1b4c05487810f4a38e41009610821b00841db83b9047e38b4029829d033211540848d99014e57e471888cd0fc9042601083b7077208fc716829d016a04248778ddf207a000ca714109847e3782003c0071c8a52141d78e39004204341db856f047e0a746f08109207a1a94a9e8e350b1639241ef9540875f5854003c021021a0edc2b7823f1c5a0a742718e470b02366428d81091bc20f6c71c86d1207a0ebc85186a51c6a017c00382148b03029cafb82128a3708fc14e81090da240f46f090a307b61a9436b851b1c69138e010810d076e15bc249823f1c5a0a7405a8ce903321154346806d0e5238bc71a80cd0b1d043611f83b9021a40f435285811b32138c71a83af1c72137c7228de10daf5344aa08e3f0d2f53b472444df87ce0f846f08e4921ae38fa194c01f08ae0ca21d7c01f075e137a271c5811b32043481e86a50da2428c2714581821a1b4c3c083b9014e0fa41f28e311c8a38fc29a96112c1e579a271c3b9047e0a74271822b1c920f9c1f18de12c0a3912271c4e300c1146e113961309c7001c107410d847e38b4086818b1c62029c6cc8109847e38b405a8de10211043611f8e2d016a043226fc23f1c5a0a7405a802119d202c405480ad1c8a3664718811b03160414868903d00da000c3528e2f00be033406783b907ba40ec72443afac2e0ca66e88e4a85ab0ee481d824587be392211fc0c71c5e0ebc720823f032a) (ReplayFast.packedGroup 6 0x412194c26d1c66003c6cc802d0022009c6f0805c84db009c0078d991bc2004410a8e3906520cbc3518011001e366402e82d5000609b2194c2151c72004400680271c5a003c6cc810504da06640c58e471c62376416a86a90f020ca4720959923ad0ca60138e2d031638c46ec81991c8e06447178011001e36640038ce909660ca41d684e31c7d0eb6026835f21150ca60138e2d031638c46ec800f07b6366216ac0271c5a062c7188dd9001e46146cc426d842a38e40138e2d001e4bec6cc42158022003471d833f020a08260138e2d015a38c40c5800f1b32014497c4011801a009c716800f1b3201441138e391c7602c4056833f1c8a38c408d818b020a1ea434f8011000a377a082c06f00da56ba008c00f1c2e3662006c0271c5a003c6cc80511c7a065c0068e39016202b47228e310236004471a82d325be08ac8db8e49020a38ca008c00d1c7238f40078d99213638cc01680271c5a02b4718811b016239140cb8051196a38dcae090f11c2d00360078d99001a08b411382151c66074c71a400d801e366402880271c5a38f40cb800d21c61be436682091c6a0b4c11f8011253108260078d990412084e01695b28413009c7168e3d032e003c6cc8051001a1ea434f820d1c7e001c86395d91c62376484d82091c6508360078d99005e084a006ce3d004e38b4003806f00e2000c0068e371c86083471981d529ee38fc10a82130d3e430411f909b1c6908fe169820e842b003c6cc82272be5084e0078d99000e15d402e8dd904d908360138e2d1c7a003c6cc822d2bda38d416988108413003c6cc822d00c256ec72083dd0d2d041608287a921c6434434f86f9000a0044a68805f042a38fc1e2856f1e1e3902082c0b11c8a009c716800f1b3201bc0058e37020a20fc81e8e3f0d4a5342013c00f1b32084c0568e31024e009a103c52f0a31009e013823f1c69009e10980ad1c620b5472084b91c8e063c0588e4508aa14d40078d9907b63a0c0138051041208341d98a2916c62134103420d94a22e2c4348207840e1ea2104c213015a38c40588e4505aa390429a84b91d06391c013800f1b3201442b794111c860a74104820d13fd0b560138761042602b40588e45001e366400383c508a633f4a7383ad1c96390c2b791e71c6e0a5435d87f1239108fe0138761042602c4722800f1b3233a410e856f254e12dc72095df2251009e0078d990426009c71a869f016239141ed85312b65009e3c5869f042602b471880b11c8a003c6cc823f0456088c7248e331c760f6c093853528fa534426c80271c7e126441f8e3722c60a5472084530fe21aea11fc213015a38c40588e45001e36641ed812700c9084e0078d991c720b5471a82270426390425b84b91c8e08fc34f87772baa39241948e4508aa0f6cae84329801e36640038ce9015e38c409380652a4601741948e33004e0ed4845423f801e36641e583db047e39121e5c2131c8212e4723800f1b3238e416a8e350a361dec11f95d31c8908fe3ce82131c8212e47238e3905aa38d4147800f1b32089c02880af1c62063c296829d1c86146428a8463047e137472587c50c0e413a109ce3905aa38d4147800f1b32089c1e5869f0ec24304aa885790426084400a83aa8af3003c00380b322a238ea1e5c00f1b3238e416a8e35044e001c088811328d6019216ac007022233a416a8e41096e4a9a16ac1131c72003c6cc82d50d3e548cad942d5822638e40078d99000e1d8471d915128ba426c05994e71c66390c116952305aa15bc1d6933f08c238fc72595650796175c71b4575805e0f440304573831638c2238c0070226040c89142138af215d41098e4a87870e841fa42d18eda1802158ccb521360a2213ac3c500c109b6aec8e3083bf00b4086d56700c1003e0ef800f1c9202ac722810d1c820f0c229856f08e1077e0868e41001e392410e8e35015202ac1688e391c8a1a1c0ef410d821a17fc719826d0b0238d2136c00f1c9209d472580a91c7202ac72285ff1c6608bc0538e310ae61dfc39387e11c7a0434674828f0db60ac41568e37065e095cae7826d065a0edc17f949e8bff04340078e49015238e40558e45014e38c401f8f191c6a015414782290ae61814716818b2b921f140348e43022611444664573821a003c72480ab1c8a029c7188573076e0ee49be87e52af515ce1af83671c7e390c1e793bc821b09d472580a91c72003c72485911c6a08a40558e45014e38c43028e2d0a6a043213ac00f1c9209d42b785731c6a17fc78c8e328bff003c72482750ae239042b98e350ade1606926821884eb567c13a8e41001e39241e1846108e3029c718955f289d09d60078e4904ea02a471c8229045e38d471981d32a2509d613a8e352b6e085a13ad60d014e38c413a8e47031e160471e80a91c7211c43f0458188c6003c72480a71c62507caf34275a13e003c724960d014e38c40548e3908e21f843028e3d1c5a09d422b8e4507d21602238c055000e1c8c38f86f923e6084495c8e43039238cc1b3803f0049077e1478453078615d4237877b21be1be48cb410d821a029c718818b051e01540078e4907b240a4723937d0b0104360538e3103160a3c02a800f1c92024c1ec811d2c0d003e0558e450c0a38b40868e4b001e39041f5858726561f1401188491c86374472390b51c69003e0548e392a5e)) (q (ReplayFast.packedGroup 6 0x123cab4922e9edf148c3604f6d84aa0a02796c64d235612fa14bc29b052e3eda786ccb123c22712785d28709e53c262918f01a672474c25e4dcd9b9a14748e34eed8c4e18b4afe4ddd8c0e3772749c0eb01e60092704c1891c1123c62a788f09b871fbc6e1423f853608fa745c63b28c93a16188934e84d717ac1354e8380de556a73ec31726b1397628592109ca7141c8fd4e4b844e3c02724c45925b1391e20e95e88b2316443044e458a9e534a721c12b21613906014806082eb05d42d14e3f80d6397271ec4872a9d182e329860a9c770eec9904e398626486271bc5e725a138d631a93aa9c6718f49734e318bd6530a717c5e7227538b6292906a9c570c3c8364e238d0a4a4a70bc0492115382e07b80f90096490a703c25b2a7137ee2eb90568a2f145c3ce86e88d7f066c35f4de79bce0f241e083bd1c49379e6f383d5079a38aa6f3cff107b6388a6f1c0f501da22d26f0c3f307e24b6a6ecc52326764e9490e4dd18fe619326e1c4310bee4a926ccd3d10c1133f60dc835299e719047034ceb83aa0952674c0f319cf0e442574c2da39e12fa588c685062e493a586c38909552c2e2fb921694a315142bd4a2d8b5e193a514d3ff22dd286e071850b02d927e62b392651021278e1109046921307b40f78b4291e3181c8ef85e30bea4042466c6330c6a305a444c489245e14748e59565097a04a429d48879f220daa426c4bf017e48fa424d33b1a760bec921483f8656181c0fe481185760b3208dcf7d1e42046c70047f3890e48bc255804b073200841af91cd097d1fc684182d68fdf17cc95247e78c7e1f8631891028df70cac37d47d9863a54623e8c1e71ffd1e8e0f9876c8a63467c2ee831d0a611e2e291848f244d11ae229846a8edb18dc379865b0f661cd43b6477f8bde07d43d7872d0edb31bc2b3474b842218a4a854729a8c6306c1bd8c428e3f114c705470f831606aa37ec2bb26591bee33f834d015a0d2a36dc07304b63a1236bcb0b06fe2c32360c32d0ced1aee091918b215200e21a1c0b906851ade0c180430301171634a86150ac90316062938885e7171485f82f28d4717d49cc4697a44a42422d1c0c102b9167e2f092af05110036006859f0b4e168a2cfc59f19751a362f992dc8d0f008c127460583e6146c16745ff8bfe18146f382231ef5181611682211bc917fe7b78de3044e3db22fec30309dd163e01f80688b0317d41258311051115e61bf931c8ae70e4c25745698c2a403a298c23b05e5146e93285688a2b0d8420c44e38042007407b44df89be037406f895689bf268c06d8b2a804f009c7498e7d04b23a2a238c9c501b62d2a1e5c65f0cce0d2a1d7c473089d0eb662685ed19250e366ee8418867b0c5c187815a865317c49df42d584d24524164426d871a12c2122d035289108562fa824b0bc1084e3b9838b004a155c1268211881e46a2107c5f30bee10c2106d47928de31e2104c3132aa9080e3298635121108062fb942c832311540cd87a8827f05ac3f74105862e0d3a013c0271fa6097c7d7402784c2096c7d3400f8bee113a006cc2d19e630e2003c00d1c6a009c7168007213638ccaed95ea801b38ec013800f001a001c14d8e3d051e38e419f8011827e0b7a006c007015a38e41468e370526392c1478e350136003c6cc800d2bae1a7a006c0ad1c7200347208007051e38d4add95b2801b001c1468e370526392c14790091c69001e013800f1b32001c00680111bb2115422b81911c8e392c71a84df2c1100361008e39001e3664113800d1c690046003800f040202cc0088e431c62041472080271c5a36641048e35041a1a7c36490c1041e11e412282031c95083e3e2856f2b8e041a008c0271c5a003c22e845b0021083671882091c6a009c716800f1b32046c10080b31c72001c0828e4100ba08340028e3f204e15bcb00953c841356cc0138e2d001e366408d82011c72548c34f86a70e121c9c1048e37267a084471e42098d4e1c9c34f876d040238e400381051c82087c804856f1c960ab412b93290b7617f2006c2011c72001c0078d99001a558a100c007004e38b40078d99016202b4b0b8e451c62392c22a81910236391c71a86711c7a0b4c09f91b10a6a22f20c8c1051c82115422b8e471c9616442c74105804e38b4007845308c2117c7228dd90023392c1008e46801b074c0078d990432003471c82331c924ac42c495f51c81003605896171c8a392c22985911c81001e0088e35000e009c716800f1b32087484d8e33045a08c471c8e49016202b42c58e451c62382c7204007801a009c716800f1b32001c089811b1c7643747184007804e38b41078573041e0b5434f8709004e38b40c88e2f001a004471a8105041238e40078d99000e084c71b82112b65084e77481b924b508460e69110841f00340088e35020a003c6cc80510426431a082c00719d201bc0368e371c5e076c1818ee924b2481c2fa81b1067a0cb2008c00d004e38b40078d99000e00441368e3303960ca434f86a50e121bbc71d83ad042a38e48888e37020a0cbc1a08e31031643b43f3816300da0eba082c00f1b3209b471981cb001a0044194869f2182083c1d68709042a38e48888e370422009c716810524b647640c88e2e875b009c716826d1c66072c00883290d3e43041078e3b001a003c6cc8051023611c471887a90682) (q (ReplayFast.packedGroup 6 0x13a460488b901ce0c647b784e9135a0c8c18886610e821eac24387d9179e2f240d2865316ae47a49b0873305421fec37288d502e648bc039853709551fee31b87350e5a196c3a8908909a60c745d58675233a181ca5947d981ce3dbc2748c9f06463dbc45c80e709d21d043b887c7a0d24a123b8cc8f029616fe5c88511a3d241ec829442388fe521c8fb84a9098a14442df84230ac600ec3b847ab8e8222e407383191ede13a44d6832304ae40bc33090f90e561ccc83790e90dca1eac0a58c9e8f57535c919831d191e51dc9f3474181ce13a419180e3262e321a392d22f18f113a619188b906320c5433084e90e4a1d043e387d901a6038c9178c77062a0c6445c832309d21c943a086610f8e1f6407187aa8fb3052c3ec47c782961fec87c872b0e6641bc87486e529ae424418e8bf90c9614b4a4387c708fa2fa48dd8f2d05f607f23fdc0d301c61fe69178be88fb31f6483492328fb3052c87c872b21d2414c5c747ab82960694069922f0e9f1a5c5c0474191720c445e686610c96166c8158725064613a42808653212a0c641888665142e2ea45e984c509a61e8c5de88d30bce121c91791bb1e5a46ac84f80eb17b20bec1628f1b28a11c961888af9062a22e419184e916122cfc362c14b034a2b9434bc31f0e82414a309c31f297113a67b7831517e222e41888f6f06462cd46468c93034a2f1c5268b87057607cca4e4427863e2e1a191c31912ae0c6407389c50cc20c5418c89830c96166c4958319062225e44b5831f063226e418c81f3166643dc4e0872b21d2464c11d860728a1039e07384d10c250c8631f908e81cf0c8419182bb0caa039c7b7831904ae184c2138f4b09d21a5c4ae919d0d8a13ec28289908d8b467483c895f0bda259a34bd0f90e661b9415d86550a0e4a1483c8b61233a0eb2274c0e70642184c2138f6f0632131c19190f90e661b944d1928518d9109e3098315098e2f745f4832101ce0c8c45c8f6f062a0c644be919d21f21ccc372872b20de0aec32a907906320c5434b898117de2f840a5909102e214b421384e88d2f17b45f1461391720c545fc832101ce0c8c87c872b21d222e47b783191362184c0a58c8c8c27537c5c7441f8c624ba2191c31111722f341888323098e2ef2191c31506222e8c2438f6f06220c6445c897506420c8c4b9865309a225bc8ce897112ee17b444e895a86470c4418c88b9034a3dbc4ba832101ce18c420f82a106721d443a9872d0fbe0b2c16786190c260c8c3c1441f86220c6426a84d10d2e069420f4697890e12ac1b9922f0096231c07b919d017e232446793a90d7a234220fc487095648bc7b78311063222e44ba832101ce107c2afc17300e614de07583110cca506c70b8e931e360a0220fc6e32866419c3ef82cb059e184c191c6470abe2962190c0e70c6222e47b7831906220c54332941d0d361b141908af315d22bc40d28653098e2bbc243922f01d612ac2688aeb233a0e245768af51d2617b43c1865b0ea21b9c19c81731c2e3c6c83a432191722cfc7b78b350cc20c5407388b90d363dbc18c941d0642069486b43218296195431890910d2e1b7c37386e520de43a43d58757098e0c8458083230a1e2b643ec8676864713a429b84d1083e2bf2190c14b066a0c7419183210cee143c26884e90a6e01c420f8451105a44aa362c69b11723dbc18c941d062a039c31883110cc21b1445287f90ff622bc45888a70caa052c0d292330d2e1b7c37386e520de1eac3ab8335063a0c8c19086770a1e13a429b84d1083e114489546c59172135459f469b8632255a2dec60723bd0ab659784c71645039e15680e715c90ab615680e301a648bc0738b808af74fec64242ad8632034c91789a31172131c18c89b0844b536c19a40e781a648bc07390a8828315242bd40e791720c5418c80e701a648bc4bf8be881cf0c7c15f86550c7e034c321863111723dbc18c831504ae48bc4cd8fab0e5a1d0c3c190012a32039c90a83351e4e1d4c3a7810102320a1439d86cb05ae439414a81cf048216f4310847d093605042d282252796415435e8b2882833dbc0a0814b1479050618c892081cf0afc31f831f1f561d0ca8c90850172400439686430246059443a814105b21a6c39d87e30ea6191c199828d1f5e0ab439187250d8a1bbc0d584c7129a039c01b93ca9f5f08bc9e5895682830674069810105c205027d5c31f057e18fc39c87510fba421c16b82d9066a0ccc7d7930e9e9718fc18f82bf1e960b2c39587350e5a1cdc87487e30ea251eca8c9087066a0ccc1479085017a04747d590eea1b748bc7f850d9976217b45e950d7862a2c22804c14b01c6402285ac14b292e43e2856c1f30df942a618c83111fe1428e0269162a13f121c7458583097d3fde21084510fd923e6280816d0dc61b7c833906f1fed22e633085210a71037645c957d01ba036c59648b991f221fc07188b89b9b373491750838caa0c7c1b2507580e60a84140506d891e12f2238c471122941ae282850d1361414e18f95189edf0c4418a86611edd25462818950a08f0aec0f98e36a06b07cc9c14f5d8a16038c7ae4c3d899e30f2818ccb10992321a814cc710bce31d2804d06914352fde9af8bf69fe32ef44bc80e315f13f6698086e29e13123c7844fd3972e179c5cf4faf851e3eae86d86d09f4f242c2f389109ef7) (ReplayFast.packedGroup 6 0x2c4a0f1c1e30cc617d4a94443f9ff23fd42708f6683c70e545d2824f03c6078433886072a7e18e421f4ba584922e9431c867b0cd22f144c54ba5872a2e9431185db0ce2181c21fc00d0b62363c68d8d951b12138460f843f18252e9618e823b1e4e19f461d8c11119a328c5898f290fd243a48c98ba5174e131c5d54f298bda30ba793c0950cd125fe188897e9e07092ca0c82148427084c1c987729dbb3b74181950a9dbb17cc20786710bbd3b3e913920d0c5238d2651cca30ca230d271ac40f0422470c27b4ca39c6a328c247852326724cec2798367076e181c639925b0cf11cf639e94fd00493a9628f862909e6174c7324e9ba29618ba73dc2c301ed39d628f867d0a7139ae30394e09ccb147c7944e598a4237ba651c6531946308a71ac6531845328e2919375194537be30386729b6f148c9ca4497881e17cc91384f7203a125c0ad4dab8a3e19f429e4ca38caa2ea2647c5f50cd131e629184bc98e7153c30393510bb92fbe2da842e97c30e2c2554bc98606057a5e3c54f0bea529c2f14bb38572034c8474b618442334a5abc0db211d2cbe76e8db704463b3a591c63b22a52bf6092811f1d492bc60a4905295d7114c1d34ae989ba104a56cc31f2926400252cc65329910c8615c8320947b0c6404585f70515286e33e86749407463ca8e49bf8bda151481b49ab8a9e181c2cc499b83724a3a4ccc24d06192636025949a92ff17d412592290616189c315866912fb19b490449778c5e0c14a9446fb861e1bea4bac63d0c7e280a4b9c62b0c5a4a9c2cb473b8e76517a4b8ce350596186430f923a92df16847ff47f58fea0b6a4add025097d23e621087ce873f49ec1cf85c291a326fc4c648c7918e39d2467c8cf02d2059c76348cf800e059473b48c982963c0a463ce6b02d6059472c48b9914e35f2457c65d0cca0d4a453c8a70b5b328c61785ad14b9229e61c954314cd2296658937918ed21d622b846308ba3ff2435c87507ca01041af839b2afe121c43580eb212e009243ac3e5295d21ae917839a905b4e0419647fb8316065c7c547f180d601c473244ed89da51d214ec52f0539180e392959708ae0a4c30147d985522b523e6c451084211a4884807a8f8f0d5c02b846121c11e1e74984ae8ee3058c98a474f8cbe150239ec497092a00921d7c5f7075d1c9622b846e8e271a0428e85388dbf01140ff469b8a0a501a0e0c1c101651a2e5ee898b034a30a2330c5f50aae09242ee4601823e45ca2e7c3110496445211fd06b1332141c62b4219ab8a162c01182188217065c169810b047d16fe03690cc853b114414e91608abf0c046f7454d9f4639ec12d8fac8a9715542ab8e928a6f0cac18783068a3307d48be44e789be21f407188b688b718a42e784f88857115c8954427a07e0a1202ec02b02420172211c06f051a438a191c9ff1412131c4fe42258cfe0cac08241f18bde17b4554413b8c5212242458ddd0831039e0a48224812b039c18c8095138a22e40738f6f012a1f6434d831102762f3c0f8877101a61c920f8cc8f0296038c2df413b81ce3dbc04a8c9f0276052c0738095205904ee34d813b01c61f640d288b901ce0c647b78095135a18dc1888a1b0dc61b7c37390670f0e41bc87491e903e2194c32d8b571022108c90041f1a98e2f2209dc8b901ce0c647b78095135a1a6c188813b03e22f24329832311aa036c213907909a62eac8ce8bd50bda2eca191c311012a039c34d8323084f0ae45ab4323a45e034c24384ab1ede0c4404a80e70fb2069445c8319135a1a6c1658b570e664d8437282a10abd07c604a80e71ede07c464f42a7863e0a9a0f8c69b0fb2052c0d28661044a0c7433b850f262e23e209dc0e7190e02563ec869b064622e47b7831906220c5433286610cce095c3d5899b08b6109c04a813b03e22ef2153c7f1066907c6330831506220c647b788b906461a6c3ec86650f56116c213809504ae266c333813b034a052c3a7413b834a4024071847f03e206943298637054e1ccc39a86e50f12196c0b98a1b095201cc0a484c506e600d4215902b00f63d4c35786cd050a139c0e381370a6e04ec6d544e789ce146409681391b89146674d81331b5d139e07c88c91b5e02ac22742a781c647a45aa41f1834a044c06d81c701f20b7c76040d981b61f1a04ac4270fb20c64330866506220c8c3d5869b0c96166c4d1896b125626f44bc831f08fe0ae432986370c823cfc10587390e7a1cec39687430fae1ef43a993cb059607c443590010a9a152c2a4833301b2497c153870d0e261a2c3e6809500ae18042bf44279ede0c644d586610cca0c4418c83230f563dbc636845b0fb206947b783110d362f1ca63872d0ea2109c19a445b9ede22e418c86610cca0c4419187ab13361f6434d8257191a198433287ab179a26c40a5845b18e62de4a6f8745147e1cec79f445b829611fc0719009298e067c395873320de1b943c491f709ce3974254845b084a00d403d85190f3a1aaa3ecc8b9062a2fe43ec8f6f062a2fc23ecc0e70fb20c5460447d98cc2199418a831106320c8c3ec87ab17d11f6618a83190d360c445d189830d8b052c80494c70a5a5264395469b862a2c2418888b91ede1a6c57c8b3f0d8a2cd23d5c64b090e46ec796941b23691d0618f91a71e7d14de09881c689d318cc46e432381ce13a45a5831501ce)))) (q (q (ReplayFast.packedGroup 6 0x261c920867f112230bc4c588e5182230a40d18b1301b6498c39986e502da192c4248bef0b36308c517814b16662ea441f8c34930f1a2c44881e3130e262c28385011852308c28c8c1c96d30dcc96b4987985e261c6518c3918322d9a4c3c68b130e0c545b44c2b8c1219d23dcc7ad0f7230825b4c68b0cfe078c54dc5e52aa91a2e5ee88910d16305c4c5468b953610bc2cd81e30cf61a2c6518c2f162628bc5b487a2953722444c58a9b182f141c2808c291cea308a54dcb131122262c61c8c2f0d16078c4538485153632e46148cfd182e39ac6198b670c7a30ac3754cfd9af628ba65ccca30cfa4a545b487e09857079c88282a10eb91a2e3458bdc8d2f121c557468b912230444c58ba90d161a5c7848c228d2f052c34b8b66983b19f46e64bdfaaa6382a5b4c5e5130e0c44aaa4b0f9122262a4aec95d0a0e2d8a473cfe31d2a3f9c71d8fde9123224447381b9044a2c3c5f78b69107e23342184b6985660892246d239095a1234a1a48e783c6121c5ef81e311223074a9988e716d203c407681610a464c9425e4c1d837222425efc1e31122239c5d5c487062e18ec33f8669088a12aa29fc51f0a7e10dc90e4b69862e18ec33f866916d212bc22281b9030d2da618b863b0cfe19a4244848d286a111425845cba3aa172c69d48e783c6121c47381e2962b0584a99489183c618ec4488b0f0cf62c546e18dd0962b2a24587c1e320fe078c61c88e50e42135461448a9a79647a40f380d3197122460f1863b11222c3c9099437085e122c1b9859b11522a6c5d48c2f162617bc0fa86fc915319ec18c8f95182613bc4544b0f97ba304461788910cf6078c31d8ba91626239461481a7161e3e5454d81f521ee1cb43a8910f145d2c3e33d8dd103c5239e31d84ad095603d4471d41b0731224645381e320fe2242454c98d073116f620785bc9123078c24381e3182212b4069889117562f7c58a8c2b11ce2da4309c2bb0c25224660881e3183a30bc25680f501da18ec2558523247e506c1db8e17004a0e649978de31e360adc1b78ddd161e135447188a91c622242587cb0f090a2a6265cd25527a628f2618c60704a5307660e907f03c50dbe18c836e983b078c2438c1d216212f2612d1470505307625681e298231c840f14c0b8a4625ba0e2c1c50a8125be8e7815d0586514a466c0b10aed146628f9374887f07bc9a382a90f6e1c1c4b741e3983610fc33d863903c6233460588610a3230bc4c58b13183a261c60b8c110622457260ec0e319461a5483391e916cd302e21f867b0c72078c6518c1d1b86302c6178c111626192c2cd87a3145d307e2aa949e983b2a2421f4c19914e1f9a608c5ed1821305e2f38c34930f17bc54d45778cfa32e219dcb0b0fde483a0f1cc1b03c60cec78445198a16140c4c3433b90c20cec5d485770cf618e47ca8c2f18522a6c2f785031946146458942f3847a0bca19dcc1b03c6148c2bb90bd0aee305c920939510c211ec1ca81e306760d0460c80f91d9230a260cd241091e50ec9ef91d5248e04442e593a50985305e2bb81e30a46304e33d86c0978f17dc8214ba7866608ec1509276974b17dc9cc48dd83e6151415c93dd26d9173606f93d88a630204a4741e3983617342bb81e3185e490429848c9862e5402298cba911922a6c2f7867b11ca2c4c15d80df03ea192c166859b0e5627e487485430a8e151461a8c330be6181c29848c98c720c542fb91531852132492088e48ed317ccab845cd983615dc33d85cd0b36192a2e6c57703c62ea42e68c2309fa30bc54d8b130bde07d4651876c8b7b17cc2de45cd984619ec31c8f9517ba2c4c4c580e3029614445b34577983610fe61c839f90c24de21b7c5f701160a220f1c1e318210a661598cfc83c7308c617829903c6306ca54836e83c7078c61a436f86fe10148ab94a1073d0a666088c1b03c6318c4668ca3175230bc6118c351872151c202847f06fe142446e900b1dd619148ba41e383c60a645f786392aba153c27786b30c5d078e0f18625053251d41b7955d0c0e16f41768bc70bea53c4127436f97de0a6614c85b905e34634722905111e10a66608800d1e520a646098c1d183218f427f88c8853314240068f29119a30bc1bf8ca32b1e30ca0f1c1e320a20a64209836f087e0bc4608443f8c72181c953859885e3306c61188cd08fe2ea421f8c2e853330440f19051053216e48c6429983c6308c0068f29194613fc60b82990b6200347948395119a328c23f8ba9187230cc61787290c7a15147b38fd705e2566a14cc4ff001a3ca465185d9182e16c40068f29072a2334651847f187230cc61787290a8a18f46c4959b056e18ba0f1c1e305320bb45f7443f98661514651842f0b362d9c2bc82bf0c82429214cc1e318220bb41ca829918450bb62a786070bc50a6627f8f29119a328c00685b1185e305c2dd8ca308fe0dfc7eb843f1ece3fd420082ed05de0bc47f686710bc63fec2a185550532566c1db8ff30aee1da4a8f42ed9756131c2908ba683c7078c17686390cf607f478d85cd1e4e093a176cc1103c6308c176860728aa16f2176c4ff1e520e544668ca3001a16c45d282ed182f307460c8bc58c7a1f82176c47f06fe3fb47b38ca3175230e461982ed0c7a1514acd4ba5982e30c426391b11849232665187e083c708ec0f18c1118463ca42868ba91192) (ReplayFast.packedGroup 6 0xa8436d4343824a0d0a6cac18f2365081e0c78206953b0f7454e4d438bea350a67ec63727b93126229919a835b063c0d64c158caa45f22e4c36f0b924742547c31f151d2c662808b18961f0074044804b28b12bd620a8cfc950318b47eb94389353012c1ce49318766121c91f48a580d64bc2310c6431149127631885471cae1274310491f971e140c5c048bd98fe39cc4dc48bb89f6141c4d4489d96f6140c5c444918fce2e221dac021076a12423bac9310a0e2a02322cc6918e116b60de9427018254ca2adc643161d126e5eb859d17a511ce75389ea80c7018c2ad847320fe126a2adc473186e018a239c6450ab616b47ff8d9509aa11ca322c7210ab721847964473982a242a232cb81099e230a11fcfa30a1a3122031c23f00c642aa0e1c685038510cea8c8af487df22f426384d5117508fe11f83ee885b15ec26393b5195908fe2d6823f206d0fbe3219253093616b4216919d18c640b424384330b3a0fbc65e4433890e318c81683ef196d10b62d6849b233a318c24d85ad085a382c219935b297510ce15c863f0c621a5483393cb0ab61dd2216c49b172e32dc24383ef8ca22272031c4730e42018c23985ad047f467411f406388e61c840314147937a16744dc406380c611cc23285ad233a10b2031c4730b5a4674928814700c6250c4b589c11ff226e2031c47300c63764a5d4063828e382c3228aa308e616b431887830d2a522439c90672796034c91c80db01c20ae40528465090e0ecc25884bf015e0dcc1f7810126ee10cc16d82d91b3a368c0f5829b00c511ce2d6891f08e6126a80acadf098e2b7248fd015123d40b65cb859d1739247e0a38aa308ca247c328902c9ff713ec4c94ff59fea2534284894a9feb142c2868b169e732e3c2638b809e532e242838966946f249c2868a368867317421989b8923f247c3188f291e7229dc58f8b431ff62caa79cc6310cb61cd43ea878905724f2c79c81f50ac2250c9548ab29e532e5c3188a871fea25ac7948b72886710cc5654ffb9e52255a0a3c5ad08f2051a79ccc7f24d226e2705cb9718a316a45034775a4e622720a3c1470b5a190c24d95450cfe121c18a83b3097e46ac705449b96ce16a473a4147828e1c840a385ad233a051c232849b085b190c8258c630c6208fc2438dd918a21a543ea90670eea3ce42ce923d197a2e7464c93cb080a15842164f39968622745cb449b828e16b47fd8ffe828f11942d68f3908e6051c24d9037a06e268c2838c76a06f140c28589b0893716b49ad8b670936179c816cc85098e32b279ccf39202b11e42d64f3988ca263c32185ad2a8a318c9ad849a9d872e242638b7a893719142d6863129762d9c761849b0f4f523459f449b8d2a419ca4482b92796156c80a847d09364f445f489a318ee143c3d34ec39fea131c5c741479e4e16745b34145828e02fc0a24dcd85722d526d2c28f259d325e02484b0961b12b45868e92972718fc31e8b9292e7189c4b94c518ca61944648859d192d2ee676192911b4a3ce25bcc6550ca22852511c4c7177126564ca8a2295c718fc57148bd917a133c5bc4c3f982237346284b3ba74a55941fc491f8c86247a511cc3f133d16962d2859d0b52288a594cb3b16512df65c584c716f931eea848c7a9443190c5108d95a9623652805d07f1fff0ecc243884d245d3ff6a4a8b250a122c6a5b5cb6b16da14245bc4b6b8a0a140c5b54a85891e4f7c9b54a3580421246248923e92bf257c283850d16d9247e51885a915091a6e34d8a350a0e247a542c995209214344cf49958a1614244ca46bf88c61afa541cffd1506179c5424ffd8bd617bc5ca4f2986fe10ca5f6c0490049257e4af850512c925865f68b6b0a1a25825f6c50b0a12257a518ca310a163ca2589cbed162631c27fdc63b0b36121c1d98ce90d7a25cc0878aae9ff31944a1843fd814a0ff27fad4c516f53fce05082869fdb17dcaaa4fd78a3e157c99b4faf89ae134448146978c761a5a7d5ce93245d3e8e4d484ff132931262808c4897b319543288bd89f1714847114f0b86f23172732c6290a3e3c2c7324e2d9c5a4fe427e8ab69edf0114024818692a325444a6850716493d9e29192789e7f1a1480d4f2da91652fc63b4a31946214344904f298a12247a793cca9098e320a73ace7514893b2652a8503148939d62638a549947328c52248a589a22292705c0b120e50ff693a809f07f9378e2d392aa98f723fc26388f297fb0e24a1f4a21898e378c63d45a597fa16945104c3f8a1a30fa6f1c5a514812f4632a8bd09b2b36545274ddd862e4fc2261c487098537362848c709b2b16946504cfd891255a265cc317030d328e2818509146930d60dc8180986718ec244862e985f0a846114c29812a0a222a9d54f22850e4e1c984ad09560e2c74943938916400c7498393096115462a986290aa23a4c2564c2385061b7c1434c21a7b62d2260ece3d073246ea514c489145125462858950838b11e40e24c198a0242d260bc67d2af128a631d8a28982314142818c3e97a319445e84befaa922ea61d9918c96cf31fc2638ca496272fb428589ae96231cb4a09922e961f0b944c34a2f8632262e0458182911348b44444987837a2c42472c633216522462ce8bc4909318ec80d483f8a0e1f82275d27f09d51a2e2fd823d1841078e0f18c17161d078e5b381e30d16)) (q (ReplayFast.packedGroup 6 0x5c65680d5006e131c83f857a81ab005c01b907f01aa31d428480630fce2604633442d898e310206ac505006e41fc00b863f00c6131c3f0865518d6486c5dd40bb8caa1f8201ccc05002f00dc216801700722b4431f80630c8e1f7432880d50fce02ec7fd88bd0a162cac2428ab2807300dc01c801720fe30dc3288ad100c61f9c31f86470fba1d0c21884a1086218fc03186470fba1d0c25185c9131e4ce205dc63f0c8e1f743968487095a46ec0698373111247a472b8b310a02254a00bc017017618fc03186470fba1cb424e918129b23e9224ec63f0c8e12643ee86511ce61f8445e863f0c8e1f6c328849d0572255a00bc0bb085a018c01b88610c7e191c3ee872d0226005c24384ad2376224c069837323d2395c59c40178ca2418c00b87e691274674438c4d103c502ee216803900c618fc32387e30eb21f7439688a901762d0a2e4ce2d09f64bfc5da44a1898e12845e592ff157d128631f80630941035631f80630c8e1f7439686510226035400b87e11842520ca6c893e81ab18fc32387dd0e5a18c424384ad2376034c1b991e91cae29d459c887112a5005e4a88017162502ee2f386470fba1f0c3d785c88073018c05d803920d203521d7c88923750356328863f01aa191c3ee872d114640644498e73279a252201cc037186e00e205dc063075e18fc32387dd0e5a02ec44984a117d10ebe216803700c641fc01c808b0c7e2fa45ff84cb1cae078c1b983ae807300dc83f863f0226018c01c84a1143900e658082b90c7e191c3ed87372a1a1f74396816316022f9c8478039279517262a38e570b924b8a50ec4c717e902ee24380bb0959267661b80368177034c05d442d90c210b24c7caf117791b1e3d88d1089472ab497f86c6885b128c3288063133a263c21687e6933b128c4ce49af81420a2a4cec65100c618fc32387dd0e5a121c4ce87e70bce40fa251c03720fe044c031863f0c8e1f743968651135e4ed43f38ffd002e47a42518c70935f194426393fb0fce3ff400b8c10933b505ca004981a3aa4e9499d44a18ca2179c2508e568c8b191463484fd1911253e6448501135d252e4a584ff129d128625087e0926b255c2808b348bd703c418885eb1d25059618f905302ca4852474c3732469232e540862e918314343f348a394d624d4a6c8a9091272c1c4c094d917cd02ee31f86470fba1cb43288631017647a42f38e5712921e0c1b9850124862c0a438c6511a5117ae160824708cb168c1864037806e119446084d7099e2d945bf919d23763ffc5b8837317364ea45ca4465806e24442678037190a00dc1adc63f00c6121c2568bb3169100de01b8465006e0d6c03188bf090e48bc25585eb11450d6e01b8465006e135c26a872106b5215691c92430bd7034c1b98f1e86b72e245b185e71ffe46ec6458b8a806f1944031863f006e0d6c42a88cb0c8e1f7443885eb211121c631f80630c8e1f7439688711126536444748d78c7e19443f048cb90aa0d6c01b88d710c218fc03186470fba1d0c3218ac708624bfc465485580c600dc1ad8855143a218431f86470fc61d6426784d5155a26740d0910f147d21560318a1d006e0d6c26784d510aa2184363c431176d0d6e582863f00c6191c3ee872d245e034c8f488b681ab18fc32387dd0e5a1ebc8dd922f06e6034c93d80bba3d22c1a01bc0bb00c6035458888b70c7e191c3ee872d23d24a0c00bc63f0c8e1f7439691e90dd600dc3ed8737057254343e186510c62179c2a392371cae07ac01c8e730fce1f5c15e8501002d035643084d5099e02ec31f806306b6267406a8b2486b7018c50f40d585722d5a05dc0d5116e018c46b80d5162218fc32387e30eb21f6c39b87dd0e5a058c15c93cb23d222a4a8680390ca223cc47484a30bd21f9a01cc0370c8e1f743e186510c62151c91b8e5703d61f5c05d835b0d8e00e2456c8ad098e22c2588c63f00c6191c3ee872d0f5e22dc8f480d309620dcc93d890a90af18fc588864681ab235c582886101a9215631f86470fb61cdc15f831f05b2047490a40d589aa133c31f80630c8e1f8c3ac87dd0e5a19443188c7b164a40a442b88550a8e395c80782b923d222a43f3803b03d61f5c06a8c3d09fe005a582c0630e42287e26a863f0c8e1f7439687af090e48bc25580d306e647a493d8b3891af235c50ec4cf17d2287426a87210c7e2c145fa8bf7228128762678a1d09aa1c8450f4ad9809207e2547d3cb00c62b648529449151d2b664eb8ad914292b2652d944915912c4658887dca16b31f452190ab83e64f2a854c86323fa203a852c63f27961a64110947aa13f02b451e5091996a0a0a844c8f71ce621f212ac2550511421e04f927d297936961138da4a10b4b6ca3f8200a0eb4fd44f081ef14d541ce93d8b96a0d7419431744e7a8021f9a26fc4e709be23da834c5eb1529412699d87c523a940fe031940518c61f9a80ccbe715224f3458045c983ce0dcc2e44d298bd634a27fdc9b912861dfc4ab49919ff626422e5c65f0b9530d618b8c3493370c544cd45698c1e15a2103c455040d2a761dc8a9c9e070c4478147f180da1fc2776c2ff1dd91c76245871c9ff318dc9c64fd78c6e44027d1c3032ae9099e31b826693c70a3c4f14ea78ca240622e2c6330b89367602890c6866f141c19b43298a1a0ca2215c293085515a632b85688db7) (q (ReplayFast.packedGroup 6 0x32cc7b58cf29e3f395c3ee87db06e63fe2785c41304293be6286892a9dc318ec9e34a538b0e0fd2521ca53098e290a5dbc569176e1f82708d2431c213b4e1d9897313253ade9a98aca9d4b499496b4e7386fe2c7a2b6c37f0ad939966eb8ff49cc308746f84e4f813e04e465c434b862e0414875834a9c6b351c6ab822319c5070623c8067038138b60f68fa89beb121c3c34c079f32301c6fa4af59ef648e4921836115e92c5600c80f5286916b60de85ad162922c683f946d1161386e33f88489c3329542828a389b33123c2918d991a7538565518b7919461f82708ce11166a296458f4e1194ee17c458f4e058a464dd26fec0e3083d2bbe8068aee9bef2acca6c89429bdb2914a6c892a92bf191c3ee872d289251344af86190fc1292e91a8a4a9b7f38f4a9b922e9b77423c97682bb16a9302e19593751816467a694c14b166934467a890e69917124c9f746d1a2f21b42644cee11b76088c7694c81a53e47422cfc2490b3d2b16562850315651f663ec8a6698fb11d4227496592ca298a598caa716622e1444d4c798b06385263ac54f0c0e55da639c09f01561122638c58929f123f663984ed05d923b647e840511d931ae8029377097928ee4968a3b00ea276a603cf991c0a088470847d98fb230225f9c59b1c8a55223dcc7b925c52f965f28c07080a2fca5d6d03323790bde15f82f6950b47542918a8494932eb45244bbb97762972634c1ef2745319e5be87e091e3153c30388f12aed315e63085ed19652e2e2a786072aee181c65a94511715232e2448e6511953156207950b09ee18a4335868c988317b462149bf86fe26fa61ec5ed16e52eee2f68a38976b27642f88a38975b13ec2828a328f5f191c3f087dd0ca6185432a8abf0f5e2ed42bc8bac929f2eec56a48bb9176253a50dc607065a286a598cb31194930de1258464983727142838cb0982311d43914bf7a53e11325fac63322b5182e202860a97cf18a42aa8399095d2a169d28a849797124c83549a5956a311403a89a49787398475b800691b332042648ca691ab0dfc27448c5918a23622efc5dd0bbe155420948c591aa0c7c4624bbb8be231925dccca50bda315a13ac02d04e92ede3088af0976702942234b9b8bde2b3a5c5c54f0c0e40442ee832d28a92e1659885ef098e2aca3a5d0530e9640025bec63d0c7e2df25bfc51f1d4a38d499b4b71979a140c5de4b6ba4d6323427e8c7696c72a542f78bfe936717b42f78aa08e9708ec0a4874a834306845b181a713652d96319958e96c723640d089848f071e0c32d87510e924eea5abc37f246215e22cac54f1b5240442ca4b39888217e2553caa715a92416482887e966317bc5624b1982ae125420884f896271f9c7614b05960a32ea343c5550d0e2ac2588d5892b0e4a8a582c5ed18c92c0e89b8c868343068c0d08bfa920b24140d288d891d723ac2f6890a9603141c6234af18c664e82564c56d24960dfc6304abf8ca619545e14abb98ae131c6214ab1881a46a2556d031122907c60f88acb0be2317254bca97113d2a9e2f78cba952f17bc4854a919e1631fa547cca506fa31da540d1bb06be307253ad04f273648fa535c90b06fa23da4aec95d1b3d287e81c884c943b082c43d49b7a5aa3bec1df8efc934f36fc6e0499da9ca393c77c49938a9e3a2a4c7cdb1044236ca450ca97156a133445049658bce29724b1c0210735257646382231771254e6f381e29297047c790494984162ee2391c04b07351be614782ab0e4643c437c94ca928310a47a943dd9bee37f42e08dec87af00ac0148006879f0f5c4a083dd079e38624a0ce1f07a23f7a49fcfe11c3a0f0470d493d88ce31921ebcfe71c3a0f5c7ee4939a9ea24a6243922f23760f8c4264621a6f2188460d48e98a0a13fc28689a6917b252c2868b189147228c28684ff1279228e49c8501153d224e28084ff13252156afe836e8c37475499c840b02aa0092100ca3d24ee4b6c10081d5009a0d84a7b8e39272500de474835a802f005c5cf8861006d172698b841e806f186c32c85c9002e00dc031864310aa227480a88899af60c8a42ad07f11123ca456f89650a0221545c2488989a213ec283907f12c649144ae461b8c36172400b806311262e24a5584e88c37005c79c45c9802e00dc2e48b6b20fe257a2f4cb4f098e2d422e4c01701aa194403185c91d86405427487a3083e12944fe45c9802e194406a86310de61ecc031907306e612c4069841f15c903562f385e916dd00e649480e31485005e31f803900c6191c3ee872d01aa005c01b8b490572423c06988890b92228c15c80630c7e423c06986470fba1cb4242894129b2186a2e4c5c90572018c31f908f01a6191c3ee872d0fbe06dc9658ac900c618c4242920f154e2aec5518a589113005c06a80391692172415c80630c7e423c06986470fba1cb42188889114726dca6c922f18f9222603184851586131c30dd22f1561172631f80630c8e1f7439687430fb61cdc3f18759151d1716323835b8fba1f7c3d785c481ab005c5a482b901aa18fc0318647211e1f74396835b0b92038c85a45c9936e18fc03186470fba1cb45a490ab125115ee09684a3891e31e2250c6550fcd127604f828a885b186c25440d5802e18fc03180390c8e1f743f1872d0eb203544548b4881ab267401b801720fe03542168c5481ab) (ReplayFast.packedGroup 6 0x190c17080170b8a107c1b9837f06ee034c163868f0d2218fc3f386470ca6195466187db0e6e54340a884b1141e28fc4e7867d0bea485a348c0d3096227f2347c921123648d43f386531245184601b83fd002e27dc01b891d0a1a17b424287e7139a19546a18a0a87fb0ff4286891887fb17b42e2837306fe27744f387e70ca6490c4f442bd84ae50c41fe87b082a318fc32387e30eb21f7439686e1057a44148fe90810d221a3c19383250e4e43140a886f51ca5183e32987a724862cd22e2c6310b8a184430790b28fbf1f7c3188e111655224e79684870d7a24c406489928f6307d467747af8bda2aea3d5ca6f16851dfe2f785ed14d9107e20f860f0c32423a3b4c4ad2a9e12aca8b80f68d7f1684528469b91d226422f4c54f0ed1172631d915c8ad313ec44945658aaa2ac229cc48b17c113ae31c87aa89cf18dc8b44299862a0a6217ec2fd1f45128628084ea88e70a7c35f42658cb209921adc63711b90d2e76e8ece85eb2f7c91c4037869611cc19582f5017600dc1ad8607130212821adc0bb006e0bd4239835b0c1111ce1a580bb006e0bd4239832b09430c5c0dc8e7d00fe4a2caac435b8bea39f21a5c2f5017600dc33f864306470acc1a542f5817600dc32185c905ea0d6c2fc8e1b09420cac33884e70bd2385431f832289cf16b4052934a894317e470d80bb0cfe190c1a580b115fe10c4250435b85ea17240f880bb006e190c30385b3043a0d6c195856511460b9419f84e71bd629244ba87b089cf06e4727435b8b92181c32182f5017600dc18b867f069602c405181b9069a0b946ee8aff06b625d432387dd13b229743bf89f086b730ec0f8835b1af62d9a1adc1f116862b8c53842f58b9202ec01b867f0c860bd42fc901b0c4a188c1ad867109e64e9420a86090046085c2cb8d990b710d6e33f920485eb02ec01b85c90cfe190c303869b063a0cac338853905ea139c2b482e485eb07c44ba835b13ea191c84787dd01a61d0c61a89d902921dfc17a8a128d37190c18b867f0696028c0dc8cb9069a15ec17245c9817600dc23985c90bf2386c8cf832b215e128661d84a1148217a62fc8e1b1876236c0f880bb0d3618fc2f48cf30f4d1a6e61d81f10f5d172623980bb006e190c8cf832b0aca1a6c17285c9114707c432185b309ce35fc52489750fc11ec61ad89d114811a6e32180bb006e11cc8cf8565065607c483f8c3b0b9215a44ba87ae8b93153c47895772ac2104a2b4c1b5062e16cc10e84e7067e37ac04f8139030d139e10e85b309ce02a47624565865616b4052857689cf16cc730435b86b619544ef44a19876139c551856513ea12847188a428acb2a8c6bd44e79692230461d8c6913d6131c4f344738cfe34ea1adc473114502ee32180632a8a2fcc303854f196a23f42ee8663254d00de01b86430c6202ec273869b177615a44f8835b13ea172434a87e70fc241e43d886110646034c98d85648b93195450b435b93e21a6c33f86430656274c1ad89ff140a131c27489fd06e6235a1adcbbb0d3618fc32387dd0b9218fc97687e706b6034c329865106e6292a2e4c69b0c62524452145698d3628043f386550ca2284c6a18a5a89cf00dc05d85c909ce07cc2b48dd7132a30f43b64995806e02ec2e484e703e61baa273cae5006e02ec2e489e5132a2bdc53784e693cb265401b80bb0b920c5433f864313ca198410b89ef18ea2b8a4f7c5f514de500431886470fba27bcaaa8aee93df131ca008b1b06fe0d6a4cac67f006e0cac4e98c63017617246bd8037017619fc19589d316921944a008c630fce2b9246bc32b062a19fc24386fb095e0acc87e82e48d8f18fc80a45c9a80a2d0c3638b6711ae318c5e885c891af0c5433f85f52aaa2d9a46ac2b30a311b1e33f832b13a6318ca028b9711ae32da05dc03711aa2eec05d8b8d132a2de4390863114621f9c34a8b9f13f61b1c4fe499597762e3418a867f0bea3b8451889951cb225d24cac6430f5e27bc28f8def0b6502ee5dd8a3714022e3431f80bb142523564ca8b8d11aa4a5432387dd03e61cb487b90d91af523564ca8b8d15e62bdc5a4872111a92bb68068aec91ab39945bd863f15b6235456e4b7b94de1f82579c643215e279401b4a6f8bda2c7a4f7c7e1198a19a24cad0af006e2d0c5c686430e4226544f28c6317a22f4c3f382bb12ce49a45bd49e5862a17d430385b3043a0acc24e8dea93a73a1433b49c9890a2762451cbc513dd08fe11e8af2806f08fc45181f113ca35ec34d848513a6272431f92ed098e191c4e880d3006e273a4f2c9f1280229dc465c1ef176d230653984c714dd228e11f8b8d03e223045da89e50c76232c24288a30941279651884850943272c25089c8918307c45c68f5113be27744f289190caa23027a8c1f1047e29dc0f787211fea2eda5dac1f11af608fa4fac2b9057627d24e8c4850fc2194c4e84a71976e1f840f7865314e1257e0f68aca847f08fc4af4a41976a284c2508a0092bf257c31f8b9692bf29745a181f112be2b2a28cc1bf069d08fe5a18a41154614645e8823f1ea21f9c5004f5197a22a8c6798bd2847f265411f8f298c76232a679c7e714d2305228cc30f06561464128ce2b02ba007c00c802104a251c2520c1f116862e346798a13146e249c32a8dfd0e422902679cb8d19e6181c8574cf3a3620c745c98bd3172e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xecc1e781e284db0cac040831704da061a288c03903d2020401c831703d2190c33f834d03ee0b941a781872a6603a428884310af6058228fc67701620584278844a8a2319fc2f9915d0c4e19d4058844b081e175c29b8160871f06d443b82b30bee022c93b8a3d049207fc1c78c7c899f0acc2e744a7a71e5034a2c448d8156424a20fd3231b520934012408781de021a1fec40f0be6020465c87731822112a19bc40f24410ca63218ac7090a0c8e45684cf09aa2c92136d533018250343b9816083ef3e2c0f4c039062e190c01b81510cfe09b40f4863b04fa123407a81eb83fe07640eb8e8a83d3054401b81e7038607ac0f481f684db19fc195832283ef1ebc321901520aa43d431f8b29201e4d6c2a1854708262d2410a88f083d700e40a881bb919a06ea0f4c7af184d070e011935c837706f46d582250375059628f8e3882a307ec01b40d98386078a01cc0d90072059400b864302a239acaa2415183d607a40a88039002e03641fe859b0be607dc102d573196a39120fbc59d028e2b3c64c86530a0250c20f5d25101b105960b281e901b2169c0f181510072005c2f9860f0b3a190c2d2814717ae07ac64c814b0a22034c071826d160507ae5bf9245094d07a662880d882cb03642cd8039002e05444ab8ae50c7e48f45848af903d239143a282050e7503660a88039002e05940fb80d90dd6079c200863f0c8e1f74396832101a612149178df682cb036431f86470fba1d0c0f581f70642038c01c80d30ff2059486d41eb83ee00e424280170b76036437581f303d618fc32387dd0e8618fc4c1897920020c7c869869883ef036431f80390c8e1f8c3ee8151002e18cc0fb89570f160ca449a8f2516690ca63ac85f30bde2c2453b831104960ca419b8b3e865317bc53b83110be62c8c163c3291656078c2678c17116d07de01c80d9002e05444ab863f0c8e1f743a181e996122be43a58d2920a5036601c8ae5090a005c0a880d912d607a461381e703ee100453f86530a0237f4163440181061602163c485058e29f20fbc4850072005c0a88b7f03ee0d2c3ba41f7890a107c2e280d301c60dcc91a834b14f907a601c848512d6005c32c8b5b150e39ac5ce93ad0fba1f8c39687850eb207dc308859481b32b94200896b16aa00e45ad801702a21e2c5c381e90c7a4a545ce8b8f0c0e131c06c866117020e4c46141e992d607a484780e30c234c5c5c0459585960b3c15b81e705790cde0d2833706720b04617456381120e6a28fc24d28e1129e2ce8f26807300e42cd80630b4e2fbc0f143fd8f16018a11fc6070b2900e60a883fd0c762f1c1fe863b007216ec2b1823f094e0ff401c85e7090a147c31f8775058d147e01c823f094e12141fe85e70ca2147c546883f126508fe1fe863b007216ec11f8563861e302c715423f894e0ff40a8823f0c7e46744388ade847f00e42f384a707fa08fc2f386510fc2191c72b941d0fba0dcc24487c3095e47e41ff9568847f19442b1883f047e29ca2b1c947047a24ba28fc5471e3e191a253c72107fb00e42f3865110c20ff42b1863f0a3e20fc59984a7147d158e1fe88610072179c32188888a3f268c253c63f0bce19443f392ed094e395a1fec03910c2179c32889510ac50ab628f8e2280730ab401c863b178e054201cc2ad0c220ff45cf863f0dd64bb40f9803887fb19fc31483fc8d13183c5af43fd87fa1a2431f8f388d130ff43238dbb0fba3fc439690f703e637b479c43fd82a24a546dd864709be1f740e183fd03c518a619589d28c2321843d3460f8a9e181cab983b32ad5158e36387e08997020c3b942ad855a121454393850dd50ab626582ad169212a40a8878b283a52ac2e244cb8e420ab643082ad090a2e146bd8c27285e131c4e742ad94ee21844a88b4902a217bc80a863f0b8a1f841b98653055a41740528772895317bc53b44038eb645821a5c40f042a3c0c314834a88032b942428a8687fb1cb419484cb148a42ac5c0432989962caa193c02102b9054619385a902a228e2193c32701ae079c37580d703ce30f46134327963e054605d815083d30aec6e6415182a214342f680d703ce2eda0a8c0bb12ae035c0f38a4681af054462e860f0ac61a44347861107fa0544a02863101ae02546a185f5172e2f4c32a878281af0ff40a89405095207a406b8aca83d312a40a880e1834a329206bc0750c62510406980e101ae2e5c652886510ce48e42588c9306e6194c52c83291d72419c2018401064e0c949e581e90d111a4639085628d1f05445a146118ac60ff42f887ab245e034c0a88b971e9607c46a190d88c1f00dc00b456390c205445b344a982a226e21fec03702a22ffa1bbc37f09510b1e2e288ab083d0af6901908d0eb907de07182cf0ac64e9a0a8c15103ee375c15e41f783ee05442d48037002e0b1c31f86470fba1cb485583771a8616a4536877f11950dde31887ab15d90b1e56d8c3d1af507de0a885ed1af607dc15ece6528023ca445e41f78bda05442d485c506fe0dcc5db8d7b006e005c32182e103ee18fc3f386471afe16cc30787df1cd6286a0fbc037002e190c5348d4315ae19543f08b8b15c5054651c8037002e05442cd859d0b4e3be4928892b140e078c53082bd0c0e2fcc75b8cb528a105461fe81511462143442b891a82a30ff42f68611184e07ac0fb8485006e) (ReplayFast.packedGroup 6 0x21c47b14511815638040578f7d024e02c47dc829300a2029473f806b1f9214b4231818f22fe02740b1816709ba31ac7a641219efa380408d81210a0742c476f43fd8eee1b3a11ecd0f0cd1083648f820d0b7a140c11e83fd0d3a0aa476445038a0616b45a445038b7a16b4288820d0a0614ca2ded037041a095c2d6843116e116b69f9878b16d5147e31c867b1b85140e28188d71d910ff6288853286470c8c1fe45119d9214444b18dd70d35144634d8963206e0c5c28892470e750ff60dc83fc8a234fcc1068b6b04ae40dc4ba85f316e2140c106823d206e2dac12b897503ea14449aa873102921f0456991f88a2308340fa90f7279a1442281cc850a0632b2288cb4f0a062d42106d3f3158a40dc10685110372147a288d3f3158a083481b85370a21083610693f28937061411d9390866f055c4bf420d92e20cdc38e820c866f08344b185030cb22cac6bd8ec8841b25c4562896305c640dc2d688830b7a220c2d6820d12c6126c81b8319066e055c42d85c5195e262c0698e2f033a47a40f3872d147a1d449c3449b89361cea2dec5bd0b8a039e18f80e68b7b2efc2818bce893714cc24d8c3b05c6191224dc49b187e126c2d48ca28937018c81b83370b7a126c3e582e301ce0c7c44e497192e22b124bac337086125c681b874b27e5150e2fa831905164594042854292c731fc2818ca492a34c0c5a544e788fe038c27349478cbe0c6403f958b0361039e07380d321f21cac39690e90ea22e9c8c940e781160c6492a8185033a039a49ec63512e124d674293748f6b0b343da87330ad610b63c4842c92671edc15c93c0926318dc806492f8976130424991509247162478c492189e2104a48ec01b2a75246e03791a28deb1bd453c491983f6351c474c8e92a9923f66f58a6691d323a4aa5942914f123c615d82bf13b923a652f954b159914e61b782470a711fd615c820b0fea512246ed449055243fa46bc2a904d707b413591491c19233e3bf8bfe919b2af41548a4c919718bc81980cd29ed230635790df145616da45ec0bf06c6385a458c1cb13c6088469548ad830e060c06080fa914741d44f08b0703da2a4a44bc3f1295d224e993885681c32ffc07089b8911f02ec00b4889896640ea441cb830a062e42440c63725f921de2d085450af921ce1d9884c90e312cc819446b88a2107489a445f877611aa009c6c90ec2117c009930a90cb3a74432811902463712432ce9d225e36ba42bc32d03f920fe50e88728ff302ac05395108fbf02b40c347db8032258a3e1d29f08251ec62d8800d1f111ebe05890928f0b3f0c22f8fc88eff29741548aca8eeb233c7a288cf1cce3aea3aed07b102115ee819857a8e9718e433d8f948e7b0d7c25f473b99621c762818c868deb2ad407189448dc307cc9d146c7810602ca34dd40f167d14ce5fc850317d114a61548a7683df07bc86589d883df07bc0fa89f08a4f14cc29485271eed14ce7bc85331f651a662f789d88ab7156c44081f3111d1a460a58b368d1f26dc4d3468d89c61c72343c65f0cce0d4a26bc68709ad1a2607a898d095d1a1e07a8ce68c7b32c42828c648c230df458b46098c6614244df45398a723f44a1f45c59682140c59645ad97d6140c5fd45a58bde16922d3c54513f1021e18b81b5010d16960fa8af08b2b32c449e8c388af73c6c6124569976611322aac8e90aa9156e0fa88828aab1a6c2b48b008a8709241b8453fa7462d2226bcbfd29fd0fbe8018b0c869b0c4c1a6438780820e6a171c86105c506de0db9310865309241b7430d82a60c32191cb190d0d0b8e32180390176005c17185a703c616a4aa2853f11250b8e05d80170072190c1c382e30652135c0f393450386150c8ce83230dd60fba2a1c5b910ee35f4243921f2115135e04583190be6427c1b78a3d24aa060c12480b10182112c94e844e881b444c720432986520e1c01c919d245e078c8dd80d309ae13441b988b125ea225a194c329070f00e483f80bb002e0e1c32387dd0e5a1e9c79c90ab1ce90e1e2f986430c7e1a245be43378be60c4c1c393c5066d0d36043834d083d0e1e0ab8c5486e34f7c39e41e9881a0e1c2aa837081b311d484940bb83d202ec2a1803901b2156a2a1c0d903d2018c2d3864303c6224caa2426d8be6386c0dc826c81b307a42d380d9007207a42d485a703c614fea5a8e74869b054c074818084db17cc18b867f272e45741a6835320be407413690610a8603a4ac0438fa73605820fbc4411e7d07a60fb863b03d200e433f8e1b06760e3c0de80810a7e16b21c7c039037200e40fb863b03d219fc19d8e1b071e46747d781e2879f1114a10438f862e03c46ee8181088a528c25741f7807207a432181f7079e14dc288838f0a3f17dc18b867f0a6e417c810808b24aa54cc06085430a3e0d3a2a1c1610d1a19c491345378cfe0cac5e045118566128e93b8ceb14790f3e01c83cf036a07dc19443cf8c8600e418b867f079e0d4c1728511065614dc0c3953322aa03a425181608a6f07a40408038879f1444195867f007207a418b8643067e0f3c334901d1afa020483080a9016233dc2dc8d792126112c29b81870182503229bccd702c6044cac080c1235e56340b084f109750f3e288832b007207a418b90610102061c0608161016202a42f9833f0cfe148c8ea848f1a7610ec25d86090b0e)) (q (ReplayFast.packedGroup 6 0x1dc7e38455033e0d647db931f08450d660238fc50146027c03b8fc706b2445c13ace0111be09d47cb435986ba01dc7e38455033e4b4a041c0a11efa063c0518fb900ae01dc7e38455033e020c34f86a921e21d843c0842306b211a43928fb706aa106ca6e8fcc810701dc7e38455033e020c2374359833e01dc7e38455074d020e0508f7d00ae01dc7e38455033e1dec3bb90df01064d046ca408381463ee46a68293051a3f347db85d701064a7c20a408381463ee41468fb705263f3404f8e0100ee020c7e3405d80ee3f1c7e48455084a01747e2836706b239fc04f80a31c023ee4149828d03223f347db877b29ba43c4041c083087a37ec7e088df0ae90d667e480771f8e11541ac86b50f0206421accfc9084a01747e2836706b2380405480a71f723df4149828d1f9a3edca6e85d70836413c34987c91f2e3b7caa981d517d90d6602e8fc500ee3f1c22a851d1f7202b41ac451d86ce067c149828d03223f347db877b29ba43c420d8e4105461f3a1acc05d1f8a025c03b8fc708aa067c1ac869f0d521e743c095e4896f059c7a643599efa00a40cf947c80bb01dc7e38455033e06443bd877921e21d7c3b286ad00ba3ee405180ad015239fc7be8e01005251f202ec19f00ee3f1c6a6829105260a347df8fcd1f6e017473f84210d263e5c0ea858d1f820bec02683591c02029c25b851d1ef91636203919109ba13840b18bc91e9912de1af83e5004a0edc2c6913086b3392c720405d8542067c04f80a11c023df41ac8fcb110a550402e81130a06046a1accfcd033e01dc7e3859b05f63f04017841d0aea0d647238385045a1ee2212c0771f8e3f2422a809d1cfe027c05081911c023df403b8fc7033e049c028877b0eee43c46ca800300bd06460cf807708de3f1a04ec0771f8e3f2422a819f00d606447908053033202720c8c06b00ee3f1c7e48455033e10947be80a7015a38047dc8051005217142df81911e9a3efc25b91ad00c112de0638e0100523ee40cf80771f8e392cb0d951d0d421aa435687810b5a1c9425b45c58052067c03b8fc70d3e1ddc03084690e4a392c25bc42908db3f3417d8fc088c7380401480511f7201ac03b8fc708aa067c21087cd08d24acc12b825b0eee237c7db85bf03223a8c7a683031f7d10967e4818f00d601dc7e38455033e118c04ec7a9013a1ddc26e8469083610842124463833a067c03b80511c02118c033853b0ffe048c7218ede88c714ec425419f80ee3f1c6a683b907b60f341e083d91c023f047e18fcb0152027c053835f05f63ee473f8f7d1f9a14d4149846d1f92067c0c7903b08c612dc0298f2088db01dc7e383db1c0202a47dc83c11f860f647e583cd1f820bec7e6829308ae029c7be8535013e39fc03584b91e42014c08e818b08da0d0c8bf84210a673b7c288c5bd1f89067e03b8fc7079a3f041ed8e0100820f047e1835f07b23f2c17d819f0cf1118e03b8fc708aa01ac236809d0836108426e8425a0a23f121a1c16b21724c3a0cfd461105901de05280ab1cfe3804014819f1f9a0d0c03b842500bd01de0cf8fcd0156380403b842587aa0f7c1e48fc11f960bec7e14077833e3f340578f7d00ee063c0c68fc9035319c47df414589723f0a03bc6a50dde1a84356869f0daa0d0c0558e01015e3df40528e7f01623ee403b8edf02d64c1c42f81a91c0e3e5c12b83311f6e3a8c0ea8fbf05d649648a68f4c80ef1a84356869f0ec20d0c0cf8fcd015638040528e7f005202bc7be80b11f7210940a28fc30a22106c0f1853307da3f04a758fc90b7a01dc85d8e0704ae118a2dec16302ce3d3406093148a671a8435690f11c0201441fc8b3b2046175c7db84231c0e1e140b384f11e9914467a9869304ae096c231cf97048737ec7db414583c60d9c35387270d421ab434f8709033e3f340558e01015e3df40528e7f01623ee41f3847908ea221459d94dd0b763edc1468e0704b654ac0b1816704860cbc4378f4d05d605140ad44258d421ab40528e7f01623ee47e295671f86078c1f08fc1084a4774349825704b63e5c56c8fb6868702ac70080af024e3df20cfc5111f8202c47dc82930156380402880a51cfe00a403580af1efa0f54a3e869f033e3f24231818f0f51067e05880ab014a39fc0578f7d0a223f04700802907aa51f40cf86a10d5a3ee42998f4d02ce381c03b83431f6e095c56c8ede8a671a84356869f0a223f040588fb9052602ac7008051014a39fc014806b015e3df429995c30f523efc0c58f21018e16b42128fc509e21b0c85081631c0e0c0c7db45ad80f601e412d81631dd23eda299c0b10156029473f80af1efa14447e0819f0d421ab46a6846108ba3f0c7e2836725364afc20d84750f921f1476f84b31c8a160c8988e16833f1a9c39386a10d5a43c47dc82931c02014446f8f97260e1a4c85d82611dbe10940b1816705563f147a6819f01823d1c98a84631f9114460588fb9052602ac7008051014a39fc014806b015e3df46a685111f8611841e4947d0d3e1a8435387610f521ab4393818f0312062c7e48f4d1e4214cc7cb90bb04c2067c46f82aa8a67031c05580af2392031c25a83a706aa385a28ec7c91dbd14461f080b11f720a4c0558e01014a39fc014806b015e3df46a681270a2212e4790853308ba3f1421a90230a3a11ea299c18b06be367498988df016a) (q (ReplayFast.packedGroup 6 0x1a7c35286c90dde041c142914f016a1dc47a6405d9c02067ca8e80651cfe028c442402b80ee3f1c00184570ce23f32001c00300ba3804151802a80bb0014316819f00ee3f1c05480a71f723df429a805d097e0d7c1f283b70ade19c43018fcc80bb029c7be809f1cfe02a47dc8041000a18b40cf80771f8e353406484b9247e3f0c033812b1dbe05ac01891ed1f8a0d84a3f943d03c21b6c1408a990aee24da015c003000a067c03b8fc71c0200ac7be853502123c8406484b923923f0c02592c10dde1e3c26c8499028a062402e4145a2f6462a084c0771f8e00ac7be80c70da61e0436740c7818e0012015c005033e028473f951d0d3e1d84364802b1e42031e142805d9b4e3d32015c0050c56067c03b8fc7019212e40888fc3037e2baca73832d0ce20d547e282ff26760e32001c0050c5618b40cf80771f8e35347df80031cfe00ac7be80a7015a38047dc829100ba064c0cb8f4d1e4212e47e1961b2a3a1a7c3b08aeb29ce0d547e289211196106c084405d9c0200a40358005033e449c46f81d71c2500ae7df819d005638040548349005638040548fb906620a440c680031cfe067c03b8fc70a6a01740898123023a3b7c8588f2080bb01ac85b8845108207043fe402b831a000c73f806b000a067c03b8fc700a200a429a8127001251f434f86a50d921ea43778297064a38248a78ef51e9a058c790830523a5000e0cf80771f8e027c05180a11c023ee47be8331031a00240018190801314d4093913328f9001603b8fc700ba031c73f81451f8200146a6845708a611447e68fc31f8a12cc21e9296800b031c73f814f1c0202847be812700ee3f1c29a9125028a3f040638e7f01423df40a78e0100ba01dc7e38d4d000a00ac0168edf1f2e00247e681a91f861c7c79084b5117906a60a28fc1018e39fc0508f7d0146053c700805d033e12e417d8f21110a062c3004009800a0024001814f1c02031c73f80a11efa049c03b8fc70a6a028c7dc805d033e0a4c39293130ef63c8486f84b9074e3f0a0c8c0512b860ff20a2c14f1c02031c73f80a11efa049c03b8fc70a6a028c7dc805d033e533c35286a90dde1e043928fcd032202640d783310351031e0a78e0100ba01dc7e381f91f82031c4a583830289031e0fc8fc10482031c7be80ad1f72053c700819f00ee3f1ca8e8f530d3e1aa412b826104b61d6c3c08f971f6e45ac82b8fcd0b76175c7238fc483f309040638f7d015a3ee40a78e01033e0b447a9825704c2096c7cb8fb7009a07e2168c24100ba031c7be80ad029e380403b8fc71a9a252c0928edf017e12e425a83631c2e04247e14241818e3df40568fb9029e38040cf80771f8e106c21084291f8a3f0462d85bb04823f3422b8293070a5474168869e870b053c70082a38226252c09285028483106c02e80771f8e10847e284ed1a9a4a5a063c14f1c0200a402e819f00ee3f1c29a947d024e1a8435286a90d5a1bbc3c08e091e9a09047e082a30836108406342a3833e01dc7e387c900f211a476f84510a2109060a78e010052067ca3e86a90f021a8435680771f8e14d402e8429232211ac3e48532829f01740cf80771f8e027c0538e7f1efa14d41208fc10852053c0b1816b02ce3b7c7a685bd0b463f1426e84510806101a0a7c09f1cfe01dc7e382411f8210a40a78fc3014e3df429a805d033e464435886b50dde1e042348099231609d608e84b91e4109060a78fc3033e0f940f1414f813e39fc0538f7d00ba01dc7e38d4d04823f040208275083610847e2836109da316c956892109ba3d340b381890546053c05a8e9a8547375436e427580ee3f1c22980a71efa01740cf8c490ef61de486f87650d5a460c041c09f1cfe029c7be87c91dbe01e4041816302ce1374121c5a31e9909060538f7d013e39fc03b8fc708524aec624420780ee3f1c95d845e82133ee47cb827522261a4a063d5311f89020e3e480791c9214ca02ec0771f8e3f2429580771f8e3f2422a819f00ba3f0c0418e7f02123df405380ad1c023ee401480151f8a108423187cd05464aca00ac0a71c0200a40568fb9040e01dc7e38455033e005423492b30ef2237c35687cf04ae096c1214015815a3ee40538e0100d6015c03b8fc708aa067c20d8429083a3f047db8361051a10542dd80150e1a439438890f10d724a84a8e81951e42044c9928f4c802b096c14680570482497c0e480151f2e53dc98f8423032a06647a680c71e410426035805700ee3f1c0cf9619040e01dc7e38455033e0e1470080a91f720a441468fbf1f6e06443bd877921be1ab408494e71f89042603b8fc70bae10743498f9703aa415c0848257060612dc03e441d883610a4a6e83611f810e160c780771f8e11540cf829d0ef61e7c234841b084210a47e28fc12c164ab214ec029033e43c4a3e42079f9a0a747dc80ad1efa067c03b8fc70fca1ddc3ce820686b3437cada429d80d6015c03b8fc708aa067c14987252c321dec3bb8f7d21e21ea42df80a703323d347008f212c365472041c05d1f86015c7e4819f00ee3f1c05180a11f723df40418fc500e20a747e682932c310a767e2835d01423df40518fb9013e380402b80771f8e3f240cf85fb053a0d647e0429d88aa00bc235841d25661dec3bc829d27ae08b43af8765051a0e143dc8e4686b33f141ae80a11efa063c0518fb900ae) (ReplayFast.packedGroup 6 0x22b2090cae5041627c208dc12102360b1a090c7a70237046c01c8b4282371c8459f907f09aa22da084c52913e1010e02180c102f203da083c20b000103fe18c808b09360dba06cd25f005a4352066c6370489031e08f8de4817b492c3db8735059218643b640b9913222cc0f6888a813702f405c809b14ba2d0c56581ed0dd62e5a04dc0bd017207bc04d8a770dd62a1a04dc0b9017a031c0f781fb056a033458485290135033605c80bd0909031e4e489f0817b02e498c81fb0b363adcaa288a700c6494c1708e0b017a17bc9e682e30b5207d439a8a391a72196c2848ed3148902f615a88cf1c5a297205cc2b50fb207ec474809b85c23ea204bc76d0a7d020e30c94ac804f06e433f809b0106025c80d8e1b062e491c20d87af044a22bc191825305ca0364040848d0226229c2dc8ce319fe009c6a38d6d045a344204dc48f013502764fa82ca813717dc2f982ad0cfe198c04d906102920c5c0dc8081030e034c95381fb013a02e42f2852309e650ec9ca83ff086e17ec18e80bd018e275c4ea89cb0b8642fca6b40c7818e284450a8a1303ea149c80f40c7a9ae1d143a390670f8220440fa85c714b502f64f68b49138e277c2a388f105e502e605c89db14ca286447489f314121d7417b40b980c6223c4f68321140102768308081013a02c4054844909e202e49ca833f217902e633f9357067e37c42d985b914a619ca04ed06102aa0c5c0dc8081030e19fc1a9809d0272421c39f80fa813b02cc21b91d4813730346e140978bee39f2041c31703f6022c2fb84cb0a6e0acc03ecceb050d01e633f934880ef1aa49624065839a4ada02ec3612612414202cc3e7207500f6017947c806b109ca74402b87aa078a00ac3e32375004e485859d1229001620d839480073cb45564001802a000473f809f006a000473f809f1c02028c7dc80031f9200547be80771f8e067c0098fb7000a09dc46f80652c061aa2009c05100de0a34b0c4005800239fc04f8e0100a2028c7dc80031f9200547be818f00ee3f1c2978455000a18ac3168d4d03c2093c4bb82ff1e9a3efc03683312a4900060018fc9002a3df403b8fc70a5e11540cf806b005611a43bc87770efa1ab43778013035a01e400080291b2a38040548fb9054a01f2009c03d1dbe00547be801302c6059c121402b80ee3f1c214802b1f8100f603b8fc700063f2400a8f7d0a5e11540cf803102d6020c7e0802b27c601e2015c01300ee3f1c20d8421255a3f1200ac0031f92001405080ad1cfe3ee400a8edf007a1b6402c825704b600ac7db8f4d032a07841278169017245c202cc03d0d5e028473f80a71c0200a400980771f8e471447c807b1f823f1420d92ac807b005476f80a11cfe029c700819f21e20494a8e40158026000c7e4800502ea3d340ca8015007a075c0ff403d814239fc03580a71c0200a40568fb900ee3f1c0018fc908aa067c46f8f971c82449c13086a105260a343568fcd1f6e23e403d841d1f8900560568fb9014239fc0538e01033e01dc7e380490096237c7cb8fc11c82098488991c48027000c002862d09ba13d4009816300ee3f1c0018fc908aa0014066855f02b63efc182819b1f6e005473f809f014602847008fb91efa3a0c29783310dde06bc01ac11302410056002801302c6157c7df80cd02b60c147db80031f92066c03b8fc708aa00547dc80ad01523df47008051053a570200ac0050026058c066815b060a3edc037855f1f7e0a5c0018fc9033601dc7e382a104b6005470080a71efa14bc02e833102d606bc76f8113007a39ea00ac0771f8e000c7e48455000a18ac316819f1a9a01640288029224e3fdc3f688df1f8a10a44658fc0802701dc7e380031f9214ac01a8f7d015a029c0098e7f00063f2404d8097013a118c7e180151f89026e03b8fc7033e000c7e484550a261e843be846e806b01dc7e380031f921154002852f031e00d479085130f4a1bc408e81aa810710a49f1919080bb000c7e4818f00ee3f1c29784550a2d004e03b8fc700063f2422a800501423df42978013006b03240c781110a26044c3d286f10355004e03b8fc700063f240508f7d0a5e027c700819f1e42046c38786ed0dd21bc487880130f02533c02e8fc30e4a11b2015c0050c5618b46a6825704b60422001c00500ee3f1c0018fc1005600d470094d10d3e1a9435487610d921d6c377878129d23f0c25c8f21018e0a147df8f4d261a065c0668edf01063df40ba84dd09e2101c7e240838a6a453c2358163262a3f1201ac02b00063f040cf80771f8e02a404f80a7006a3ee473f8f7d1f8601ac21484b91e4214d4029818b068610ac76f8fcd007a020c35786b10d9a1e34377828509b21c3c7a6849902c647aa041c0771f8e35348c891c502c6059c12b825b1e9a3edc17e80fe805700ac0538f7d006a09d47e1403580063f0404f8e7f006a01dc7e3842929d21d8c3b286ad010500ae08980050056026606481108057000c7e080771f8e38040158fc30236028473f8429040d00ae25c894a800701dc7e380030136026422b845308a23f347e18fc505f612e4790802b020e38044a580bc820f3efc0cf80a9014e0f947dc83491efa0cc45ee40bd800a18ac316819f1a9a38040838f7d014202b473f8fb9110a00a430092cf017a095c12d8f4d021325dc7db41079c0201dc7e3853500ba)))) (q (q (ReplayFast.packedGroup 6 0x45a08ecee7000e3b9471d8ee2822f045c63f890b09923292063c4231e460b743418639065e49c42cd8929018e3e5408bc1f30a8a045c08e831d032207cc32082b90416401a08bc1f311ee2e0462186410572082c08b411d83e6151408e8191918630f45b980df24964994151411d84ae040c82c88eb032217ec0fe410384160ae432081f30a8a037c7a0938b214e1c0439c87bb0e62014411a82db05ae1afc2be87b30522040c230857910a60aba063c56f1e460b7463f890b172e037c10584271e460d0410e811d024e3afc8aa80c6884f1a0c5e041178bda492c3d687b70e6e1c1c39a82db046e045c9c54425803e0064832936888471a0c3258f2305ba2a2459f88b709a61324595892903c510869a28dd2883b3b541e68ed8880f110423d435586aa545a009c013121d100e57e8dca87fb2cbc4c7822d044e3b2a1d3ceaf1b5a089c759438d9bd602721c2cb97268e2e721bcc4871099031e0638f1086ef241c43c8949117d0b3632d8bf50e6a31ba151c2cd0c3e0a8a1b7c2a900b6069c11c907d221d0d5600f83930fb50d2e0a985650fde452c2f994710cda17721a4c2b90fee47a21a1c5450b490cce18c8c8e864b151485581f30b42499a179c4890e7e2bd2163cdbd07b63bea13bc50b04eb038c133c1f3059e1814216873284bb07cc04e42458bda14143d141a389a606a20b6c8df013b07dc1099241140e084c0fb868302da276404e892b048a27c444680f924c61cc4243864b0f6612ac2cd8b6914b905b6109809d1256218452a816d0346223492081f794ce02740fb416d93e20914069834904260274122886114aa05b4522825d01f105b60b682670e6a084c4f8809d1256218452a85070c6e035c53386831776196c32a8651142e18a4531416d848a034c04e892b10c2295428387330dca05b40a48213062a099c122804903ce218452a809d1256141c4f88bbb03fe305482d8a1684cf18ec5e3821384262594109827704ce084c4308a55013a24ac51281a513e2141c12280d3062209d461b82b7140e0b2c9b0873305421b949ea85ce84ef1a6452e427586962eea133c09d13e228944308a551256069412280d3142e43e43968751066a0c7c503421390c229544f8809d1256141c12280d304264d3450b421390c2295404e892b048a034c4f885070426298c3288276842727c404e892b048a034c4308a55144a0694283943302e601cc9198149058e084c4ec8311049648a42c0830b056e079ca394213848a02744f88a2504ea2234075807310c2295449581a50a0e034c03a82671472194c1098a4c858f27c404e892b048a034c4308a55144a0694283943302e601cc9198149148a24f41b982c713b201d41338a390ca61dcc52642c7a4520bcc2c0409d858e02745dd42c7940e27c412280d323d2419c1638a17013a28e431b8a5924362932163c09d10c2386412280d313e20aec32a8bbb20f10976263924114cd027612280d313e2218452a82c7142e281c12e888d013a1cc439587c121d213545338613144a0c5ca80832514c62914199831d0e9607f44ec868b14b90cce4308a5513e20914069888d0c262894a808a630d060aeca408fed13b10c9612e888d09320d5212ec86114aa27c412280d3058e03c452284c714ce08345038a170caa0274395872d21d21d449208a25063e039c8009489066609744ec42c790c20b1c28f8a66858f09144308a55098e291407884d511190a4e32f958b1f3d09169178861048a39d45334245864a29144308293144a10bc52e859b0b5e281c53085450c8209141b7892b058e0d0a1b7c9f110c229540d294d90e5a1d4419a831d1b6e293432984e6858f21841068a4513e219541638a390e961a640f78c1485270a4c1aac861148a132452a4349a3d2281a1a1c51f142d0c96522886114aa0c8e26281e281b308b406c42ff831a44e217ec50906ed0bde44b8c72807b0f5401e42f381864cd2176c4fd181d0b4608d8b4a859325bc0af42c78c6626fa0e2c68503890ab62fa859e853319fc14c42a5aa122362151c50916ad0a7611386f8852f0ee4450414b81c611fc0a58c1926e248aa149d24111190a061bc81e284ef5224503427584ee0cbc13a81131bb509de52a82770992291213bc32f04ea044c16f92c684c7141c1308263288509d653381f7807229720dec1bd0d0a044c31d91bb0a82261c85881f705ca24e45408f12848b297433d909514c215145dd89f1057252b40f381ef048a19543288a171a86298a122ca5d0cf64254530842f0b362eec2a28a390c1229143908e19291222ac47240cba9ea42bc5c680ca84870b04611424199562e4208ec341043a3794091811d1b6645546e342078c0e39ac42b41f9a37631da0f0c48709ad07367c88c1e8383153c6f782ed0bd255cc2918fbd0826198c49241ad98363c340d68c09288e2d2a0d6cc091e1a195430c865117b633045a583390ea2350c39693b08357242c2668c7e8353133463b419f86f617b42d581f325e642aa0cdcb4123d22e420cac315191d064e33f92c883231afc92492e0831f32d484d8282819718e429091b1031e064408880cb00424cac25d4191898254142c39342831f22541964115822a0d0a0c4c8ed122505d64ac89c3137625b4599892c8173156c05c4169922e23440d288a282ab23a47d8414f8cd2189c1834145813e) (ReplayFast.packedGroup 6 0x160c79182dd01f218e48988e3d01ed011600486830c9616bc0638f2305ba01140f1804f00b202a4a57927d00d2163c055801b083a085c06f82211dde0f3477940598d06192c79182dd0c72016463c8dbf0d06192c2d781e31e460b740d54059809e1a0c32585af03c63c8c16e8639264a01f407c805901722e940fd81030a82044411a80a50b0a242c4ae805b122e36c2081c347046e16141fe40b99e460b74341864b00fa16bc0f180b90346131447940b9834623fa02cc5af03c60e5402c847b15220b1a02cc3b50c7202e402c82370b0624ba05cc4b90222322c34793450b0a02c41fe40598c7214ec08884930192016425d407da3563c8a027cf2305ba034c9179282808b0024063804f1e460b74341864b0b5e18e40228487245e0de4aa785832a6d01160f98f2305ba03e426f80450e520e546de858f1da9011603e8f2305ba166c0f184df008a07cc07c86830c720df45c084d316662a3c64287f9032a546a03ecf2305ba166c0f184df008a03e42cd92f503e618dc31c84d3059e1cc43d987eb03521fe4820951a808b011443e404f83e61a0c32585af0b363c8c16e863903c6016c461887d057238dc488803509be011647b8a6b0a16099a01ac54f076a121c91789932a9e24748989461058900260818f2305ba1a0c325892907b6040c341864b018e3c8c16e80f9008a00249928035013e225c1f983eb00fa0874027407d82061a0c325803507d60fcc79182dd112e027c0049325008a031c07c83db00f9013e003842b0592108a01acf2305ba00249928045009e031c07c83db0c72087408e81fb07fa0cfc6448111003e008405a84930192093c31780350ab202e42dd81cf024e0d44051895c824f36b41118eac823b3c8c16e800907b6031c07c82b3023900d67578edb006a0bbc4694035806a36ca090c121168d047610d8110806b049c75f4009808a3c8c02780c705ba03e41ed86830206192c2cd83b90c860cbc01a8865116e234c87c82bb0e621ecc382800904ae0474003821d035e0f8c1f38239120e22fc1058db31dc625047734239800e07cc11c8f53019617b492588f4847354b411c41af800e219421384bf09820ddc23e848f0a1e06bc6d98d9f107d06be15d8f530fa6032c60c88ee823b3c8c16e80f90d0618e413e843d04f64e6205ccdb504463b32004c865077207ec05c8db11d7a3a7c0c58009014a3b6429a84db0f2206ba004cebd03160ee41eb90f30012231c76c83e7084d00d60228f23018e0b7407c83db0d06040c325809f112e0fcc1f58007084e01f40fd82c9122e3b5476b8ed91d5a3a7c1c1803480fb001c12b821d023a10b421b820b12d5011605380c707b63c8c16e80f9068e01140fd843c808b031c0278f2302061a0c1ed82dd01f20d1c10d815b00fa0114325859b077210f40f38f1903860e9c17b8007174a508c1a08ea11b66047c501434181f2082c4b08341068a0db445b8add15c2100c1bf82271b790db616787310f66492c60a8b52868b17b45cb434195b62dbc5a68c3d0b4d0bde791868305ba03e41a3843d0c7209f203ed151014e086a022cf23068e0b7407c804503f6029c21e4045808a12fc2478f23125e067416e80f90d06192c351836d00fa027c44b83f305ee10dc4ce8baf163a5304625407d9e460d1c16e80f9087a3c8c16e8a350682028403e4341a84602bc1fa407d9e460d141a385f700f9011631c8f2305ba1a0c32580f9068e0d141a083eb0762086c21e81fb088207fc162804508a22eb431791150baa467a228cf23068212cc9ca44418c7221c49ca443d843a0ff210dc01f268a086c1fe404f9e46031c16e80f907b6013c0814437934226d44b489550572032c5d28996885b368c5e18e3b0ee9108e0fd891710f63b5c76a83831db10b260fd8da3118e2f0c3ba83830171013e791821d061e1a0c32582dd0c720cac9ba84231b6e07f40fd82c9009e1c52213d325084d10ae00381fb08563b2c76c88c71daa3b5c1c1883e8857245c534820b1ce1109e61684c0809f18b431582c3058248fc1f583e307620ff49b480a3009d108e341832b13a630aa1edc0c71e460b74069922f09bd0e16247900485af138c1db42af87b6078a151c3c903c5045e1bc80f881bf3b9c1e68ee2819714240f985ed06fe1ed2063c0c7022e032c06f409783e6025a11bd151046b03249b340cb8d06425406586830c9642542cd8f2305ba18e411a88c91b860a8c8dd8373055e08dc48542af8c72192c2cd82a303c6134c652903519590a8e6e181e30346242c53582379f4e42b446942358d0642540f18f2305ba374411a8237098a23da11bd09509a6078a11ac1a31205037e06386830c9616d411a81170d06192c2cd8f2305ba24a45ce890f1966320c62b81f301be24cc5644235822e1a0c325859b11922e746598b331979045e5a38683212a045a0dec4cd1655045e79181e305ba22dc26684d316562cfc0de922e818f031c2b781038d0616d432540c788463c8c16e86830c720cbc06392710b3624a408b8a8715662b2c44f820b01be15140f781032716232419d872b17b2064615c86410e6e1d3467e82db0afa11f40809098822f3c8c2cd82dd03da15bc08b8b81118617341c2411783da190410594490fea1cc43d98705268e08dc08f890a818f3c8c16e80c708461a0c197864b1252166c1f98de115fe)) (q (ReplayFast.packedGroup 6 0x121c31d8c1f1d36068c04293fd0525047e9bb922905860442087c63b090e00746a19033021e4ce42a991d4821f007412580f7012a121c25684ab08ca505431583610429007600e80898cf60222059c9c112d62ccc4ab4089812a3fb407b8dd080430024966401d803a005c04a867f1fda008406b863b090e40cc0ff801d012a005c33f8fed004206f406b4021803a03dc447872120fe4e7200ec4870c76007483f8021150a486c90f88552066186a010c01d20fe1c8407b848700420b9c04480af0166165420b8189095a04a40538f2f023e3872044c01d0112043c39080f7090e18ec23d9255145e49dc51e80ed1c2e05841c583051901043e0588089803a008483f872101ee02cc2ca841705ce3e1c0448188816741fc24385f7011629d422540899fca2f940d38cb08043007483f872101ee18ec5e3847b0b2a229c2dc82e51fcd0076044810f02b21c840938393003a0a84a5981ac803b022400e80210e42056c8dd819301ee101c917812b0165064e044801d021e049c71e80952501056e044810f024e38f41c980f7090e12fc8dd835f07310086044810f024e38f407b8021004a121c91784ab209a1cf20acc2b3037e064a00ec089021e049c00e80f70042056200ec01d008e37d2010c02106aa37d20acc089021e049c04f8393014a009407b81e3090e12ac3f9835f127d049e07b84870036007c01182c1095a17ac34b9048821f022404a84870c76043c2bd8159024e03dc243863b013e056c3c380a5110e254a0adc09f0c76506c02380a11d264dea0acc4870c763c6c255941b1f55049e0878c29024e48ba087c5f7021d049e07981ea821f03dc243863b2a9e238c25540dba8e20c9c1854089812a022433f8fed01ee121c3b44099815a3fca044c72101ee0b9c0e38127021e0b9c39081c7024e026404480f701b6056c3908127038e0b9c0ac40db8d1a1c840e3812728c2036c0acc0c102b1036e34b87b081131c8407b84870036006400e810f01124ff474440998e42049c0e382e72672026406d872101ee043c2fb8b0e81b702643908127038e0b9c07b84870ae6043a04cc721024e071c17380f70c7608dc315953701325184346810e81331c841738237267226b409381c71e7a3b0411c809f013209ec06d88c504a909ee3488afa84ab0cb47c2409985ce21fc04c8db884730adc6908e5f12b225b44c2897b063e1cbc8418f8503ce17947768c28846f1c8409381c705ce03dc3d880f703c618ec39082e7038e049c243823702b2287c1ec8f88846f18ec39082e7038e049c2438f87015637a491781e3143e0f7c7c4410f88f616547c340f7821e3ffc07b415988e23b0207bc1590cfe08dc8dd8391021e025431d922f191e03da11bc159021e08dc172829881ef03dc0618bca83c3446c14541598e42043c04a84870c76056411c8039002e12b40f080ed191e198433581112a4108e60ac823723760dcc65f8239233a2c1465f863d2a8a2d9211cc10f0ca6195411c8b3715f6486c29182f4847346748dd8b0507220e241b9848728062e8432886550a8a47a4398872d0f661d442b581e718122f6c66094610579056611b810f23764c641c88389233a121c11c8b45160a300462f890d1732329c0d382b90a0a420c5ea9403297241e418e865302b2325211ccca509aa242a11bd1bb021e121c004922f109a086e1f191e4821f043c8dd41d9804605d20d7c65b0fc21cd481693cb0f9505d62fa855702e9043e917863b012a043c64785f50712121c674907f233a152c7d582490cc206ac33681591e11066e2fa81ff03b205d612481aa821f025483f848719d2086c08783ef0c7605d48d586bd1e36309432f8c2a82eb121c674821b021e05d41f7863b1e36025461282b3079505d60878389090e33a404a82371a8a121c0ba86bd20fe0bcc8ce8721046e086c1b980950c763c6c612865f09d6035c0d74175a0fe0bcc8ce87210aaa08dc00f88db0436035c2438ce9012a18ec78d9097184a179432f922f2356034c32693190cb61b9c39a82390766154434b8597056e30242cd82cb033605d459b928515f508e606b8373035f55140d7423787123eaa10dc48719d218ec8c4410f890e33a431d918920fe46746ec8389090e33a431d80d7021e0ecc1f183e5085e086c19682b3254e23f210dc42502ba08d2087d07f233a37641c4848719d212fc0879377043608d601294612089086e24384bf19d241fc04a863b2bfa309491791ab209a0cb41598686837b013464b41af91b6318c65f8c4f16ca32ea0c4d1d503123f92044c095090e17dc0448573009209520c1c0ad030506ae20985e0835317d404a956d010a2c549ff8946834717d4243863b2452092c74980c10086385c61441a183de2b2a0caca27125a069452b41278342241208ed1d502c1045e6048cb126de271206fc88f18f5031e05d8c7a817302a406f80b9014e031a081cd090cd1037e18a830f20220c5c04f80df015202e484d832f042e007c053833d0222397c48b8fa91da239e478e8f710db60464018818b23e1037e06f8317123a085a06fc0a7015202e4063c67f06a502e600482e480fb23048e2405b83a61b7a02cc0f9013e029c456404f9d4a4f32022c2d7022d002604e80c70012011479182dd116e0164027922f03790166341864b0b5e078a027cf2305ba1a0c32580f906f2) (q (ReplayFast.packedGroup 6 0x2c42380bb10cd002e042884700160174411400b80160214109400b801607b4417400b85520244436800b00da01ac03782690e2e1c6c83386e523fa02340ce80891cba01c416788371066034c04792390085023638c8755221d022604882a900d601bc134871b0dca47f44308b3e80e30ae4035806f055207b416a405d90da0224430805d00160214036807100d60234415882510062cfc414847f034a1282046c08d00ba2164036806b1cba024c371883520ce5362049c06d00e201ac061408d90c20174005808500da01c4403880d101647dc3cd86e72151017602e886d001602144308803104a2cfc8fe81a50dca1d5c9058db680bb024c436800b010a01b403580cd107219ec07a808d10760c4402e88431cba038c7ec408d819a03d4283808d10da19ec41c80930c7247f4371906723d253640699239242e20f207ac86d0cf6218441c80cd012601b40358bcd062203d439986e51cba31dca048fed02de05c207ac86123d25364a048c76819b002c066880480bb55547f6805d0119033615c886d0cf6002c6db85231a76192c18e906d0bf64cec2cd880102020e842c388690c82082c16c87bf0afd024e00582eb1e110246005880e811f1a0443140438a8212c425680a5204614f48e787f0801721b4042886100862174005851f0cf6047c03680710ca6024427d808d0412033431b8093103a20c40478832819b194c03680711036209c41485f101e9024e005867b023e147c04884fb011a08243298093103e213c2f880cd102d024e31b867b0a3e024427d865300da01c48fb87950f32419c3ea8823289217c440a409180da01c44108837167e214427f808d041231dc8fb879520ce512440c408f8be24dfa021c00b02ae047c2188b19062618e433d866908b602341068489008630ca005cc130016024408f811d012638fc31c8db7011e073404084128017047431c800b0a46023e9b98f910831002e08e811f012219c40498e3f0cf618e40b1800b011e01b40378523255e3d5c8dd820d011a05f42ef8f3b22ba10e40bf8f5b0d763ac2049c63900da01ac80882530bb2175ca9484ed0102396c73484b30b3217447314091823a047c31c809104a6175ca1d81fd0bfa54a2048c11d02b619ec31c8093012201ac0378c1309e213bc85081610d660e3c3e1862f1c9a03042dd915d0ba6001c0bb8e8d1cde1b44987411d8cf6047c31c811d024e215c038806d00de3d6408f8175049e07547a490111e9e19ec08e86390ce2404c7b4817d01463d0c7af82210a5a20620bac11f023a19ec31c806d00e201bc0fe81751eb23d94808824f20263d3c0ea817d01463d247a18f5f04420cc44094175823e04740adc67b0c72049e0bd81790cd20234917820c823b01ac038806f1d0e1fc4127801f0239047e18c8639003a083433d808d0cd103d680b91f6818747dc3c98e5c810b0024436405d8a0e1414404403580ba31dc01a839e80bb134401a81e280730c642a18f6f06e100d6171888f007202ec3218045006a03dc106805d17722cfc63b808506fe2db46298d7b279e194c32a80c3188d02167b08ca880bb02ec447805d006a03dc10680390632190c0228631010a17b408d80f50caa305463381e71fae40b43c18c0281eb131c2f6820d0072190c5818c670ca631b490d8bbc810b190c16882e316e6190c05d888f008a0b8c02e8035209618fc32380f7010a08343ee8931007235ec63386531466030e90d8a0c810b02ec1718c4317c630f453782b90c7e195c1718039063218c4375864703ce15743ee87e30e861f5c3ac93bb176211fc90d8c4c806b0b8c01a8aa90c8602ec4478045018600d456785ed00724ea404284c706e6194c32a91bb1516486c55540c385c600d45508ac113663d841b9837f03f1017632180bb111e011417180350c6217942fa85cb00ba2a845608ab7284a296202ec0bb111e17d42e585e50c860114171805d0186194c30b8619157238cc1b9837f23762aaa061c2e30c8602ec44780450bca17d42e5805d159e0216282889080bb2a7c53d8aa50ca613ec9e740458c1e17d404d40438d12518201ac0bb04ae0096321809a803b03dc04a863b003a17d404281cd006a41fc022805d264a00943ef81a9011609c45f395731ece06aa012c05d006a41fc00e85f50c7602140e6848701ea03b402180251c2e0924614405d812a00d400e863b010a073424386892672516c07680251c2e0ca40ba4045812a00d400e863b010a0734243804500ba1a2499c81d9004a03b4a2d405d803a17d401a907f0c7602140e68095090e030c02e84ae818703d4076804303c2009202ec045006a007431d808501ee06a44714045806a18ec2438a3d243e462201ac01d008a264c71e80f70c7602140e6854f0c0e198401285f523be030c01a80250c7601746fa4045812a007431d8085039a121c7848045237648bc08f8e92808b03dc24380450959047e8198557055901761c9805d1915043e31d93c90039021600e85f5010a19fc70d8628810b00741258e6b01ee0254243863b010a17243c584010aca40cc9fe9471076e0e4ca1f866f023e130a042c01d049617d404a810f2ada0214914830b0c5625f2042c01d021e486c07b872108f60224735800d0b6241fc1738257010a18ac785821506c2414403f88e6810b043c0a9801d2436076404a85f52ada) (ReplayFast.packedGroup 6 0x7400bc05d18fe004c430805d0236190c01a801705c201144b389b50126249a022c4c701c62e2452793b31941005e4308621002e190c009804480c70b044cc4035806a009418980170b76058c009864304ae17d419b824b1cd601fc1448f190b6655241708dff03864d147ea8e9500020a540e791071c3e00fc0cd834b046900d60128861006a062443080350026190c00b8ec316223ad431f80451442018c32387dd0fc61cb43ac889b167e22a45dc4063806a083458940258026009200bc013002d00e61ad86570649009e0fd81548027025c0a880bb0072004c01381b5018e46749ce4027804e004c01c8097010210c405d8c91062e4a34043818102c2033c060820d00c503061e78e1a810f009c00983170072025c0408431251a021c06080f1018f009c01c8097010202ec1068c9100c7018c5688b128183004c5d594a4810f004c01c808101da03a406f408180260c5c01386430cfe031c2f9901d20be09b417281b920c20204043818701824554298832b029e0d341128165097e175c30380b103d2409422340c782a2025e01c80c70026035419580f5012d035633f81b501a9025e0098097004e05844cd40f58026009c29b80f5036a28bc944925481eb00e406340d585660412063c01d018d025e9a280368073004c0dd801302a211dc57f4013802605c4013803902de03d42f9860f002602ec45d83b9012e194c8ce80bb1726190c0ca4013802600e40a580d703ce009c01c816f01ea17d430780bb11760ee404b86530c8618c45c99545035e1eac37580d4802721840b7812b0c8619fc00986070a9e050c0e04013804e00e41dc80970ca602ec45d8b930026031c08781988027190c31886950fc2419c00987cb172e498c0a341998c8607c454b919d054905be01c81c5004e02ec45d806300720ee404b865303322b44589919d090e05bc06b41998176018c01383b9012e194c07b80c71d8618fc3f08c6302970acc23a81bf00ce1b1a095c0270cfe0c3c195812b029619d43038250829704ac187802700720ee404b86530c8619fc5c6801901762e4c45d814b01ae17240cad54516621f820a5c1fb0257056437d864305c900e601c80f58176009c33f89b91926046c5c68bd30e42052c63f4039817600e4a9381e30c864e7458884d1090e378c255922f204a256c8aa812b01e9064e1b18bf680732184a938027017622ec0ca832b032600e42fa8204807319fc05d8315004e2afc0f1864300c600e454d8b108327009c05d819506562afc45d952703c6064c11f82f0832b078c7d7867f03c602ec01388bb0cea181c6488193062a19fc46a419380c62b4401cc4d10921009e2918e050cfe009c24b8027032605440dc83170bea0acc03f81e10071064e05d867f004e37bc5c98e0510c2125c06b940503ce06540f88a290325065633f8e05004e125c06b81e710c202eca028def1726190c18a85f52aaa064c3d58bb9098e3b0c58186ea832718c40d781898caa288c5e640d5868a2dba013ce05004e066405d8861032603540a49331032a018c06b81e70dd63b0a06ac1931c0a009c0cc80bb10c219fc33b831d01aa0c7405d8e05037206c4069922b17a5035603180d7280a06240f386eb01aa2e520c9c0271c0a064c0cccbc70c4a13d41599261094647fa0c9c0bb10c22cfc2638dd9164d009e70280bb17a22184318867f032606540a48027154617e4424820d0cee196c18e8749031210cc570418997a218c432d874900c61f9ca6b8b52804f064c18b8063004e3084541832101a606e40408186804f064c70280bb091e13cc2058bd100c6218433f8199109208340dc80811972009c3f081890e4506660c9848f09e610ec013419589ea13dc24a8c9c8327123c7028f0083134d6c5c9417f833204020becae7041627ca0bdc195197e09041058b5d034a25b20bbd44924ae443a0b2c31302c905d60fa80cc82e307ec06b416f8c7640cc7aa9071095d00661878e2b06563814218815d27ca00620adc94512b225ec4e1826b1259002e0059186827b002c3e34127801611ca08fc00b04fd04760059126820f002c86841018016377a07fcdb9027a245207acfe30792387a065c37f03e617b4065861d0c3e15ac30682fc81b71b5c1bd8610819b17bc3b640c9992603240668c6d098a025a066cb35012e0ee4004842f0b3603345c38a4d0b6a067c5998c4d19360e4c30385e9049a215a066c00917e21c846468b35085e166c04b88fb149a07cc1b7801d1579025e0668c9f012e078a036c2cf0cb21cc43d9806c812f025c59a8901193253d42cd8c93149a151407a40979926323404b800901fd025e06d8c9b0bce52ec59a820d085e166c04b8a4c81ff10bc2cd810081b7036c07f40838cae020a080cb35149a07cc5f8919d003a313415a81fb119a34d412240ff966a32642a2867b0c96166c52680f583e62e1c15c90ab041652b439586570321036e2d78ba8819b030c05d8c928193218464640c381862cd41d68c931af6084a061c2e3192501be195806f1269024e10e810681230afc153408f811e097c1308d58811f34c412d8d32811b45646e9408981924542042c3c103c501c61de81e28033057c0ae801901b501be03f84ce80db16849d7406b81a603fa021cb2112b201d453c400b80d6010c005832f004901ae00e88670016017643080348087))))) (q (q (q (ReplayFast.packedGroup 6 0x1994145863b228a18e4a0580d70dea3322025c03d07c233741ae8459005e33440028cd5077200cc20d8443198e1a4c35786ab21be1d6c92e951f081233942b794d4807b03b4019403bab0600ce06080bb006600bc02580c701aa0fb401d805f015e0ee4043869f0ec2430406f83b9000a00f46b38d4b1aca0d5c111810e807b0ee41168d91007a4cfc6a7405f805e02ec01980c10096031c06a83ed007632d402f4087800a51f468f80611a39017e1f683b9000a1994331828301b21a7c02f83b928fa001431c866300c2347c05088e9010e026a030c22d00c1036600286650cc60a0c1f683b90ec2037c06c8d5b267e357206fc3b91a7e4cfc69e40d98ec20ee400280d91ace4cfc6b240d9877218e4116828d04b20184353872705560cbc04d40d5877200146b68d4707f23634116802d00c21a7c350876121821ab4a8f8d911b1e355cab280d501e1031e02580c101760ee4019802f000a0f9c1f08d6d1a8e00ec11680610d3e1a8486086ad1b22355c06a8d5f01b216ec2c880c71b2e17046c740d59a8e00146b686650cc6076c05780a51a5a0a2c67f92592176059c68d40c7800a0f9c6b68b3b1cda106c3498cfe809702ec1dc802f00960f8401d80c107ce351c0028d6d045a018435086ad014a351c0028d6d0cca18e4331828b19fe026c474815108361a4a025c0c101760ee401780050cca197433180c71ada351c1fc8d8d045a00b4072810d047a363c02580e8818f15bcad840c18c72338c2d980bb0c4a4ccc35e915519ad02ee01786390b72338c6a380c1023900f60028d671b223542019c03d0ade00bc06f8033077202ec6688d471a7e0fb401d8d3d01aa017e31c805f02260b9469b40bb807a001432e80bb19aa338c09e8221018e334a09ec0bb0066338c1f68cdb007a037c66e800519aa0ee42b7813d19a61bfc6c8413d8cba031e2c48674817700cc1dc80df000a199432e8639005a031c6b38d83045a01843538727015e0d3c05d8d26818f00cc09e83ed018e361209ec02d007a037c01983b90ade00141fc813d1aca08b4030869f0ec243046c88d4f0b1256d46c5413d805a0ee42b7800506ae04fc6b18143044635846a585891ade11841d4876b0d5251f468f829f08c2001409e8fbb032e04946898d07017e45420a1c02d077215bc00281430d3e1d8486083a9021e11846a585891add050e1dc8060827f0d5c01683b90ade08b4030869f0ec20eaa087c1cb256900ce06f802f03c6043c0f1802f000a18ec08e8cd519b233741488057077a336c1ca84350886106c66f8cc708b200cc13087ed031a02bc667411d83c6001433286390c76198c1ea83c91b0e359c1ca8443045a106c1458cf904c234440898296821f33441e48d3e81bf00f406f86392b45037e67183b30183199432e866303c6030406f804b020b039411e40f19abe16ec06c40cf845a1034349403d815e0014ad88d6d19c600bc6a3822d1b0a033c6c486650cba18e4696834f007a1a9c39380bba216095c04d403b8176336c01d8cd0819f18e481380cf07da16c2067c02f1a8e36146c680c7815e338c01680051ada08b414886650cba18ec3318d2d031a031c22c8d8f27ee0d8421a8cff135204fc11e40c799c60f2408e402f819e00ba05ac005045608a466a402f805e18e4aa2802f01e20ecc2cd83f8811b15bcaa2402f81e20ee406380050cca197431d8663020a0f9caca8ce31ada00bc072823d2aae355cb09869f0d421a9c3568727016a023412b8da4816b00146b695571aae0a3c11380b5065e46e415540b58d9200146b6812d1a2a555c6ab81371a5a089c08993051b0a062c31d90ef050a02d468d933502f2496c0b18cff1c0e357a082c0f1020a043c1fc4135800a1994331812b83a632d408dcc2303f5043e0fd80050cca198c08791ef014a0782087c639018e16cc2b781fb04ae0014332866301ca341c17082e5065e044c14e818f1a09041607883b9018e18e466e8cdb19c60d5c2d9856f01ea332c999863b025a108207ad34503f60014332863b0cc603941d58cc90ece10848f79335207a044c0f0828502f23332078d5ab03c603b40608ce281db18e445340e98c760d8421a839c818f031c0678d7281bf18ec1f0911c819f013400286650c76198c0fd81c303fe0e7422181e0818f001431c8d6119ae00bc0638d7d0b7216cc1f383b90ade35d406780012c26035634f8761267d033e332865d0cc6248caab8d81020611840928fba818f00146b08233013903061ef83d51b1102ee017802d1a79025e09a93b8812707d4ac9408798fa00da00bc0871a6d001600282b3002d021e31c86251a8e16e435e812d2895005e002863903f602044748d37067e0d1c0fd863911d2347400280870542199432e91b1233e481430380a3003233b4946815f02b6059c68b40058126005c33186650c72021c3118625015202c405182b12aee001433893d08127005c331866504ae18e417080870cba35c433a9205015a02c43038d230152028c6bc818d25d60ac467b805100020014014829b07663fdc6bb851507e9005e31c82e10c7607ec69b801711d1001631c809b04ae18ec0f185b9114e35f46c98cff19c60ba41e88a9d0226362471a80051a21021e31c85b30c7255140438081056618e448c40878c7255146ff40818c76005a02ec8e91a05011638187d0806b) (ReplayFast.packedGroup 6 0x55146be823d05d2137c57f800280b700b49db800c808300b400680170c4618e4099812f1afa012caa290cf1a31003600b80ab001900ee332865d0cc60412006c1e30c72003401d95ab114e36241e68d92801b00b40f186392b564f840068d8d0782364a01bd5451af900b600b86630cca00b40fd802f807e07fc0ea95a6805b03940178081005a005c312803707d6430c00b80050cca18e431d8663013e0164145805c806f005c332863b006e016433180050cca010414580810c720172020c09f002d00de0178081005a005c00286650cba18e43318625026604e46818d07047a08bc52f85612b5a342a017c017000a19943318037093a00ba01bd5a9002d00be00b809f002e00b40178139026600dc0408665030e010407280051a06341c13080068083078c00b86390c7618945668ab50dea0df46858041223a12fa017c037010200b400b80050cca18e431d86630b1e027c0a2828b01ba017400b863b027203e2016c02f005a012e0258067002d012e31c863b000500f600b863b0c4a0fac01e84bf277202fc07d403d802e0fc46b983eb07e635e4332865d0c76198c31280971a4614d463b84a5227e040a016c017007a35f40558d79009600b46ba404b9af2078c02583bb1ae5012e00b863b0cc601041ca839b06c2027c225403d83c600f41e38d7480874c3c8f187c8807b078c01d83d31ae500ee00b863b2b0900de0538016805f00bc00b865d014e1502017c4790c7216e431c88b8805b005c17d83eb1ae600a61e681e2802f18e40fb802f005a15bc00b8029000a199431c8663006e07ec143803b007a33846698cd7016a338c2dc80430096016c1d98cdc80b70dcc1e1404b8772070c31d8cdb2b224fdca118cdd19be106c1ae951f01ea437c665877b0262312466740438c720b9201ec663000a19940fd8c2300360a1c0e193450c7218ec11982271aaa355c2dc803d022610840928d04807b0ee46ab856f007a353ca68869f0ec216dc1d98d50807b18ec85193f7284635446a9808b225a03f43b580771a0900ee0178663000a199400b803703f6308c00d828703864d14016856f005218e431d8d6b19aa352c6b080b51ada16e41dc803d1aca34949fb94231ad2022c01d912d01fa1dac03b8d06807b15bc00286390766359c22993ed1f7500ee002863b022604942108d06805f00a4002803b03f6075488c825703fe0134024802f1ad6335467a8d650086341a017c02f007607540ff8049009a07ec12b9119002e00a401e82271aaa33c46a78d05008710a41e881251ea500f6014803b223200bc0ea81ff009a07ec12b802d002e18e46708cd3198e336c05a91c50852338c35a88c10b721e0466e83b92192161c672403b8c72005c0fb8037806e00ec66882271a5d00ee1168b60806f001466a8d330446352a016c017000a18e42d9954519c635b46ab822703ed005e00286650c72198c00b85b32a8a087c6718d6d005a00dc6a38283045a276201bc0050cca198c0e9811a805b095c0fd80051ada351c12c8d5e802f18e401d802d03f6005c668803385a202740f7895e802f00cc01d802d006e07ec31c809d045a34dc00b82e4807700dc019858b19c6027411681351a8d00b60198029000a199431c8663005a338c2dc804307e900b601b802d013a08b409a8d3e805b00dc019856f005200143328663009616246c988e103c60fdc01d828b1a8e4fdc0168061007a363a025c0290c4618e42c985b907ea00143328663008700ec848403d8ede44b201bc0330052001433286631ada35ac2c58d67007a424400280290ade00cc66a8d6d0b16359c2c48d6f1ad6010c67a803d1a66188c31c8663013623a401b841b0096016c6b293f71ad2176c89693290ec63564872806480b716dc86f877b08bd012e01480051ad633546b383c503c60fd49fb8d6906ba24240a14043800a35b46b5803d1a6600b41e286650c72198c039828b013623a401b841b008632d4047404380f60d64357403d800a18e401d805b03f6359467a825700f900ce00286650cc604ac002803319aa18e4699823103ed00ee026870a806700cc119802e806700143328663013a08bc0958cd0805300f401480330b360fe41d9803a805f18e40fb4029805200cc2cd803d07c20fea014c05f0086012c0178033007a0f8404380931a7e33b4014808c8127198c0028665051618ec8a283b90c7200b403086a10d5a023467c82612176058ca0580d70dea3432046c639011a3e82043c02f0066001431c8d671a6608c4016808d2139017e021804b005e00cc01e83e10772001420d844300be359c699823103bd017e119805f1a7e33b4014810c80bf00b4030869f0d421d6c356869319f23e8422c835d0ade15c420494d51a01010e025803d077200bc0028043083610d42218d411ad2033c67d4043814a18ec8a2804b005e00cc01e83b9000a199431c86630516017ca0580d7010e34cc67a8d07134a010c04986f4810f00bc06b8663000a19941458639010e23a46764087806608cc01780d70c7228ea02fc00502c6017c6a08d6919f608bc8e091132175017e332863b06c226a4043404b805e199431d804b19be0d849fb84351352017c043c0af030d012e052804b007a0f8466e802f19a2001466a83b9006618e4663805f02c642ec35790df011a547a02fccd1000a335466382610cc6)) (q (ReplayFast.packedGroup 6 0x37e47cd82271f5901e6157853507ba2b0a02fc05f1b4101be17c831a80bf0abc2a6401580de121c02f864d0c9604b400a84be80bf46ec07b81fb00120ad42438079145a193c02f83f102d901e607b806f03f6002415a84870c9204b409c86bd00be0e32037c00906f2086c8dd4067813605740a280f9013a07b40128067182a0432033c0fb064a01e40a8406382061944a4480fa80c312cc060402f805e001443084310626037c0da806702ae018403186b701a1019e0028861086203fc2a780df20fe01bc65a80ef0116085c00d8023073a019c57485e280cf019c63840ef90c203ba037c00510c210c407f80df20fe083403780ef0a9e0094045926f0b36194c0ba82d08117051c453808a81ff2184002821d02a2037c83f820d006607ec012806f2a8a16cc6a48f9d0686057a013c2e5004d037e43080df01df083c02440df85ca001406f83b501da3ffc60e40ed90c2000a06fd5450b66009a06ac881094a06ba062c03902a1022e2dc847b006607ec7da406f800a03e2030c18f03260662024c049005d014e191810480930c4c33f8040805f001404d401381f60b440a793c2800b00bc2dd8053002617dc045804902ae0c0c1809277000a02c4037404980a6004c030866f0626022c517818502520c4c0458185145e17dc06f804920b6031425e406fa242112a009c01d00a60cac009831d005e01bc0ab80d680271484430805306560c7401785bb003a01bc0ab80130336063c20a406f804a0494098820d021e194431985e7037214b41b240538a6e009401785e700a608ec12380d504e609bc13880ed00de143c00e80ef0292055c101817d025d03be189805301aa09c40c1406f80a6091c06a827304de09c4076867700de19e2076c02f0b7614e403080ad145e3e7c0a980b101de03b206ac053005e16ec06a8a3d01fe022c2fb8247062628bc7b78305000a38e207fc0af04010356029823b005e0b44012831301aa179c328801d215e19e433a820d02e2197c03f828b03ce4f0c775840502550356029823b004a00bc2fd85470bce18cc00e91b1041a3a9a037c025005e179c2a38053047617ec31983130cfa19ac06a83090c5a01bc00940d58cfa009401785e70a8e18cc0ab806f823a3a9a029c025005e151c2f3831306160c1c0a4815700a649dc037865f02c901be33b86750a1e17ec3cb81ba80a70c4c185815702920094017854700a6197c2fb86770cea143c2fd81b080a70c4c183862d00a60b8461280a9015a01ec8e480fe805f095c1898163020617d473580d5049601fcaa2821d0b6601bc17080011faa3a5414a81cf220e00bc70f41bd88fe04120ddc01d040604ba0dccdc90209066e0ab819a82f715140bd834283631e5c09241af8c660b3208ec4fb09fe04720d6c3a503c506ae1d181e283530dd40f141a7877e078a0d1c3c703c5067e1e981e2802713d4009419b89ee004a0ccc4f900250656207801283271044009415782ae004a0c7c495002502e6247801280b3016405c4019971a00620c4c64120ed059e430851e80a70c4c0b3400b80a6002a0c0c78b002501e6303807882fb13fc305417b8cb24e7a0bcc17902361434092417982f2004c280811a82f305ec1d7817882f70414285811a82f3043c283811a82e3148c00940818bee02020b7c46703c5059e161830c82cb0c441214025804a32ea0b0c02502f5057e012817c804f009401340ff804a03fa08bc025022d0576012863c82b700940d64155804a25420a8c025197d053e0128b3c829700949814147804a16520a2c025129d050e0128b04827f0094553413d804a3c3209ac025205d04c60128c08825f0094622412b804a2dd2092c02518c904760128c58823700944e2410f804a32c2086c02517b504160128c868207009466040fb804a2e8207cc02515a900d62448012804b00d401240f588f60302078c5f70896158c22340ef81de421200bc5f70622092c00b8c2281db054c0ab84a681d313cc00940e58bda15b206fc0ad135d037632c826526de1b8c37290670eae0b3c131833881b318dc3f440d7a672004a06ac07f0b01033e3898012819329dc0718ab2818f04e493e40c3844e0272060cde707ea078a035d0f721f2079c0354005800a064a05fc00522dd02ee00283328173001444440b5800a21c2050c005191d025e0029038812700148ae408f800a0cea046c0051b85021e0028aae810300148a9407d800a50aa03dc0052a6901de002941a80cb0014aa34061800a3e5202fc00529dd0176002943c80b700149534059800a0daa025c005208501060028668807b0014317403b9ef23cdc2708f748027032400980c3193d00de1be81e2805b001458540138026327a00bc557003e0934031821102b900362ab801f0036198420f831a800b003400b86650cba18e431d86630c4a00140168059006e1af402e4037802e0014006862516ed00b6002800d002e18945bb8017006e04e4016800d0c4618e401d94672a8900de006802d002e18e401e83f307d24f8401b403d801a005c02580971a31001600680170cba01041f98005026604bc2a0803c800b005c311802d001a01041f58639000a198c2d985992136199404f828b0172026a020c00d005a005c332865d0c7218ec331804100b2016c1f493e100bb5514082405b8cca005c31d804100b2198c32e863900b6) (q (ReplayFast.packedGroup 6 0x2c36681a90dda0bfc7ed40259e6a01c47994011831a010c8cc8f2b06460cc404540098006028401180dd265601e400a80ab070e00247f780711fd5002601480851fd100160638040800702842da80ef0142000c32f8667009a004405f85f7007a18b40eb81dd00ae020c0048015097e4b948aa94b701820294012800480130024051803b003e366a01ec003002217dc01d805b014100ee00180110012199c00f801b116a03bc011946128d200f403e8477007501f63a7803b841e0e12004c00900230284011801b0732218404180f48013000c00f801b116a008c2fb807928c200f407380150006028432f804d010603bc9728011014a0302002c91700120272001c0a1000a008c00184b3265602d2001c0ed018202c40528003012a0782004cc07054601c46f9400381820294002862d014203bc0498861008211ec02d808d00225554226813b0006175c004401183f621842cd8023003e006c07e8011096a02e41c280c52242009448b80b30075016e0fd801f003622d407080dd18620792002c0a10036008c049886100fa016c04194611356033c00a817125ca448400280c08167027405980de81e7026402040ef815e029c0508083018203b600a92e48107008c00d932b01ba02d4a308058801b16d4050400980120032000c083000103ae84a800081d3000400482068023002400840e782ce0002070c0010012224a06fc00901c1037600488570001035e3a5800081a300245b140cf80121b02062d55d000102fe00494f28043008400040b5a8760002051d395000102862178000813707f400040998c920002049c67b0001022e0048be8810f00245f140818012260a03dc00917fd01e6004832c80eb00240e3406f80123012035c0091805019e2d7800080cb00245ad405d80120ad202bc00905bd01368158000808f002454a403f80122d62015c0091745003e00a8041009a3c140158efd05463704007889702663aac0538ec70316027c00380a91de6015c01f8ee7051e09e476c8221116206b4452403fa5ca085a015c00f009a3c140158dc100ce0054004804d1e0a162c773856f001e00ac6e082fb1e0e0d7c1cd93eb072a011c76c841b000e088c45892b91de61bdc15a86ad04ae1f3a015c35f002a0e1a007c041009a3c1477d80711dfa00ac6e082191dce01ac779828f013e001c02a803f00d2029c0998ec71d56062c007836906ce3bfc4ce805d1e0e161c2da405da3e6117435591db0d26095c0328ed8801f01040268f051df600ac6e0806902663aac08980711dfa0864773806b1de60a3c04f800726560edc783856f11623b640fd934503fe025402e80b51312003c7de838510ea511475d403f80d63bcc0268f051df600ac6e080711dfa0864773803f1db2088404e406b9df600ac0548dc0809b01340cf8efa809b01bc0358ef30152370403a804d1db208c404e4075802a4472037c1a31df901ae0cf8efb013a08cc1148dc110d63b9a033c02b05463bec7878efc80c700cc4cf405f8066268a029c0091611012e019894c809300545594041a17a0002019c033041a1404020403398fe00cc63b80011656010432994f50b3605d404e800129ea166c34086e1156600d46424041819e000201ac095014100ce0048be9034a00240008be916562e0404e867b085e05dc15c81f30b362acc717872f190a0c7418f89d3177900be01b8266804b2f0c6d181a71b3d00762748b48801300240004013967e2e3c0278ca4800b515c23d4003891600d433391210ad1000600a8005000203b40ac800280030b4408681050002046c32a801d1eb90006086865510c2083400081050c6a007432d87350e92004c03582d080272184012810d041a0074168814f18290016168800504ae004c0bc801d02964d34a19810d026a0004040815b022e0a8403985cf00c500161688013029605e400e934d0009004e017810d0caa0b4400e8001026203ec013802501ce004a013c861041900760a18027027e007404a8080804f009408280fb013a179c08185e50302183c168847f01890076029810e8003007429282d1000205740a18655057649b412e8024803b21840874019802a0832000c001000b000c08640018002043400a81030286001416886510031000643085f5021a01241888e6b04960874aa285b3003a0b84000816101323e2200ec5f5009500660bc80fb02aa5222001c02f05a200540a580f9023603ec15c800302622184087813d01ba009a001c861021e0c3c07d8015020a0b440a5817923d21cac399906f0f120064033832b0cfe00740de82ed09ca014c001837307fe11d428c80a30891009e00a810501c605e493494330ca6194405c817101ae03a40818149032a397403a8124803b05c49ba4015802a009c4538015004a121c00e922301f20b4402780fa804f48bc243802710e603ac07983b30066166c4b980868067121c013900b01ee0054019802502f20ecc02d89ab2746040a013c01501ee46740a28151004a16ccaa28545002a0094319803303f6009c2b38d4920fe1ecc0bc86f2802b48bc0208379002a0024243954f05be01a4327807b0b6a162c00e82b502d901060798487242600540048861217a19ec00e842f017e04b409b8139056a16d425f858b0b0e025c33a806f013a17fc0b48041237637440498b39088a10ec776805f00f2) (ReplayFast.packedGroup 5 0x166c029874106722be43a980451a85009606b8e7300470054595401d802a007401b80db01ae012a00ec015014216d42cd886101d2083400e401f80ce028200dc01500bd004e04385ed00f5003e28d93ca80132d1c5ce8cb31c5e32f2001c015000602bc0508067014e0e54060858b0012004c00780ad1c1e0abc7ed40139f9e0abc701400f8012028403380a700060e5414780c3013a08846f9801f1b7a003c0098e20801f01040508067014e000c1ca80af001238940078e2908ae0154060856f024e389c03080970112373c0cb81190075004e050806700060e540538009003e36f40578e250026006a00fc041026e108200dc02116e62b945c0816f01c62e3c0db896a802701040508067014e000c1ca80af001238940078e2908ae03049a2805722a2044c09b8dcf029a36f405b817f00b2389a004c0a100ce006c001c8610082007c0098015015e02840ce8075015a04dc001805f00ce0c8c2fb820d167e2f344d894c701c6402439986e5001205cc0ca8073089e09e49728f6c8027010400a80a10132008409b8861005a000e050820d00ce166c00180131286027406480231595004e019893a800702840fd80ad00ce029c2cd8003042e027402f83fd094a0c8c0094023805e29da00fc0410366015a00dc72918ba0a0463f401184960c2a007c587015e0302005c61500010026223807701e1001e48481a0800b2bc43d18545168d000e00a8003015603bc0118007001200147c98071070e3e3a002c00b000602ac00a8005000e003c0b580090062006c0348113003e0044012818b016e4c3c08a86cb06464652008c023070d002e0508083000602ac003809f002a008c74c8071070e3a5a003c0ef0006027c0558015000a007c98880090022001c00580850a6a048c7288b3f18ee062cad0930e80130024011801b28c2028499580590169007e00f811102660102002c005000500460018023002a002c29a808500520e1c7988ef703160452005c015000603bc0118029010a0e1c7c6400981420054001809f015203bc0e48023003601e44308041000a0374995932700d2044c0998009001600440c68029010a14d459f8c77007a010c7788ee506620b4c01f4043831a0454071930d1d1e443417f403d9e62394475483970836466201dc0b705a6041a008c029010a3e347c18f151efe042c13c82211ee5002e001801b00d2044c04f80ab01de072400780111e2e3e0473b8f930ff602dc14d8031020206ac00540118006027c05480ab00223a047488e5505a60cc40458323007d004600180ab001e006c0348113006205ac0c68003015202ac0e4801108360e5c012930d016e)))) (q (q (ReplayFast.packedGroup 4 0x24c01a401d802a31fa008c015012602842cd816300660014071809d001e001c5cb8641041653641a48731063a0c7c3de809b0bf6050465b89d317a5003e04e8007000a02842cd800f0022082c46e807a8023001c5cb400f9596001e00a800f0116006c04e801101ae07ec02e8b81087e001a008c005001e027400a81f30b4221841068c410179003e00a80050022038c04e85a1001e1514013800503e600044b587a302ea30f406b8a868023001404e81f30b42003c2a2863701963d043a8801d10c20b3c0008065171e2dcc39987350dca196c0bd8fd3150e060404a80d712d648cc36281a502922d5419a831d002100760f9806c801f00140108113013a15142d081f3001e00e42408483041607cc2d08641057215141c0849f2716429c7a0872b00a21ce43dd81892a0e0b6c08f86bf10ee1b340cb81d108c2246a003c01500be28f45594005813a2d0c00a8023003a12a402e81fb00a6042405080f30b36001c69a8861004e2cfc00280eb0645007600a8861041a028400e80f30b3613a401a8b48803b0054050801d00ce0094025837f163e00a45a48fa5002a19444308b3f041a02842cd863300a62b944ab8b470de63ae43de831d028217ec04d402990c22cfc029812115ca255c5a38641034a00a4150801701222be2014cae50142) (ReplayFast.packedGroup 3 0x218400c86e103e6033400980e90091005600a8026802700546424011802a320a007c015001e018c19188611949003e050859b000a003404e801b006e09dc4b5804f1666250c07489c08007001403d8003013a003c0508015012607cc045859b00ce00dc13b8081011e00ac82386fd00de02ec068400f800e01aa001c00700060284033806a8007005403d808b000e001401b80a1002601ac043859b013a000c28481f304ea032c37e80e50102034c01587b700ca0c4c39a93cd030e01fc0234007800e01ec4308011000e26e40038005013a003c5cb801501ae02842cd820d041600846318cb70ca215240c880d88043)) (q (ReplayFast.packedGroup 2 0x6c3d1401d81420274002859b0f46181c07481f101ce037200dcc6301ae2b42005c86100160c8c652401390c2003404e800b000a0004009801b01d20c8c468401b8ca232da009c005013a0004328801301d232da009c0030efe07ec02e8d34800318540f9800080170034002801d0142166c04e81f30016) (q (ReplayFast.packedGroup 1 0x6404e859b03e600046548011173a002412280d518c22e6c06b8181137a1b149b18bd70542005a005c00d014202742cd800f000a0054009800b003a) (ReplayFast.packedGroup 0 0x2c00f80071966000c00288610142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33053 : (runProg 6 (evenMask 217) (s33053,get4 s33053 0) p33053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h72 h84 h90 h91 h107 h108 h110 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4051 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5096 u84 84) u91 91) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1873,(R Z5641 u114 114),Z1873,Z1873⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6808 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4751 u84 84),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1123,(R Z5215 u91 91),Z1123,Z1123⟩,⟨(R u57 Z2091 57),(R Z5777 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3302 126),Z6966,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,Z4885,Z493,Z493⟩,⟨Z1485,(R Z5342 u90 90),Z1485,Z1485⟩,⟨(R u62 Z2358 62),Z6098,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3509,Z7162,Z3509,Z3509⟩⟩,⟨⟨(R Z701 u110 110),(R Z4985 u114 114),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1732,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1732,Z1732⟩,⟨Z2640,(R Z6566 u28 28),Z2640,Z2640⟩,⟨Z3696,Z7418,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4227,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R (R Z5121 u84 84) u114 114),Z971,Z971⟩,⟨Z1928,Z5683,Z1928,Z1928⟩,⟨(R u57 Z2948 57),Z6848,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z4782,(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1182,Z5261,Z1182,Z1182⟩,⟨(R u44 Z2147 44),(R Z5838 u114 114),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3352,Z7040,Z3352,Z3352⟩⟩,⟨⟨Z557,(R Z4911 u84 84),Z557,Z557⟩,⟨Z1555,(R Z5371 u90 90),Z1555,Z1555⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6309 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3546,(R Z7217 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z770,Z5016,Z770,Z770⟩,⟨Z1765,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1765,Z1765⟩,⟨Z2670,Z6717,Z2670,Z2670⟩,⟨Z3754,Z7506,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4421,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R (R Z5151 u84 84) u114 114),Z1046,Z1046⟩,⟨Z1962,Z5713,Z1962,Z1962⟩,⟨(R u57 Z3033 57),Z6894,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4809 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5293,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z5869 u56 56) u120 120),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3390,(R Z7072 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z595 u108 108),Z4933,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1638,(R Z5401 u90 90),Z1638,Z1638⟩,⟨(R (R Z2506 u108 108) u110 110),Z6378,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3589,Z7300,Z3589,Z3589⟩⟩,⟨⟨(R u72 Z802 72),(R (R Z5051 u56 56) u120 120),(R u72 Z802 72),(R u72 Z802 72)⟩,⟨(R u44 Z1823 44),Z5559,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2735,Z6743,Z2735,Z2735⟩,⟨Z3801,(R Z7589 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4659,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1088,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),Z6924,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z457,(R Z4843 u114 114),Z457,Z457⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5321 u90 90) u91 91) u114 114),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2310,Z6010,Z2310,Z2310⟩,⟨Z3452,Z7098,Z3452,Z3452⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4956 u91 91),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5446 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z6494 u28 28),Z2576,Z2576⟩,⟨Z3642,Z7348,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5075 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1845,(R Z5602 u114 114),Z1845,Z1845⟩,⟨(R Z2770 u125 125),Z6778,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3861,(R Z7749 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4079,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,(R (R Z5100 u84 84) u91 91),Z924,Z924⟩,⟨Z1894,(R (R Z5650 u56 56) u120 120),Z1894,Z1894⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),Z6818,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z292,(R Z4761 u84 84),Z292,Z292⟩,⟨Z1127,(R Z5220 u91 91),Z1127,Z1127⟩,⟨(R u121 Z2115 121),(R Z5817 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,Z6977,Z3319,Z3319⟩⟩,⟨⟨(R Z517 u43 43),(R Z4890 u114 114),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1496 u125 125),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2365 62),(R Z6130 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3517,Z7176,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R Z4996 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1740,(R (R Z5488 u91 91) u114 114),Z1740,Z1740⟩,⟨Z2646,Z6622,Z2646,Z2646⟩,⟨Z3713,(R Z7451 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4275 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,(R Z5131 u84 84),Z977,Z977⟩,⟨Z1937,(R (R Z5690 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6862,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z4787 u90 90),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1193,(R (R Z5265 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2161,(R (R Z5844 u56 56) u120 120),Z2161,Z2161⟩,⟨Z3359,Z7046,Z3359,Z3359⟩⟩,⟨⟨Z573,(R Z4917 u84 84),Z573,Z573⟩,⟨(R Z1579 u63 63),(R Z5377 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2458,Z6330,Z2458,Z2458⟩,⟨Z3551,Z7240,Z3551,Z3551⟩⟩,⟨⟨(R Z779 u8 8),(R Z5030 u114 114),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1788,(R (R Z5529 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2681,Z6730,Z2681,Z2681⟩,⟨Z3763,(R Z7512 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4469,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,(R Z5165 u84 84),Z1056,Z1056⟩,⟨(R Z1972 u110 110),(R Z5726 u114 114),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3115,Z6899,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z427 65),Z4815,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5299 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2255 44),Z5958,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3422,Z7079,Z3422,Z3422⟩⟩,⟨⟨Z599,(R Z4939 u90 90),Z599,Z599⟩,⟨Z1653,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1653,Z1653⟩,⟨(R u57 Z2518 57),Z6395,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z7314,Z3596,Z3596⟩⟩,⟨⟨Z811,(R (R Z5058 u84 84) u91 91),Z811,Z811⟩,⟨(R u44 Z1827 44),Z5564,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2744,Z6752,Z2744,Z2744⟩,⟨Z3809,(R Z7594 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4699 u56 56) u120 120),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z1097 u30 30),(R (R Z5193 u90 90) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2052 u8 8),(R Z5762 u114 114),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6931,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z467,(R Z4853 u114 114),Z467,Z467⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5327 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2319,Z6030,Z2319,Z2319⟩,⟨Z3469,Z7107,Z3469,Z3469⟩⟩,⟨⟨Z657,(R Z4961 u91 91),Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z5452 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2584,Z6510,Z2584,Z2584⟩,⟨Z3649,Z7385,Z3649,Z3649⟩⟩,⟨⟨Z869,(R (R Z5080 u84 84) u90 90),Z869,Z869⟩,⟨Z1851,(R (R Z5614 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u62 Z2780 62),(R Z6783 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3873,Z7769,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4131 u84 84) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z5108 u84 84),Z940,Z940⟩,⟨Z1914,(R (R Z5660 u56 56) u120 120),Z1914,Z1914⟩,⟨(R u57 Z2939 57),Z6832,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4772,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z5237,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5824 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3325,Z6987,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R (R Z4898 u56 56) u120 120),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u126 Z1535 126),(R (R Z5357 u90 90) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2403,Z6178,Z2403,Z2403⟩,⟨Z3524,Z7189,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),Z5004,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,(R Z5492 u91 91),Z1753,Z1753⟩,⟨Z2658,Z6678,Z2658,Z2658⟩,⟨Z3732,Z7465,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4327 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z5138 u84 84),Z986,Z986⟩,⟨Z1949,(R Z5696 u114 114),Z1949,Z1949⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6886,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z4792 u90 90),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R (R Z1207 u8 8) u56 56),Z5273,(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z5850 u56 56) u120 120),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3376,Z7056,Z3376,Z3376⟩⟩,⟨⟨Z578,(R Z4922 u91 91),Z578,Z578⟩,⟨Z1614,(R (R Z5391 u90 90) u114 114),Z1614,Z1614⟩,⟨(R u44 Z2465 44),Z6354,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3568,Z7265,Z3568,Z3568⟩⟩,⟨⟨(R Z784 u8 8),(R (R Z5039 u56 56) u120 120),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R u107 Z1793 107),(R (R Z5539 u56 56) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6734,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3778,(R Z7529 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4527,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5173 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1981 7),(R Z5732 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6910,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z436,Z4821,Z436,Z436⟩,⟨Z1352,(R (R Z5307 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u44 Z2259 44),Z5974,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3428,(R Z7085 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z625,(R Z4945 u90 90),Z625,Z625⟩,⟨Z1657,(R Z5424 u91 91),Z1657,Z1657⟩,⟨(R u121 Z2547 121),Z6422,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7327,Z3615,Z3615⟩⟩,⟨⟨Z833,(R Z5065 u84 84),Z833,Z833⟩,⟨Z1831,(R Z5573 u114 114),Z1831,Z1831⟩,⟨Z2755,Z6758,Z2755,Z2755⟩,⟨Z3825,(R Z7633 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4734,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5200 u90 90),Z1105,Z1105⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5768 u114 114),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u127 Z3257 127),(R Z6936 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z479,Z4861,Z479,Z479⟩,⟨Z1464,(R Z5332 u90 90),Z1464,Z1464⟩,⟨Z2336,Z6050,Z2336,Z2336⟩,⟨Z3475,Z7121,Z3475,Z3475⟩⟩,⟨⟨(R Z677 u30 30),Z4968,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1706,(R Z5460 u91 91),Z1706,Z1706⟩,⟨Z2619,(R Z6534 u28 28),Z2619,Z2619⟩,⟨Z3665,(R Z7401 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z878,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z878,Z878⟩,⟨Z1860,(R (R Z5629 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u62 Z2792 62),(R Z6796 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3877,Z7798,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4163 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5113 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5667,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z2944 57),(R Z6840 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4778 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5251,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R (R Z5829 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3333,Z7017,Z3333,Z3333⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4905 u84 84) u90 90),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u126 Z1546 126),(R Z5365 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6254 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3531,Z7203,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5009 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u114 114),(R (R Z5497 u91 91) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2665 u123 123),Z6713,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3739,Z7494,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z996 u28 28),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1954,(R (R Z5705 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6890,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4797 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5287,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2233 107),(R Z5858 u114 114),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3384,Z7061,Z3384,Z3384⟩⟩,⟨⟨Z586,Z4926,Z586,Z586⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5397 u90 90) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6363 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3574,Z7294,Z3574,Z3574⟩⟩,⟨⟨(R u72 Z798 72),(R (R (R Z5044 u56 56) u114 114) u120 120),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1818,(R Z5545 u114 114),Z1818,Z1818⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6738 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3784,(R Z7578 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4579 u56 56) u120 120),Z141,Z141⟩,⟨Z1077,(R (R Z5178 u84 84) u114 114),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3191 62),Z6918,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z450,Z4836,Z450,Z450⟩,⟨(R Z1364 u28 28),(R (R Z5314 u90 90) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 (R Z2264 u43 43) 44),Z5994,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3445,Z7090,Z3445,Z3445⟩⟩,⟨⟨Z644,(R Z4950 u90 90),Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z5436 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u114 114),Z6450,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3619,Z7337,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1835 44),(R (R Z5581 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2764,Z6766,Z2764,Z2764⟩,⟨Z3854,(R Z7695 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4745 u114 114),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1114,(R Z5206 u90 90),Z1114,Z1114⟩,⟨(R u72 Z2074 72),Z5772,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z6949 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z489 u90 90),Z4866,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1474,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1474,Z1474⟩,⟨(R (R Z2346 u110 110) u125 125),Z6074,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,Z7146,Z3501,Z3501⟩⟩,⟨⟨Z683,(R (R Z4976 u56 56) u120 120),Z683,Z683⟩,⟨Z1723,(R Z5466 u91 91),Z1723,Z1723⟩,⟨Z2632,(R Z6550 u28 28),Z2632,Z2632⟩,⟨Z3690,Z7408,Z3690,Z3690⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5090 u84 84) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1868 u108 108),(R (R Z5635 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6801,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨(R Z3985 u90 90),Z7815,(R Z3985 u90 90),(R Z3985 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4059 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5097 u84 84) u91 91),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1876,(R (R Z5644 u56 56) u120 120),Z1876,Z1876⟩,⟨(R (R Z2850 u56 56) u63 63),Z6810,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4752 u84 84) u90 90),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1124,(R (R Z5216 u91 91) u114 114),Z1124,Z1124⟩,⟨(R u57 Z2093 57),(R (R Z5780 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3303 126),Z6971,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z499,(R (R Z4886 u56 56) u120 120),Z499,Z499⟩,⟨Z1487,(R Z5344 u90 90),Z1487,Z1487⟩,⟨(R u62 Z2360 62),Z6114,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3510,Z7164,Z3510,Z3510⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4988 u56 56) u120 120),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1734,(R Z5471 u91 91),Z1734,Z1734⟩,⟨Z2642,Z6574,Z2642,Z2642⟩,⟨Z3706,Z7437,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4243 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R Z5122 u84 84),Z973,Z973⟩,⟨Z1930,(R (R Z5684 u56 56) u120 120),Z1930,Z1930⟩,⟨(R u121 Z2951 121),Z6856,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R (R Z4784 u90 90) u91 91),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1183,(R Z5262 u114 114),Z1183,Z1183⟩,⟨(R u44 Z2149 44),(R Z5839 u114 114),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3353,Z7041,Z3353,Z3353⟩⟩,⟨⟨(R u44 Z559 44),(R Z4913 u84 84),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1556,(R Z5374 u90 90),Z1556,Z1556⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6310 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3547,Z7227,Z3547,Z3547⟩⟩,⟨⟨Z771,(R (R Z5018 u56 56) u120 120),Z771,Z771⟩,⟨Z1766,(R (R Z5518 u56 56) u120 120),Z1766,Z1766⟩,⟨Z2674,Z6719,Z2674,Z2674⟩,⟨Z3756,Z7507,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4431,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R Z5153 u84 84),Z1047,Z1047⟩,⟨Z1963,(R (R Z5714 u56 56) u120 120),Z1963,Z1963⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5294,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5915 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3413,Z7074,Z3413,Z3413⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4934 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1642,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),Z1642,Z1642⟩,⟨Z2507,Z6379,Z2507,Z2507⟩,⟨Z3591,Z7301,Z3591,Z3591⟩⟩,⟨⟨Z803,Z5052,Z803,Z803⟩,⟨Z1824,(R Z5560 u114 114),Z1824,Z1824⟩,⟨Z2740,Z6748,Z2740,Z2740⟩,⟨Z3803,(R Z7590 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4663 u56 56) u120 120),Z165,Z165⟩,⟨Z1089,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1089,Z1089⟩,⟨(R u7 Z1997 7),(R (R Z5747 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),Z6925,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,Z4845,Z459,Z459⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5322 u90 90) u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2313,Z6022,Z2313,Z2313⟩,⟨Z3454,Z7099,Z3454,Z3454⟩⟩,⟨⟨Z652,(R Z4958 u91 91),Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5447 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,Z6498,Z2579,Z2579⟩,⟨Z3644,Z7352,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5076 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,(R (R Z5605 u56 56) u120 120),Z1847,Z1847⟩,⟨(R Z2771 u125 125),Z6779,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3864,(R Z7752 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4083,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5102 u84 84),Z926,Z926⟩,⟨Z1902,Z5653,Z1902,Z1902⟩,⟨(R u57 Z2935 57),Z6824,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z293,(R (R Z4762 u84 84) u114 114),Z293,Z293⟩,⟨Z1128,Z5225,Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z5819,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z6980,Z3321,Z3321⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4891 u56 56) u114 114) u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1497 u125 125),(R Z5352 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2367 62),Z6138,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,Z7177,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4999 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,(R Z5489 u91 91),Z1743,Z1743⟩,⟨Z2649,Z6626,Z2649,Z2649⟩,⟨Z3725,Z7456,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4283 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R (R Z5132 u84 84) u114 114),Z980,Z980⟩,⟨Z1943,Z5691,Z1943,Z1943⟩,⟨(R u121 Z2962 121),Z6864,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R Z4788 u90 90),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R Z1203 u8 8),Z5269,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R (R Z2183 u108 108) u110 110),Z5845,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3372,Z7048,Z3372,Z3372⟩⟩,⟨⟨Z574,(R (R (R Z4918 u56 56) u84 84) u120 120),Z574,Z574⟩,⟨(R u127 Z1583 127),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u44 Z2459 44),Z6338,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3563,Z7243,Z3563,Z3563⟩⟩,⟨⟨(R Z780 u8 8),(R (R Z5033 u56 56) u120 120),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R Z1789 u43 43),Z5530,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2682,Z6731,Z2682,Z2682⟩,⟨Z3764,Z7515,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4485,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1058,(R Z5168 u84 84),Z1058,Z1058⟩,⟨(R Z1974 u110 110),Z5727,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3118 u108 108) u123 123),Z6900,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z428 65),Z4816,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5300 u56 56) u114 114) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2256 44),Z5962,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3424,Z7082,Z3424,Z3424⟩⟩,⟨⟨Z609,(R Z4941 u90 90),Z609,Z609⟩,⟨Z1654,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1654,Z1654⟩,⟨(R u57 Z2521 57),Z6406,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,Z7321,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R Z5059 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R Z5566 u114 114),Z1828,Z1828⟩,⟨Z2748,Z6753,Z2748,Z2748⟩,⟨Z3818,(R Z7595 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4711 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5195 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5764,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u127 Z3245 127),Z6932,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z470,(R (R Z4856 u56 56) u120 120),Z470,Z470⟩,⟨Z1447,(R Z5328 u90 90),Z1447,Z1447⟩,⟨Z2320,Z6031,Z2320,Z2320⟩,⟨Z3470,Z7113,Z3470,Z3470⟩⟩,⟨⟨Z663,(R (R (R Z4963 u56 56) u91 91) u120 120),Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z5454 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2585,Z6514,Z2585,Z2585⟩,⟨Z3651,Z7391,Z3651,Z3651⟩⟩,⟨⟨Z873,(R (R Z5081 u84 84) u90 90),Z873,Z873⟩,⟨Z1854,Z5615,Z1854,Z1854⟩,⟨(R u62 Z2781 62),Z6793,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3874,Z7771,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4139 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,(R (R Z5109 u84 84) u114 114),Z942,Z942⟩,⟨(R (R Z1919 u69 69) u103 103),Z5664,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2941 57),Z6834,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4774,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R Z5241 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,Z6990,Z3326,Z3326⟩⟩,⟨⟨Z546,Z4899,Z546,Z546⟩,⟨(R u126 Z1536 126),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2423 u43 43),Z6190,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3525,(R Z7192 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),Z5005,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R (R Z5494 u91 91) u114 114),Z1756,Z1756⟩,⟨(R Z2660 u123 123),Z6682,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3733,Z7469,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4331 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R Z5140 u84 84),Z989,Z989⟩,⟨Z1950,(R (R Z5699 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6887,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4793 u90 90) u114 114),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u72 Z1222 72),(R (R Z5274 u56 56) u120 120),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R u107 Z2226 107),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3378,Z7057,Z3378,Z3378⟩⟩,⟨⟨Z580,Z4923,Z580,Z580⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5393 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2469,Z6358,Z2469,Z2469⟩,⟨Z3569,Z7267,Z3569,Z3569⟩⟩,⟨⟨(R u72 Z795 72),Z5040,(R u72 Z795 72),(R u72 Z795 72)⟩,⟨(R u107 Z1799 107),Z5540,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6735,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3780,Z7558,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4543 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5174 u84 84),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1984 7),Z5733,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6911,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4823 u56 56) u120 120),Z440,Z440⟩,⟨Z1358,Z5308,Z1358,Z1358⟩,⟨(R u44 Z2260 44),Z5978,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3430,Z7086,Z3430,Z3430⟩⟩,⟨⟨Z631,(R (R Z4946 u90 90) u114 114),Z631,Z631⟩,⟨Z1658,(R (R Z5425 u91 91) u114 114),Z1658,Z1658⟩,⟨(R u121 Z2548 121),Z6426,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7331,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z840 65),(R Z5066 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1832 44),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2757,Z6759,Z2757,Z2757⟩,⟨Z3830,Z7641,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,(R Z4736 u91 91),Z247,Z247⟩,⟨Z1106,(R Z5201 u90 90),Z1106,Z1106⟩,⟨Z2067,Z5769,Z2067,Z2067⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6938,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z481,(R Z4862 u114 114),Z481,Z481⟩,⟨(R Z1469 u30 30),(R Z5333 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6055,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3477,Z7123,Z3477,Z3477⟩⟩,⟨⟨(R Z678 u30 30),Z4971,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1712,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1712,Z1712⟩,⟨Z2620,(R Z6538 u28 28),Z2620,Z2620⟩,⟨Z3675,Z7404,Z3675,Z3675⟩⟩,⟨⟨Z879,(R (R Z5086 u84 84) u90 90),Z879,Z879⟩,⟨Z1863,Z5630,Z1863,Z1863⟩,⟨(R u126 Z2806 126),Z6798,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3878,Z7801,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4191 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5115 u84 84),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1924,(R (R Z5669 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z6841 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4779,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R Z5255 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2140 44),(R (R Z5832 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3339,Z7037,Z3339,Z3339⟩⟩,⟨⟨Z551,(R (R Z4906 u84 84) u91 91),Z551,Z551⟩,⟨(R Z1547 u90 90),(R Z5366 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6286,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3533,Z7204,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z725 7),Z5013,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u114 114),(R Z5499 u91 91),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2666,Z6714,Z2666,Z2666⟩,⟨Z3741,Z7496,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4371,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5146 u84 84),Z1023,Z1023⟩,⟨Z1956,Z5709,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4803 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),Z5288,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R Z5860 u56 56) u114 114) u120 120),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3385,Z7063,Z3385,Z3385⟩⟩,⟨⟨Z589,Z4927,Z589,Z589⟩,⟨Z1633,(R Z5398 u90 90),Z1633,Z1633⟩,⟨(R (R Z2502 u108 108) u110 110),Z6366,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3575,Z7295,Z3575,Z3575⟩⟩,⟨⟨(R u72 Z799 72),(R Z5045 u114 114),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1819,Z5547,Z1819,Z1819⟩,⟨Z2719,Z6739,Z2719,Z2719⟩,⟨Z3786,Z7581,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z161,Z4623,Z161,Z161⟩,⟨Z1079,(R (R Z5179 u84 84) u114 114),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z5739 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6919,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z452,Z4839,Z452,Z452⟩,⟨(R Z1365 u28 28),(R (R Z5316 u90 90) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 (R Z2267 u43 43) 44),Z5998,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨Z3446,Z7095,Z3446,Z3446⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4952 u91 91),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u1 Z1668 1),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2564,Z6462,Z2564,Z2564⟩,⟨Z3620,Z7338,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R Z5071 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1836 44),(R (R Z5584 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2766 u125 125),Z6767,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3858,Z7707,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4746,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1118,(R Z5211 u91 91),Z1118,Z1118⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5774 u114 114),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6954,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4880 u56 56) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1475,(R Z5338 u90 90),Z1475,Z1475⟩,⟨(R u62 Z2351 62),Z6078,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3503,Z7147,Z3503,Z3503⟩⟩,⟨⟨Z686,Z4977,Z686,Z686⟩,⟨Z1724,(R (R Z5467 u91 91) u114 114),Z1724,Z1724⟩,⟨Z2635,(R Z6558 u28 28),Z2635,Z2635⟩,⟨Z3691,Z7412,Z3691,Z3691⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5091 u84 84) u91 91),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1869 u108 108),Z5636,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2825,Z6804,Z2825,Z2825⟩,⟨(R Z3987 u90 90),Z7817,(R Z3987 u90 90),(R Z3987 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4063 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z5098 u84 84) u91 91),Z917,Z917⟩,⟨Z1879,(R (R Z5647 u56 56) u120 120),Z1879,Z1879⟩,⟨(R Z2851 u63 63),Z6811,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z290,(R Z4755 u84 84),Z290,Z290⟩,⟨Z1125,(R Z5218 u91 91),Z1125,Z1125⟩,⟨(R Z2105 u43 43),(R (R Z5783 u56 56) u120 120),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3306 126),(R Z6972 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z514,Z4887,Z514,Z514⟩,⟨Z1490,(R Z5345 u90 90),Z1490,Z1490⟩,⟨(R u62 Z2362 62),Z6118,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3512,Z7165,Z3512,Z3512⟩⟩,⟨⟨(R Z703 u110 110),Z4989,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1735,(R Z5481 u91 91),Z1735,Z1735⟩,⟨Z2643,Z6594,Z2643,Z2643⟩,⟨Z3708,(R Z7444 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4263 u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z974,(R (R (R Z5124 u56 56) u84 84) u120 120),Z974,Z974⟩,⟨Z1931,(R Z5687 u114 114),Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z6858,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z4785 u90 90),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1184,Z5263,Z1184,Z1184⟩,⟨(R u44 Z2151 44),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3355,Z7042,Z3355,Z3355⟩⟩,⟨⟨(R u44 Z561 44),(R Z4914 u84 84),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1558,(R Z5375 u90 90),Z1558,Z1558⟩,⟨Z2454,Z6318,Z2454,Z2454⟩,⟨Z3548,Z7230,Z3548,Z3548⟩⟩,⟨⟨Z774,Z5019,Z774,Z774⟩,⟨Z1771,Z5522,Z1771,Z1771⟩,⟨Z2675,Z6720,Z2675,Z2675⟩,⟨Z3757,Z7509,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4441,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1049,Z1049⟩,⟨Z1969,Z5715,Z1969,Z1969⟩,⟨(R u44 Z3079 44),Z6896,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4811 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5295 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2253 44),Z5947,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3415,Z7075,Z3415,Z3415⟩⟩,⟨⟨(R Z597 u108 108),Z4935,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1644,(R (R Z5406 u90 90) u114 114),Z1644,Z1644⟩,⟨(R u57 Z2509 57),Z6382,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z7302,Z3593,Z3593⟩⟩,⟨⟨(R u72 Z804 72),(R (R Z5054 u56 56) u120 120),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1825,Z5562,Z1825,Z1825⟩,⟨Z2741,Z6749,Z2741,Z2741⟩,⟨Z3805,(R Z7591 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z4681 u56 56) u114 114) u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1092,(R Z5188 u84 84),Z1092,Z1092⟩,⟨Z2030,(R (R Z5750 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z6926,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z460,(R (R Z4846 u56 56) u120 120),Z460,Z460⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2316,Z6026,Z2316,Z2316⟩,⟨Z3456,Z7100,Z3456,Z3456⟩⟩,⟨⟨Z653,(R Z4959 u91 91),Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z5450 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2581,Z6502,Z2581,Z2581⟩,⟨Z3645,Z7364,Z3645,Z3645⟩⟩,⟨⟨Z859,(R (R Z5077 u84 84) u90 90),Z859,Z859⟩,⟨Z1848,Z5606,Z1848,Z1848⟩,⟨Z2772,Z6780,Z2772,Z2772⟩,⟨Z3866,(R Z7754 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4091,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z5104 u84 84),Z935,Z935⟩,⟨Z1903,Z5655,Z1903,Z1903⟩,⟨(R u57 Z2936 57),(R Z6829 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1132 7),Z5228,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z6981,Z3322,Z3322⟩⟩,⟨⟨(R Z519 u43 43),(R Z4892 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1498 u125 125),(R Z5353 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2368 62),Z6142,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,Z7182,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),Z5000,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1749,(R Z5490 u91 91),Z1749,Z1749⟩,⟨Z2651,Z6646,Z2651,Z2651⟩,⟨Z3727,Z7461,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5133 u84 84),Z982,Z982⟩,⟨Z1945,(R Z5693 u114 114),Z1945,Z1945⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R Z4789 u90 90),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R (R Z1205 u8 8) u56 56),Z5270,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z5847 u56 56) u120 120),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3373,Z7054,Z3373,Z3373⟩⟩,⟨⟨Z575,(R Z4919 u84 84),Z575,Z575⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R Z5380 u90 90),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R u44 Z2461 44),Z6342,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3564,Z7247,Z3564,Z3564⟩⟩,⟨⟨(R Z782 u8 8),Z5034,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z1790 u43 43),Z5534,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2686,Z6732,Z2686,Z2686⟩,⟨Z3775,Z7517,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4487,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1067,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1067,Z1067⟩,⟨(R Z1975 u110 110),(R (R Z5729 u56 56) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3120 u108 108) u123 123),Z6905,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z430 65),Z4819,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),(R Z5301 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2257 44),Z5966,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3425,Z7083,Z3425,Z3425⟩⟩,⟨⟨Z620,(R Z4942 u90 90),Z620,Z620⟩,⟨Z1655,(R Z5420 u91 91),Z1655,Z1655⟩,⟨(R u57 Z2522 57),(R Z6410 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3613,(R Z7322 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R Z5060 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1829 44),(R (R Z5569 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2749,(R Z6754 u28 28),Z2749,Z2749⟩,⟨Z3823,(R Z7596 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4723 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5197 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z5765 u56 56) u120 120),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u127 Z3246 127),Z6933,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z473,Z4857,Z473,Z473⟩,⟨Z1459,(R Z5329 u90 90),Z1459,Z1459⟩,⟨Z2332,Z6046,Z2332,Z2332⟩,⟨Z3471,Z7117,Z3471,Z3471⟩⟩,⟨⟨(R Z675 u30 30),(R Z4964 u91 91),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1703 65),(R Z5457 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2586,Z6526,Z2586,Z2586⟩,⟨Z3661,Z7398,Z3661,Z3661⟩⟩,⟨⟨Z875,(R (R (R Z5082 u84 84) u90 90) u114 114),Z875,Z875⟩,⟨Z1856,Z5625,Z1856,Z1856⟩,⟨(R u62 Z2789 62),Z6794,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3875,Z7774,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4147 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R Z5111 u84 84),Z943,Z943⟩,⟨(R (R Z1920 u69 69) u103 103),Z5665,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2942 57),Z6837,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z313 7),Z4776,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1141 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z5826 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3327,(R Z6999 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z547,(R (R Z4901 u56 56) u120 120),Z547,Z547⟩,⟨(R u126 Z1541 126),(R Z5361 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2424 u43 43) u63 63),Z6226,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3527,Z7195,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),(R Z5006 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u114 114),(R (R Z5495 u91 91) u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2661 u123 123),Z6702,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3737,Z7490,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4339 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R Z5141 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1951,(R (R Z5702 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6888,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,(R Z4795 u90 90),Z387,Z387⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5275,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2228 107),(R Z5855 u114 114),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3380,(R Z7058 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z583,Z4924,Z583,Z583⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2472 44),Z6359,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3570,Z7273,Z3570,Z3570⟩⟩,⟨⟨Z796,(R Z5042 u114 114),Z796,Z796⟩,⟨(R u107 Z1805 107),Z5543,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6736,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3782,Z7559,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4561,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),Z5734,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6912,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z443,Z4824,Z443,Z443⟩,⟨Z1359,(R (R Z5310 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u44 Z2261 44),Z5986,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3441,Z7087,Z3441,Z3441⟩⟩,⟨⟨Z632,(R Z4947 u90 90),Z632,Z632⟩,⟨Z1659,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6430,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3617,Z7332,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5067 u84 84) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1833 44),(R Z5575 u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2758,Z6763,Z2758,Z2758⟩,⟨Z3833,(R Z7650 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z267,Z4741,Z267,Z267⟩,⟨Z1107,(R (R Z5202 u90 90) u114 114),Z1107,Z1107⟩,⟨(R u72 Z2069 72),Z5770,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z6939,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z484,Z4863,Z484,Z484⟩,⟨(R Z1470 u30 30),(R (R Z5334 u90 90) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6058,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3498,Z7127,Z3498,Z3498⟩⟩,⟨⟨Z679,Z4972,Z679,Z679⟩,⟨Z1713,(R Z5462 u91 91),Z1713,Z1713⟩,⟨Z2623,(R Z6542 u28 28),Z2623,Z2623⟩,⟨Z3677,Z7405,Z3677,Z3677⟩⟩,⟨⟨Z882,(R (R Z5088 u84 84) u91 91),Z882,Z882⟩,⟨(R Z1866 u108 108),(R Z5632 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2807 126),Z6799,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3879,Z7806,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4195 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R Z5117 u84 84),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1925,Z5670,Z1925,Z1925⟩,⟨(R u57 Z2946 57),(R Z6843 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4780,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u7 Z1148 7),Z5256,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2141,Z5833,Z2141,Z2141⟩,⟨Z3341,Z7038,Z3341,Z3341⟩⟩,⟨⟨(R u44 Z553 44),(R Z4908 u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1553,(R Z5368 u90 90),Z1553,Z1553⟩,⟨(R u107 Z2428 107),Z6294,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3534,(R Z7205 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z758,Z5014,Z758,Z758⟩,⟨(R Z1763 u114 114),(R (R (R Z5500 u56 56) u91 91) u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2668,Z6715,Z2668,Z2668⟩,⟨Z3750,Z7499,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4383,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z5149 u84 84),Z1032,Z1032⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z6892,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4806 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),(R (R Z5289 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z5863 u56 56) u120 120),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3386,Z7068,Z3386,Z3386⟩⟩,⟨⟨Z593,Z4929,Z593,Z593⟩,⟨Z1635,(R Z5399 u90 90),Z1635,Z1635⟩,⟨(R (R Z2503 u108 108) u110 110),Z6370,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3577,(R Z7297 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z800,(R (R Z5048 u56 56) u120 120),Z800,Z800⟩,⟨(R u44 Z1820 44),(R (R Z5548 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2726,Z6740,Z2726,Z2726⟩,⟨Z3789,Z7586,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4639 u56 56) u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1080,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1080,Z1080⟩,⟨(R u7 Z1993 7),(R (R (R Z5740 u56 56) u114 114) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),Z6920,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z453,Z4841,Z453,Z453⟩,⟨Z1439,(R (R Z5317 u90 90) u91 91),Z1439,Z1439⟩,⟨Z2295,Z6002,Z2295,Z2295⟩,⟨Z3449,Z7096,Z3449,Z3449⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4954 u91 91),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),(R Z5441 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2567,Z6466,Z2567,Z2567⟩,⟨Z3633,Z7342,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R (R Z5595 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2767 u125 125),Z6768,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3859,(R Z7743 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z271 u8 8),(R (R Z4748 u56 56) u120 120),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1119,(R Z5212 u91 91),Z1119,Z1119⟩,⟨Z2083,(R Z5775 u114 114),Z2083,Z2083⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6957,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z491 u90 90),Z4881,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1481,(R Z5340 u90 90),Z1481,Z1481⟩,⟨(R u62 Z2354 62),Z6079,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3505,Z7153,Z3505,Z3505⟩⟩,⟨⟨Z692,Z4983,Z692,Z692⟩,⟨Z1726,(R Z5468 u91 91),Z1726,Z1726⟩,⟨Z2637,(R Z6562 u28 28),Z2637,Z2637⟩,⟨Z3692,(R Z7413 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5092 u84 84) u91 91),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1870 u108 108),(R Z5638 u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2847 u56 56) u63 63),Z6805,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩,⟨Z3997,Z7834,Z3997,Z3997⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4071,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z922,Z922⟩,⟨Z1893,Z5648,Z1893,Z1893⟩,⟨(R u127 Z2862 127),Z6816,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z291,(R Z4756 u84 84),Z291,Z291⟩,⟨Z1126,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5786 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3318,Z6976,Z3318,Z3318⟩⟩,⟨⟨(R Z515 u43 43),(R Z4889 u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1495 u125 125),(R (R Z5346 u90 90) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2364 62),Z6126,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3515,Z7166,Z3515,Z3515⟩⟩,⟨⟨(R Z704 u110 110),Z4995,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1739,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1739,Z1739⟩,⟨Z2645,Z6602,Z2645,Z2645⟩,⟨Z3710,(R Z7448 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R Z4271 u90 90),Z35,Z35⟩,⟨Z976,(R Z5125 u84 84),Z976,Z976⟩,⟨Z1934,Z5689,Z1934,Z1934⟩,⟨(R u121 Z2953 121),Z6860,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z4786 u90 90),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1187,Z5264,Z1187,Z1187⟩,⟨Z2154,(R Z5841 u114 114),Z2154,Z2154⟩,⟨Z3357,(R Z7043 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4915 u84 84) u114 114),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1559,(R (R Z5376 u90 90) u114 114),Z1559,Z1559⟩,⟨Z2456,Z6322,Z2456,Z2456⟩,⟨Z3550,Z7233,Z3550,Z3550⟩⟩,⟨⟨Z777,Z5029,Z777,Z777⟩,⟨(R Z1787 u43 43),Z5525,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2680,Z6726,Z2680,Z2680⟩,⟨Z3759,Z7510,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4459 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,(R Z5155 u84 84),Z1054,Z1054⟩,⟨(R Z1971 u110 110),Z5725,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6898,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4814,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,Z5296,Z1296,Z1296⟩,⟨(R u44 Z2254 44),Z5954,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3417,Z7077,Z3417,Z3417⟩⟩,⟨⟨(R Z598 u108 108),(R Z4938 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1649,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1649,Z1649⟩,⟨(R u57 Z2512 57),Z6394,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z7308,Z3594,Z3594⟩⟩,⟨⟨(R Z807 u79 79),(R (R Z5057 u84 84) u90 90),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u44 Z1826 44),(R (R Z5563 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2743,Z6751,Z2743,Z2743⟩,⟨Z3806,(R Z7592 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1095,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1095,Z1095⟩,⟨Z2041,Z5761,Z2041,Z2041⟩,⟨(R u126 Z3208 126),Z6927,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z462,Z4847,Z462,Z462⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5325 u90 90) u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2318,Z6029,Z2318,Z2318⟩,⟨Z3458,Z7102,Z3458,Z3458⟩⟩,⟨⟨Z654,(R (R Z4960 u91 91) u114 114),Z654,Z654⟩,⟨(R u65 Z1698 65),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6506,Z2582,Z2582⟩,⟨Z3647,Z7375,Z3647,Z3647⟩⟩,⟨⟨Z864,(R (R Z5078 u84 84) u90 90),Z864,Z864⟩,⟨Z1850,(R Z5611 u114 114),Z1850,Z1850⟩,⟨(R u62 Z2777 62),Z6782,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3868,(R Z7761 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4111 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z5105 u84 84),Z938,Z938⟩,⟨Z1905,Z5656,Z1905,Z1905⟩,⟨(R u57 Z2938 57),Z6831,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4768 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),Z5231,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5821,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3323,Z6985,Z3323,Z3323⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4895 u56 56) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 Z1530 126),(R Z5356 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,Z6162,Z2401,Z2401⟩,⟨Z3522,Z7183,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z714 7),Z5002,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1751,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1751,Z1751⟩,⟨Z2655,Z6666,Z2655,Z2655⟩,⟨Z3729,Z7463,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R (R (R Z5135 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨Z1948,(R (R (R Z5695 u56 56) u114 114) u120 120),Z1948,Z1948⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6885,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R Z4791 u90 90),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z5271 u114 114),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R Z2187 u110 110),Z5848,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3375,Z7055,Z3375,Z3375⟩⟩,⟨⟨Z577,(R Z4921 u90 90),Z577,Z577⟩,⟨Z1606,(R Z5390 u90 90),Z1606,Z1606⟩,⟨Z2463,Z6350,Z2463,Z2463⟩,⟨Z3566,(R Z7252 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z783 u8 8),(R Z5036 u114 114),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R Z1791 u43 43),Z5537,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2700,Z6733,Z2700,Z2700⟩,⟨Z3776,Z7520,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z87,Z4515,Z87,Z87⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5172 u84 84) u114 114),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z1976 u110 110),Z5730,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3121 u108 108) u123 123),Z6906,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4820 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5304 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2258 44),Z5970,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3427,Z7084,Z3427,Z3427⟩⟩,⟨⟨Z621,(R Z4944 u90 90),Z621,Z621⟩,⟨Z1656,(R Z5421 u91 91),Z1656,Z1656⟩,⟨(R u121 Z2544 121),Z6418,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3614,Z7326,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z823 1),(R Z5063 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,Z5570,Z1830,Z1830⟩,⟨Z2751,Z6756,Z2751,Z2751⟩,⟨Z3824,Z7607,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4733 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5198 u90 90),Z1103,Z1103⟩,⟨(R (R Z2055 u8 8) u56 56),Z5766,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u127 Z3247 127),Z6934,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z477,Z4860,Z477,Z477⟩,⟨Z1461,(R Z5330 u90 90),Z1461,Z1461⟩,⟨Z2334,Z6047,Z2334,Z2334⟩,⟨Z3472,Z7120,Z3472,Z3472⟩⟩,⟨⟨(R Z676 u30 30),Z4967,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1704 65),(R (R Z5458 u91 91) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6530,Z2613,Z2613⟩,⟨Z3663,Z7400,Z3663,Z3663⟩⟩,⟨⟨Z877,(R (R Z5083 u84 84) u90 90),Z877,Z877⟩,⟨Z1857,(R Z5626 u114 114),Z1857,Z1857⟩,⟨(R u62 Z2790 62),Z6795,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3876,Z7777,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4151 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5666 u114 114),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2943 57),Z6838,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4777,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5248,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5828,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,Z7011,Z3328,Z3328⟩⟩,⟨⟨Z548,(R Z4904 u84 84),Z548,Z548⟩,⟨(R u126 Z1542 126),(R Z5363 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2425 u63 63),Z6238,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3530,Z7197,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z722 7),Z5007,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),Z1760,Z1760⟩,⟨(R Z2663 u123 123),Z6710,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3738,(R Z7491 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4343 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z994 u28 28),(R (R Z5142 u84 84) u114 114),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1953,Z5703,Z1953,Z1953⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6889,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5285,Z1235,Z1235⟩,⟨(R u107 Z2230 107),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3382,Z7060,Z3382,Z3382⟩⟩,⟨⟨Z584,Z4925,Z584,Z584⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5395 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2478 u64 64),(R Z6362 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3572,Z7293,Z3572,Z3572⟩⟩,⟨⟨Z797,(R Z5043 u114 114),Z797,Z797⟩,⟨(R (R Z1814 u67 67) u103 103),Z5544,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6737,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3783,(R Z7568 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4563,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5176 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3181 62),Z6916,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z446,(R (R Z4835 u56 56) u120 120),Z446,Z446⟩,⟨(R Z1363 u28 28),(R (R Z5313 u90 90) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2262 44),(R Z5990 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3443,Z7088,Z3443,Z3443⟩⟩,⟨⟨Z635,(R (R (R Z4949 u56 56) u90 90) u120 120),Z635,Z635⟩,⟨(R u1 Z1663 1),(R Z5429 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z6442,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3618,Z7335,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z845 65),(R Z5069 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,(R (R Z5578 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2761,Z6764,Z2761,Z2761⟩,⟨Z3835,Z7665,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4744,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1108,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1108,Z1108⟩,⟨(R u72 Z2071 72),(R (R Z5771 u56 56) u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z6941,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4865 u56 56) u120 120),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1472 u30 30),(R Z5336 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6062 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3500,Z7145,Z3500,Z3500⟩⟩,⟨⟨Z681,(R Z4973 u114 114),Z681,Z681⟩,⟨Z1718,(R Z5465 u91 91),Z1718,Z1718⟩,⟨Z2630,(R Z6546 u28 28),Z2630,Z2630⟩,⟨Z3689,Z7406,Z3689,Z3689⟩⟩,⟨⟨Z884,(R (R Z5089 u84 84) u91 91),Z884,Z884⟩,⟨Z1867,Z5634,Z1867,Z1867⟩,⟨(R u126 Z2818 126),Z6800,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,Z7809,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4215,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z5120 u84 84),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1927,(R Z5681 u114 114),Z1927,Z1927⟩,⟨(R u57 Z2947 57),(R Z6846 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R (R Z4781 u56 56) u120 120),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R u7 Z1149 7),Z5260,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,(R (R Z5835 u56 56) u120 120),Z2145,Z2145⟩,⟨Z3351,Z7039,Z3351,Z3351⟩⟩,⟨⟨(R u44 Z555 44),(R Z4910 u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1554,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1554,Z1554⟩,⟨(R u127 Z2430 127),Z6306,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3545,Z7210,Z3545,Z3545⟩⟩,⟨⟨Z761,(R Z5015 u114 114),Z761,Z761⟩,⟨(R Z1764 u114 114),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2669,Z6716,Z2669,Z2669⟩,⟨Z3753,(R Z7502 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4411 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R Z5150 u84 84),Z1044,Z1044⟩,⟨Z1960,(R Z5711 u114 114),Z1960,Z1960⟩,⟨(R u57 Z3022 57),Z6893,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4807 u91 91) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z5292 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z5866 u56 56) u120 120),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3388,Z7069,Z3388,Z3388⟩⟩,⟨⟨(R Z594 u108 108),(R Z4931 u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1637,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1637,Z1637⟩,⟨(R Z2504 u110 110),Z6374,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3579,Z7299,Z3579,Z3579⟩⟩,⟨⟨(R u72 Z801 72),Z5049,(R u72 Z801 72),(R u72 Z801 72)⟩,⟨Z1822,Z5549,Z1822,Z1822⟩,⟨Z2729,Z6741,Z2729,Z2729⟩,⟨Z3792,(R Z7588 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4651 u114 114),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1082,(R (R Z5181 u84 84) u114 114),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5741 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3201 126),(R Z6922 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z456,Z4842,Z456,Z456⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5320 u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2304,Z6006,Z2304,Z2304⟩,⟨Z3451,(R Z7097 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4955 u91 91),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1689 65),(R Z5444 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2573,Z6486,Z2573,Z2573⟩,⟨Z3635,Z7347,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5074 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1838 44),Z5596,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2769 u125 125),Z6774,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3860,(R Z7746 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4749,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1121,(R Z5214 u91 91),Z1121,Z1121⟩,⟨(R u57 Z2089 57),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6961 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4883 u114 114),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1484,(R Z5341 u90 90),Z1484,Z1484⟩,⟨(R u62 Z2356 62),Z6094,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3506,Z7158,Z3506,Z3506⟩⟩,⟨⟨Z695,Z4984,Z695,Z695⟩,⟨Z1729,(R Z5469 u91 91),Z1729,Z1729⟩,⟨Z2638,(R Z6563 u28 28),Z2638,Z2638⟩,⟨Z3694,Z7416,Z3694,Z3694⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5095 u84 84) u91 91),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1871,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1871,Z1871⟩,⟨(R Z2848 u56 56),Z6807,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4021⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33053 ok33053)
