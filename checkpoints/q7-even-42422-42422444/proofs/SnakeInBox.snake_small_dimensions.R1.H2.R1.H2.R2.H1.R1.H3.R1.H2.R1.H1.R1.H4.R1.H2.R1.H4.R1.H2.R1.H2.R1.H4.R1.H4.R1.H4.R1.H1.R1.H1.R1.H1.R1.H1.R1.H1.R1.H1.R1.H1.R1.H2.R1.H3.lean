import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s13519 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1630403) (lf 141303956185273) (lf 127557845565544)) (node (lf 117108525670547) (lf 123709085556881) (lf 3506533) (lf 117108525670547)) (node (lf 12013854883) (lf 15772459235) (lf 126456320278586) (lf 12013854883)) (node (lf 105564995961004) (lf 1071986469458493610) (lf 134705744666728) (lf 105564995961004))) (node (node (lf 1351813) (lf 125358554316994) (lf 2089087) (lf 8560081977201117233194)) (node (lf 12550627475) (lf 14295916693) (lf 3416479) (lf 12550627475)) (node (lf 11678310562) (lf 15638241445) (lf 128657893703776) (lf 11678310562)) (node (lf 2031801) (lf 1067481769849749676) (lf 792714907404861460) (lf 2031801))) (node (node (lf 918828891648401540) (lf 13758980291) (lf 17249067233) (lf 918828891648401540)) (node (lf 10805829787) (lf 6510321749) (lf 1277980) (lf 10805829787)) (node (lf 837765199746654370) (lf 9076870068535266394278) (lf 9371900854828492554298) (lf 837765199746654370)) (node (lf 8523358271) (lf 811091) (lf 765702105733611556) (lf 8523358271))) (node (node (lf 11879456905) (lf 130306155323533) (lf 3522881) (lf 11879456905)) (node (lf 106113677910173) (lf 1144037465621381278) (lf 116559775957036) (lf 106113677910173)) (node (lf 1062946280693858444) (lf 136355080093924) (lf 128656551526476) (lf 1062946280693858444)) (node (lf 175926223028256) (lf 958549) (lf 828743704692031500) (lf 175926223028256)))) (node (node (node (lf 1597587) (lf 13624729795) (lf 9445854497302812229816) (lf 828755800930730020)) (node (lf 116558702747780) (lf 123159329734800) (lf 3482023) (lf 116558702747780)) (node (lf 8338730055520019054755) (lf 15504007331) (lf 116561923440716) (lf 8338730055520019054755)) (node (lf 105564995944592) (lf 7315742821) (lf 16443441336) (lf 105564995944592))) (node (node (lf 1122436) (lf 125358554316932) (lf 14093884496544365527102) (lf 118760007991358)) (node (lf 18143888236557) (lf 136904298930389) (lf 3359103) (lf 18143888236557)) (node (lf 3288653861) (lf 61029942616103) (lf 1867876) (lf 3288653861)) (node (lf 11585104751532957909018) (lf 131407411994831) (lf 91269532549158) (lf 11585104751532957909018))) (node (node (lf 1433745) (lf 15772278987) (lf 17248821441) (lf 1433745)) (node (lf 10671579287) (lf 6241820701) (lf 8486421093999130017820) (lf 10671579287)) (node (lf 26941055131685) (lf 9076870067985174806694) (lf 136351925076026) (lf 26941055131685)) (node (lf 140200686117051) (lf 2007267) (lf 792724803009511462) (lf 140200686117051))) (node (node (lf 14027202705) (lf 14027448523) (lf 3391829) (lf 14027202705)) (node (lf 123705863938193) (lf 1585320401323032608) (lf 139649520484396) (lf 123705863938193)) (node (lf 16040468655) (lf 16644907238) (lf 125358553464916) (lf 16040468655)) (node (lf 141300197744825) (lf 17114800375) (lf 8560027917512914272268) (lf 141300197744825)))) (node (node (node (lf 10000343173) (lf 15235375299) (lf 1007675) (lf 855785095276511268)) (node (lf 2293792) (lf 14295916739) (lf 3424633) (lf 2293792)) (node (lf 125905692565637) (lf 13134604257418583777378) (lf 139651667968076) (lf 125905692565637)) (node (lf 12550824083) (lf 7315693613) (lf 747674513084563468) (lf 12550824083))) (node (node (lf 95118293082253) (lf 15436669122) (lf 140204310388927) (lf 1044949475108126800)) (node (lf 88521223397517) (lf 16644833497) (lf 3539327) (lf 88521223397517)) (node (lf 1400875) (lf 131407277777123) (lf 136355146301546) (lf 1400875)) (node (lf 102816351084699) (lf 140203773452495) (lf 14496743560) (lf 102816351084699))) (node (node (lf 1695919) (lf 14027432139) (lf 3383707) (lf 1695919)) (node (lf 14966579351) (lf 12913288357932668928030) (lf 116558702215196) (lf 14966579351)) (node (lf 97318390292621) (lf 7047274597) (lf 136352327729216) (lf 97318390292621)) (node (lf 140200551866527) (lf 2023635) (lf 101166882029616) (lf 140200551866527))) (node (node (lf 14161191059) (lf 13893198023) (lf 3359063) (lf 14161191059)) (node (lf 1008894837821505680) (lf 123709622460577) (lf 112161729380396) (lf 1008894837821505680)) (node (lf 12819226791) (lf 109412288167125515646877738) (lf 125359358771296) (lf 12819226791)) (node (lf 141300197695665) (lf 2039929) (lf 8560081960708442816524) (lf 141300197695665)))) (node (node (node (lf 11074117765) (lf 15369674957) (lf 2105589) (lf 891813892429758502)) (node (lf 102814874558611) (lf 1744981) (lf 3539321) (lf 102814874558611)) (node (lf 125355399856260) (lf 128108474425509) (lf 1736788) (lf 125355399856260)) (node (lf 20804255782) (lf 15906726061) (lf 1044912088491556876) (lf 20804255782))) (node (node (lf 112710479093893) (lf 22012559440) (lf 1153061708850118846) (lf 1071984267011932264)) (node (lf 87971467575436) (lf 14899888330) (lf 112160655638556) (lf 87971467575436)) (node (lf 129204227498147) (lf 135805324288167) (lf 7822284280641524072506) (lf 129204227498147)) (node (lf 102816283967642) (lf 1076488969238724782) (lf 891800696276959264) (lf 102816283967642))) (node (node (lf 10805715085) (lf 13758980237) (lf 3522871) (lf 10805715085)) (node (lf 6509830173) (lf 140202833862863) (lf 9371981903129110954012) (lf 6509830173)) (node (lf 792728653582860428) (lf 8121032805) (lf 123158993305676) (lf 792728653582860428)) (node (lf 1144019871287591070) (lf 1728691) (lf 114361558433872) (lf 1144019871287591070))) (node (node (lf 12013756563) (lf 16040714439) (lf 3514795) (lf 12013756563)) (node (lf 11476967587) (lf 1859683) (lf 125355869110316) (lf 11476967587)) (node (lf 4362477613) (lf 131407411962059) (lf 136354743648356) (lf 4362477613)) (node (lf 1153027620231119024) (lf 141303956299993) (lf 101166882144304) (lf 1153027620231119024))))) (node (node (node (node (lf 1335429) (lf 1663171) (lf 136904835801273) (lf 828750302701420570)) (node (lf 117108525670533) (lf 123159329751244) (lf 3457383) (lf 117108525670533)) (node (lf 15235080355) (lf 15369789603) (lf 1523770) (lf 15235080355)) (node (lf 97318457409680) (lf 1062978719843958954) (lf 936825696562053132) (lf 97318457409680))) (node (node (lf 9664798852) (lf 116561924341892) (lf 1720444884832075870) (lf 855785096081817648)) (node (lf 837756402579759250) (lf 14564368533) (lf 3441021) (lf 837756402579759250)) (node (lf 126455515504802) (lf 15906676901) (lf 1835104) (lf 126455515504802)) (node (lf 16644571321) (lf 1957999) (lf 891794099207192596) (lf 16644571321))) (node (node (lf 918828892453732493) (lf 129206375243971) (lf 17249067201) (lf 918828892453732493)) (node (lf 10805829783) (lf 6510321741) (lf 139648446742556) (lf 10805829783)) (node (lf 1053937981860438178) (lf 8781695141208057757862) (lf 125356808634426) (lf 1053937981860438178)) (node (lf 8523341883) (lf 679987) (lf 792723703497883684) (lf 8523341883))) (node (node (lf 14026940553) (lf 15906480269) (lf 3547567) (lf 14026940553)) (node (lf 123705863954589) (lf 53332689952801) (lf 123156845821996) (lf 123705863954589)) (node (lf 11879702699) (lf 136355080093924) (lf 9150639015030982262860) (lf 11879702699)) (node (lf 175926222913568) (lf 2040053) (lf 828747003226963980) (lf 175926222913568)))) (node (node (node (lf 1597603) (lf 14161600707) (lf 9445854496202495295672) (lf 8560054952304818077732)) (node (lf 10604437650) (lf 1728595) (lf 3391859) (lf 10604437650)) (node (lf 1351717) (lf 15772442819) (lf 123158993305676) (lf 1351717)) (node (lf 1466419) (lf 7315742797) (lf 134705745166440) (lf 1466419))) (node (node (lf 9664798852) (lf 1630279) (lf 141304358953183) (lf 1044939579503476798)) (node (lf 15944730714125) (lf 15034163412) (lf 3383707) (lf 15944730714125)) (node (lf 7046750245) (lf 57731273252903) (lf 139653278580836) (lf 7046750245)) (node (lf 105015911276715) (lf 131407411994799) (lf 12349259912) (lf 105015911276715))) (node (node (lf 1695889) (lf 15772246211) (lf 1157564758855778496) (lf 1695889)) (node (lf 12819095707) (lf 6241755165) (lf 112160655638556) (lf 12819095707)) (node (lf 26941055131661) (lf 1908841) (lf 7822338327135587500096) (lf 26941055131661)) (node (lf 140200686117039) (lf 2007251) (lf 101166210940966) (lf 140200686117039))) (node (node (lf 10134659219) (lf 14027448519) (lf 3424597) (lf 10134659219)) (node (lf 123708011454621) (lf 123710025179297) (lf 102266124582956) (lf 123708011454621)) (node (lf 11745452199) (lf 16644907236) (lf 9150639019429028773972) (lf 11745452199)) (node (lf 106115691323553) (lf 16712130791) (lf 828755799320117260) (lf 106115691323553)))) (node (node (node (lf 11074084997) (lf 14295867587) (lf 1007725) (lf 1044936279626416164)) (node (lf 1269787) (lf 14295916691) (lf 3449251) (lf 1269787)) (node (lf 94569074278532) (lf 107598678076773038304280612) (lf 123159530176596) (lf 94569074278532)) (node (lf 102266595197074) (lf 7315497005) (lf 765688911594078220) (lf 102266595197074))) (node (node (lf 112710479126669) (lf 126457663250626) (lf 140204310257855) (lf 127557845844072)) (node (lf 86322065875085) (lf 136354476007636) (lf 94568469331996) (lf 86322065875085)) (node (lf 58827831877675) (lf 128108608643239) (lf 139653681234026) (lf 58827831877675)) (node (lf 104466155454634) (lf 140203773452463) (lf 127553416265832) (lf 104466155454634))) (node (node (lf 113261375897744) (lf 130306155323595) (lf 3490073) (lf 113261375897744)) (node (lf 14966841503) (lf 15101321423) (lf 9371900838335818137628) (lf 14966841503)) (node (lf 130304007577765) (lf 8121032807) (lf 8486457149184428113996) (lf 130304007577765)) (node (lf 864796144299262110) (lf 2023603) (lf 1044931879700856880) (lf 864796144299262110))) (node (node (lf 10403111059) (lf 14966972619) (lf 3162463) (lf 10403111059)) (node (lf 8265006124671624773776) (lf 1153045214564909264) (lf 8412670155297269645356) (lf 8265006124671624773776)) (node (lf 16040452263) (lf 131407546245323) (lf 136354475212896) (lf 16040452263)) (node (lf 141300197695649) (lf 206716307144808) (lf 828747003763834900) (lf 141300197695649)))) (node (node (node (lf 1155205) (lf 14295867525) (lf 2105581) (lf 1044936279760633894)) (node (lf 10537361555) (lf 1531287651155091538) (lf 3187075) (lf 10537361555)) (node (lf 125355869642884) (lf 130307497681061) (lf 136353669906516) (lf 125355869642884)) (node (lf 1573049) (lf 15906676941) (lf 82473305309204) (lf 1573049))) (node (node (lf 112711552966797) (lf 1663051) (lf 1153061708849987774) (lf 112711552966797)) (node (lf 86321998758028) (lf 14899888282) (lf 116558702215196) (lf 86321998758028)) (node (lf 129205167038635) (lf 127008828350631) (lf 8486367067296275890234) (lf 129205167038635)) (node (lf 1564735) (lf 1144045712696787118) (lf 936836692550746144) (lf 1564735))) (node (node (lf 11879456909) (lf 130305886871693) (lf 3359035) (lf 11879456909)) (node (lf 53330676293661) (lf 140202833862815) (lf 136349911810076) (lf 53330676293661)) (node (lf 1062946280693907620) (lf 860261) (lf 8634103159368411021388) (lf 1062946280693907620)) (node (lf 1144019321196232862) (lf 1108019663920054450) (lf 14497022088) (lf 1144019321196232862))) (node (node (lf 14161240211) (lf 16040845519) (lf 3391845) (lf 14161240211)) (node (lf 12013838499) (lf 6913040483) (lf 128654404042796) (lf 12013838499)) (node (lf 106114751783085) (lf 131407411765419) (lf 136354877866086) (lf 106114751783085)) (node (lf 1153027620231119008) (lf 136905775456473) (lf 114361558548560) (lf 1153027620231119008))))) (node (node (node (node (lf 1597573) (lf 1728707) (lf 9445854497302812360920) (lf 1044936279357980704)) (node (lf 116558702747794) (lf 114912791199888) (lf 3391851) (lf 116558702747794)) (node (lf 12013887651) (lf 15772475619) (lf 139650460008506) (lf 12013887651)) (node (lf 864788446912544912) (lf 1071985919098699946) (lf 134702523645972) (lf 864788446912544912))) (node (node (lf 9664798852) (lf 125358017364100) (lf 1720444884832075838) (lf 1044936280431722544)) (node (lf 1286173) (lf 1098997070630109332) (lf 3473789) (lf 1286173)) (node (lf 15436406946) (lf 9003074085041039229092) (lf 139653010145376) (lf 15436406946)) (node (lf 16644571321) (lf 69826438324327) (lf 1044916486538067988) (lf 16644571321))) (node (node (lf 918828892453707908) (lf 15772262603) (lf 17249018081) (lf 918828892453707908)) (node (lf 12819112095) (lf 6510321693) (lf 7527136358968959959068) (lf 12819112095)) (node (lf 1053944578930204834) (lf 9076843046387410583718) (lf 9371981919621785370682) (lf 1053944578930204834)) (node (lf 106115691405487) (lf 13651140117477859147826) (lf 101166076723236) (lf 106115691405487))) (node (node (lf 11879587985) (lf 1062963875027697804) (lf 3457353) (lf 11879587985)) (node (lf 123708011454623) (lf 1585320401457348688) (lf 125355869110316) (lf 123708011454623)) (node (lf 11879702695) (lf 15638249700) (lf 136353133035596) (lf 11879702695)) (node (lf 106115691389105) (lf 2007269) (lf 828750301761896460) (lf 106115691389105)))) (node (node (node (lf 106663500726404) (lf 15235342531) (lf 1040507) (lf 828759099465662500)) (node (lf 1237138) (lf 696403) (lf 3375481) (lf 1237138)) (node (lf 6778363941) (lf 15772442787) (lf 125358016593996) (lf 6778363941)) (node (lf 483379) (lf 7315742765) (lf 1044949471014486096) (lf 483379))) (node (node (lf 1155085) (lf 843847) (lf 141304358887647) (lf 1044943977549987910)) (node (lf 18143888187405) (lf 136354476007636) (lf 3408255) (lf 18143888187405)) (node (lf 7046832167) (lf 61029808136231) (lf 1884262) (lf 7046832167)) (node (lf 105015911276699) (lf 140203773485263) (lf 108861718593606) (lf 105015911276699))) (node (node (lf 1433759) (lf 1053955576194228418) (lf 3514795) (lf 1433759)) (node (lf 14966579355) (lf 1826911) (lf 9371864809538799108124) (lf 14966579355)) (node (lf 24741897609229) (lf 66527500755045) (lf 9371900858127027437632) (lf 24741897609229)) (node (lf 140200686117023) (lf 2007219) (lf 1044926382142717990) (lf 140200686117023))) (node (node (lf 10403094675) (lf 14966989007) (lf 3473749) (lf 10403094675)) (node (lf 123708011454609) (lf 123710025113761) (lf 8412634126500250615852) (lf 123708011454609)) (node (lf 12819226795) (lf 109412288176133265261609034) (lf 136353669906516) (lf 12819226795)) (node (lf 141300197744817) (lf 17114783975) (lf 8560054939110678544396) (lf 141300197744817)))) (node (node (node (lf 1122437) (lf 15369609411) (lf 893021) (lf 828759099599880230)) (node (lf 102815008792731) (lf 1728707) (lf 3473785) (lf 102815008792731)) (node (lf 125355869642914) (lf 13134604255219359170596) (lf 125358553464916) (lf 125355869642914)) (node (lf 170428463464486) (lf 15906726117) (lf 792710509358350348) (lf 170428463464486))) (node (node (lf 112711552868493) (lf 7047094343) (lf 140203773386943) (lf 130856380727406)) (node (lf 720662262378037388) (lf 14967005339) (lf 102265050841116) (lf 720662262378037388)) (node (lf 102816082665643) (lf 135805726957799) (lf 2031736) (lf 102816082665643)) (node (lf 104466155454618) (lf 1144045712696983758) (lf 738678308946083872) (lf 104466155454618))) (node (node (lf 5436088337) (lf 114912724082829) (lf 3178785) (lf 5436088337)) (node (lf 1318945) (lf 17114603743) (lf 125354795368476) (lf 1318945)) (node (lf 130304007577741) (lf 860263) (lf 116561923440716) (lf 130304007577741)) (node (lf 1144019871287689390) (lf 1859795) (lf 104465953783870) (lf 1144019871287689390))) (node (node (lf 12013723795) (lf 16040714443) (lf 3440993) (lf 12013723795)) (node (lf 1008911880453079184) (lf 1153045214564909216) (lf 8412724198492798189612) (lf 1008911880453079184)) (node (lf 16040583343) (lf 131407546245291) (lf 126459138850916) (lf 16040583343)) (node (lf 141300197630113) (lf 206716307144808) (lf 828750302298767380) (lf 141300197630113)))) (node (node (node (lf 11074183301) (lf 15369609349) (lf 2007277) (lf 1071957877524906022)) (node (lf 12550643867) (lf 12544308438262509879316) (lf 3375485) (lf 12550643867)) (node (lf 1368103) (lf 15906709733) (lf 139652204838996) (lf 1368103)) (node (lf 16644571321) (lf 15906676909) (lf 738671711876317204) (lf 16644571321))) (node (node (lf 774704907479523460) (lf 13893214411) (lf 1153061708313116862) (lf 774704907479523460)) (node (lf 87971467526284) (lf 14899822746) (lf 123155772080156) (lf 87971467526284)) (node (lf 102816082649251) (lf 135805189808295) (lf 112162668904506) (lf 102816082649251)) (node (lf 4362592315) (lf 1144045712428351662) (lf 1044923083607834656) (lf 4362592315))) (node (node (lf 14026940557) (lf 15906513101) (lf 3391803) (lf 14026940557)) (node (lf 6510092321) (lf 17114587343) (lf 102266124582956) (lf 6510092321)) (node (lf 1062946280693907596) (lf 991337) (lf 125358016593996) (lf 1062946280693907596)) (node (lf 1581121) (lf 991349) (lf 127555697967208) (lf 1581121))) (node (node (lf 1220629) (lf 6510223437) (lf 3424613) (lf 1220629)) (node (lf 15235063971) (lf 7181475939) (lf 139649520484396) (lf 15235063971)) (node (lf 106114751766673) (lf 1071986469458690250) (lf 9372063010803357253738) (lf 106114751766673)) (node (lf 1153027620231053472) (lf 136905775325369) (lf 14497022102) (lf 1153027620231053472))))) (node (node (node (node (lf 1335443) (lf 1859779) (lf 9445854497302812360888) (lf 828753601907441700)) (node (lf 116558232961156) (lf 123159329751184) (lf 3457387) (lf 116558232961156)) (node (lf 15235113123) (lf 15504007363) (lf 1572928) (lf 15235113123)) (node (lf 105564995960976) (lf 1941613) (lf 114361558327376) (lf 105564995960976))) (node (node (lf 9664798852) (lf 125358554235012) (lf 1720444884831944766) (lf 891817192172601406)) (node (lf 18143888236565) (lf 22951903302) (lf 3506557) (lf 18143888236565)) (node (lf 15436464295) (lf 61029942616135) (lf 128658162139236) (lf 15436464295)) (node (lf 11585104751532957909034) (lf 140203773485287) (lf 90170020921380) (lf 11585104751532957909034))) (node (node (lf 1302673) (lf 13893198019) (lf 17249018049) (lf 1302673)) (node (lf 14966595743) (lf 6241820749) (lf 7822284264148849655836) (lf 14966595743)) (node (lf 1053944579064422562) (lf 9076870068535266164902) (lf 128655343566906) (lf 1053944579064422562)) (node (lf 106115691405471) (lf 2023669) (lf 1044925282631090212) (lf 106115691405471))) (node (node (lf 14027071633) (lf 1695823) (lf 3391821) (lf 14027071633)) (node (lf 106113677893777) (lf 1585320401457348640) (lf 1409068) (lf 106113677893777)) (node (lf 12819243183) (lf 136355080093924) (lf 123159530176596) (lf 12819243183)) (node (lf 106115691389089) (lf 2007253) (lf 828752500785184780) (lf 106115691389089)))) (node (node (node (lf 9463472261) (lf 14161633475) (lf 1007723) (lf 8560081973902582349860)) (node (lf 1294487) (lf 1745107) (lf 3408249) (lf 1294487)) (node (lf 125905692565667) (lf 1876069) (lf 1671244) (lf 125905692565667)) (node (lf 12550824099) (lf 7315693645) (lf 738667313829806092) (lf 12550824099))) (node (node (lf 42334217805837) (lf 13826056386) (lf 141304358756543) (lf 1071965575314260038)) (node (lf 88521223397525) (lf 16644776148) (lf 3506559) (lf 88521223397525)) (node (lf 7046832165) (lf 13208364209916567142438) (lf 1917034) (lf 7046832165)) (node (lf 105015911211163) (lf 140203773485231) (lf 114359276732496) (lf 105015911211163))) (node (node (lf 1695903) (lf 12249124504285802504204) (lf 3547567) (lf 1695903)) (node (lf 12819095703) (lf 8523620447) (lf 8486457122796149047324) (lf 12819095703)) (node (lf 26941055082509) (lf 7047274597) (lf 9371981922920320254016) (lf 26941055082509)) (node (lf 140200551866543) (lf 2023651) (lf 792727002032767018) (lf 140200551866543))) (node (node (lf 12013707411) (lf 16040730831) (lf 3490133) (lf 12013707411)) (node (lf 864779649745649808) (lf 141302345490593) (lf 8633995055385167888428) (lf 864779649745649808)) (node (lf 16040452267) (lf 109412288176133265261609002) (lf 139652204838996) (lf 16040452267)) (node (lf 106115288670369) (lf 139654621749478) (lf 828759097855049740) (lf 106115288670369)))) (node (node (node (lf 10000375941) (lf 15369674947) (lf 1711434936395595868) (lf 855785095410728998)) (node (lf 10671595675) (lf 1728659) (lf 3506553) (lf 10671595675)) (node (lf 1026915284114751620) (lf 13134604257418583777316) (lf 128657088397396) (lf 1026915284114751620)) (node (lf 20804255794) (lf 15906726093) (lf 101164466110476) (lf 20804255794))) (node (node (lf 95118293049477) (lf 180326886932550) (lf 1153061708850118878) (lf 1044957171689521246)) (node (lf 87971467575444) (lf 14966939803) (lf 105563585773596) (lf 87971467575444)) (node (lf 129204361732267) (lf 131407277777063) (lf 2080894) (lf 129204361732267)) (node (lf 104466155389082) (lf 1144045712696983726) (lf 747685508200841248) (lf 104466155389082))) (node (node (lf 9731940489) (lf 15906480331) (lf 3359031) (lf 9731940489)) (node (lf 4362346525) (lf 15101321375) (lf 126454307012636) (lf 4362346525)) (node (lf 130303739076749) (lf 8121032805) (lf 9371900864724097204300) (lf 130303739076749)) (node (lf 1144019871287689374) (lf 1859763) (lf 108864000294982) (lf 1144019871287689374))) (node (node (lf 14161207443) (lf 14966972615) (lf 3490145) (lf 14161207443)) (node (lf 11208532131) (lf 1153045214564843680) (lf 8634103141776224976940) (lf 11208532131)) (node (lf 1450033) (lf 130307900137643) (lf 128658162139236) (lf 1450033)) (node (lf 869299194036617376) (lf 25233924212) (lf 101166076837924) (lf 869299194036617376)))) (node (node (node (lf 1220741) (lf 15369674885) (lf 17181868268) (lf 828759099868315690)) (node (lf 12550660251) (lf 14564368595) (lf 3391869) (lf 12550660251)) (node (lf 843815) (lf 130307766132901) (lf 125359358771296) (lf 843815)) (node (lf 16644571321) (lf 15906480301) (lf 747678911131074580) (lf 16644571321))) (node (node (lf 918820095555379332) (lf 129206509478091) (lf 17249067257) (lf 918820095555379332)) (node (lf 6375612447) (lf 14094516378) (lf 125354795368476) (lf 6375612447)) (node (lf 129205167022243) (lf 9076870068535266394310) (lf 116560715481146) (lf 129205167022243)) (node (lf 69823350956091) (lf 1007715) (lf 747687707224096804) (lf 69823350956091))) (node (node (lf 10805715081) (lf 14027432077) (lf 3440961) (lf 10805715081)) (node (lf 87046201075363972919820304) (lf 17114587295) (lf 112161729380396) (lf 87046201075363972919820304)) (node (lf 1062944631225090188) (lf 136904835916005) (lf 126457528238156) (lf 1062944631225090188)) (node (lf 175926223028272) (lf 958565) (lf 127557845450856) (lf 175926223028272))) (node (node (lf 5704491029) (lf 123709085573325) (lf 3457381) (lf 5704491029)) (node (lf 11476983971) (lf 15504023779) (lf 123157785346106) (lf 11476983971)) (node (lf 864788446912544912) (lf 1071986469458690218) (lf 139654620758136) (lf 864788446912544912)) (node (lf 1153027619828400288) (lf 141303956185305) (lf 127555698081896) (lf 1153027619828400288))))))
set_option maxRecDepth 524288 in
private def p13519 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe5c185824306f90ede259810d097d033e06781d8876b0ed402883b68eab04ec0ad4753803600f217dc2fb0e6e0fca3a8c0b1007d1d3e12882848e9b07c420f45d389520fca226c44d07e5173617f8324868f174c2e64343868e0f3c1a1474b848a0df2335c3e90cd517d61c885f48e930e7420f46d1868a1b441a344b183be118425845d38252174a3a3c09d016d1d1617f83448e8701e403780b6802b0054014474182020482059c203003e0032044c0b301111cfe076828105ed084613a83790422093239ec23b05791cee37082f68e73024c0d44737891e11ec188473587da10da398c38f0e611cce17e83108e630d5c188472f818a1c22396c0b9016e005c020472b883608fc1324729810202f2393c39f00760572392c01b00891c2e1f58447080d17ae0a785ea8beb043418b45f3859a0af22f0c70b05cd0a6e237829a815317d42f980a90bc112261ee81c309110c4e17e83128e47021c05d4721851e0afa198c33107b51c7e0cb82930207040c24c46f18de20a6a082c105020e0f6a20cc419031e1c761ed810703711c6e0328719818a014a12bc257083d1c5e0328715818e014a389c16303051c46062816703d6074a254c4a909191c3e32283f28e1b066c204401d803a021a385c477082d1c260b680528e0f0e5c1bf4271888210da064c0c900e6022a104c27104111c1606581af02da074a381c1af0cd906260aa805b008106060c4804903011c0601d80bc8dff14d437ec3590a511bee146829c895f0b9c23b84ae8df3111c20f408980da028a042c0890002021237bc16d03b11bd6169824c84530aa43774209841208ca110c221000a08a2379c05d00811bc623784168ddf0a3c15243c188d211ec18883c105350dc6252848706e11bb6180837c8dd703ac0fd46e9848a0ae2373c09d05751b96181800c8d5b0f9435646e3851e0ae222fc3d10571078622f81e08dc303a407180528dbf04ec1bf449389260a4a36ec2fd06e11a0e0b681af0d051b6e02c80528db3000408946d7860a0df236ac1690da709bc1dc46d1860a0eea367c16703051ae61ca86b88d9b028c03d82b88d97060c02882848d93011c0c146c780d2060a355c30d0d551b1613682e0841b003c05a418582ce0612105c20d04160f6a0fac1f5083d1b0e030802a8d830e5c1c146bf8002009a0bfc16902fd1af602680ee8d77034c0e9465781a6195a35ac27b0d69195e0ba86568d730c041c146b7840209dc11746b5886a18fa359c049008e074a0abc157083d07a60f4841e8cfb002c112463f82ea0ef2255c1d302ea10da253c397083d128621a817503b1081e1cc815c840b081c10283da889f1034227449f881a19f2244c40d0c7d11e620884aa86e3103c1b8436f881e0dba1b6c40f06d90c561ef8314853b0f8414e4423881a108a0d3c411034d06a620881a885370f8414d4425881a1092214c40d08510c5e1ef831686230f7c188431387be0c4a233c4a1093d118e250846688c3118c230447788f211da237c47908dd121e24484868907122424144658912119223fc48908fd105e2538416893f127c20b44a5894a105a251c4a3082d109e20684268cd70f8c335440b87c6102a32cc39b0cb10bb603382ec864b0f94192440587c61012152c3e70549101e1f1840688130f8c204465b8412196a358c01509351abe220841e8d5b0e6c20f46ab86160032354c44b083d1a9e22486408d4b031c17580f08d47019c143465581ee008e0b981208027004c32a400f801e008a015c01500551a860b481868d3f059c0ed469d80ba02f234dc05103b51a66025805103051a5e02581868917011c0268182878b128424583c48d2b0bc4143469380a20a1a0f1c45f03c51a460d081fa8d1b0134346468f82f2078a22ec4a108b91a36023818684d709ac345c201045d117e248845e8d13059409043f587ea124e20b848f0942127a035c06b01191136226846e8923124c2484469894211a2343c0eb03f9109e1678426895706340e181a8895312ac25486768d0b09bc02946838196076a340c0cf011d0046008802888b712ac22d467f809e076a33ec3dd089f113c33b467b81d607fa02bc1710241008e02b8022890b12b408dc4a10909045608a800302351276023804903b5116631e83f2846308041184451800a002c0894025802a0092227c4a908a2127420b41d780c2060a0eac1d7009a0752081c44f08b10406080810307b5113622684968cf30f9c20f46758cea116a22bc4ab08ad19de206842688d7124c2354453889a114a33ac4ab091911c625584708ce706d40db818f028519c601980e9017119be0738033017119b60b6814088eb05ac0a142898922124c23a42838506012c144466b887e101a334c3e1051a0a6a333c0010012088a332c0fb01f206e2331c1b5037203e4330c16d0285102e222840a8cbf110c20f465d8096013c078447d882e11f424984a281fb03ec07e83da8cb709c41174659873e13e232bc27b00a5126e02f802688e7126c23942ed85da09b4143465580c2009a329c3e907da0d82328c1690779193e224841e804b018c012464d84d608ba325c3cb083d192607f81408c8f0f741fa83130c8b123c23dc4a108f5190e1e58641873e107a31fc3f5084a18f624683f7895612a2149c3dd07ed0a461488293001918ee208818d037a069a1f9c3dd07e5) (q (ReplayFast.packedGroup 6 0x14c4146840f0de100ce0c5803282130424284809d00660f6415f8191031e02cc332410983661c341a6856d07be1fca019c09d08de102433181b9036a198423a81d10006041c019810886270fcc3228312889f1f4c029442b813a13ba214c42b0bc1102600387dc807300e405e434d8a460d3420481b30bc20a3c295856108510d3628d834d081206cc04e85e107aa0f6414781b5037211d409881c703760f8c223841f070e02741ef83a10cde1c2411e8777059a195c13b844f0f6a0b0428b87a106dd0d36204853307120d342f0828b051e147416086f08853146c20485e107b20a3c14b809d0cc2000c0da81c5038e06ec0dc8017010e03543e58777059a12bc33b436f86de1214214470d8f821f22332c0b70fb20134062867286df0bf41b746358e3a198228dc4090a3617820a1c09d02860af22f0c09d0dce0afc3e687e48ac30b042b4447d881e11f2120c2410fb5146e147866488131c8c20444fb80be02f2204c40907d20f8c04e84fb09df0a3c15f821b04821f6c27744fb887e0fa4155870c89df11bc33081b9036a000c003816d020a0744029828f006511be16e823d05790a7614e87ab0e65105e04e8720881306cc21f83e30742107a200c7bd09dd0ffe1058232802f02dc05c8017010d0f860b9874083671f8c291852f013a06cc1f086ad087e146c200835f07fe0ed429b87a10c690f860d983e1013a1f9c2b087cd0fe21f9c2b081b3088e02743e687e705c2014402582730ce61cb415f81e707a20aac20443e187ca10fc20f87f7059a139c27d840f05820f8404e84170bc211bc06a80b700fa1dfa3fbc09d041e0af220bc40f082d01de03b808c8ccb027433247df8fbe1fd600d80ba8f870a743e185e08fe31bdc1ec87ef8fca0afa37bc1b90dee06d2391c09d085519961ec82970cc2000c391451b843a19920d9c5350fce06cc28d84fb0fde14243f8852e8fe7145c3f8c40f0925142616182c10a111fbe3f381b30a42103c289850b058e146c27d84928857072421541d983b219ca2bec40d081e15f23f6c2730499113622686688ab30b1c2ac4561813a158415e47eb858615523f1c7e70a311f7e05b80bb00b201023d3c0030016088a332c7a707360c9410a86650fbd1e9e1eb83030cc11c8e04387e2883305e40ef41b38d5a1f9c04e81b30e4610bc0da83d903220afc10e84188e4702743f381b30f9a0e6c170823d04ee09ec15f8215043a0f441ea83d9052e00340dc84750f4e0d241b441b38e461dda09ec7db03650426084813d00a51fa611783428fcf0a3c3b5809d057e09cc3bd47e584e60b823f1c7d9036a031405b47e18fb606d23efc7db001a1f7604c86608fb7063c0c8800c8ee319cc0db80490ee203d405c442b836a0f4c21547d9816e02ec02c80f48857110c0e48673036e05bc21c4419813a1ab4120842b083200323ebc41b08711f5622181c908751dee10c877c89f71dec27d47d381ce07f23e8c3d1053e10123e7c345068209e613c822e8f9b01340698672896310940e084b0822703f408947cb817602dc3b8823d0db51f0e03e80d5016d15863ba8723028513ee2b0839309f51efe21f87be8f171e2c22187c28f9315dc1c884fa8cc306e433081b48f8f0f7424942e584fa0b921fac3dd07e91f161eb81b2897312e428582cb097912e616182c5097112fe28682cb097d1c3e1c4870f0e6512061c8846685371ccc14d848088fb11f439947798042089a20bc38d082d009e0028026841f1dd410782750ef11f0e0e4876e88470b3c211409f813e074415d83d108751f061c4838d09c91b96192821d0dc91cbe23786688e471ee411e809d0eea0aec1ec81b504b2087405c80330e5d1bc61f086f08ab702742ad403380661c8a3dfc3e9086d011600c80448f7b0e243de477b871a0e2c26f414382861dec3b8809d0e45156e32582ba89df156c1c8838f09dd156e27b83930ab51ef61c6838b09d91eee04e83490a970f4415d4143800e00240a144c78a960b2c26347b9852e028415d47b784d209323b7c76f08751ed61f5834883c306f40f047b3887e1e1a3d8c3e3088a107a0f1c1e305251b761c486dc884b070421247af88821cd23d6c443086d1eae23784808f530fb41a447a7820e03e4192478b83921e2a3d2c35f05fe1e8e1f5833e8f430e94296479f800a04623cec3c7083d1e6e0be81608f17110c3c546f987c61be2254c4a905251e66213853283c30784149451b87ba0f8428d47978182014a3cac45d0c751e4e20683f48f23058c0c3478f891e0fca3c6c0ff02d6051a3c5c43d08760fb43b047898092011c0a3800701451e1e1f4843a86e3103c1c483708f0b14b41d2853686e30bf41b8434d881a103c29942fb869a0bea079c06501e51d561cc87548f070e24399471b82ce1c6a3c0c1c10ced128606984a08eff0b0437d46ed872a1bb2324c16b0c911dc63b8877b00811df6101824c841f0934005820f0dce05123bdc003000a050e0a1805104991de620d8437087a0f440d782ba8eef027415e4775813a1dce15d83d903711dc6024804b0286002c126476f87a606ca3b6c0eb05ed1dae04e875c8ed303dc090476782ca049a3b2c00700020462079c1ef01e51d8e180839506491d8613a816f06f60ee23afc44108751d7614782ba8eb70f6c10287598612003222cc459084511d607f84748eaf) (ReplayFast.packedGroup 6 0xfe0af805b007d181e1628466847702c415f40e38476038a301c51f021a138a227c493089d17ce07582f488fb0e2423e45eb87320c141bf45e5860a0e9c1bf45e387821e3a2f0c0030cf917460b887408aff0e74192442b84f610aa1a9c2450eed040e1a9811f02060fca0cac27b04e61b5a08fc11f03290d1e1a385c681bf0b8c06f41a780321bca055c1c3031a069a053c57f0156029a038c06d00e20aea2bfc0ad014d153e313832b0c2d14ee2a781c30a7515f61da83b904f610ea2bcc16f028d04a62bc86130c4a04a430d45798af204bc09586148af3183409686068787110c214843a854f0f0c1534405888a0aa420240a78bca029c2f140ab8156180a1a8c35106a60d642ba43518af20d442bd4577820a05022b9c0cb035e1b322b8c1050cd915be1f8836a8adb023c142c047009e0a122b5c2690ef915a60518565800215920d4c18d0351033606680a281a3034404745658012089212dc00b0012096a07ac05f018603d20b5c2ff06be0c9207fc0ff02d604822b1c0c3016d1586047808d008e1afa29cc2030fd9146e1ca851a8a67091415f453185aa0aea293c173024d13be277829280e71f84039800c865b0cb4194862c8a43030405141258202049228dc30106fd0cbe08f832e8a2f1ecc0cf450b831a1ce2284c2c308cd0a9615882a489ef0f443c582b8832b06340ca44ef891e12c62348668895f129409d87c4894b0e6436f40e38712038a250c4490ed9121e21f848689030f7c240449382fa05ec029440988821022243c3e9086e05d43c3448587da0ecc21c44758daa10f2237c2c70cd1088e00f822288d703b4214442b82d21c5a214c1cd0396014a204c2d505ed1006018879a878b03ac05e401d817a02e4036801c874b003404c87e0871b187c2f58608841f026c107416382c605a41bf4371834618a21b7c0070db10db61ee879282db05b40a3410f8602043a1a6c17102450c8612586ec86270a5c04d83130fda0afa189c2bb0136003217ec09705750a6e14d85c485df08d42eb429b85361742087c10f06fd0ba6161827d05d10a6e09485ca85170b3422c425b83260812120c01f010d077e0e185388223096c2e8410f87320c040ef8325021e00841c18203022209d41f28241083e112c145830107ca0fac1d583db001a01bc3a1807901760aec06386da851704441cc83010706077c1928021021e080c1208275077a0134006809b0515077e1cc832103bd0a2e17082ba82230e6408881de850300c405c420f852e0aea0efc15f02b600c4350411187320c041c183a3021e0444101824103be14dc258850683bf0e64180838303661ec41f2841f021e044410183a3041e0eac09081de84b704b42e541df833a075429a81df0a0614dc0e1812d0c2d090614b800c841f003404d82bb05de0fbc3a183da83bf140c244853683670c041cc813b06fe06cc04e8773094206da0ecc27d0a1d06ce180839902760dfc0d9809d0ee6195c0db41d18732193a0d9c03102fa0572083c2950499027e129841e800b027c0d983e7000a086c04e8106839f0bf439841b986d618ca0d9c09f036606e404f41c7813a0afa0d9c033051e0274330800b036506e6019809d0ed606d40dc8671038e0b4c38441b38ed61bd415f4191813a06d2083c3d904820afa071c2fd06d9027e08380e3013a027c0da81b9037604c429b8293090e14ba0a1c1c103bd038e0718107879a041c002c3a1083e00cc224844107b2027437382bf05ae0b4c177824d0172076400280490081041e0c883cd07b200cc04e86e7057e005c177825681c7027c0718401036615b42be81070ac60a3416381ce820f02740dc847502621984083800b036a06ec2b6803302860b34169824d057e0a2c1e8857f06de0e8c1d2857b0aca0d04163834b0535038e04f80e2838f02543e640e381c602740da81c5038e00cc04e867100a608f4169877681c71024019809d0dee038c00b41cf8de215aa0d9c03307421ec20c7c28104fe014a04fc0330882027416a81b5013e1ddc2ad81cf041e19c423780528067063c1c681b3031e149c01981d107b20d320e8c46b031e06cc2b081b3078a124a019c03303a211ac12d8033806611ac249818f036613941b88313058614320c7c18f07b20d340c7848507b202742f086e7057e0b7c249818b06e21dc40dd871e86e30f4c1e6842a869b02742144307860e1d620c7c34d0a42063c1a6810909c5063e0c7834d88d6124c1b8809d036a06e404e81b30e1a04c41a6849f858214621a6c1bb0699121e247848d02360fdc36e8677047617ca1a6c421081a0f7c23384a5093e12b424382cd0f321cf436e425b869a02742f081b503721bdc1e587cd018a0af40a180b904b61aa2235c09d036a0f9c147876b0bc210cc31a4371806614cc24980330ade0b0404e81b902620f74207838909460dc4235823b057e1ddc14582cd0f85124e1a68534890b00cc0e8c3d90bc100ce01981d1071b06cc2b841d183a200cc0d9856905820e3427b83c5881e0f741e2438d83a206cc019856905820e321e2c70d09250e362bb831387ba103c1c6849283a300cc0d9834d0af104261c4810d06b20c4a019c7230212159c146818f0a420bf41c4840f07be0a4c249848f058e0f14019850a831f0d342b9410983661c34084818f058214bc20783df0925063e1a681090582))) (q (ReplayFast.packedGroup 6 0x5c003806f0cc112c602384b089a30b5423984410f5e0ecc39d44cd8f0a14ba061c08f0d02030c0fd406787da019a264c4cd0aa6132223ac47503f9077e136826f03b506fe29f8541037e077a265c4cb0aaa0b2c268434187b20f4c3a08340899f169429d4325879a0c92266c553099d131e26384d3058e1332263c2c90596155a262c4c705920b1c262456781ca0b5a108c3cf042106b616a81ac826714bc27385070266140a0d6c1ad0ebd156602e815c85df0bbc2ec45478822103c2a3451387ca0e6c32744cb85920b1c265413382661702108c3d505aa084413844bb85fe1d1410087ce85a70b4c25d82c50a250b0616087eb0acd0b06160855885af0b5c17b44c9858e1322284c2c30f8d12f61c785088963038404b872c895b15a43ae445b87ce0a3c1ed43ab896212b2169c2c90979091e16982b9047a128412382490f6d06a60e183f708b619dc16681a901261d721d4c4490d0d0d261d483ab00a505161a486d6820b04140a2473f8e7e10f23a1c04b009e03ba39fc0c503a5062600d8188812b025424946cf8d9e07ea129c0eb05aa102412986e28e7b068431a425b834219ea112c25b0449185e30b820a8d3b1cec370869d00a513de16a84f68087016c021437785aa0dda39cc41f07961cde16a86e88e6719042538004820f0b54298810705790d2632d83488e63117c138472f8d9a0af2391c4a10b6a19ea390c39f0cbd0f0e1f6847307851c7e1cf86f887830f043c7415f873e00ec0af46b582621e5232ac42b039a0cfc24986548c4f0d943354621860a0e9c1c245738426086c310441782761f14314424b813a105c12587e08703086c31341af870206bc2994381872e09143058381060a1ad21a9c6e906a60f542adc2450c1615cc15e437985aa0f541e782b906f209c21bbc7770ab60ddc3ba4621844a14cc05086208e3b1aac1ed471987d20aa4033c2d500ce09c616a827089ef13dc3ea471786d21c561d3873485eb0b5422082f48e270e6420f46ef85621bba384c305074e0dfc20d87348def01943c8467b889219ea0fbc1a103ed1bd61cc837e8de70f941ce864e8de30f9c357459f8b3e16f22f4c03b0bd1178e1c785e287c30b243344241854609021ebc3a70f510d1632383d50dd10a060738280803f007c3fa433f885210aa192c3d707a60f641a283e1067d0c0e1b5834482df0df41c1816f0aed06f606886810f6503de18180f70649040e0de81028bcf1bfc2c541498292179a0edc1d30f5a076a376c44109091b561ed8551852e0a5400645498aa206f42a4406788821d7c17a806705e50c361cc830d02720dfa2a6c13b040d06b606581ad0a9918f6023804f050d18e6149863d0849186e08684e8865b18e4196861a86cf0d9c36a46eb80d20a1a1a0c3d307ae0d02132c75304c913c61c8838f09e111f61ef847c8dcb0e9c36b438b8716143a36fc38906d914f629e838f0a851b561a886328d5306f40d444bd858212f2108c2110571109e0e1842687830e3c1e0406780ce1aa2336c4a70da90c4e0038312800b0c3c00245f3889217ca239c4410cd90a761c4829c86270004189445588921cfa12cc0590ea1080e00d820304b208920f6c1ed083d0b46168847308a90c1e0418081060d1b760b881268bc70b0c2f146d9837a063236ac64100650cbe1aa832e8cab039c0ff442b888610aa2e6c3eb0f4a1d1432a85cc877f0fd41f983bf0e6d1afe160872e865f08b4197418d831a065a35ec39f0cf10f0616383c08d770f943a446a984de1722350c24508360e0c1c083d5085a0ae234ac69500a60b7c1e1469585ba0eb43d64309821a14a20a3c3050612051a303c3930c0d1a161c1837d02de0ef233ec01f0546199c0434675863a0d92205c2a9081510ae215843a8ce3182c1ea853285cb0b0c172466f813a076a293c3370a4d19b61f682d9076210da215c44303f607e42158438829700b40a5838c8417082c117466582e21aea30fc0490d79089e003800b0f4e187c113466387da10ea255c4ab0875128e25183bf062119361cc86f885fb0b5c17e4647872e1d2a0a0c00b028205140b78756822f001c00081168be30e6409d815e8bdb0efc32345e9873e058203fc51900fe1302139c2730e29053e0a785f10bd205242f64645883607e231ac4490dd50b860e1818d0e3d06561cb83ed07a214cc3748097032a0b82316c0d305c118a61cc813b0705189e1098621801a0c3409f860b848a1b022e7c397073e00ca2e4c1750e31053e0a78621029a183a0a7c14f0296182a1dac3b5077a09d41c1415180b6054438945c3872e1b5a2dfc2690e9d16de033826f0d2916d603485b4867b0dcc20f407b80f201ec19d833d07b516d60b486848ad704140a3406180c2014a2a2c20b0c990cc6128856a81530cd419840a7814e02a229dc53b037a15122d2c1c10a75162615685888b4317742e5812b0b89044608885dc8b3f16d409585b6825b168409685a48a9b01e4051412d825a167a1a3c3470b9216fc2e485c28a8315040de854c8b930d1c097812b0b9116fe09685be8aa70b2416585528b830a4c33a863a867f0f4c1eb833e8b2b00bc12745938b2617042c781490b2917060a5814d0b85164e2c985c1029e173a30fc39b0dc9185e005800903251856207838b0596119a066c2bf019a0ae211ec23d05a60ae2304c13b0eaa) (q (ReplayFast.packedGroup 6 0x8161e08518837f00b42944187895a0fd2021c35d0a6e00b40c38043042e143c0df83f3091e13c4206853b081a087c170820509fd087e25c8480842f137c0168187037e13c4206853b09c5081614784b1013a155a0dfc52b0a1a10340df83930a76147a0dfc4f50586085a021c187005a010c295851d0a22178c2924043805a061c16081bf058213e4021850c830f061c01683f1040a186c0d0836b0c2508160c3802d0a55061e10f83f10456081401683f1030e04340d0856f0c25061e1f38186840b0fc4102822b834218d433d81bb09520b3427d84a0840b00b427284f10409087e01683f3091e11ec10f85f50a1a0e4c1b6850d058e145210fc21f09e20db427082c709bd087e27984ed058e085e2aa836c840b0db425982cb09bd06fe278836c830f061c1c3864e833b1b742d04187897e0db20b1c1a103f105460ba81fc828b110421b86d305ed04ce2a383f4821f110c33c404387260db201fc1a10b5500b6287803f002e00b4379835d07e61254232852304fa08e2016c50f007e00b4297838b0a5e103c2848522805b00b400b835d07e2068431a867b037613ec25082cd0ba614dc075840909f6096a01fc35d037e043c1f983f1005a00fc3b1836906520514115403f8ec60da410f821706020ca41ca8043007e06040b181870a8603a401887290019043e0df835d0a320fcc2478469021e0b04334410f87e200b40ce83010ec60ca41ca83e5046e06cc09986af06d2199c3d381930536043c37b8151017a081405983350dad08de3b18329030200fa0dfc35d072a0f9432781bf0a3219e41f984430457148c24b84770a1e14dc10ec2cf05c907562138502837f0a641ca83e50c9e0b04277416189ce0e4c287407986ba143c1f9848f08d211ba021c3a700d500b6016835d07e6123c23484c107c2146201fc1a104c900b6260850f07e206fc021828303aa0d741f9849508ca123c22e84b900f200fc1ce835d07e6125c23b848f08c609f4172802d059a0fc41ee83f506da18542c3858d0a6e14bc0f88716805b0584016824e807f0e741c5852f06021d8c194827d043e006c1b4803f046e140c098822b01560f5c29b41d58086148a0dfc04307ba0d741f9848f037e12e423185230982139c287827d0b2906fe20985230982139c303850e808701e422486bb07e206fc02186c30342139c260850f005e165a0dfc07908920f940df831d0c9d06fe03c835d07e206842ee80ff8056017c0ff4079802e1d8c1f880ff042a0c042af821d07ca06fc12286470c1604e40068551057e01e436a80a907dd06fe194814506d103fe1f880170abe03fc00d81d506ba158c1f9848f08d20dc41858669037d158e1f88015033a0f6615385aa828700542d540ff802e157c07f801b87b2006c2f840ff802e050c07f81448abf005c3b1832903020fc40ce8265802a0a6a0adc2450c8e1a140ad826f04c9050e00b81430ec5150e09c810e86e30abc1b8426d84de09b421e414586020e541f683a702890eb61d783ad00a5121622181cb0909047e08f855f071e15d207fc3a701fe17ac2a140d7851e084406b442d848a14cc15e83d5085a191a2aec1cd014506160c2843c8487121c1dc40cd84861594066453984ea10da1bac3750a71156e34080d10875150e18283a707da1924384837f0cca1f5a275c543072213aa27ec6a909fa18ea29cc57108710de616a83790e6e156c07a44fd8262024c33844c7859a0e8c1a244c587e6123c24084fc867f1e3419f42fd85fa014a185c4c703821312153c0c901a21d72121c539054e1df20a0c30b0282090a0adc04900960ef201fc03f02b5090e12186c08aaf1fbc15d455589e213e41c9855c8aa705640b083990ad50ed635583b48a830e5c1da42b386d61bfc15944758d321baa159c2b30c650cae2148474865303fc293851a864f0c9c194832b0c5d0c9e30c83270c390ed61da837e80af1a2402b81fc8a7f012402680f089f701a436542ef85de1772266c2190505128e028867e8923034c34d862c83f71974351416783fe07ec34f81670d91114e00480a285d3130c164851c855b0e3c1b6428985d20a241494199891e124423d84a282870fc41b44133801e1b0c0b0411d891e0f7426086150a1d035e1f68091835a0f6a035c2d50f5d005e297801706ba0fcc283849708a6130406b8090802f141c0a1806b06ba0fcc24c84610266139c00b868e80d7141c03584fb07ca0e74357835d07e61234238845707ee133429b82ff0f0218e416683a303821b640378503033208ac08e87ba80d7050c1f882ad00d5050e29f850707e2068c27d835d07e6126423085410302139c09981790832050c31281bb0a6e0da437685f9019219ca2a0c3e5073a1abc29b81c1043e00a42ea86810b5514fe27d835d081e148c10c838b0a76143a27dc52906ba1c3a008c02b001e004427d420d811a16aa07ac3d10ebd01ae1f881a30bfa176c064806b01ea0832266c4cd084a14da06ac61f0db5005e06a80168a770b0c1fa43d3811e0324035856281bf18042b085de80ab015406f41ad87a606b2189c0090625128e1ef84a289a70d7c2e644ad882617b20a5c1770295089e001822687b30e6430440df817e037a087c399021d06b61ec81ad0a610cfe2bc8342854f013c256422387620cfa102c3db040a0a84111406f854e065a00bc09d0e8e) (ReplayFast.packedGroup 6 0xed2066c3e70102020c3558541027e06ac148871c815f029401884a3092202bc31f8344815f06ec1f9817b061e1c3417d40a580aa00c4049810f04a601540188093019a061c05283f1061e194c15880de814b110c05283f3091e046c1f8843907461bbc14780af0a5e038c15f41878126033407384430852059c06681e707e20c3c158836682c709cc29c40cd819a0fc40b140cd8062024c02a844307ce1ccc08783f3091a115c0dd8387019a04340c684dc82f7123422b818d0a01059e16e83b10e69058e221869080ab0fc402a830f03420aca0adc245038d04a61cb82450c8e04a41a486848253091404b82bc80ab00c402a809302b60b54094415b88920e5c39c412981d611242508455078609fc195405580620fc4187805508920dac32081a10b15015604980eb08920fc402a800502510156049844900620fc41cb84a70c96055c02a83cd0321055e22480eb025306840b3400b80161e7a018c03102160814066411d81d60bd2084c1090749007e04e801f049500760ab801c81af1304164851881270d5c049811d01ae005c0948397048a1b940ad82fb0a59056e1c880a109cd04a6049801701ae0fcc247845d0252141a09ec1310bc90476049801701ae14dc1f9848d07ee0474283412989fa140a08ec425098e1e02084c13f027902ae147857281270d5c3878093015604241f380d7073e0472084c52f02120b4c22685188157035c05583e7012614bc1cb811d8cbe14da084c09301ae0de429b40ab89ce02ac1c882d3077d02ae05580d7012614bc08e810909d1047622484a7078e0b543ea410987220ba40f640ab8126035c297837905d2141420884c48127024c05580d7073e130408483e70c9e1b7c162852282130fcc049848f071210341ef810905a6119a084c0ab01ae0e7c0bd864e8127024c29740ab89ce024c084852e81430914314841707aa0152049c0a101ae091404983d50c5202ac281409387e612341fb848f08ba14cc3748093059a11e433b845903760e8c25785028143047406b80a1060a058c14781288143035c08e839707e6123c23d842102b60f5417c85330252028420a831081430fcc24681a9061e0db427580a1070104a616983f3091e103424084e6823b035c09483970c9e04740bdc3f10342021403f85848253035c0948305072e193c1e581638c8e1ba41d1828a81570fcc247845d091202ac1d181310e0d04a606b83970842193c1e4815a81af0c3c06b40bf817e061a06bc50f0dfa006c085838f019b0fcc0db848e803700b400d852881230f9c14782110121006e28783590252006c21084cb09720f9c06b80cc803704a4165816306b200c400b84cb09860fcc0e0848d093206a423084b50832006c2594163806204a416584b682530e3c1ac83be819b0b2c1c78031005a0fc41b082fb0992136416a875d033e03242ff40bf840a14a2052c3e7094d0186224856680ab06bc1a9404388a61eda018c043005a0d74066806102c60724094871107e200c40f2817d086a10c40e680a50842077421485b50446099c1b186370c0a18c405f82e305a20152094c163008600c4218806106ba033422183f102520ec40d086548063010c0b181cb039a0184016835d019a110c1f8817b0626022c018817d03321cd416e8428833307940df403180860d7406681630392072c030844302520fb439a82dd085210041408031083a0ad42a9412982c61b741f8802d06c60684094417b8732100432f83c70d29058e030804306ba033422183f102c605ec0ce81990886073c33183b105be113a0e7c3b90afa09d413d845e833b01841f8804306ba0334221816302fa06741d680e10d2106761cc84430f3a10e2030c061005a010c1ae80cd08860fc4258819d0742043c20f81d5086a075c0e741d588860e8420f83c707e20684215419d805a010c1ae80cd00c20fc41d383af03aa06840ce41d783421c8a0eac3f1075e110c0b1818301ce1a420cec6dd06c606740eb812880c300b4021844307e201841d0810f083e0f1c13881cf83421622030c043088600b41ae80cd09620fc40cc81cb039206840e7843305ba1a5407381ff00c2016c05c82b5056e06743728621083a0dd20cec3630339073e0cc804308861a041f881a1005a0d7438a81bf86c617fa0ccc3f1008600b41ae8443087210f41f68363034203442ff411f8a961eb2066c0cd037e08141f984b9033103360df81cf005a047c29780cd099611f208fc3f1008606fc102811f03aa110c0168399023a0e9c2658363042d08161c7850e823f010c0ea81cf037e00b404a83f1040a06ec2218399023a01ac26583f3091a115c1f88363023e085e1fa8581083d047e08f853c840b110c21e82d905b6124c0b141d5837e00b40ea85550972139c0f6c10d030d075602181ed005a15540df84e7021a0754265818683db0fc40168363037e139c08681a10c2507561f380d6839f13dc02141b788f60c5a09dc24705f9033614780cc8087010c29b411d87ce0742021c02d07e21bfc0df8043012b1c3c29740438a1e010c1cc81cf037e047410b83e7040a07b40ea813b082e06dc2578275012908163aa81d587e612341fb81d50a45073e02181bf07e6123c23d850f040a0f9c0e881cf0a5d047608e850f09720ab210bc5230bc6146208ec21707ce0744297811d07e5085e26582ad0a1d)))) (q (q (ReplayFast.packedGroup 6 0xd616a801b08521ecc0fb8031881200740b486c6801b102416a844100620ea43af843d02d201a40064031803610a417a81cb08820b540e6869d08aa19f200dc2d509ee1104028804b009e00c4204826904da09bc00d872e806311040b3804f0096014400e82d509ee03ac397826904ea058c179843d07a204dc0f381eb000e00041a6849b06de0a6a00ec2d509ee110435d8043003a011401a82b90062013c134824904ea028c204843d000e000412c81eb02da1d940ac403185aa110427b8043003a011415c803500aa1c4c1e3843b031a09c434a846b06f605f4204805d040d007602182d509ee128404b8039039600c4249867b003a0fa40d0401d85aa00742508043012e00e40e5844109ee00c434e84930cf6022407581a108820f8c38c80aa803b047416a84a10086025c01c81cb088213dc018869d092619ec04480eb041e0f2c1e8828f03a204e400e82af010e05140ac840300060cfa018c03103bd00d627b80350e41015616a844109ee010c02282b9049a00240518521008e01841e1832a808b0f4414b855d0875010e16a84410a620af408f83cb052a190c13a8713049900e622083a904da124a017c0430d9900b6095859080530c9c196401f81a619ba00dc1db001b0f4409d4005800a146403c800d07ca0e6c00d8099083d006e002801f014a148c00d800d019a0e8c28c80810a6d007e014801f0a0d00a6289800c803f006c00683010c1604c406683a30c72170429b850300720de200dc35d001a0e6c1f280050a32005c327852307e61afc24b400d800a14642948293091e11a423780290a1d001607b850f001a148c16180050036042c1ae801f017e14a200fc00d0a4603dc287835d000a007c1f9849708ee0b94260828901b6141c1ce83e70cbe0b3c29b401f86ba03dc002801b0982143c0068523058605842738045005e0a0c13e858307e900161ae80f70a1e003429182c3005a058402a80f70a1e003429182c3005a05841b68537000a14a41f38033072a107c14786e7085e007a016c0050a520e741f8802d0a0e00341f3801703661c4c1f985030896123c081845d0a5a04f431d402d800a14a407b850f001a148c161802d0a6e110c08786bb070e0e540198132805b03dc00685230a1e0fcc24b847704390016002850701ee143c006852305860a4c247849708ee037417382cd051e1b9c2818411015d003607b800d0a6e110410882d506ba0fcc24a848d0906115c238802d0376065c037818b045a116c1f6852c805b10f433183a3065e14b2006c0f7012600b401083e707e20034327831f06ba0a9c0d085fe801b141c00b863903820e5418083a309520dfc19082cd026203e400685c10f72140a049c28f0a52050400280930a0e0a4c247848d08ba0fdc22b80a10a6e1e040e082cd0dce1d742858502814304fc36c8502813302642218507002e0a4c01c86a1091e1ad428140998882110c29185070982036c00b81e103c6140c050809881ef0864014852881a3032406880f6812b14a404a81150302141c04c81a50c190646370818d85aa09c40ba875e830f049c1f687408107106c367808282bb153c31540f780ee0aea059c0150b95008e07b80228077094414185e1044215940598228806b0de416a839f08820f2c1e382bb04e210ec06581750076063c01a8789081201940ae417b86d6179a073c0e700a504361f5810c82df05bc1ce845102f30bfc1af83eb0f9e1da40288173045e1e920b7c3eb06be0bfc26982010f9e1da40afc0510d15056e18c876482af0d7c2bf4141800a005a08cc021023104fe22083768273185c11740c7818a031c3d9413785d6148415d410984161514084412980a21a5a08dc35506b615d2086c35f080d042613b82f681c7090c3df40df87ce008408940cd8602191a057c3df097902ae00e8552814b127c291409982f2139a04ac10d09cd020e20d81fe81030eac21140558a0610441fa403b847a014a014c005061e00ec1ac83f10346005c1b58029004a1772014c21b00520bbc32d8213046209e42e1403b87e200140d1803b07e20c3c1b583570c6500ee1f882ae80730e5c01c864b02b500e604e842c800b0d5c002403187a2091a002c093006201541f38005073e00ec1f9848f08f600e407080e7015e129c0fa87270bd204dc0858053062a1cac11f82f904de0df201cc031012601541f380050e420fcc247847b00761c0401c80b90102032410982a10f06003435e852f0d5604e4186872702be1b0413a865103e203ec05485fe800b024c00280eb00aa0f9c018830f012a129c0f983f1056206e2002c3f1000a112402a809307ce00c439980a502ad0016049803100aa00e404c80ab000a084c0844039810600e2055c055012600c41f8830f012a0e5c0a080ab017a033418282030b860e0c13c864901be0f4418140df87e20a92066c093006202ac05b8039017a029402a83e7012a0e5c1f8830f07de080c066828f02dd033604d86aa815700c404a839700aa024c1f3808101061aac05582a1048a06540b740ab8062025402a80930106020435583e7014a0a3c1f883ef072e09140b7409980aa024c018830f013202ac00240998132029402a809300620fc4251849d09221bbc1838129012902be23d87830a5d026602a8093014a00c41f883ef015e00142e781c5019a00e405b86830132) (q (ReplayFast.packedGroup 6 0x139a01fc03505460d7c0228403004e0a7c01f80bb019201842fd403f840608ea013c035004a0d7c00c8403088e1be404186bd0aca0832012c0350806050c023808e803300d42018447004d003e2ee82350bb1002e07080e68007000c012807e800701f40058067089203ac1e282f700ba17cc039804b04c2003c02081a70006003420184fb00ae0d1a005c07d01d602dc1e284490032012402d800b0fa5006603e80eb016e0f1403580190192003c01f401981d60f14224804b006a0044075865700ce0f1422481e508060ff40398019068e1b740488171013e0f5405187a28033045400c839b008101ae03e803501d602dc03383c5089218d40fe80c903060594039800f0e7a100c1fe809d056a026c03580b306360452035c02500d2064c07d8226809707fc035805b02aa020a01dc5bb0b7208d42de4025808a003200dc3eb0e8a1e9417f83250036106c3e88068800b0d2c012800507d61014266834b000a00941f584050c7a0a3c01d802f05721b1421f8678800b012c0d080048097133437f4005800a02e2012c025099a046a012c045009500161a5840b05e20a8c01285ab014e00942d580c9000a1594142808a814f08642b6400584be029c05a8004817300942ed40b38b66169c09585a8816304542cf80390b3901b60368118800b001426d40af8d32128c32240678de6004403380450dfe0dac0d085dc80cf019c11040ab86660ce4034406380c6044a054c0630449029603181868147018c08440a180c6154a04fc063068102660318104812f018c253409580c619b203dc06300f5024e03185768123018c2e8408980c60492043c06307fd0206031875a80f3018c3a6407380c6193a038c063020101be031874080db018c07e406b80c6107a034c06307b5019e03186a680970d7402540658c82018e03183e507c605ea031c3e3034101860ec852280bf183c36185c680b30d9418e86f880470e3401181490bdd01560b4815080a7033c039404b86aa15ea022c2a90069008e1c6814b029a1832009c4470e16011401181ff0ece02cc0258561002604ac2fb404b888e030c2d540238e16111c358802302220f8c358804b02a607d2025c4470e16008c2d04045888e030c2ff404384c602e405e806d048100e630180d9076d00b62cc802d0b1d00d600a80d10b6100c60248692803f13740e184e88017002c00f402f84ba0a0a013c6c301fd008e36e876703f1005e0b780168037149c011401785fe055a006c0050a69002e22082d50016006c1f382570dc5002e005802707da02440068016804f009c00583ed08e60644268802f0062095405e40318016009c03583b305aa110438a866308e6041c065869c805f002c03382d50dc60034157402785aa01c4005824100cd006e006800b002f0abc033400d80161104006806b0e3211cc1d9801b00a6009c00b83ed0322017c0d6819b07c619ac086833701520a543bc829a802f002c03583b300361c64204818f002e0d7c1104017802e19aa013c06500d2102200dc00b0882031c16b82d50cc6032c15e828507c6027a005c00b002f00340cd400b802e002c16a84090036038c31383950f61007626b834f09a9005e005840905ea0b5400b8047055e16fc3714017801a067c005840900360bd400b8053055e018c1ec4017802e002c20482d5031a0ebc1e883310571005e16a8441087a003413883d10a621c141e787bf004e067c15c82090dba00a42bd80170dea007404a4027803a0b543df8360803b0b543df800d088210f413883d10a621c1415c800b0812006c17a851b0061006e16a826904de1cc2005c01b001a0b5400587b30ebe0f4429880c90a2e0d440df400b8036007400682d50016012402580e900b21acc013871901c60de4110402785aa1104013827107a20f3c15c879d005e12941cf877c805f003404a4027801a0ee42a680948017031400682d5001617240ba827503a61ddc077400b818a006c00e800d05aa09c41e883cf057214c4382802700a203bc01c802f0dea1c9c0ac800b049900be16a800d0f7e0252013c2d504e20f44298800d088200bc029401d801a0074094871a803b019416a84410ebe10f41e88169057209d400e401b801a0b54220801b00ca1aec0bf81848037003416a844100360af415c80c107a210ec255818d04e21c1404e86b90e860ee200dc2d500360034220843d04e20f4429887050a3600bc01a805f0d5a009c1264035801a0b5400d87bf033e00d417885da807302c406a403585aa006c3df844105e610f4006827107a214c4382851b005e00c63bd82ae805f01443a1809d0e7d006e1f2844104ea006c19e83b8803b0b543cb85c901ea14c200dc04905aa121c1d7820902e605d43b084410ede003400b857b07ca110420f819f003600ac14d401b802e0c7c2a4815c801b0b5422084f70036003407580e508d603b439780530ebe10f41d783d1078e14c4290800904ae0932006c01b003a0b5427b844108120034018811f087a073421480a308aa001c01787030a361592018c00d0812006c27b82d5088200d4023845500621c540178106806300d400682d508aa00c417a8039055e024421881f680730b542048035001a13dc068803907ca011c397804900360ee41b980630f6607a42d5403985aa003427b8035008e1cbc024801b07720dcc22a86f10441) (ReplayFast.packedGroup 5 0x5c22386ad0a52002c27340178e3e0032009c013002e14a4006839b02d608540bc40178a5a001401a82ab0006021411680150462168a009c35b001a001401a82ab0006035c28c828d0df60a74236852f08fe19342fa84e68017003401a835b0612045400885c708061712002c00d002600d4002840307fa0a7c0058045088e005c028853f0d1601540138342802f003401a80050026006400b84470d7a159404683fd053e01b4201801500de02ca00cc00d008a0064018800d000a00d42018013003209ac00d8115002a0ff414f806f068600742da83468033003400c8013006a001420183fd004202340478007009a013c090868b0da100860068035000a100c010865b0d6e1b8a010c015008100660068013006a001400a840307fa0a7c22384850ab60294059802100c5004e0068045002600bc37c4013801a00d40028013088e100c00a82310d7a1aec2b2808d0081004e009848b001a00d414f800507fa004c2018015009a049c00c401d801a011431e4013801a001401a801508060ff414f80890026006606f834680270034002803507fa0a7c2018015011e004c0198089001601140bb80f300f2006419180b28033003401a8005002a100c118803b07fa0a7c044800b0e4a0a8c0228115007202c401680ad003a017a009c00d000a00d41fe829f08060054044808f043204540594005801a001437c80190cea004a002c0050033003400c870a800b003401b800b008a001426681fb06ca045430280390c2500de0068015006e006402c4037801a1c2c00782310bad00ce00680450505009e006844700e2015a005c00d0df2003401a82a3053e01142238027007e0ff4021800b073a0bfc35683950976006c3ef803300d201c403d8192801700340248035007e00441fe8027053e0114223806d0016025c04a806504c6026401b859306b6196201bc14f09cd002e0068043006a00fc1fe802705460a7c2b285e100160e6418287df00d20c940c9865b040209e40d883848017003401a8565053e00fc1fe806d0086012400880270742012c005805100de0d1a005c00d006a0a7c01f83fd00da010c024802705461a2c1928081006e02f40ac81350015012e2f080a9006e0564050815f067d010e0068045005e010a024c03f006a0a8c0f780248087009c118801107a601062d685b3046a16ba01fc00d004e1c2c11880110bba175c002800e804f003400c8674804b02f402181888033011400c803505061c7c23a844708060fac0ff828303f60bb42db86a30cf202543d680ae8033009c0128035008a0a7c00c80f10d4a030415d4019806a0d7c2018019007e1c7c08a85c50612))) (q (q (ReplayFast.packedGroup 3 0x21c00d400b8286023403a8009000e023c027804d0d02003406480210016004409183bd046606d400dc02900361752010c5610285003e007802080471bac2ac8286802b00542ed40218056175a00fc0210046007c31140218046007c308812f0c55000e0018052803b000c346400d837a003200dc003099d0066222800c802f0fec006401387f20032008c3eb0019002e203800c800b066c001c00b000a00d415580030022021400a8667011a166a008c00d000a00d4155800b01d6004433d87b10cfa0092008c00d0016001401a82ab000603ac20187b1001a00440028035088e19f43d3802500ae04b2005c00d0026) (ReplayFast.packedGroup 2 0xeec3f48143011a00240008007011e013400a800d0016000c03a8681009e01dc00980690022051c1e982ff0036006420d804700420cec011800e803700240008143000e0134001804700ee122c01e8093022e007a008c143011a00240008007011e013400a800d0016000c0098681009e01d40108123077a)) (q (ReplayFast.packedGroup 1 0x48a001c143011e02340008015028601dc03a801700d2008400e815b053500060a1808d0012023c0278075009a005400680770016004c0348011060a) (ReplayFast.packedGroup 0 0x2814300ee023c046804d000e01d400080030156)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13519 : (runProg 5 (evenMask 217) (s13519,get4 s13519 0) p13519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h76 h84 h90 h91 h94 h98 h100 h107 h109 h110 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u36 := (R (R (R (R (R Z5360 u26 26) u56 56) u90 90) u100 100) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s13519 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u98 (R u65 Z1689 65) 98),Z3115,(R (R Z7288 u11 11) u44 44)⟩,⟨Z473,Z2071,Z3782,Z473⟩,⟨(R u65 Z851 65),(R u121 Z2538 121),(R (R Z5335 u26 26) u90 90),(R u65 Z851 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z2769 u125 125),Z5947,(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R (R u98 Z1759 98) u100 100),Z3211,Z7641⟩,⟨(R u109 Z644 109),(R u98 Z2171 98),Z3875,(R u109 Z644 109)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u98 Z2602 98),(R (R Z5399 u26 26) u90 90),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z2821 u120 120),(R Z6737 u4 4),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R Z296 u69 69),(R u109 Z1902 109),(R u126 Z3293 126),(R Z296 u69 69)⟩,⟨(R u71 Z733 71),(R u62 Z2360 62),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R u71 Z733 71)⟩,⟨(R Z1070 u69 69),Z2661,Z5550,(R Z1070 u69 69)⟩,⟨(R u27 Z1560 27),(R u57 Z2945 57),(R Z6794 u4 4),(R u27 Z1560 27)⟩⟩,⟨⟨(R u71 Z366 71),Z1966,Z3619,(R u71 Z366 71)⟩,⟨Z787,(R Z2452 u107 107),(R (R Z5198 u26 26) u90 90),Z787⟩,⟨(R Z1128 u94 94),(R (R Z2713 u100 100) u120 120),(R (R Z5747 u56 56) u120 120),(R Z1128 u94 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u62 (R u57 Z2971 57) 62),(R Z6891 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1698 65),Z3120,(R Z7502 u28 28)⟩,⟨(R (R Z492 u76 76) u90 90),(R (R Z2082 u100 100) u120 120),Z3830,(R (R Z492 u76 76) u90 90)⟩,⟨Z859,(R u121 Z2548 121),(R (R Z5363 u26 26) u90 90),Z859⟩,⟨(R (R Z1234 u84 84) u120 120),(R u62 Z2777 62),(R (R Z6554 u28 28) u44 44),(R (R Z1234 u84 84) u120 120)⟩⟩,⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R u98 Z1764 98) u100 100),(R Z3235 u64 64),(R (R Z7737 u28 28) u44 44)⟩,⟨Z654,Z2280,Z3880,Z654⟩,⟨(R u20 Z971 20),Z2620,(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),(R u20 Z971 20)⟩,⟨(R Z1470 u30 30),Z2863,(R (R Z6751 u4 4) u11 11),(R Z1470 u30 30)⟩⟩,⟨⟨(R u71 Z321 71),(R u109 Z1911 109),(R u126 Z3306 126),(R u71 Z321 71)⟩,⟨(R u71 Z742 71),(R u62 Z2367 62),Z5007,(R u71 Z742 71)⟩,⟨Z1077,Z2665,(R (R Z5584 u56 56) u120 120),Z1077⟩,⟨Z1583,(R u121 Z2951 121),(R Z6807 u4 4),Z1583⟩⟩,⟨⟨(R u71 Z370 71),(R u71 Z2007 71),Z3708,(R u71 Z370 71)⟩,⟨Z799,(R (R Z2480 u44 44) u64 64),(R (R Z5207 u26 26) u90 90),Z799⟩,⟨(R u71 Z1165 71),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z5776 u56 56) u120 120),(R u71 Z1165 71)⟩,⟨Z1639,(R u121 Z3045 121),Z6957,Z1639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u65 Z1704 65),(R u62 (R u57 Z3131 57) 62),(R Z7522 u28 28)⟩,⟨(R (R (R u12 (R (R Z571 u4 4) u11 11) 12) u28 28) u44 44),(R u121 Z2117 121),Z3860,(R (R (R u12 (R (R Z571 u4 4) u11 11) 12) u28 28) u44 44)⟩,⟨Z909,(R Z2581 u34 34),(R (R Z5372 u26 26) u90 90),Z909⟩,⟨(R u121 Z1280 121),(R u62 Z2790 62),(R Z6718 u4 4),(R u121 Z1280 121)⟩⟩,⟨⟨Z287,(R (R (R Z1815 u67 67) u100 100) u107 107),Z3255,(R Z7761 u28 28)⟩,⟨Z680,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3886,Z680⟩,⟨Z1023,Z2640,(R (R Z5413 u26 26) u90 90),Z1023⟩,⟨Z1490,Z2868,(R (R (R Z6760 u4 4) u11 11) u44 44),Z1490⟩⟩,⟨⟨(R u71 Z332 71),(R u98 Z1951 98),Z3341,(R u71 Z332 71)⟩,⟨(R u71 Z749 71),(R Z2425 u45 45),(R (R Z5018 u56 56) u120 120),(R u71 Z749 71)⟩,⟨Z1105,(R u20 Z2670 20),(R (R Z5650 u56 56) u120 120),Z1105⟩,⟨Z1595,(R u121 Z2956 121),(R (R Z6829 u4 4) u28 28),Z1595⟩⟩,⟨⟨(R u65 Z422 65),(R u71 Z2016 71),Z3716,(R u65 Z422 65)⟩,⟨(R Z806 u76 76),Z2498,(R (R Z5265 u56 56) u120 120),(R Z806 u76 76)⟩,⟨(R u71 Z1172 71),Z2744,(R (R Z5840 u56 56) u120 120),(R u71 Z1172 71)⟩,⟨Z1650,Z3071,Z6990,Z1650⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u98 Z1755 98),(R u126 Z3200 126),(R Z7590 u28 28)⟩,⟨Z631,Z2136,Z3864,Z631⟩,⟨(R (R Z914 u84 84) u90 90),Z2590,(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u126 Z2807 126),(R Z6729 u4 4),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨Z291,(R (R u36 (R (R Z1844 u4 4) u34 34) 36) u44 44),(R Z3259 u125 125),(R Z7768 u28 28)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z4941 u26 26) u90 90),(R (R Z702 u94 94) u110 110)⟩,⟨Z1056,Z2648,Z5511,Z1056⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z2874 u120 120),(R Z6786 u4 4),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R u98 Z1957 98),Z3579,(R u71 Z362 71)⟩,⟨(R u12 Z771 12),Z2435,Z5050,(R u12 Z771 12)⟩,⟨(R Z1123 u94 94),(R u20 Z2681 20),(R (R Z5735 u56 56) u120 120),(R Z1123 u94 94)⟩,⟨(R Z1604 u91 91),(R u121 Z2963 121),(R (R Z6843 u4 4) u28 28),(R Z1604 u91 91)⟩⟩,⟨⟨(R u65 Z430 65),(R u71 Z2022 71),Z3763,(R u65 Z430 65)⟩,⟨(R u65 Z843 65),Z2507,(R (R Z5300 u56 56) u120 120),(R u65 Z843 65)⟩,⟨(R u20 Z1193 20),Z2757,(R (R Z5860 u56 56) u120 120),(R u20 Z1193 20)⟩,⟨(R Z1654 u94 94),Z3103,(R (R Z7238 u11 11) u28 28),(R Z1654 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u98 (R u65 Z1692 65) 98),Z3117,(R Z7297 u28 28)⟩,⟨Z484,(R (R Z2077 u100 100) u120 120),Z3789,Z484⟩,⟨(R u65 Z853 65),(R u121 Z2542 121),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),(R u65 Z853 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z2770 u125 125),Z6083,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R u98 Z1760 98) u100 100),(R (R Z3232 u59 59) u64 64),(R Z7688 u28 28)⟩,⟨(R Z646 u69 69),(R u98 Z2177 98),Z3876,(R Z646 u69 69)⟩,⟨(R (R Z966 u67 67) u84 84),(R u98 Z2605 98),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z2825,(R Z6741 u4 4),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩⟩,⟨⟨(R Z297 u69 69),Z1903,(R u126 Z3294 126),(R Z297 u69 69)⟩,⟨(R u71 Z736 71),(R u62 Z2362 62),(R (R Z4951 u26 26) u90 90),(R u71 Z736 71)⟩,⟨(R Z1072 u69 69),Z2662,(R (R Z5574 u56 56) u120 120),(R Z1072 u69 69)⟩,⟨(R u27 Z1566 27),(R u57 Z2947 57),(R Z6795 u4 4),(R u27 Z1566 27)⟩⟩,⟨⟨(R u71 Z367 71),(R u98 Z1969 98),Z3620,(R u71 Z367 71)⟩,⟨Z788,Z2463,(R (R Z5201 u26 26) u90 90),Z788⟩,⟨(R u71 Z1158 71),(R (R Z2714 u84 84) u120 120),Z5748,(R u71 Z1158 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 (R u121 Z2992 121) 126),(R Z6922 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1700 65),Z3123,Z7510⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z2083,Z3835,(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z864,(R u121 Z2550 121),(R (R Z5366 u26 26) u90 90),Z864⟩,⟨Z1235,(R u62 Z2780 62),(R Z6562 u28 28),Z1235⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z1765,Z3243,(R Z7739 u28 28)⟩,⟨Z657,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3881,Z657⟩,⟨(R u20 Z974 20),Z2623,(R (R Z5407 u26 26) u90 90),(R u20 Z974 20)⟩,⟨Z1484,Z2864,(R (R (R Z6754 u4 4) u11 11) u28 28),Z1484⟩⟩,⟨⟨(R u71 Z322 71),(R u109 Z1914 109),(R Z3315 u120 120),(R u71 Z322 71)⟩,⟨(R u71 Z745 71),(R u62 Z2368 62),(R (R Z5009 u56 56) u120 120),(R u71 Z745 71)⟩,⟨Z1079,Z2666,Z5598,Z1079⟩,⟨Z1588,(R u121 Z2952 121),(R (R Z6808 u4 4) u28 28),Z1588⟩⟩,⟨⟨(R u65 Z415 65),(R u71 Z2010 71),Z3710,(R u65 Z415 65)⟩,⟨Z800,Z2487,(R (R Z5232 u56 56) u120 120),Z800⟩,⟨(R u71 Z1167 71),(R (R (R Z2718 u84 84) u100 100) u120 120),Z5784,(R u71 Z1167 71)⟩,⟨Z1640,(R u121 Z3046 121),(R Z6972 u28 28),Z1640⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u98 Z1743 98),(R u62 Z3181 62),(R Z7529 u28 28)⟩,⟨Z599,(R u121 Z2119 121),Z3861,Z599⟩,⟨(R (R Z911 u84 84) u90 90),Z2582,(R (R Z5375 u26 26) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u62 Z2792 62),(R Z6719 u4 4),(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨Z288,(R (R Z1817 u67 67) u107 107),Z3256,(R (R Z7764 u28 28) u44 44)⟩,⟨Z683,(R (R Z2294 u76 76) u100 100),(R (R Z4921 u26 26) u90 90),Z683⟩,⟨Z1032,Z2643,(R (R Z5414 u26 26) u90 90),Z1032⟩,⟨(R (R Z1495 u94 94) u125 125),Z2869,(R (R Z6762 u4 4) u11 11),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1953,Z3437,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z751 71),(R u109 Z2429 109),Z5020,(R u71 Z751 71)⟩,⟨Z1115,(R u20 Z2675 20),Z5712,Z1115⟩,⟨(R Z1600 u91 91),(R u121 Z2957 121),(R Z6837 u4 4),(R Z1600 u91 91)⟩⟩,⟨⟨(R u65 Z424 65),(R u71 Z2018 71),Z3750,(R u65 Z424 65)⟩,⟨Z808,(R Z2501 u110 110),Z5271,Z808⟩,⟨(R u71 Z1174 71),Z2748,(R (R Z5850 u56 56) u120 120),(R u71 Z1174 71)⟩,⟨Z1651,(R (R (R Z3092 u44 44) u59 59) u64 64),(R Z7058 u28 28),Z1651⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u98 Z1756 98),(R u126 Z3201 126),(R Z7595 u28 28)⟩,⟨(R u109 Z632 109),(R (R Z2157 u34 34) u44 44),Z3866,(R u109 Z632 109)⟩,⟨(R (R Z916 u84 84) u90 90),Z2593,(R (R Z5380 u26 26) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R u126 Z2815 126),(R (R Z6731 u4 4) u11 11),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨Z293,Z1871,(R Z3260 u125 125),Z293⟩,⟨(R (R Z703 u94 94) u110 110),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R Z4942 u26 26) u90 90),(R (R Z703 u94 94) u110 110)⟩,⟨Z1058,Z2655,Z5516,Z1058⟩,⟨Z1553,(R Z2875 u120 120),(R Z6788 u4 4),Z1553⟩⟩,⟨⟨(R u71 Z363 71),Z1960,Z3589,(R u71 Z363 71)⟩,⟨Z774,Z2437,(R (R Z5054 u56 56) u120 120),Z774⟩,⟨(R Z1124 u94 94),(R u36 (R u20 Z2682 20) 36),Z5739,(R Z1124 u94 94)⟩,⟨(R Z1605 u91 91),(R (R u121 Z2964 121) u125 125),(R (R (R Z6844 u4 4) u28 28) u44 44),(R Z1605 u91 91)⟩⟩,⟨⟨(R u65 Z431 65),(R u71 Z2023 71),Z3776,(R u65 Z431 65)⟩,⟨(R u65 Z845 65),(R u57 Z2509 57),(R (R Z5307 u56 56) u120 120),(R u65 Z845 65)⟩,⟨Z1210,Z2761,(R (R Z5866 u56 56) u120 120),Z1210⟩,⟨(R Z1655 u94 94),Z3105,(R (R Z7252 u11 11) u28 28),(R Z1655 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u98 (R u65 Z1694 65) 98),Z3118,(R Z7451 u28 28)⟩,⟨(R (R Z489 u76 76) u90 90),(R (R Z2079 u100 100) u120 120),Z3803,(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z854 65),(R u121 Z2544 121),(R (R Z5339 u26 26) u90 90),(R u65 Z854 65)⟩,⟨(R Z1232 u120 120),(R Z2771 u125 125),(R Z6130 u28 28),(R Z1232 u120 120)⟩⟩,⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R u98 Z1761 98) u100 100),(R (R Z3233 u59 59) u64 64),(R Z7695 u28 28)⟩,⟨Z652,(R Z2185 u110 110),Z3877,Z652⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2608,(R (R Z5402 u26 26) u90 90),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z2836,(R Z6746 u4 4),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R Z298 u69 69),(R u109 Z1905 109),(R u126 Z3302 126),(R Z298 u69 69)⟩,⟨(R u71 Z739 71),(R u62 Z2364 62),Z4980,(R u71 Z739 71)⟩,⟨(R Z1074 u69 69),Z2663,Z5580,(R Z1074 u69 69)⟩,⟨Z1581,(R (R u57 Z2948 57) u59 59),(R (R Z6796 u4 4) u28 28),Z1581⟩⟩,⟨⟨(R u71 Z368 71),(R Z1974 u110 110),Z3656,(R u71 Z368 71)⟩,⟨Z794,(R (R Z2475 u44 44) u64 64),(R (R Z5202 u26 26) u90 90),Z794⟩,⟨(R u71 Z1161 71),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5750 u56 56) u120 120),(R u71 Z1161 71)⟩,⟨Z1637,(R u126 (R u121 Z2996 121) 126),(R Z6936 u28 28),Z1637⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u65 Z1701 65),(R u62 (R u57 Z3125 57) 62),(R Z7512 u28 28)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R u57 (R u43 Z2086 43) 57),Z3858,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u20 Z877 20),(R u121 Z2551 121),(R (R Z5367 u26 26) u90 90),(R u20 Z877 20)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u62 Z2781 62),Z6683,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z247,(R u43 (R u36 Z1773 36) 43),Z3245,(R Z7752 u28 28)⟩,⟨Z663,(R (R Z2291 u76 76) u107 107),Z3882,Z663⟩,⟨(R u20 Z977 20),Z2632,(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),(R u20 Z977 20)⟩,⟨Z1485,Z2865,(R (R Z6757 u4 4) u11 11),Z1485⟩⟩,⟨⟨(R u71 Z330 71),(R Z1920 u69 69),Z3337,(R u71 Z330 71)⟩,⟨(R u71 Z746 71),Z2401,Z5011,(R u71 Z746 71)⟩,⟨Z1082,Z2668,Z5616,Z1082⟩,⟨Z1589,(R u121 Z2953 121),(R Z6816 u4 4),Z1589⟩⟩,⟨⟨(R u65 Z418 65),(R u71 Z2012 71),Z3712,(R u65 Z418 65)⟩,⟨Z804,Z2489,Z5262,Z804⟩,⟨(R u71 Z1169 71),Z2740,(R (R Z5786 u56 56) u120 120),(R u71 Z1169 71)⟩,⟨Z1641,(R u121 Z3055 121),Z6980,Z1641⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u98 Z1744 98),(R u62 Z3191 62),(R Z7578 u28 28)⟩,⟨Z628,(R u121 (R u109 Z2126 109) 121),Z3862,Z628⟩,⟨(R (R Z912 u84 84) u90 90),(R Z2584 u34 34),(R (R Z5376 u26 26) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u126 Z2803 126),(R Z6720 u4 4),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z289,(R u36 Z1824 36),Z3257,(R (R Z7765 u28 28) u44 44)⟩,⟨(R Z700 u110 110),(R u109 Z2334 109),(R (R Z4938 u26 26) u90 90),(R Z700 u110 110)⟩,⟨Z1051,Z2644,(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),Z1051⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z2872 u120 120),(R Z6779 u4 4),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z1954,Z3469,(R u7 Z343 7)⟩,⟨Z758,(R u109 Z2430 109),(R (R Z5044 u56 56) u120 120),Z758⟩,⟨Z1118,(R u36 (R u20 Z2676 20) 36),(R (R Z5714 u56 56) u120 120),Z1118⟩,⟨(R Z1601 u91 91),(R u121 Z2961 121),(R (R Z6839 u4 4) u28 28),(R Z1601 u91 91)⟩⟩,⟨⟨(R u65 Z427 65),(R u71 Z2019 71),Z3760,(R u65 Z427 65)⟩,⟨(R Z809 u76 76),(R Z2503 u110 110),Z5292,(R Z809 u76 76)⟩,⟨(R u71 Z1175 71),Z2749,(R (R Z5854 u56 56) u120 120),(R u71 Z1175 71)⟩,⟨Z1652,(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7072 u28 28),Z1652⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u98 Z1757 98),(R u126 Z3204 126),(R Z7596 u28 28)⟩,⟨(R u109 Z635 109),(R Z2159 u44 44),Z3873,(R u109 Z635 109)⟩,⟨Z917,(R u98 Z2598 98),(R (R Z5381 u26 26) u90 90),Z917⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u126 Z2816 126),(R Z6734 u4 4),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R Z294 u69 69),(R u109 Z1899 109),(R Z3261 u125 125),(R Z294 u69 69)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z4945 u26 26) u90 90),(R (R Z704 u94 94) u110 110)⟩,⟨Z1060,Z2659,(R (R Z5539 u56 56) u120 120),Z1060⟩,⟨(R u27 Z1554 27),(R Z2876 u120 120),(R Z6791 u4 4),(R u27 Z1554 27)⟩⟩,⟨⟨(R u71 Z364 71),(R u98 Z1962 98),Z3591,(R u71 Z364 71)⟩,⟨(R u12 Z777 12),(R u109 Z2441 109),(R (R Z5194 u26 26) u90 90),(R u12 Z777 12)⟩,⟨(R Z1126 u94 94),(R u36 (R u20 Z2686 20) 36),(R (R Z5740 u56 56) u120 120),(R Z1126 u94 94)⟩,⟨Z1606,(R u62 (R u57 Z2966 57) 62),(R (R Z6846 u4 4) u28 28),Z1606⟩⟩,⟨⟨Z440,(R u36 Z2041 36),Z3778,Z440⟩,⟨(R u65 Z847 65),(R u57 Z2512 57),(R (R Z5311 u56 56) u120 120),(R u65 Z847 65)⟩,⟨Z1222,(R Z2766 u125 125),Z5871,Z1222⟩,⟨(R Z1656 u94 94),Z3107,(R (R (R Z7253 u11 11) u28 28) u44 44),(R Z1656 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u98 (R u65 Z1695 65) 98),Z3119,(R Z7491 u28 28)⟩,⟨(R (R Z490 u76 76) u90 90),(R (R Z2081 u100 100) u120 120),Z3806,(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z856 65),(R u121 Z2547 121),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R u65 Z856 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2772,(R Z6551 u28 28),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R u98 Z1762 98) u100 100),(R (R Z3234 u59 59) u64 64),(R Z7734 u28 28)⟩,⟨Z653,(R (R (R u43 (R Z2213 u11 11) 43) u44 44) u59 59),Z3878,Z653⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2619,(R (R Z5404 u26 26) u90 90),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1469 u30 30),Z2862,(R (R Z6750 u4 4) u11 11),(R Z1469 u30 30)⟩⟩,⟨⟨(R u71 Z320 71),(R u109 Z1908 109),(R u126 Z3303 126),(R u71 Z320 71)⟩,⟨(R u71 Z740 71),(R u62 Z2365 62),Z4981,(R u71 Z740 71)⟩,⟨(R Z1075 u69 69),Z2664,(R (R Z5581 u56 56) u120 120),(R Z1075 u69 69)⟩,⟨Z1582,(R u121 Z2949 121),(R Z6804 u4 4),Z1582⟩⟩,⟨⟨(R u71 Z369 71),Z1977,Z3672,(R u71 Z369 71)⟩,⟨Z798,(R (R Z2477 u44 44) u64 64),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),Z798⟩,⟨(R u71 Z1163 71),(R (R Z2716 u84 84) u100 100),(R (R Z5771 u56 56) u120 120),(R u71 Z1163 71)⟩,⟨Z1638,(R u126 (R u121 Z2997 121) 126),(R Z6949 u28 28),Z1638⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u65 Z1703 65),(R u62 (R u57 Z3129 57) 62),Z7520⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R u121 (R u109 Z2115 109) 121),Z3859,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z897,Z2560,(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),Z897⟩,⟨(R u121 Z1279 121),(R u62 Z2789 62),(R Z6717 u4 4),(R u121 Z1279 121)⟩⟩,⟨⟨Z267,(R (R (R Z1813 u67 67) u100 100) u107 107),Z3247,(R Z7753 u28 28)⟩,⟨Z679,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3885,Z679⟩,⟨(R u20 Z983 20),(R Z2638 u59 59),(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120),(R u20 Z983 20)⟩,⟨Z1487,Z2866,(R (R Z6759 u4 4) u11 11),Z1487⟩⟩,⟨⟨(R u71 Z331 71),(R Z1950 u34 34),Z3339,(R u71 Z331 71)⟩,⟨(R u71 Z748 71),(R u43 Z2407 43),Z5016,(R u71 Z748 71)⟩,⟨Z1088,(R u36 Z2669 36),Z5646,Z1088⟩,⟨Z1594,(R u121 Z2955 121),(R Z6818 u4 4),Z1594⟩⟩,⟨⟨(R u65 Z421 65),(R u71 Z2013 71),Z3713,(R u65 Z421 65)⟩,⟨(R Z805 u76 76),Z2490,Z5264,(R Z805 u76 76)⟩,⟨(R u71 Z1171 71),Z2741,(R (R Z5787 u56 56) u120 120),(R u71 Z1171 71)⟩,⟨Z1649,(R (R Z3069 u91 91) u107 107),(R Z6982 u28 28),Z1649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u98 Z1746 98),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7588 u28 28)⟩,⟨(R u109 Z629 109),(R u121 (R u109 Z2128 109) 121),Z3863,(R u109 Z629 109)⟩,⟨(R Z913 u84 84),(R Z2586 u34 34),(R (R Z5378 u26 26) u90 90),(R Z913 u84 84)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u126 Z2806 126),(R (R Z6721 u4 4) u28 28),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨Z290,(R (R u36 (R Z1839 u34 34) 36) u44 44),(R Z3258 u125 125),(R Z7766 u28 28)⟩,⟨(R (R Z701 u94 94) u110 110),(R u109 Z2336 109),(R (R Z4939 u26 26) u90 90),(R (R Z701 u94 94) u110 110)⟩,⟨Z1053,Z2646,(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120),Z1053⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z2873 u120 120),(R Z6780 u4 4),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R u98 Z1956 98),Z3572,(R u71 Z361 71)⟩,⟨(R u12 Z770 12),(R u109 Z2431 109),(R (R Z5048 u56 56) u120 120),(R u12 Z770 12)⟩,⟨Z1121,(R u36 Z2680 36),Z5716,Z1121⟩,⟨(R Z1602 u91 91),(R u121 Z2962 121),(R (R Z6841 u4 4) u28 28),(R Z1602 u91 91)⟩⟩,⟨⟨(R u65 Z428 65),(R u71 Z2021 71),Z3762,(R u65 Z428 65)⟩,⟨(R u65 Z840 65),(R Z2504 u110 110),Z5299,(R u65 Z840 65)⟩,⟨Z1182,Z2755,(R (R Z5857 u56 56) u120 120),Z1182⟩,⟨(R Z1653 u94 94),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R (R Z7205 u11 11) u28 28),(R Z1653 u94 94)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u98 Z1758 98),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7633 u28 28)⟩,⟨(R u109 Z641 109),(R u98 Z2164 98),Z3874,(R u109 Z641 109)⟩,⟨(R u27 (R u20 Z926 20) 27),Z2599,(R (R Z5397 u26 26) u90 90),(R u27 (R u20 Z926 20) 27)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R u126 Z2818 126),(R Z6735 u4 4),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩⟩,⟨⟨(R Z295 u69 69),Z1900,(R u126 Z3291 126),(R Z295 u69 69)⟩,⟨(R u7 Z714 7),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z4946 u26 26) u90 90),(R u7 Z714 7)⟩,⟨Z1067,Z2660,(R (R Z5548 u56 56) u120 120),Z1067⟩,⟨Z1557,(R u57 Z2942 57),(R Z6793 u4 4),Z1557⟩⟩,⟨⟨(R u71 Z365 71),(R u98 Z1963 98),Z3616,(R u71 Z365 71)⟩,⟨Z782,(R u109 Z2443 109),(R (R Z5197 u26 26) u90 90),Z782⟩,⟨(R Z1127 u94 94),Z2694,(R (R Z5744 u56 56) u120 120),(R Z1127 u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 (R u57 Z2970 57) 62),(R (R Z6879 u4 4) u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z2058,Z3780,(R u12 Z453 12)⟩,⟨(R u65 Z849 65),(R u121 Z2535 121),(R (R Z5333 u26 26) u90 90),(R u65 Z849 65)⟩,⟨(R Z1229 u84 84),(R Z2767 u125 125),(R (R Z5872 u56 56) u120 120),(R Z1229 u84 84)⟩,⟨(R Z1658 u94 94),Z3114,(R (R Z7255 u11 11) u28 28),(R Z1658 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13519 ok13519)
