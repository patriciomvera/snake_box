import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s25868 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116976278525247512) (lf 155653) (lf 155653)) (node (lf 1369129474381430800) (lf 126457528811622) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 69825498701915) (lf 1117015860944044118) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391797) (lf 8560262112390119358490) (lf 3391797) (lf 3391797))) (node (node (lf 112710479093893) (lf 864776894657511452) (lf 112710479093893) (lf 112710479093893)) (node (lf 1581121) (lf 102259413696566) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 1130494776270176282) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440993) (lf 7674737351848366751806) (lf 3440993) (lf 3440993))) (node (node (lf 84122774184073) (lf 14630469684) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729796874249) (lf 8265006138411358617658) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147479) (lf 1103509466014089296) (lf 8121147479) (lf 8121147479)) (lf 11543412747)) (node (node (lf 11208532131) (lf 1867860) (lf 11208532131) (lf 11208532131)) (node (lf 52232775721031) (lf 139646433132616) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371)) (lf 1144034160575987723))) (node (node (node (lf 106663500726404) (lf 1008889885857857560) (lf 106663500726404) (lf 106663500726404)) (node (lf 169328347742228) (lf 15705342124) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025212121) (lf 1117021365884354662) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 7305766428382346068006) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 9371810766343270563868) (lf 5436219409) (lf 5436219409)) (node (lf 5033730115) (lf 125357210992694) (lf 5033730115) (lf 5033730115)) (node (lf 1126030764498763978) (lf 1130507971215212582) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 15435874358) (lf 50031738740763) (lf 50031738740763)) (node (lf 15772377291) (lf 1144016568389910586) (lf 15772377291) (lf 15772377291)) (node (lf 206716307046488) (lf 882806691161735176) (lf 206716307046488) (lf 206716307046488)) (lf 102258474139659)) (node (node (lf 125355399856260) (lf 136354072559706) (lf 125355399856260) (lf 125355399856260)) (node (lf 66526963769431) (lf 15302492244) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 7453376395475658784780) (lf 3293449) (lf 3293449)) (lf 10200973336))) (node (node (node (lf 11074117765) (lf 10469425180) (lf 11074117765) (lf 11074117765)) (node (lf 1414162721943142426) (lf 125357210992692) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 1130512367248523272) (lf 15772459235) (lf 15772459235)) (node (lf 3342663) (lf 8560262124484747264048) (lf 3342663) (lf 3342663))) (node (node (lf 29139004497941) (lf 8265123215508996046876) (lf 29139004497941) (lf 29139004497941)) (node (lf 1459212463588810756) (lf 136353133035574) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 7449944145) (lf 1130507971886301232) (lf 7449944145) (lf 7449944145)) (lf 83568521052171)) (node (node (lf 156132597514260) (lf 12885491776) (lf 156132597514260) (lf 156132597514260)) (node (lf 1712331) (lf 128656552230976) (lf 1712331) (lf 1712331)) (node (lf 2056379) (lf 7969885227341442498568) (lf 2056379) (lf 2056379)) (lf 128655343173643)) (node (node (lf 102815948431523) (lf 11543314484) (lf 102815948431523) (lf 102815948431523)) (node (lf 136904298930329) (lf 15705342156) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162391) (lf 882806691967041556) (lf 3162391) (lf 3162391)) (lf 125355869536280))) (node (node (node (lf 9740205143287027277830) (lf 94568469561372) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 864795044787617948) (lf 15704162356) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 61029942616135) (lf 1103509461450686476) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359063) (lf 999907981276201030) (lf 3359063) (lf 3359063))) (node (node (lf 84022336846697872777953286) (lf 1409108) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 57729259987013) (lf 1035947767908483126) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007219) (lf 1130525565012131902) (lf 2007219) (lf 2007219)) (lf 1144000075715018763)) (node (node (lf 4228112407) (lf 15435874376) (lf 4228112407) (lf 4228112407)) (node (lf 15034097868) (lf 1035953271506518080) (lf 15034097868) (lf 15034097868)) (node (lf 141304358887615) (lf 7674512144379207122956) (lf 141304358887615) (lf 141304358887615)) (lf 15302492167)) (node (node (lf 792728653582860428) (lf 102266124812346) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610245001371) (lf 125359358738516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 855785094336987158) (lf 3490077) (lf 3490077)) (lf 1035911484024471576)))) (node (node (node (node (lf 286731) (lf 125358017019928) (lf 286731) (lf 286731)) (node (lf 12886352044) (lf 119858310889556) (lf 12886352044) (lf 12886352044)) (node (lf 12913153249393756520478) (lf 1144040757645852758) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3522869) (lf 972878685588357156) (lf 3522869) (lf 3522869))) (node (node (lf 112160656171140) (lf 981870486713974812) (lf 112160656171140) (lf 112160656171140)) (node (lf 12953575613) (lf 981886979388424246) (lf 12953575613) (lf 12953575613)) (node (lf 8121032807) (lf 1130514567479771162) (lf 8121032807) (lf 8121032807)) (node (lf 3539297) (lf 8781541996272953114686) (lf 3539297) (lf 3539297))) (node (node (lf 10268876937) (lf 1916980) (lf 10268876937) (lf 10268876937)) (node (lf 1663051) (lf 1035930175722291258) (lf 1663051) (lf 1663051)) (node (lf 8523800631) (lf 5460866824533992112136) (lf 8523800631) (lf 8523800631)) (lf 15302230027)) (node (node (lf 11476983971) (lf 17046683732) (lf 11476983971) (lf 11476983971)) (node (lf 52232641470535) (lf 136347495612488) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 7305676342096147333132) (lf 3252619) (lf 3252619)) (lf 1144037459110920203))) (node (node (node (lf 2483101701) (lf 1116976278525362200) (lf 2483101701) (lf 2483101701)) (node (lf 11437512780695877238806) (lf 5637586996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17248821471) (lf 1130484879457419272) (lf 17248821471) (lf 17248821471)) (node (lf 3506497) (lf 8560226090190170095654) (lf 3506497) (lf 3506497))) (node (node (lf 1812127763) (lf 981896879422521372) (lf 1812127763) (lf 1812127763)) (node (lf 13624713411) (lf 5637734454) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 8560262142076933308496) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 105565599039546) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 114912724082829) (lf 9371927876426256826426) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905775456441) (lf 999900281473581064) (lf 136905775456441) (lf 136905775456441)) (lf 119852807667723)) (node (node (lf 10847144912193109417990) (lf 15705309280) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 66526426882073) (lf 139651667968084) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244301) (lf 8191264172823892541452) (lf 3244301) (lf 3244301)) (lf 10201137176))) (node (node (node (lf 13221798021) (lf 13691486236) (lf 13221798021) (lf 13221798021)) (node (lf 105015911211163) (lf 126450682888244) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 1130525561388253192) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 936853188446388286) (lf 3162443) (lf 3162443))) (node (node (lf 46732801122309) (lf 8486511165991677591580) (lf 46732801122309) (lf 46732801122309)) (node (lf 112163408068740) (lf 15301509174) (lf 112163408068740) (lf 112163408068740)) (node (lf 860209) (lf 1130525564072607792) (lf 860209) (lf 860209)) (lf 85765396856843)) (node (node (lf 10537361549) (lf 119859653066816) (lf 10537361549) (lf 10537361549)) (node (lf 1663175) (lf 1144019866924777536) (lf 1663175) (lf 1663175)) (node (lf 2105565) (lf 8560262102494514708488) (lf 2105565) (lf 2105565)) (lf 105558888153099)) (node (node (lf 102266125508770) (lf 119858310889524) (lf 102266125508770) (lf 102266125508770)) (node (lf 16644776088) (lf 119852807929940) (lf 16644776088) (lf 16644776088)) (node (lf 3293463) (lf 999900282278887444) (lf 3293463) (lf 3293463)) (lf 83567715975192))) (node (node (node (lf 10201669764) (lf 125355869569052) (lf 10201669764) (lf 10201669764)) (node (lf 69823350956091) (lf 15301525556) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 138001058529300) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178841) (lf 972891881070067792) (lf 3178841) (lf 3178841))) (node (node (lf 10201784466) (lf 1867948) (lf 10201784466) (lf 10201784466)) (node (lf 44535120453641) (lf 1144037459110920246) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023603) (lf 1103509465208782916) (lf 2023603) (lf 2023603)) (lf 688139)) (node (node (lf 15100780697) (lf 1671252) (lf 15100780697) (lf 15100780697)) (node (lf 6107619411) (lf 1144042961098489920) (lf 6107619411) (lf 6107619411)) (node (lf 9445881521099734106334) (lf 8781316788803793485836) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 5772050443)) (node (node (lf 3288719403) (lf 981890283426496576) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029609626) (lf 15705342036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227941) (lf 999900282413105174) (lf 3227941) (lf 3227941)) (lf 7084387477402337886232)))) (node (node (node (node (lf 548899) (lf 981868287690965016) (lf 548899) (lf 548899)) (node (lf 3557187619) (lf 15704883284) (lf 3557187619) (lf 3557187619)) (node (lf 17114587355) (lf 128658163056730) (lf 17114587355) (lf 17114587355)) (node (lf 3522871) (lf 882806693175001126) (lf 3522871) (lf 3522871))) (node (node (lf 385035) (lf 1116978477548355612) (lf 385035) (lf 385035)) (node (lf 17248559295) (lf 1116994970222805046) (lf 17248559295) (lf 17248559295)) (node (lf 136355080093924) (lf 1130512369127571492) (lf 136355080093924) (lf 136355080093924)) (node (lf 3482023) (lf 8781695118660283990078) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007061) (lf 12885426230) (lf 119309428007061) (lf 119309428007061)) (node (lf 1486237360089219082) (lf 125358017298490) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 17114800375) (lf 828744803935240200) (lf 17114800375) (lf 17114800375)) (lf 105557411659787)) (node (node (lf 15235113123) (lf 15435874390) (lf 15235113123) (lf 15235113123)) (node (lf 103367511432038939215151126) (lf 1144037459110920264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 855785093665898508) (lf 3449251) (lf 3449251)) (lf 85772107743256))) (node (node (node (lf 4630618117) (lf 9371927857734559154200) (lf 4630618117) (lf 4630618117)) (node (lf 16644513944) (lf 126450682740788) (lf 16644513944) (lf 16644513944)) (node (lf 15101272273) (lf 1130494775062216712) (lf 15101272273) (lf 15101272273)) (node (lf 3195205) (lf 882806693846089776) (lf 3195205) (lf 3195205))) (node (node (lf 14161191059) (lf 981870486714220572) (lf 14161191059) (lf 14161191059)) (node (lf 15235342531) (lf 139646433034294) (lf 15235342531) (lf 15235342531)) (node (lf 140203773485287) (lf 1130507971483648042) (lf 140203773485287) (lf 140203773485287)) (node (lf 3408255) (lf 8781695132953935151192) (lf 3408255) (lf 3408255))) (node (node (lf 120409073868947) (lf 12482953274) (lf 120409073868947) (lf 120409073868947)) (node (lf 114912724033677) (lf 1144042960695836730) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445854497302812360920) (lf 7305766411889671651336) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 864793387331960843)) (node (node (lf 15436406946) (lf 1917156) (lf 15436406946) (lf 15436406946)) (node (lf 66526426865737) (lf 126457528238166) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 8781650055176219508748) (lf 3211535) (lf 3211535)) (lf 119856968712216))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (node (lf 9224218816401005428890) (lf 119860458373172) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474425541) (lf 1130494775330652172) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178833) (lf 1071961177267748926) (lf 3178833) (lf 3178833))) (node (node (lf 86321931657349) (lf 1053968767111708700) (lf 86321931657349) (lf 86321931657349)) (node (lf 1630279) (lf 139646433132598) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 138002669437008) (lf 974947) (lf 974947)) (lf 85766739034123)) (node (node (lf 12684861589) (lf 15705047104) (lf 12684861589) (lf 12684861589)) (node (lf 1958087) (lf 1144019866924793920) (lf 1958087) (lf 1958087)) (node (lf 1153058959936684220) (lf 6124985642184786214924) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 125357210992651)) (node (node (lf 128655344099490) (lf 13691617334) (lf 128655344099490) (lf 128655344099490)) (node (lf 1558297154224275482) (lf 15704178772) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 8560145015501272629268) (lf 3162395) (lf 3162395)) (lf 128653061423128))) (node (node (node (lf 352267) (lf 85766739230748) (lf 352267) (lf 352267)) (node (lf 96111964126363120197550110) (lf 125358956036148) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777095) (lf 1130496975025029142) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 999917876880851032) (lf 3440987) (lf 3440987))) (node (node (lf 1253401) (lf 17047060606) (lf 1253401) (lf 1253401)) (node (lf 48933703852101) (lf 139653278580790) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859763) (lf 1103500669249847366) (lf 1859763) (lf 1859763)) (lf 15435874315)) (node (node (lf 15033663640) (lf 1867980) (lf 15033663640) (lf 15033663640)) (node (lf 14698569875) (lf 136353133035592) (lf 14698569875) (lf 14698569875)) (node (lf 9408965512754617893054) (lf 8781325796003048243212) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 139646433132555)) (node (node (lf 3154468903) (lf 11543429192) (lf 3154468903) (lf 3154468903)) (node (lf 14832853197) (lf 136355146301524) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 8191210135125922136086) (lf 3260711) (lf 3260711)) (lf 1026926278357811224)))) (node (node (node (node (lf 1597573) (lf 128653061685272) (lf 1597573) (lf 1597573)) (node (lf 102266595197074) (lf 126455380754518) (lf 102266595197074) (lf 102266595197074)) (node (lf 1585320401457315920) (lf 1144042962843320410) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506491) (lf 972878685722574886) (lf 3506491) (lf 3506491))) (node (node (lf 3288473613) (lf 8043618171436002656284) (lf 3288473613) (lf 3288473613)) (node (lf 17248559289) (lf 105558753935414) (lf 17248559289) (lf 17248559289)) (node (lf 16644907238) (lf 1130496976098770982) (lf 16644907238) (lf 16644907238)) (node (lf 3252619) (lf 7969930296323065118788) (lf 3252619) (lf 3252619))) (node (node (lf 119309428007049) (lf 704566) (lf 119309428007049) (lf 119309428007049)) (node (lf 129206375243971) (lf 1144016568389894202) (lf 129206375243971) (lf 129206375243971)) (node (lf 2039929) (lf 7674638242969750470664) (lf 2039929) (lf 2039929)) (lf 5771788299)) (node (node (lf 125905692565667) (lf 123159932829786) (lf 125905692565667) (lf 125905692565667)) (node (lf 48934106603593) (lf 139653681233992) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 1044936278015803404) (lf 3383707) (lf 3383707)) (lf 1026906487148216344))) (node (node (node (lf 10000343173) (lf 1117018062114979864) (lf 10000343173) (lf 10000343173)) (node (lf 34638576050203) (lf 102260219002932) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 1130507969201946632) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 1044936280431722544) (lf 3211591) (lf 3211591))) (node (node (lf 14161240211) (lf 1144000075715477532) (lf 14161240211) (lf 14161240211)) (node (lf 46734143692867) (lf 123158993305654) (lf 46734143692867) (lf 46734143692867)) (node (lf 139654017663206) (lf 1130522265135022122) (lf 139654017663206) (lf 139654017663206)) (lf 702645106632753163)) (node (node (lf 981886983818403986) (lf 126456320278586) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 936861435992506508) (lf 105558888218688) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9445854496202495295672) (lf 7674728314962298044424) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 102260353220619)) (node (node (lf 10994520702000933650442) (lf 136354877866086) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53332287234073) (lf 125359359623264) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326223) (lf 828753600833699860) (lf 3326223) (lf 3326223)) (lf 15704719384))) (node (node (node (lf 9739988966106397196292) (lf 136349911810076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12685107357) (lf 5772050484) (lf 12685107357) (lf 12685107357)) (node (lf 1099005867797004452) (lf 1130512367516958732) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391829) (lf 999906881764573252) (lf 3391829) (lf 3391829))) (node (node (lf 85771907383428) (lf 1409078) (lf 85771907383428) (lf 85771907383428)) (node (lf 12027736550504384708614) (lf 136347495612470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1666396739890462770) (lf 138004682702958) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981870486713761803)) (node (node (lf 8117414155484147122316) (lf 704584) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6510223433) (lf 9371927879724791709760) (lf 6510223433) (lf 6510223433)) (node (lf 1720444884563640382) (lf 7010429357724455305228) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 13690896395)) (node (node (lf 95119232770189) (lf 126455380754486) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610379350219) (lf 1035947767908483156) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326235) (lf 7969930269934786052116) (lf 3326235) (lf 3326235)) (lf 83568521297944))) (node (node (node (lf 9887580933094851559428) (lf 125354794975260) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 139650863194298) (lf 126459138850868) (lf 139650863194298) (lf 139650863194298)) (node (lf 128108608413863) (lf 1130512368188047382) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 1071984267011932264) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 589876) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166948361) (lf 864793387868880954) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 1130517869235929162) (lf 2007269) (lf 2007269)) (lf 11543166987)) (node (node (lf 2617548835) (lf 17047322750) (lf 2617548835) (lf 2617548835)) (node (lf 1531272257522515988) (lf 15301509192) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17249018081) (lf 7453178237092054122508) (lf 17249018081) (lf 17249018081)) (lf 139646433148939)) (node (node (lf 7449468967) (lf 139649520484424) (lf 7449468967) (lf 7449468967)) (node (lf 14832738461) (lf 128657490919510) (lf 14832738461) (lf 14832738461)) (node (lf 3260715) (lf 828753601236353050) (lf 3260715) (lf 3260715)) (lf 83568655663128))))) (node (node (node (node (node (lf 286725) (lf 1143997876692123672) (lf 286725) (lf 286725)) (node (lf 12886352044) (lf 15705145516) (lf 12886352044) (lf 12886352044)) (node (lf 53332690034719) (lf 1144037459110920278) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424565) (lf 828753601907441700) (lf 3424565) (lf 3424565))) (node (node (lf 112711552835717) (lf 112160655458332) (lf 112711552835717) (lf 112711552835717)) (node (lf 175926223028272) (lf 112162668757046) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266164902) (lf 1130496975293464602) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473761) (lf 7969885257028256448574) (lf 3473761) (lf 3473761))) (node (node (lf 10268893321) (lf 15033172020) (lf 10268893321) (lf 10268893321)) (node (lf 57730333745161) (lf 1026926280639512634) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121147447) (lf 1130534362313244752) (lf 8121147447) (lf 8121147447)) (lf 11543429131)) (node (node (lf 11476967587) (lf 15435874388) (lf 11476967587) (lf 11476967587)) (node (lf 52232775720983) (lf 123151745466440) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075)) (lf 125359358738443))) (node (node (node (lf 1089541) (lf 125354526818328) (lf 1089541) (lf 1089541)) (node (lf 34638307581975) (lf 128658296897638) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321437) (lf 1144042963648626790) (lf 15101321437) (lf 15101321437)) (node (lf 3375425) (lf 8560145025396877279270) (lf 3375425) (lf 3375425))) (node (node (lf 1204243) (lf 112160655605788) (lf 1204243) (lf 1204243)) (node (lf 6644342851) (lf 128655745876022) (lf 6644342851) (lf 6644342851)) (node (lf 1126030764498763946) (lf 1130512369261789222) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3506553) (lf 8781587036667273412678) (lf 3506553) (lf 3506553))) (node (node (lf 50031738707987) (lf 1916982) (lf 50031738707987) (lf 50031738707987)) (node (lf 129207314768067) (lf 8265123232001670463546) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303956299993) (lf 891813890416492552) (lf 141303956299993) (lf 141303956299993)) (lf 105557411676171)) (node (node (lf 125355869642884) (lf 139652607492186) (lf 125355869642884) (lf 125355869642884)) (node (lf 53332287348761) (lf 126457528238164) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 8191246158425383026700) (lf 3326217) (lf 3326217)) (lf 10200989720))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (node (lf 11584834533905444192282) (lf 1035933474257109044) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15369789635) (lf 1130514566271811592) (lf 15369789635) (lf 15369789635)) (node (lf 3408201) (lf 8781623053369664536624) (lf 3408201) (lf 3408201))) (node (node (lf 46731190542357) (lf 1026940572277620764) (lf 46731190542357) (lf 46731190542357)) (node (lf 125907840311491) (lf 139651667968054) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449944113) (lf 1130512369932877872) (lf 7449944113) (lf 7449944113)) (lf 981868287690473483)) (node (node (lf 156132597514252) (lf 13691781184) (lf 156132597514252) (lf 156132597514252)) (node (lf 1712327) (lf 105558888316992) (lf 1712327) (lf 1712327)) (node (lf 2105595) (lf 8560181037701221892104) (lf 2105595) (lf 2105595)) (lf 1144016568389681163)) (node (node (lf 129204227498147) (lf 13691617332) (lf 129204227498147) (lf 129204227498147)) (node (lf 16644833497) (lf 136354744336504) (lf 16644833497) (lf 16644833497)) (node (lf 3211543) (lf 891813891221798932) (lf 3211543) (lf 3211543)) (lf 1035922482496585752))) (node (node (node (lf 10201669764) (lf 112161730035740) (lf 10201669764) (lf 10201669764)) (node (lf 1564735) (lf 136347495596084) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 1130534357749841932) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408215) (lf 1044943977549987910) (lf 3408215) (lf 3408215))) (node (node (lf 84023517438318590189256710) (lf 1409110) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 40136939708425) (lf 1144034160575987766) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056439) (lf 1130534361105285182) (lf 2056439) (lf 2056439)) (lf 1409035)) (node (node (lf 6375596055) (lf 1917000) (lf 6375596055) (lf 6375596055)) (node (lf 1728595) (lf 128658162843712) (lf 1728595) (lf 1728595)) (node (lf 140204310388959) (lf 7969660049559096819724) (lf 140204310388959) (lf 140204310388959)) (lf 15302492171)) (node (node (lf 846773498580123788) (lf 981886984891613242) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410684874907) (lf 128657893621844) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522845) (lf 891813891356016662) (lf 3522845) (lf 3522845)) (lf 128653061439512)))) (node (node (node (node (lf 548875) (lf 1035940074682630168) (lf 548875) (lf 548875)) (node (lf 1466419) (lf 123156845822036) (lf 1466419) (lf 1466419)) (node (lf 15101321435) (lf 1026943874973302874) (lf 15101321435) (lf 15101321435)) (node (lf 3359031) (lf 828755801064947750) (lf 3359031) (lf 3359031))) (node (node (lf 139275) (lf 1008892084880850972) (lf 139275) (lf 139275)) (node (lf 106115691389105) (lf 1008908577555300406) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274569) (lf 1130525562596212762) (lf 7047274569) (lf 7047274569)) (node (lf 3285391) (lf 7969930293024530235454) (lf 3285391) (lf 3285391))) (node (node (lf 12416393365) (lf 16643981364) (lf 12416393365) (lf 12416393365)) (node (lf 1486237360089219082) (lf 1144016568389795898) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 7986798679) (lf 828743704423596040) (lf 7986798679) (lf 7986798679)) (lf 139649520484363)) (node (node (lf 12013854883) (lf 14630469718) (lf 12013854883) (lf 12013854883)) (node (lf 52232641470487) (lf 139646433149000) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260675) (lf 7453250294686092181516) (lf 3260675) (lf 3260675)) (lf 15705341963))) (node (node (node (lf 4630585349) (lf 1143997876692238360) (lf 4630585349) (lf 4630585349)) (node (lf 136902151184537) (lf 5771804724) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709890961617) (lf 1130485978969063432) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522881) (lf 8781587019075087368230) (lf 3522881) (lf 3522881))) (node (node (lf 10134659219) (lf 125358017052700) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 119852807815222) (lf 14161584323) (lf 14161584323)) (node (lf 8523735143) (lf 1130534359494672422) (lf 8523735143) (lf 8523735143)) (node (lf 3416479) (lf 8781623070961850581072) (lf 3416479) (lf 3416479))) (node (node (lf 102814874558611) (lf 12482838586) (lf 102814874558611) (lf 102814874558611)) (node (lf 121509793849541) (lf 9371954898024021098554) (lf 121509793849541) (lf 121509793849541)) (node (lf 141303956185305) (lf 1044936277747367944) (lf 141303956185305) (lf 141303956185305)) (lf 123151745204235)) (node (node (lf 88859811120685952352403462) (lf 136354475212896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53332287332425) (lf 119860458373206) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 8560199054298754662412) (lf 3293453) (lf 3293453)) (lf 13691453464))) (node (node (node (lf 73735) (lf 10469670940) (lf 73735) (lf 73735)) (node (lf 9224227824150620029098) (lf 136347495497780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504007331) (lf 1103509461182251016) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 972881985465417790) (lf 3195211) (lf 3195211))) (node (node (lf 83418980732527781374738436) (lf 1035953269090598940) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1026932878448541828) (lf 126450682986550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 663601) (lf 1130534360165761072) (lf 663601) (lf 663601)) (lf 85765531074571)) (node (node (lf 14832345243) (lf 123158187999296) (lf 14832345243) (lf 14832345243)) (node (lf 1827019) (lf 981890277923536960) (lf 1827019) (lf 1827019)) (node (lf 2105533) (lf 5534689831825006821388) (lf 2105533) (lf 2105533)) (lf 981890277923356683)) (node (node (lf 128654404575394) (lf 15302230068) (lf 128654404575394) (lf 128654404575394)) (node (lf 1794139) (lf 123151745466452) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 1044936278552674324) (lf 3326231) (lf 3326231)) (lf 981868287690702872))) (node (node (node (lf 1245321) (lf 1035922482765021212) (lf 1245321) (lf 1245321)) (node (lf 69823350956087) (lf 126450683002932) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407277777123) (lf 1130507970007253012) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277145) (lf 999913478834339920) (lf 3277145) (lf 3277145))) (node (node (lf 10201784466) (lf 15436447846) (lf 10201784466) (lf 10201784466)) (node (lf 57730333745223) (lf 126459138850870) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056419) (lf 1130534361507938372) (lf 2056419) (lf 2056419)) (lf 704523)) (node (node (lf 15101075613) (lf 1671254) (lf 15101075613) (lf 15101075613)) (node (lf 6107586627) (lf 9372062987713613070400) (lf 6107586627) (lf 6107586627)) (node (lf 9445881521099734106302) (lf 5682272791614206427148) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 119852807913483)) (node (node (lf 3288719399) (lf 125357211877440) (lf 3288719399) (lf 3288719399)) (node (lf 9224362949183415074970) (lf 139653278580820) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 1044936278686892054) (lf 3162407) (lf 3162407)) (lf 8043618169236979400728)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857841176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959873587) (lf 139649520484436) (lf 3959873587) (lf 3959873587)) (node (lf 139653010940122) (lf 1117018066544164954) (lf 139653010940122) (lf 139653010940122)) (node (lf 3359035) (lf 891813892429758502) (lf 3359035) (lf 3359035))) (node (node (lf 385031) (lf 1144000075715231772) (lf 385031) (lf 385031)) (node (lf 12953559225) (lf 1144016568389681206) (lf 12953559225) (lf 12953559225)) (node (lf 136355080093924) (lf 1130514568150859812) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359091) (lf 7674737355146901635140) (lf 3359091) (lf 3359091))) (node (node (lf 12416393353) (lf 589878) (lf 12416393353) (lf 12416393353)) (node (lf 14698520779) (lf 128656552181818) (lf 14698520779) (lf 14698520779)) (node (lf 16712130791) (lf 7969669054559328321544) (lf 16712130791) (lf 16712130791)) (lf 4832264203)) (node (node (lf 8338730055520019054755) (lf 1917014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103367511405016791359471638) (lf 128658296324168) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3482023) (lf 909828289194442764) (lf 3482023) (lf 3482023)) (lf 702645108377616408))) (node (node (node (lf 2483200005) (lf 9371954879332323426328) (lf 2483200005) (lf 2483200005)) (node (lf 136352328261784) (lf 136347495350324) (lf 136352328261784) (lf 136352328261784)) (node (lf 17248821465) (lf 1130496974085505032) (lf 17248821465) (lf 17248821465)) (node (lf 3227973) (lf 936849889374634032) (lf 3227973) (lf 3227973))) (node (node (lf 10403111059) (lf 125354795237404) (lf 10403111059) (lf 10403111059)) (node (lf 15235375299) (lf 13690896438) (lf 15235375299) (lf 15235375299)) (node (lf 16040943847) (lf 1130512369530224682) (lf 16040943847) (lf 16040943847)) (lf 3441023)) (node (node (lf 102265051635858) (lf 119859250413626) (lf 102265051635858) (lf 102265051635858)) (node (lf 121510062301325) (lf 9372062984415078187066) (lf 121510062301325) (lf 121510062301325)) (node (lf 9445854497302812360888) (lf 7674701293364533772296) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 102259413696523)) (node (node (lf 1884327) (lf 16644866168) (lf 1884327) (lf 1884327)) (node (lf 48933972287513) (lf 125358956970074) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244303) (lf 828744804740546580) (lf 3244303) (lf 3244303)) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 15302098972) (lf 1122313) (lf 1122313)) (node (lf 9224227823600260169882) (lf 15302492212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 125909316706469) (lf 1130496974353940492) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 891820490707484740) (lf 3244369) (lf 3244369))) (node (node (lf 702645114753925252) (lf 9371981903129110954012) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 56630687899719) (lf 119852807929910) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 134704671424600) (lf 974931) (lf 974931)) (lf 112160655245323)) (node (node (lf 14832345237) (lf 139650862661696) (lf 14832345237) (lf 14832345237)) (node (lf 1958111) (lf 8265123235300205346880) (lf 1958111) (lf 1958111)) (node (lf 2089087) (lf 6272559594774731063308) (lf 2089087) (lf 2089087)) (lf 128655745875979)) (node (node (lf 97318390292645) (lf 11543412790) (lf 97318390292645) (lf 97318390292645)) (node (lf 1558297154224209946) (lf 136347495612500) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 7969885233938512265236) (lf 3195163) (lf 3195163)) (lf 837753097467379736))) (node (node (node (lf 614411) (lf 112160655441948) (lf 614411) (lf 614411)) (node (lf 96114251527134608856825886) (lf 1035947767908483124) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407277777063) (lf 134702523662358) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 1044953873154637912) (lf 3490139) (lf 3490139))) (node (node (lf 13745439023113) (lf 442420) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729796874309) (lf 128658296324150) (lf 57729796874309) (lf 57729796874309)) (node (lf 1728691) (lf 1130525565549002822) (lf 1728691) (lf 1728691)) (lf 1916939)) (node (node (lf 15033958556) (lf 15436709990) (lf 15033958556) (lf 15033958556)) (node (lf 119860928987282) (lf 5772050504) (lf 119860928987282) (lf 119860928987282)) (node (lf 17249067257) (lf 6272586616372495335436) (lf 17249067257) (lf 17249067257)) (lf 119852807929867)) (node (node (lf 4228243499) (lf 123156845822024) (lf 4228243499) (lf 4228243499)) (node (lf 14832853149) (lf 139653681234004) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 7969876227838769135638) (lf 3309863) (lf 3309863)) (lf 9371810764144247308312)))) (node (node (node (node (lf 1335443) (lf 1116976278525345816) (lf 1335443) (lf 1335443)) (node (lf 169328347856932) (lf 15704883286) (lf 169328347856932) (lf 169328347856932)) (node (lf 193520556818520) (lf 1053968771675111520) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522875) (lf 999900283486847014) (lf 3522875) (lf 3522875))) (node (node (lf 5435957261) (lf 1026922980091314204) (lf 5435957261) (lf 5435957261)) (node (lf 17248559281) (lf 105558888153142) (lf 17248559281) (lf 17248559281)) (node (lf 16644907236) (lf 1130500274633703462) (lf 16644907236) (lf 16644907236)) (node (lf 3375481) (lf 8560226106682844512324) (lf 3375481) (lf 3375481))) (node (node (lf 7969822186296669536392) (lf 14630469686) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 129207314784459) (lf 981886979388653626) (lf 129207314784459) (lf 129207314784459)) (node (lf 1693419988264484952) (lf 7969786148149640167432) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 119852807651339)) (node (node (lf 125905692565637) (lf 15302606938) (lf 125905692565637) (lf 125905692565637)) (node (lf 66526426882133) (lf 13690912852) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 7305766414088694906892) (lf 3178761) (lf 3178761)) (lf 8486204919017992585240))) (node (node (node (lf 11074084997) (lf 1144039659879251992) (lf 11074084997) (lf 11074084997)) (node (lf 1414164371814629418) (lf 1035930175722176564) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913024067) (lf 1103489669972656136) (lf 6913024067) (lf 6913024067)) (node (lf 3227975) (lf 8560145030894435418160) (lf 3227975) (lf 3227975))) (node (node (lf 7748434236364146507923) (lf 981870486714236956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953868501719538221060) (lf 15302492214) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 909417) (lf 1130525563669954602) (lf 909417) (lf 909417)) (lf 94568200732683)) (node (node (lf 119859250946194) (lf 15704997946) (lf 119859250946194) (lf 119859250946194)) (node (lf 990906280989769868) (lf 981890277923422272) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2089211) (lf 7969876220142187741192) (lf 2089211) (lf 2089211)) (lf 981886979388424203)) (node (node (lf 1342097980609806346) (lf 139653412798566) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 66526963769369) (lf 128657894506592) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178773) (lf 7969741118750436147220) (lf 3178773) (lf 3178773)) (lf 136349643374616))) (node (node (node (lf 79791760533807327459983364) (lf 139648446742556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953559213) (lf 119852807913524) (lf 12953559213) (lf 12953559213)) (node (lf 1099004218327990436) (lf 1130514566540247052) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424597) (lf 1071964475802632260) (lf 3424597) (lf 3424597))) (node (node (lf 85772108734596) (lf 12886310976) (lf 85772108734596) (lf 85772108734596)) (node (lf 15436669122) (lf 139646433148982) (lf 15436669122) (lf 15436669122)) (node (lf 2023669) (lf 1130512370872401982) (lf 2023669) (lf 2023669)) (lf 1008892084880637963)) (node (node (lf 2080595991) (lf 14630469704) (lf 2080595991) (lf 2080595991)) (node (lf 53331750363153) (lf 1026943873228472384) (lf 53331750363153) (lf 53331750363153)) (node (lf 1720444884563509310) (lf 7231790286609372577804) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 13690912779)) (node (node (lf 97318390243469) (lf 15704883254) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610379350171) (lf 128657490919508) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375389) (lf 8191327227616722354196) (lf 3375389) (lf 3375389)) (lf 83568655515672))) (node (node (node (lf 1206973497100812292) (lf 1035913683047710748) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 139650863194298) (lf 139653278580788) (lf 139650863194298) (lf 139650863194298)) (node (lf 9076870068535266394310) (lf 1130514567211335702) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342687) (lf 7305793463174249873470) (lf 3342687) (lf 3342687))) (node (node (lf 1261056275853262868) (lf 1671220) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 57729259970569) (lf 864793388674187322) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543)) (lf 102266124582923)) (node (node (lf 2885984291) (lf 704596) (lf 2885984291) (lf 2885984291)) (node (lf 1531270608053633044) (lf 126450682986568) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018049) (lf 8191048000041778364428) (lf 17249018049) (lf 17249018049)) (lf 1008926169741606923)) (node (node (lf 7449600047) (lf 13691617364) (lf 7449600047) (lf 7449600047)) (node (lf 1008927827197264028) (lf 1117012562409111638) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3309867) (lf 855785094605422618) (lf 3309867) (lf 3309867)) (lf 981868287690866712))))) (node (node (node (node (node (lf 548869) (lf 981896879154085912) (lf 548869) (lf 548869)) (node (lf 1450156) (lf 136353133461624) (lf 1450156) (lf 1450156)) (node (lf 69825498701911) (lf 126459138850902) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473717) (lf 855785095276511268) (lf 3473717) (lf 3473717))) (node (node (lf 112711552966797) (lf 85767544553500) (lf 112711552966797) (lf 112711552966797)) (node (lf 21475369022) (lf 102260219002934) (lf 21475369022) (lf 21475369022)) (node (lf 9076870067985174806694) (lf 1130507970409906202) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 8191246185913173721150) (lf 3490145) (lf 3490145))) (node (node (lf 12416393367) (lf 1867828) (lf 12416393367) (lf 12416393367)) (node (lf 99135754527527676485877828) (lf 1053947878403735610) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523800679) (lf 1103509466550960216) (lf 8523800679) (lf 8523800679)) (lf 119858310889483)) (node (node (lf 12013838499) (lf 1917012) (lf 12013838499) (lf 12013838499)) (node (lf 65426915254343) (lf 15301525576) (lf 65426915254343) (lf 65426915254343)) (node (lf 3195139) (lf 8191102043237306908684) (lf 3195139) (lf 3195139)) (lf 128657893621771))) (node (node (node (lf 872488965) (lf 1035911484024733720) (lf 872488965) (lf 872488965)) (node (lf 11437512784544503578662) (lf 102258474139700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321433) (lf 1144050660498456696) (lf 15101321433) (lf 15101321433)) (node (lf 3408193) (lf 8781505954281794551846) (lf 3408193) (lf 3408193))) (node (node (lf 1543675923) (lf 1144000075715379228) (lf 1543675923) (lf 1543675923)) (node (lf 5033746499) (lf 1116998268757737526) (lf 5033746499) (lf 5033746499)) (node (lf 1126030764498567338) (lf 1130514568285077542) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3539321) (lf 8560262136579375169606) (lf 3539321) (lf 3539321))) (node (node (lf 85231410240267290920763402) (lf 16643981366) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1053962173263995074) (lf 1026940574290886714) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 141303956299961) (lf 936849886690279432) (lf 141303956299961) (lf 141303956299961)) (lf 5637586955)) (node (node (lf 10846928735012479320070) (lf 15302656096) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 66526426882121) (lf 15705145428) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 8781541968785162420236) (lf 3178765) (lf 3178765)) (lf 102264782405656))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (node (lf 105016045559979) (lf 13690798132) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789603) (lf 1130517864806744072) (lf 15369789603) (lf 15369789603)) (node (lf 3424585) (lf 882809992917844030) (lf 3424585) (lf 3424585))) (node (node (lf 46732801155093) (lf 8486484144393913319452) (lf 46732801155093) (lf 46732801155093)) (node (lf 125907840311429) (lf 5772050486) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449747505) (lf 1130514568956166192) (lf 7449747505) (lf 7449747505)) (lf 10469212171)) (node (node (lf 1279038238836817932) (lf 12885590080) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1827025) (lf 125357211156544) (lf 1827025) (lf 1827025)) (node (lf 2056413) (lf 7969930263337716285448) (lf 2056413) (lf 2056413)) (lf 112163071459339)) (node (node (lf 129205167038635) (lf 11543412788) (lf 129205167038635) (lf 129205167038635)) (node (lf 15034163352) (lf 139653279219838) (lf 15034163352) (lf 15034163352)) (node (lf 3227927) (lf 936849887495585812) (lf 3227927) (lf 3227927)) (lf 128654404419608))) (node (node (node (lf 10201669764) (lf 94568469659676) (lf 10201669764) (lf 10201669764)) (node (lf 35738356244535) (lf 139646433132596) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273252903) (lf 1130494775867523092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424599) (lf 1071965575314260038) (lf 3424599) (lf 3424599))) (node (node (lf 84023517546408279781031942) (lf 14631141466) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 48933703852103) (lf 125359358738486) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023651) (lf 1103490773510832196) (lf 2023651) (lf 2023651)) (lf 425995)) (node (node (lf 6375858207) (lf 16643981384) (lf 6375858207) (lf 6375858207)) (node (lf 5839167571) (lf 1144039662563606592) (lf 5839167571) (lf 5839167571)) (node (lf 140204310388927) (lf 8191020978444014092300) (lf 140204310388927) (lf 140204310388927)) (lf 15705145355)) (node (node (lf 846771849111306380) (lf 128655344107578) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9224371956933029675210) (lf 1117015860944044116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178789) (lf 936849887629803542) (lf 3178789) (lf 3178789)) (lf 1116976278525100056)))) (node (node (node (node (lf 286739) (lf 128656551903256) (lf 286739) (lf 286739)) (node (lf 3691421747) (lf 15302230100) (lf 3691421747) (lf 3691421747)) (node (lf 140202833862875) (lf 1053965472737525850) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408183) (lf 828759099599880230) (lf 3408183) (lf 3408183))) (node (node (lf 139271) (lf 125354794991644) (lf 139271) (lf 139271)) (node (lf 12953575609) (lf 125356808290358) (lf 12953575609) (lf 12953575609)) (node (lf 8121032777) (lf 1130534358689366042) (lf 8121032777) (lf 8121032777)) (node (lf 3309935) (lf 8191327250706466537534) (lf 3309935) (lf 3309935))) (node (node (lf 14563877013) (lf 17046683700) (lf 14563877013) (lf 14563877013)) (node (lf 181424452288522) (lf 112162668970042) (lf 181424452288522) (lf 181424452288522)) (node (lf 7986798647) (lf 7010429355525432049672) (lf 7986798647) (lf 7986798647)) (lf 3624304651)) (node (node (lf 15235080355) (lf 15033172054) (lf 15235080355) (lf 15235080355)) (node (lf 52232641372183) (lf 128657893621832) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 8191120057635816423436) (lf 3293443) (lf 3293443)) (lf 139653278580747))) (node (node (node (lf 1409392645) (lf 8265123213309972791320) (lf 1409392645) (lf 1409392645)) (node (lf 12886417560) (lf 119852807667764) (lf 12886417560) (lf 12886417560)) (node (lf 15101305049) (lf 1130488177992351752) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 8560262118987189125158) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 1035940074951065628) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 126450682888246) (lf 15235326147) (lf 15235326147)) (node (lf 8523735087) (lf 1130500274902138922) (lf 8523735087) (lf 8523735087)) (node (lf 3359103) (lf 8781695128555888640080) (lf 3359103) (lf 3359103))) (node (node (lf 120407060603027) (lf 13691732026) (lf 120407060603027) (lf 120407060603027)) (node (lf 112713566560397) (lf 1144039662160953402) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956185273) (lf 1071957875511640072) (lf 141303956185273) (lf 141303956185273)) (lf 15301263371)) (node (node (lf 1368226) (lf 139653010145376) (lf 1368226) (lf 1368226)) (node (lf 66526963769429) (lf 123158993305686) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 8781559983183671934988) (lf 3326221) (lf 3326221)) (lf 10201235480))) (node (node (node (lf 188423) (lf 10469687324) (lf 188423) (lf 188423)) (node (lf 9224227824150620029082) (lf 139646433034292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772442819) (lf 1130531058946473992) (lf 15772442819) (lf 15772442819)) (node (lf 3244363) (lf 999903583229689918) (lf 3244363) (lf 3244363))) (node (node (lf 83418980840614172431630340) (lf 128658162548764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 125357547602052) (lf 15704162358) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047094321) (lf 138001461477438) (lf 7047094321) (lf 7047094321)) (lf 837755296490422283)) (node (node (lf 103914386186381) (lf 15302393920) (lf 103914386186381) (lf 103914386186381)) (node (lf 1958091) (lf 125357211172928) (lf 1958091) (lf 1958091)) (node (lf 2007261) (lf 5682263784414951669772) (lf 2007261) (lf 2007261)) (lf 1008911876090232843)) (node (node (lf 128655344107691) (lf 102266124582966) (lf 128655344107691) (lf 128655344107691)) (node (lf 52232909840411) (lf 15301525588) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 1071957876316946452) (lf 3408153) (lf 3408153)) (lf 125354526539800))) (node (node (node (lf 106507) (lf 128654404452380) (lf 106507) (lf 106507)) (node (lf 34638576148527) (lf 136347495612468) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608643271) (lf 1130522263658627092) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 1044949475108126800) (lf 3359067) (lf 3359067))) (node (node (lf 1245335) (lf 1917100) (lf 1245335) (lf 1245335)) (node (lf 48933166964745) (lf 15705342006) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056403) (lf 1130514570432561222) (lf 2056403) (lf 2056403)) (lf 14630469643)) (node (node (lf 15101075609) (lf 14631403610) (lf 15101075609) (lf 15101075609)) (node (lf 6107586579) (lf 13690896456) (lf 6107586579) (lf 6107586579)) (node (lf 9445881521099733975230) (lf 7010438364923710062604) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 15301509131)) (node (node (lf 4228259887) (lf 13691617352) (lf 4228259887) (lf 4228259887)) (node (lf 9224371956382669815962) (lf 128658296324180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211559) (lf 7305766419586253045782) (lf 3211559) (lf 3211559)) (lf 1026922979822878744)))) (node (node (node (node (lf 1204357) (lf 125354526801944) (lf 1204357) (lf 1204357)) (node (lf 12550824099) (lf 119858310889558) (lf 12550824099) (lf 12550824099)) (node (lf 1843297) (lf 1053968771272458330) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 909828290939273254) (lf 3391803) (lf 3391803))) (node (node (lf 9961448981879765155846) (lf 7084387479601361141788) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12953559217) (lf 105557948629046) (lf 12953559217) (lf 12953559217)) (node (lf 15638249700) (lf 1130525563267301412) (lf 15638249700) (lf 15638249700)) (node (lf 3391859) (lf 7969885260326791331908) (lf 3391859) (lf 3391859))) (node (node (lf 14563877001) (lf 1671222) (lf 14563877001) (lf 14563877001)) (node (lf 15772262603) (lf 981886979388637242) (lf 15772262603) (lf 15772262603)) (node (lf 17114783975) (lf 828753600028393480) (lf 17114783975) (lf 17114783975)) (lf 13690634251)) (node (node (lf 1351717) (lf 16643981398) (lf 1351717) (lf 1351717)) (node (lf 1777753) (lf 1144040757645852744) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 936849886958714892) (lf 3514795) (lf 3514795)) (lf 702645109585575960))) (node (node (node (lf 4630683653) (lf 1035953268822163480) (lf 4630683653) (lf 4630683653)) (node (lf 136352328261784) (lf 139646432886836) (lf 136352328261784) (lf 136352328261784)) (node (lf 17248821457) (lf 1130500272620437512) (lf 17248821457) (lf 17248821457)) (node (lf 3342661) (lf 972878686393663536) (lf 3342661) (lf 3342661))) (node (node (lf 14161207443) (lf 1035913683047972892) (lf 14161207443) (lf 14161207443)) (node (lf 8338874188302428700867) (lf 13690912822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114718443) (lf 1130514568553513002) (lf 17114718443) (lf 17114718443)) (lf 3506559)) (node (node (lf 119857237680274) (lf 123157785346106) (lf 119857237680274) (lf 119857237680274)) (node (lf 121509793800333) (lf 112163071524928) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445854497302812229816) (lf 7969849198544423469064) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 112162668757003)) (node (node (lf 15436406946) (lf 17047519358) (lf 15436406946) (lf 15436406946)) (node (lf 66526426865689) (lf 1035947774753685594) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260687) (lf 7969669061156398088212) (lf 3260687) (lf 3260687)) (lf 15302066200))) (node (node (node (lf 40133852209157) (lf 126454307012636) (lf 40133852209157) (lf 40133852209157)) (node (lf 12953559227) (lf 126457528238132) (lf 12953559227) (lf 12953559227)) (node (lf 128108474179749) (lf 1130507969470382092) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 936856486981271620) (lf 3342673) (lf 3342673))) (node (node (lf 85772108734610) (lf 1144042958682570780) (lf 85772108734610) (lf 85772108734610)) (node (lf 12027664485213765386246) (lf 123151745466422) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 974899) (lf 138003608961118) (lf 974899) (lf 974899)) (lf 85767544340491)) (node (node (lf 12684861581) (lf 1671240) (lf 12684861581) (lf 12684861581)) (node (lf 1071978771065159878) (lf 1026940574693539904) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826438225983) (lf 6493920523659648335884) (lf 69826438225983) (lf 69826438225983)) (lf 119852807815179)) (node (node (lf 97318390292621) (lf 11543429174) (lf 97318390292621) (lf 97318390292621)) (node (lf 1558295504352788506) (lf 139646433149012) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 8191246162823429537812) (lf 3244315) (lf 3244315)) (lf 864774695634255896))) (node (node (node (lf 1155085) (lf 85767544537116) (lf 1155085) (lf 1155085)) (node (lf 140200686117051) (lf 1117012562409111604) (lf 140200686117051) (lf 140200686117051)) (node (lf 135805324288199) (lf 138001058545686) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539291) (lf 1071975470918910040) (lf 3539291) (lf 3539291))) (node (node (lf 48929945346069) (lf 12482723892) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535120437257) (lf 139653681233974) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224480056518695862450) (lf 1103509465343000646) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 16643981323)) (node (node (lf 15033958552) (lf 1917132) (lf 15033958552) (lf 15033958552)) (node (lf 48933972254741) (lf 119852807913544) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249067233) (lf 7010456379322219577356) (lf 17249067233) (lf 17249067233)) (lf 123151745466379)) (node (node (lf 7449468971) (lf 126455380754504) (lf 7449468971) (lf 7449468971)) (node (lf 15101305037) (lf 1008926169741606998) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 7969885235038023893014) (lf 3195179) (lf 3195179)) (lf 112160387170328)))) (node (node (node (node (lf 1597587) (lf 1143997876692221976) (lf 1597587) (lf 1597587)) (node (lf 169328347856916) (lf 139649520484438) (lf 169328347856916) (lf 169328347856916)) (node (lf 193520556818512) (lf 9371981940512506298464) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211583) (lf 1044936279760633894) (lf 3211583) (lf 3211583))) (node (node (lf 3288473609) (lf 9371783744745506291740) (lf 3288473609) (lf 3288473609)) (node (lf 9445602264933595545776) (lf 981890277923356726) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407411962027) (lf 134702523793446) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408249) (lf 8560262135479863541828) (lf 3408249) (lf 3408249))) (node (node (lf 1269787) (lf 15033172022) (lf 1269787) (lf 1269787)) (node (lf 14698504387) (lf 125356808519738) (lf 14698504387) (lf 14698504387)) (node (lf 206716307161192) (lf 8560081958509419560968) (lf 206716307161192) (lf 206716307161192)) (lf 15301246987)) (node (node (lf 94569074278532) (lf 126458467762266) (lf 94569074278532) (lf 94569074278532)) (node (lf 48934106603545) (lf 119860458373204) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211529) (lf 7453340366678639755276) (lf 3211529) (lf 3211529)) (lf 1053928084912439320))) (node (node (node (lf 13221568645) (lf 11544002588) (lf 13221568645) (lf 13221568645)) (node (lf 1414164371814629402) (lf 105557948629044) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024035) (lf 1130511267736879112) (lf 6913024035) (lf 6913024035)) (node (lf 3260743) (lf 7969930285327948841008) (lf 3260743) (lf 3260743))) (node (node (lf 1220629) (lf 125354795253788) (lf 1220629) (lf 1220629)) (node (lf 1459205866317692932) (lf 126457528238134) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 909393) (lf 1130534359763107882) (lf 909393) (lf 909393)) (lf 837753097467133963)) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (node (lf 990904631520952460) (lf 1144019866924679232) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056427) (lf 8560172030501967134728) (lf 2056427) (lf 2056427)) (lf 125356808290315)) (node (node (lf 1342104577880973322) (lf 16644915320) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 66526426767385) (lf 1117015866581385312) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195157) (lf 8191120062033862934548) (lf 3195157) (lf 3195157)) (lf 139648178307096))) (node (node (node (lf 9740205138888510980100) (lf 94568469413916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953559197) (lf 15301509172) (lf 12953559197) (lf 12953559197)) (node (lf 1099005867796758692) (lf 1130517865075179532) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490133) (lf 936857586492899398) (lf 3490133) (lf 3490133))) (node (node (lf 1237015) (lf 1409096) (lf 1237015) (lf 1237015)) (node (lf 44535120453701) (lf 1008926169741606966) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 1130514569895690302) (lf 2007267) (lf 2007267)) (lf 125354794778635)) (node (node (lf 4228112411) (lf 15033172040) (lf 4228112411) (lf 4228112411)) (node (lf 1513262256791027728) (lf 1053965470992695360) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 141304358953199) (lf 7305577262904345001996) (lf 141304358953199) (lf 141304358953199)) (lf 119860458373131)) (node (node (lf 103915460010125) (lf 112162669690938) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510733373595) (lf 1117012562409111636) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391773) (lf 8560262109091584475156) (lf 3391773) (lf 3391773)) (lf 1008889885857595416))) (node (node (node (lf 1206980094371930122) (lf 128653329858588) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 17047224511) (lf 1144040757645852724) (lf 17047224511) (lf 17047224511)) (node (lf 9076870068535266394278) (lf 1130525562327777302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 7674728344649111994430) (lf 3375457) (lf 3375457))) (node (node (lf 1261056275853246472) (lf 688180) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 57730333810761) (lf 864793388808405050) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523817079) (lf 1130534361910591562) (lf 8523817079) (lf 8523817079)) (lf 105564659515403)) (node (node (lf 2886000675) (lf 14630469716) (lf 2886000675) (lf 2886000675)) (node (lf 1531272257522401300) (lf 15704162376) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17248821441) (lf 8781343810401557757964) (lf 17248821441) (lf 17248821441)) (lf 125358956036107)) (node (node (lf 1450033) (lf 13691617366) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 125359358738518) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 936849887898239002) (lf 3178801) (lf 3178801)) (lf 1008889885857742872))))) (node (node (node (node (node (lf 155659) (lf 1008918476918358040) (lf 155659) (lf 155659)) (node (lf 1573041) (lf 11543429204) (lf 1573041) (lf 1573041)) (node (lf 69825364451415) (lf 15705342038) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506485) (lf 936849888569327652) (lf 3506485) (lf 3506485))) (node (node (lf 94568470126724) (lf 85767678771228) (lf 94568470126724) (lf 94568470126724)) (node (lf 21475369008) (lf 102260353220662) (lf 21475369008) (lf 21475369008)) (node (lf 1908841) (lf 1130512368456482842) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 8560181067388035842110) (lf 3514795) (lf 3514795))) (node (node (lf 14563877015) (lf 15435874356) (lf 14563877015) (lf 14563877015)) (node (lf 99135754527523827993837576) (lf 9150449853951027707962) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8523800663) (lf 1130534363252768862) (lf 8523800663) (lf 8523800663)) (lf 123156845821963)) (node (node (lf 15235063971) (lf 16643981396) (lf 15235063971) (lf 15235063971)) (node (lf 48934106488855) (lf 15704178760) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 7010528436916257636364) (lf 3227907) (lf 3227907)) (lf 1117015860944044043))) (node (node (node (lf 1409359877) (lf 128653061701656) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503578646) (lf 13690650676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321425) (lf 1130480481410842632) (lf 15101321425) (lf 15101321425)) (node (lf 3440961) (lf 7674737338654227218470) (lf 3440961) (lf 3440961))) (node (node (lf 1812111379) (lf 112160655720476) (lf 1812111379) (lf 1812111379)) (node (lf 13356277955) (lf 13690798134) (lf 13356277955) (lf 13356277955)) (node (lf 1126029114627145898) (lf 1130517866820010022) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3187075) (lf 8781695123058330501190) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 17046683702) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 114912724082885) (lf 1053962172055109690) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905775456473) (lf 972878683709308936) (lf 136905775456473) (lf 136905775456473)) (lf 5771804683)) (node (node (lf 10847144907794593103878) (lf 126458870415456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48934106505241) (lf 136353133035604) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 7969903243938975268876) (lf 3195149) (lf 3195149)) (lf 105563317338136))) (node (node (node (lf 13221666949) (lf 10469572636) (lf 13221666949) (lf 13221666949)) (node (lf 105016045559963) (lf 119852807815220) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772475619) (lf 1130522262853320712) (lf 15772475619) (lf 15772475619)) (node (lf 3457353) (lf 891817192172601406) (lf 3457353) (lf 3457353))) (node (node (lf 46732801187861) (lf 1053962170041843740) (lf 46732801187861) (lf 46732801187861)) (node (lf 125358017388738) (lf 119852807913526) (lf 125358017388738) (lf 125358017388738)) (node (lf 860241) (lf 1130517867491098672) (lf 860241) (lf 860241)) (lf 94568469200907)) (node (node (lf 10537361557) (lf 12885606464) (lf 10537361557) (lf 10537361557)) (node (lf 1958097) (lf 128655746039872) (lf 1958097) (lf 1958097)) (node (lf 2056381) (lf 8560226073697495678984) (lf 2056381) (lf 2056381)) (lf 105558753935371)) (node (node (lf 129205167022243) (lf 11543429172) (lf 129205167022243) (lf 129205167022243)) (node (lf 136354476007576) (lf 136355146989688) (lf 136354476007576) (lf 136354476007576)) (node (lf 3277079) (lf 972878684514615316) (lf 3277079) (lf 3277079)) (lf 83566508015640))) (node (node (node (lf 1122436) (lf 981879287236476956) (lf 1122436) (lf 1122436)) (node (lf 35738356244527) (lf 119852807929908) (lf 35738356244527) (lf 35738356244527)) (node (lf 56631493189671) (lf 1130496974890811412) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490135) (lf 1044946176573243466) (lf 3490135) (lf 3490135))) (node (node (lf 10201784466) (lf 15033794656) (lf 10201784466) (lf 10201784466)) (node (lf 57729796874311) (lf 1117015860944044086) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023635) (lf 1103500669115629636) (lf 2023635) (lf 2023635)) (lf 12885426187)) (node (node (lf 12953297049) (lf 17046683720) (lf 12953297049) (lf 12953297049)) (node (lf 6107603027) (lf 1053968769527627840) (lf 6107603027) (lf 6107603027)) (node (lf 140204310257855) (lf 8559955859918876213260) (lf 140204310257855) (lf 140204310257855)) (lf 139651667968011)) (node (node (lf 846773498580074636) (lf 1144016571477246010) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9224371956933029675162) (lf 126459138850900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195173) (lf 972878684648833046) (lf 3195173) (lf 3195173)) (lf 1143997876691976216)))) (node (node (node (node (lf 548883) (lf 83568655761432) (lf 548883) (lf 548883)) (node (lf 3959857203) (lf 126455380754516) (lf 3959857203) (lf 3959857203)) (node (lf 17114603743) (lf 1035953273251348570) (lf 17114603743) (lf 17114603743)) (node (lf 3424567) (lf 855785095410728998) (lf 3424567) (lf 3424567))) (node (node (lf 253969) (lf 1035913683047727132) (lf 253969) (lf 253969)) (node (lf 12953575601) (lf 128655343173686) (lf 12953575601) (lf 12953575601)) (node (lf 136904835916005) (lf 1130494776941264932) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457393) (lf 8781623061066245931070) (lf 3457393) (lf 3457393))) (node (node (lf 119307280490633) (lf 12482723894) (lf 119307280490633) (lf 119307280490633)) (node (lf 181425458995210) (lf 981896881435787322) (lf 181425458995210) (lf 181425458995210)) (node (lf 7986667575) (lf 7969660047360073564168) (lf 7986667575) (lf 7986667575)) (lf 102258474123275)) (node (node (lf 12013887651) (lf 1867862) (lf 12013887651) (lf 12013887651)) (node (lf 103367511432038939215151174) (lf 1117015860944044104) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 8781415867995595816972) (lf 3318163) (lf 3318163)) (lf 139653681233931))) (node (node (node (lf 2483134469) (lf 1026940572009185304) (lf 2483134469) (lf 2483134469)) (node (lf 16644571321) (lf 15301263412) (lf 16644571321) (lf 16644571321)) (node (lf 15101305041) (lf 1130493675550572552) (lf 15101305041) (lf 15101305041)) (node (lf 3178821) (lf 1044936280029069354) (lf 3178821) (lf 3178821))) (node (node (lf 12013707411) (lf 85767679016988) (lf 12013707411) (lf 12013707411)) (node (lf 14161600707) (lf 15704064054) (lf 14161600707) (lf 14161600707)) (node (lf 1648386740300070958) (lf 138001058709546) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3383707) (lf 8560289168072744091736) (lf 3383707) (lf 3383707))) (node (node (lf 120409073885339) (lf 12482936890) (lf 120409073885339) (lf 120409073885339)) (node (lf 121510062301381) (lf 1053968769124974650) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835801273) (lf 7231979435594699227144) (lf 136904835801273) (lf 136904835801273)) (lf 15703916555)) (node (node (lf 15436406946) (lf 15436906598) (lf 15436406946) (lf 15436406946)) (node (lf 53332287332377) (lf 15302492246) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162383) (lf 8560262104693537964044) (lf 3162383) (lf 3162383)) (lf 10201251864))) (node (node (node (lf 319495) (lf 119857237147676) (lf 319495) (lf 319495)) (node (lf 9224227824150619963546) (lf 13690896436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15772442787) (lf 1130534357481406472) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 1044939579503476798) (lf 3342667) (lf 3342667))) (node (node (lf 86321931657363) (lf 1144039660147687452) (lf 86321931657363) (lf 86321931657363)) (node (lf 125358017388676) (lf 136347495596086) (lf 125358017388676) (lf 125358017388676)) (node (lf 1657385142991847472) (lf 138002266783818) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 864776894657298443)) (node (node (lf 10537312397) (lf 126456722931776) (lf 10537312397) (lf 10537312397)) (node (lf 1827015) (lf 128655746056256) (lf 1827015) (lf 1827015)) (node (lf 1810621) (lf 6051198665889813790732) (lf 1810621) (lf 1810621)) (lf 125357210992647)) (node (node (lf 1053944578930204834) (lf 11543314486) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1558297154224275530) (lf 126450683002964) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490073) (lf 7969849205141493235732) (lf 3490073) (lf 3490073)) (lf 1035911484024455192))) (node (node (node (lf 221195) (lf 85765531271196) (lf 221195) (lf 221195)) (node (lf 69823216705591) (lf 139646433148980) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726957799) (lf 1130488178931875862) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 1071971072872398928) (lf 3391835) (lf 3391835))) (node (node (lf 1237138) (lf 16644407416) (lf 1237138) (lf 1237138)) (node (lf 57729259986953) (lf 136354743648310) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859795) (lf 1103496271203270726) (lf 1859795) (lf 1859795)) (lf 15033171979)) (node (node (lf 12886179992) (lf 15034056800) (lf 12886179992) (lf 12886179992)) (node (lf 14698569923) (lf 126457528238152) (lf 14698569923) (lf 14698569923)) (node (lf 9445881521099197104318) (lf 7453160222693544607756) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 15704162315)) (node (node (lf 7449485359) (lf 11543412808) (lf 7449485359) (lf 7449485359)) (node (lf 15101305051) (lf 1144040757645852756) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 7969849206241004863510) (lf 3227943) (lf 3227943)) (lf 9371783742546483036184)))) (node (node (node (node (lf 1335429) (lf 1035911484024717336) (lf 1335429) (lf 1335429)) (node (lf 12550824083) (lf 15302230102) (lf 12550824083) (lf 12550824083)) (node (lf 53332690018385) (lf 9371981937213971415130) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 936849888703545382) (lf 3440955) (lf 3440955))) (node (node (lf 1140957193) (lf 918836589034422300) (lf 1140957193) (lf 1140957193)) (node (lf 12953526449) (lf 112163071459382) (lf 12953526449) (lf 12953526449)) (node (lf 136355080093924) (lf 1130534359360454692) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424627) (lf 8560181070686570725444) (lf 3424627) (lf 3424627))) (node (node (lf 14564139161) (lf 688182) (lf 14564139161) (lf 14564139161)) (node (lf 120410282221763) (lf 125356808503354) (lf 120410282221763) (lf 120410282221763)) (node (lf 139654621749478) (lf 828759097586614280) (lf 139654621749478) (lf 139654621749478)) (lf 5637570571)) (node (node (lf 160531180961796) (lf 17046683734) (lf 160531180961796) (lf 160531180961796)) (node (lf 53332287348821) (lf 136355146301512) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 972878683977744396) (lf 3547567) (lf 3547567)) (lf 8043483061248158040088))) (node (node (node (lf 9463472261) (lf 128658162515992) (lf 9463472261) (lf 9463472261)) (node (lf 1531963) (lf 102259413696564) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191888) (lf 138001058430984) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162439) (lf 999900284157935664) (lf 3162439) (lf 3162439))) (node (node (lf 12013756563) (lf 128653330120732) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 119860458373174) (lf 1613893) (lf 1613893)) (node (lf 17114718439) (lf 1130517867088445482) (lf 17114718439) (lf 17114718439)) (lf 3539327)) (node (node (lf 119859250954395) (lf 15302344762) (lf 119859250954395) (lf 119859250954395)) (node (lf 990906280989769924) (lf 105558754000960) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9187586568371679461560) (lf 7305793433487435923464) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 102260219002891)) (node (node (lf 1400875) (lf 15705358438) (lf 1400875) (lf 1400875)) (node (lf 66526963769417) (lf 1144034165810774106) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 8191029990041315360788) (lf 3293455) (lf 3293455)) (lf 126454038577176))) (node (node (node (lf 40133852274697) (lf 15704752156) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685107373) (lf 136353133035572) (lf 12685107373) (lf 12685107373)) (node (lf 1099005867797004484) (lf 1103490769752735756) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375445) (lf 972885284000301124) (lf 3375445) (lf 3375445))) (node (node (lf 83572884127876) (lf 1409076) (lf 83572884127876) (lf 83572884127876)) (node (lf 12027736542807803314182) (lf 15301525558) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 679987) (lf 134705745166440) (lf 679987) (lf 679987)) (lf 85767678558219)) (node (node (lf 14832345229) (lf 688200) (lf 14832345229) (lf 14832345229)) (node (lf 1712209) (lf 9150566950839874437184) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640414) (lf 828743704692031500) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 123151745351691)) (node (node (lf 103915460059301) (lf 119858310889526) (lf 103915460059301) (lf 103915460059301)) (node (lf 12765570287405265141786) (lf 125358956036180) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 8560181044298291658772) (lf 3277083) (lf 3277083)) (lf 83567715991576))) (node (node (node (lf 9887580933094851559428) (lf 981870486713958428) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12886466746) (lf 1117015860944044084) (lf 12886466746) (lf 12886466746)) (node (lf 135805324288167) (lf 1130507970141470742) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277151) (lf 1044957171689521246) (lf 3277151) (lf 3277151))) (node (node (lf 48929945346057) (lf 12885426228) (lf 48929945346057) (lf 48929945346057)) (node (lf 57730333745221) (lf 1144050653250650166) (lf 57730333745221) (lf 57730333745221)) (node (lf 2040053) (lf 1130534361642156102) (lf 2040053) (lf 2040053)) (lf 11543150603)) (node (node (lf 1335331) (lf 16644669560) (lf 1335331) (lf 1335331)) (node (lf 1531272257522516036) (lf 123151745450056) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17249067201) (lf 7305604284502109274124) (lf 17249067201) (lf 17249067201)) (lf 15704178699)) (node (node (lf 4228243495) (lf 15704883272) (lf 4228243495) (lf 4228243495)) (node (lf 15101304989) (lf 125358956036182) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 7969930271034297679894) (lf 3244331) (lf 3244331)) (lf 83568521445400)))) (node (node (node (node (lf 1597603) (lf 981868287690981400) (lf 1597603) (lf 1597603)) (node (lf 1387137825643986964) (lf 125358956707930) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 193520556769360) (lf 136355147186296) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277119) (lf 1071957877524906022) (lf 3277119) (lf 3277119))) (node (node (lf 5435957257) (lf 1026926278626246684) (lf 5435957257) (lf 5435957257)) (node (lf 4765294659) (lf 1008911876090232886) (lf 4765294659) (lf 4765294659)) (node (lf 129207851638955) (lf 138001058676774) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424633) (lf 7969930297422576746566) (lf 3424633) (lf 3424633))) (node (node (lf 50031738724379) (lf 1867830) (lf 50031738724379) (lf 50031738724379)) (node (lf 15772246211) (lf 128655343403066) (lf 15772246211) (lf 15772246211)) (node (lf 206716307161176) (lf 855785093397463048) (lf 206716307161176) (lf 206716307161176)) (lf 139646432870411)) (node (node (lf 125355869642914) (lf 15705260122) (lf 125355869642914) (lf 125355869642914)) (node (lf 53332287348809) (lf 123158993305684) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 8191210129628363997196) (lf 3227913) (lf 3227913)) (lf 11543969816))) (node (node (node (lf 10000375941) (lf 10469408796) (lf 10000375941) (lf 10000375941)) (node (lf 1414164371814563866) (lf 981890277923356724) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 1103490769484300296) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 8560226095687728234544) (lf 3293511) (lf 3293511))) (node (node (lf 46732801122323) (lf 1035913683047989276) (lf 46732801122323) (lf 46732801122323)) (node (lf 11953868501719538221060) (lf 15705145398) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 909361) (lf 138001058758704) (lf 909361) (lf 909361)) (lf 112160386777099)) (node (node (lf 15944730714125) (lf 139650460008506) (lf 15944730714125) (lf 15944730714125)) (node (lf 990906280989720716) (lf 125358017347648) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056411) (lf 7674737322161552801800) (lf 2056411) (lf 2056411)) (lf 128655343173639)) (node (node (lf 10994520702000933650442) (lf 17047568510) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 103971162662587912732344344) (lf 126459139686502) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227925) (lf 855785094202769428) (lf 3227925) (lf 3227925)) (lf 981879286968041496))) (node (node (node (lf 9740205143286557491204) (lf 864785696924631068) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12684992669) (lf 126450682986548) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 1130525561656688652) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 972886383511928902) (lf 3539285) (lf 3539285))) (node (node (lf 47832447000599) (lf 1671340) (lf 47832447000599) (lf 47832447000599)) (node (lf 48933166964805) (lf 125358956036150) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007251) (lf 1130517868430622782) (lf 2007251) (lf 2007251)) (lf 128653329661963)) (node (node (lf 6375596059) (lf 1867848) (lf 6375596059) (lf 6375596059)) (node (lf 15101206733) (lf 9371954901322555981888) (lf 15101206733) (lf 15101206733)) (node (lf 141304358887647) (lf 7453151215494289850380) (lf 141304358887647) (lf 141304358887647)) (lf 123158993305611)) (node (node (lf 846773498580123812) (lf 102266124795962) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122610245066907) (lf 1144034160575987796) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 828753600967917590) (lf 3440925) (lf 3440925)) (lf 125354526556184))) (node (node (node (lf 95118293049477) (lf 837755296490635292) (lf 95118293049477) (lf 95118293049477)) (node (lf 17047216314) (lf 864793387331960886) (lf 17047216314) (lf 17047216314)) (node (lf 8781695141208057757862) (lf 1130534358420930582) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408225) (lf 7969876249829001691198) (lf 3408225) (lf 3408225))) (node (node (lf 10268893333) (lf 704564) (lf 10268893333) (lf 10268893333)) (node (lf 48933703852041) (lf 8043645209526441345082) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147495) (lf 1130525566220091472) (lf 8121147495) (lf 8121147495)) (lf 13691617291)) (node (node (lf 3422871587) (lf 15033172052) (lf 3422871587) (lf 3422871587)) (node (lf 48934106587207) (lf 136347495596104) (lf 48934106587207) (lf 48934106587207)) (node (lf 1157564758855778496) (lf 6272640659568023879692) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 128657490919435)) (node (node (lf 4362477615) (lf 15302492332) (lf 4362477615) (lf 4362477615)) (node (lf 53332690034775) (lf 128657893621846) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 1044936278955327514) (lf 3375413) (lf 3375413)) (lf 125354526703640))))))
set_option maxRecDepth 524288 in
private def p25868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f9666d8ce106920f3466e4f9f9f3e0f3465d4fe3821a0f127f0c45f03653f7e29f853b0a822ca459083cd071a31ea2e4c1f30b913f760f98239002206fa7edc2ef0b13012c2c44fd98b5e02527ebc34119b93f567ea81f903f632827eaccab03ee338a7bec53f0a7632c465a8555079a305a7accf59034d1a56355869509b12d66134890e95ff14fc29d85411faa09941358b28953b14fc29d8541153a2d641378afe9ebf0a9c16445f3809617ca138c23904e1018602580608be700a402c45c983f632f22d0c45f035d000602580010cf217cc0d2800d00063d7a000c04b0b42172400041a99efa06a27eac53f0a761504571826915113f4e7e98c8c9f8f060c7e34fd3847232f2319c6990c65190631086409fa314f42a081d503993f3e05580d69f9b060c0ce4fcb8b6202527e4ccad047233027e3c53d0a82074c0e740778096025c03b805b1f8b167c2d44fc386d20ffc1e84fc184d20a0a7dfc5470a7a15047dec1d103c93e3e29e85410fa1298635886158d5618522fcc68b0bf117ee29782348b5717ec33c85aa916f076c7c7487d8d3e189a3e8c18903a11e763ce87d114c2030c43e479d8f3a030406288b68f3b2064063879c9f770d9c1da8f448b2b165432e4f0d9e1a106a7dcc4fd0a393ede358866f8d5619ba34fc6a10d3d3ed62db80949e8314f42a0893b0a7626fc7a0826f12453ece33386870d693d0629e8541127614fc4cf853b137e264c28384070ab61ac435586151e811966355865896d3083c10e4af5850214f42a08af51f663b5a57ac53b0a7a2bd4132826f16d12bd629d853d15ea09a45514613850616662cc86129f6709ac5474fb18a0e10142ad4faf841e086a7d6c21304de08f27a0c23d041e2422356c6af0d5a3d027d5c20f047a184c357869b0a393b467688c2c9f530a940094fa782260a340b74fa58a7a23b27d1c4c519f13e8601d80689f3f32d41a48cb29f3b05f423481aa9f371a642f7459f8d32167a7cccc4306923102653c4c5194d3e5e02680950b8a03927cac6af0c253e4e1a08f749de700e47794f91994a11a467645a78d52169a7c7c041010d3e16038804f02fa3e140dd8f8d8bda1aa42fa4f7d9efa17ba2f5c037010d163e2a0853d165d019608180648b07151c2a2803700720562002c5eb0be6160c2c7859b0c7e00127c5c5b30129162604a85af0b66160c2c4859b0c760016002805c9f131a6431d4f8783b20732651c04f00a2328a7c2c17d034d3e0e152838d05b103860548f7a8003016400080e09f0300ec0334cd1898a33427bdcf7b01293dfe29e89508b8b17147bec6990b653dee2da8eef01c13de62628c44800b001416b4f7780de01c46414f758142027462245c18d4e17027a8c059012a3d442cd4f7382b603827b8c1491ec53dbe35385ea9edb1aa42e94f6b8a8e150429e81e31ed3079c7b3c18303a133ae1a4832d065233dc6758d03053e0b747b3834b1a0d18de35386369ecf01440af80950b5e16cc2c185890ca218ec1ae83ff05a93d962a0853b051e09ea7b1c5410a7e04da7b0c5410a7609fa2f8c0ab01cd171e2e3868b0be13d7e07080590b821a9c2cd45bd8d5216f27aec5410a7a07327adc58f0be53d662f980950b1e16da7abc5410a7e17f20d1cf5719b1067e0cf801703453d5e2a0853b1eab0a3413c4f5382fa06922fec0b30275080610080950bfa3d4635385ae8d1f06040d645938b261a3a7a7c4fd0ab23d36760851a9e970a9c16d4f498032007c0ce4f47807a019a797c5411e2314fc09d4ec589fa3b12308c3b706b2123478845978b2e18420c6cf2f0c25062e0c5818d09e93d161bc8f438cba147c2cac5950d453d0627e855a9e433c843094f3f8d3a180635586008b231a7c2c8862705053cf628582d3071d3cee34285950c520a122ccc5990c451a0620d83650d023ce632d83789e6f14242ad4f358c46182e357860a9e67106432c86ab0cfd180e30182850b22189a798c6ad1e5f1abc2ff4f2d81be089a34bc69709b13cae2ef865b8d42196a336c66d0d5e176a794c53b0a2215aa2e7c5950b9d3c9e33986870c313c9632b8f238d5e19b2790c6af0d353c7e1c78f1d8cae198635786609e37177c78cc6a10c053c5e0c881ca9e2b143c1d180df07213b3627584dd1d993c4e12e855086db0d9c1b682bb002618bc35385809e23146c787c4191e1b1a7c35086809e1715cc2994f0987323c1e1b283769e0b005400e82c89e07060c0eb81c89e0309d41264eff84b609544ee4efd9dfa35141738d408a7315e429c4efd9dea351c1758d3e84a3150412b82509df715041284ef98a7615dc77bc25b0aa13bd617e82e51a853bce08480649de318f4777c68b0b8d11b6236847509e93bb60c2818709e93bae1a58c489dd314442094ddb820605ba6eac3f5067536de6ed8db7070e3752773c5130a6d3b9600e80d89dc7040c0b84ee18226018a76fc11500c93b761fa833e9db713dc29c4ed989ee144429a4ed78a7614f42a08b309dab0a5c1034ed38a2214542484435886a10bc2a84ed198860f346244ecf87f2097c2a844ed89da137c766c25d1d970fe42a84ec983120722763c3f50aa13b1628e8ec38ab23b0634d8ebf8d5e1ab275ec5010752147a75dc0b902693ae6281851e9d6f084c132823a836b06240da4eb587fe0da41e74bbd86b22ef2759c2d30609) (q (ReplayFast.packedGroup 6 0x121464b8f7c992300dc03141f3992207cc0f88ca0992332446584cb7879a33520dcc1b9001a05f40948ca5079a32a203ec07d1e81325e65e8469193132460fb8c98991f18dc2cd416582c2059463e8f57191516ce65081a30a7e13ac271853d090a16cc66d4aff9eda18e254ecaff1539319629f853d133d317e29f853d0a823fb203ec53d0a7e01f44cf4c5195fe080260bc55508d2305a611c53f0a76150411c85551651306604a85c50b61305629f853d0a823fb465d493b8a7e14ec2a08b291646101458d48d58a7e14ec29e8c1886170a94185463b82ba057c67041a9835202522f7c1f11ea5179608380ec8b8b1aa432545b388d230522d7c0950b8a038a2c7c34519bd09ce29d853d0a82163a03ec27300fa0d142d788d48b1f163c2558b308b5f09cc03e8353097a068a2d0c223151d09ce139809f012e027403e8345198e31747e88cb7047214f42a0893a86ab17d4325835484e701f41a582728b0b0bd41ae427384e607cc0ae807d00de012c04a85b10d5217d4325858506aa17922c2c27303e601bc0ae804b012a16c435485f50c960d542d986990c7608e403e83450b4233e21aac06f1fba0c32139c07d069609cc0fd815d00fa01bc02580950b661a6431d83551f1e32d46118f8f068a32dc7f08c9486ab09cc03e83550b0a16ba2f2c34f19d916be03e815d00de07ec02580950a7a15040e8817703060d3c2d786a70bca324401481968b0b07ec037815d009602542d986990bde14f42a082d10b0a32947c881a702ee07422c2c06f009602541528c510b621aa42c285af0d4e166c037804b0a7a15040e88017003605dc0c18c8f0052004c02c80a701e2035c6324c51809614f42a0846903a205dc7ac435583f601bc0ae804b012a16cc34c863b196a32641aa8c23869e32ca1aac469192a0d1465b427380fa0d4c65e8f8f04c63f540ae806f009602542d786a70b3609cc1a78cf684e709cc17483451a0509ce025853d0a820174012802918c63e1c64b41ed83da07dc64d412381e203b203ec07d024602746648ed519a906f62348b2e824701f4679812300fa341c037804b02ba07ec04a85b10d5217d41398f8f037a32ea139c12300fa341c037815d009607ec04a85b10d5217d46548273197608e40dfc17d037d09ce03e81231a0e01bc0ae804b03f6025413984bf199109ce2d786a70b4a01f40378fd118b2317a03ec07d024609cc1aa81a318463d8466084c51fad308e091807d04e60d540d18341097a3d9466f435582be01bc11c8355013e3b5c7f543559dae07cc02580950b5e1a9c32883490a76150467b8feb06aa24fa46ac53b0a8209fc66f45b7812a16c435485f503710d56174840106b901f629d854100fa0d547c7827f19610d5646a812300fa068c139853b0a820d542db8fd503de07e413d8c9b0516327a2dbc53f0a7a15040e8801f064a0d040e684e3069213ac242815f00de012c04a85af0d4e169462c8c51065a02142db853d0956163c08f88d08347068c67148d580fa3d8465845c9812a16bc35385a500f516de2a2853b0a7a150419f808519d614ec29e88d480fb09cc091835500fa3e3c037815f0096172404a85b70cf21a3465e85551fc212ba1aac09d012e027c7f48341198e3f4462e407d8246098c7ea853d0a7e09cc1a4815f00de012c29d8541012a16bc35385a506aa155461181cd03a2007c192834100fa33ae08f8b3098b3009403d407d809602542d786a70b4a14ec29e807d18a2021446a4c5198ba314462c82e908d21622611c5550246138c29e8273069213ac242853b1f3e32642348c2286ab01bc29f853d0a8232f40e8801f03060c9464b8ceb005201ec631427382460f341aa8cb504e614ec2a08ff9068633b411c8fdf1927333c30fc10501d90d561e68c93013a025c6628fd118b509ce1e68cf9013e048c67e815f00de012c29d854106aa0b446498cb503ea02542da868b0c3e09cc13f8fe484e70f3467e81f519f2057c11c855504e60a0426282071989324e09183cd19fa057c037804b0a7614f42a08f8f03a2329400d8177030607e46498095005216bc2d986a70d32166c2f78059034a03c4073827f1fce088c66e4123869a0d1c0914fdb813a3f6a64ac04b054a0ba416b4123824633ec67f8c9519e73d846704c9582460d4467982e9054a027c037804b0a7614f40ae8c95197607cc04a85b30d3218ec16b845f09713256025853d0a823e3c0e88ca9030607dc7f88c949f533fbc04a412382460f3429d8541069a3fe2091c347069a3ea40f983cd02be048c037804b19f2027c04a85b10b661aa434c85f50c7633e41a88ced0b430ba40dc804b02ee00440be82d70b4232927d4c3cd02be01bc1a68ff31fed048e09081231fea14ec2a08fa904fe33827fac34d1fea0f3429d85411ff309fc66e4fa980de14f42a0823919763e3c1a681d1195233ec0bb818303ee32540148fa9068e33fa7d4c04b013e02542d886a906a216147d48cf29feb0f347fa834d1fef0d446764ff5847204841a383cd00de0d347f9c04b0a7a150465a8cf91f1e027c0e882e9194a060c0fb8c931fe302540148fef8b66167c02e4fed84722c9a7f5c3411a053f7e67e8cfb0aaa3f7a7ebcce119be0f347eb4fe9997632dc1e68341196930662aa8c188b7316e404a4ed78aaa3b5a0dec23903793f9e63e83cd18f5) (ReplayFast.packedGroup 6 0x9c40ae85d3195d05761a280951526168204ac1ed02ba01bc6658cab1a06013c05080950b621aa42fa81bf19b201f40f98c4e837f01bc65e8fd3037d09ce2a1834503da05740378547053a0d6c13981cf837216840898c910c96044c2a3853d0a82073a139c06f02ba07b42a18547053a0d6c1a28273194e0d142d08113050205740378c91009e13142d98c5c8b4301f47bc427389d6138c7e48273069e12121adc281068a332c68180a10b4105960de812100fa05946218cfd19f615541ad81f3199d0d6e03e8c4306b6192c667416582ca01f42db89dd189233540f9c53d0a82044c32581f300c516de0b285b71976174e11c8af50ba516de0b289dc8b6b01f46198ed1184631220b2c12103da0574037807d0a8e150c140829d02ca310c6528cc5009e16cc33b8c5a86b7151c29d8541196a077c11c89e682cb150c0908547053a06f40b2835b06aa19dc03e8ed111aa31220e7c1e7039e005c03145b3813208021adc1b9050207b40ae806f00fa313c089835b1922318a1adc0990b4106e603e853d0a8230d4089864b037207ce00b80371f7e073a0dcc07d00c630d20b2c5430242151c14e81bd00fa16cc0b28c31193232a457981b9184505960de81210a7e14f42a0816506b608e40f981b9164d059603e8c3302ca0d0c0f945b380fa151c29f8541189e3f4c683864b079a24ea2d0ccab009e08021aac5470a7a15047b481cc84e307b429d853d0a82326c6568fc919961cfc5988b050aaa09ac1aa8cc90d5217b41a78f9d198506f603e853d0a8206f40e8801704e216846214271824214f40de854103a2005c0f6815d00de0d1c1a98351194609c42da8ee1196e16ca2dac07d1da23dd4628427180fa30d43f58cc8837b04840f6815d00de01f40de8c43194a32d4027817d047209c401b85a19dc2333a138ccb5198a316c04c85b6837b04840de85b5153a2b8c01b85a1037308e429d834503da05742a38541079a32a402781b90d5217b430e8271151e33547a9864b04d6077c4f34a8f8472174e29e8541160909c61a281ed02ba151c2a18281053a09c408980ed151d06e603785d30bea06e2571c34500fa3b4462f4a9d847204842a3853d0a82078c4f2493b83be278a2dac34503da057403e8c33195a326465d804f079a16cc2da8677806e3b822dac07d1866044c1a28cbb00de314c04c80950b6a1a2c33b893b02e21054218840919720e041a18cb293bb0f3454e41bd824206f45718c990472277401b8ee1193d27762a385450a82078c19d89dc95e72c3c6544ae3824206f41a981f3809e07b40ae81f315c608e40be8b0f15e633fa587c1f3006e1faa579c06f199202842db4ae3806e32ec3f5c3cd0b433b842d941f38a8e15140f1833b03e608e42d0464b80763b822d9c5470a860a7454e45a18a8227720f9c53f0a76150465d83cd0b4106f60f6815d00de01f46188c45186630d402780a1047205f42db4165998e32ea090c07d0a7a150409081d1002e05940338c2c82cb1504090853d03a201f40b285b3187105960378541024214f40e88fd11f8e05740b283430b6601f4618804f037905962a081210a7a07447e38fd102ca01bc0ae85b3194606f41a284e309d6121403e853f0a7630c46278c411da2305c62441658a82048429e81d11fa215141a3833b06a60d440b28c8b190e321464081f318de088c1c68ab482cb04841a883530a8a3f441a3833b0a8214f40e8853f02ca33746708cdb03e60f3463b838d175505960378165068e04847e88fc7194606f42a0853d03a216ce00b80668b432c3c5db826f156d07ce00d80ee837b01f46188c45185e309c0fb802f01361722090c4eb09c614f42a081bd02ca3d040ae863b1942068c1a7848519b616cc2348121165d05960f98c8506a605920f9c3530c7506f603e81f30b423d0432581bd0fd630e466682971527044c0b7858300c51fae29d854104721fac6528c7b19fa088c5498555069e33ea3f5c7eb069e2a3c60a8a9d18460a5c66c4a8f879a3f9c1118ca88fd708e43f541bd8b423d04271807d09d614f42a08485037a30e46508cdb034611a42d98b2f023e3334468893b8b063b820dec64b0b423d040f981bc912b21fc1358894837b08e43f584e309d6121429e8541037a2bd464f8297160906f629e8541044631e40de8c7e8fd714f42a08a8e8c9716847a081f3196232646388cbd0446192c168834f0a7e14ec65d8f9f0aaa2b8a325c4eb09c614f46598485192e2bca2d0cf4103e6192c1a8853f06a6168466e8cdb19c231dc1c683cd131516861a9854104721fac7f385a1194a33b467d8223071a2a1a3f5c53f0a822a745448b1b12760a5c0b687eb01be31d22d0c53d0a823f9c1e685a1195124ee29f8541151224ec654822318f9192e6588cb5193231c4111835118e214fc1a98cb319760e341e68ad283e7338c0f98f4119be0d6e03e853f09d6138c29e8541186230e46278239164e3b441a78485037a31020f9c07d03e6337c61641f386a601f464981f319be31220f9c3511946338c0f98f770c961aa42d88639012a337c1e6835119460d4c1a3807d0a8a14fc29d85430a8230e46228c4104720a94594835b1646179421b435b880a0d6a325c3cd06a2192c675830b19b533ae1a985f50ba608e40dc435b86b60b52671c07d1866337e081806a998f32f427584e31966))) (q (q (ReplayFast.packedGroup 6 0xc426f9c2ff05ea37ca092c15b0152049276fc09f0b5d3b6604f85f2982f00d460b4ed786ea0efa768c42302ae05ca683c0b7027516be02685ae9a0715d42b44cff816603ba67ec24904ed33ee12481c899f33c643134cf782a61542679c365072e0de2670c36519c133b67d88ceb8836338e33c86b499c30e5c7d8837919bb196c3594cdb8af6154206ac0db002a035266cc2b706ed0b3e1158534858f0b1c00c82ce99ab010c668c32d199f0aa41644ccd8a62139422c4ccb8802106a1ebc40707ad33261b2865906ed331e134823e998b04bc0ac4cc38afa10da660c20d04d6089a65fc6171e322da2128c1c504a132f61cd8f44997711042504cb987e20c6c1f24cb387e632ca65bc659080a32d633f8418996704bc1f34cb1888a00821e9c40107a532be037807318fa0d9c79c8670995b13f428f4cab8d3a147a654c3ad06ee0adc19f8357083d329e272845a994b095c2a84ca390fa0a12650c0c70289326e131828499333e542ed4c97838a128a649c1c50495322e1078240990b159c1264c7f80de01b40a14243842609bc1214c7d86ce0f5263dc24904fd18fe027863f1f123d6c7c58009034d31e600a819c98ef0fc41f54c7580860222638c5a70c7131be16b8c8f00b9319e026838d1f063bc40724c63888e128262fc0990062172262ecdad08d2368262cc037011116c605985b098ab04cc09b80b907c905560aa855098a3113c2d942b18af21542157c2b1055e13d2199c33302ae0222627c28b040d0a5614d82950aa131361b383ce989316742c681969663009402c468b808a2cc43454c47804a0bd402d8c459f8a01e2621c13f00f1310625a8568987b110422b4c39851e081a61bc29f05a930d615682cc986711042534c318036035a2d5c025012e16aa617c20f047530b66d084651b5530ae00f81a09853086c30086250505309e22a8b268b17038c777858a83bb07742a84c238a5e0f2260bc3750195305611b8276976f10cc2a846518ca20d72598c01b01b12cbe2cf80609653167c02c4b27854e0b322d5c0790b5606ea591c62b05090ab615682ab09e92c6e0af8648961f14b411745618ac209f2357c5731db1163e0bd858f03751aae01c80628d5319e420c46a78a5e1262350c0191dc9172603685c88d33013c7ac41a9809e06a21b6c5031f550dae1b5836c8d2f01cc7ed400580a200122c2c09f0b090c2e039830a80ef01b403b4693890e3bf2348c06d18b11a360f88f848d1701140ce468785fe3bd2342c5411e010176025805c80b3012c02c405f8096017a02dc04b00b504960378124834b013c0d2407b80da01ea0ddc0710375049e0378126825301bc09442d780a20b5a186c07306190b5602882d485b3014416c41ab809e06aa0d3c04f034d039602680e481c70134071430f80e60c3a03cc06d00f10c4603983108cf71a8434b46658d421992322c6a10c89183e350860e8bbb1aac2ee45878d32161a2dfc6990b7d19263538fd88b031a9c2c0462d8d4e1922315c62d0c55186e316861a8c1318b430445e38c5a178a33cc6870d0919ce34386728ccf1a1c333465d8d0e19722f0c6870bc1191e348864689b31abc26c46218c4219ea32ac6210ca918d631086348cd719e434646318d1619aa2f3c6a90c61163635485e689b31a4c26c40138b1a004a2c5c58b0025161e2c380128b03160400945ef809e17ba582c0a9009a3dca57ac4f71e1514e627b853895e713dc773445989f21162251c53d094515c629d85708adf14ec2b7456b8a7615aa126c541049915a629d85688adb14ec2b6453189ee14c21f3c53f07cd129e29e84a687d314fc1f443eb8a7e0faa1f2c53f07c9115e27c845688bb13e422e445b89f2116a252c53d0949128629e84a08a6713dc299453789ee14da29ac4f70a69094e2a08252849f1504127424b8a82092a1f6c53f07d92b8e18481ec953b01f47cc4a93807a3b7a547c07d189d279e03e8c4893bb01f4623493b80fa311246ac07d18851fae03e8c408e7f01f461e467780fa30d2327c07d1865187603e8c308bf301f461745f780fa30aa2fac07d185117a603e8c268baf01f461645d380fa30e22e8c07d189916de2ba855080cb00dc03240e7820a039a2dac0ff0be116ce22680208b63040c073458f837217da1adc14f007e036a139c42502e109c62fc85d683e715242a7829c83db3d9404a41cf8c42193a0dec6a70ba106e634c85e9032d068e00d81ac812b025408e8f4082bb01f461b40959e820574666815d012a06e403e8c391f1e151c2a281130c96018c0ef8039006e160c01e8c6b034631520dcc07d18723e3c2a3868f040a079401b8063022633320aec1b90ba606f40ae85470a860a740dfc11300d506f60dc823902ba02547c7853f0a8206f4499807d06a63b420dec07d186a313c0df85b4837302547c7815d195e01f461985470a8a044c325806303be00e401b8583007a319c62981a3867a04fc431415d812a3e3c0ae85470d1e08140f28165806e019a0aec207024301f414b8c36812b3d04090809519ba33040b281a302ba13142c7416586a6057667083cd199a01f461c864b03e6151c29f81df11c9025609081bd02ca0d1404a8cc51f4633f204ac1bd024205941a2809502ba06e46688121037a05941a28095039e05720dfc3450b4106e60dc8cbe82bb04840de816504e6) (ReplayFast.packedGroup 6 0x144c24244838906147a879cf3f0a4143c62ab84bd08310cfe1a0833ea1df096c66d50ed86b2107a875c265213943a62b9908ea1cf006c0e84cb58cde32d2872c11d1915438e00e801901ad4386062821c856313dc15850df83fa0a1a86ec3a11799436e0628fbaa1b3180426b821aa1af1424135855899530fe434e86a30cb219e465450d58d6a155a869c5770ad106360c68c2ea1a309a47dc8f21185d433e5b48f3f1f71433628a848485670acc1548456a19706440c18458a1930e6c5ff50c7856e115a862c0b30269430e28f90398d3a180432c9038a1833dcc1bc50bf832a0adc22d50bda036148285dc6031f0d424613a9090a01b123c21f90b88c43123c31045058a0a403285cc51308f52d9e2558b66a16f12ac5f65083875e420a85ac3a1076e2dca241c4830d3942ce06390b28d270ddc1c782dd08311a1e34986869e4b0d9c63e8f2506ed42ce7c390b199f20a1a857c28710fa147265ec36519793d067a08d268cfb3c8c33e50ad80320682848c5772121336e27b8cdaa157322c0c68fae8d5b1ab428f4ced880a0e5c1348ceca153031c67950a7872e031c82e8cf2997b031c2808cbca14b012419f50a387560e5c5c3504187364102815d02b1d71428632f909f8c123e1a820c20d018e410475c509d99463ae284dc2c50336116a7a2c4ab1e89426678c8f86a12f031c84ac37d1ee60882849c39f17a142461a6856ea11f14442b6508d815a0362844c3ab075a0e5c5c4508387560e5c3fc503b94c2156281cc37909ae0872536c3ad072e29b2633c16318cd2e661ab8b9880f700bc03d502785de409a80ed039207504a60af81289fbf0fc47ef4f83813601e278ec3651e390f5e1b483d6988f026c6234eeb80a23e0a646c3f32111322608a806a990f0fe480e4c8384d63cda348c0970d211a1612a868480fb01f47754c8180de01cc6448349190e01c46418f8f19020d3464684eb09c6420a818c57320613c5e24e8f169e5315cc794508b88d20012844c12f07d1421e09783e709e63bea842c06f00e2322a841c469090a1bc278dcf1b043942060a280c70edd41fe63e876ea0fb13a41254ebd8b2a3af283dc4890a3941e634f851ca0ef03147bc5075803600540d04c6f88821162002cc6f000940de2ba856c808b011406c4b9985d23a5a5c9cb9909562e4a814c48912c11a4e81486928d0f40a46a386871a9140a681b9028a0e7257c24689b287bf02e41ef507182f207dc0d245c981361722837c44b00413d3627e8f4d0aad41b61508310a0d702e41f1813aa0d307140ef50678086021a832c39d07460ea45f2506382e23bdc0b74ff188d23fc20dcc1b90b5141860a48088a0bf0d9c1bb505d8cb219fc20f505b8aae3b0428f4ff982f23fe282ccf5b034d0f861f08134a0af0dcc27a5055854a0c32587c163071a038a14cc299161d414e19382c89d2f3a5c17a82fb1d413a5e74983011d2d339617d8ce4a0a30fc419d502785ce409a310c43f08ad102620486210b95413e2978117079141362ca8520a09712ac1358f44a093342c6e182e91b89411e8238d2305f2394a823c2ed05be3482822c5010a3d410e28e90419e7e0872175c2eb05ee34da81fc2e91cd140f617f8e5ca07740ec74a83031d2d40ee17c82fb1d4940e617182ef05da3a7281bc2ed05d20bbc754503582fa1a62819cd4305be34f2818c5110a6140be57188d4a05b3e645b4502b8d3a18047c35029a0520bfc1808ea4a0533a7c1818ea0a04f0b8469c5025887e1162241c601044111fe24184e508fd408e1718e5496532ca42d4502189fa155a80fc31b09414076042833ea0371a74300821aa033404c6914c6f8022000c6374af58a222bd280bc3651e7940561698dc2a0270ba417a8e5298e331c403c4c29841a30a2072c1ab0b8e0392808c17504ba05c26e4cd291bd203cc6e4500f8d52156a806c4ab0aad1aa635486b4a0170a0c804c62b0d6d401e300821ca00b074c101500387e61542800cf7316d13ffe21f84809ffb0d9479e8ffb8832198433e4ff983d61a62002c005034d3fde12b824c9feb0a7c16f82d49fe705e47f8c1f9034d01a601e80689fdf18cc32643df87be04ea0c5c18b03593fb612c8eca82530f340944feb809a058c7da4fe9816a03ba3cccfe91fd61e6406288b29fd7030406388149fd31f3443c80c314b93f9e33681429fcb150412a85509eef14542b44ef78afa3bda269c4d309aa3dda7f0c4fd0a353c0e7818c329fbf0c6c19e4ccf88b2115c0248cce9fbb152418a833a9fb7097c04281e29fb309ac1424fd79a2a38441718e129fab144c7e9c57b0a653f461fe841c9f93030c7bc4fc7843213d27d5c3f906753e8e34e8eb89f3f12a42ac4f9d843a3e6630486a50a3d3e4610680c104393e1e106821c9f0b09bc7624f7d8d3a18047d74dcf875e36ee1b383789a1b343407b82231b75343668680f71b9d3de61b2839d06f13c7628780df073a030c1c88f1d06f13dde1bc8f75843a3dce304865e9edb059c118446b88d613d22cbc597044d3d663048f588b2f165c3524f6988020f427b2c02500b63f143484f598d4a14720c7c18f032213d27abc181035d3d4e03986489e8b14142ac4f419cae0bd47344f3988620f12785c1d31e03060c0e44efd851e09da356c6ad0d353bd66b180f71a953b9e7db83d09dcb009403c4ee1879a)) (q (ReplayFast.packedGroup 6 0x196432151e19c32088c72551df96d247767b98cf2a293098c8a451db83e2163a8ecc447192d0936279824ca3af40248d24c8589d2139c0978cb304b232128eac4a3036e322a8e9ce5108d2391a8e8c61523953f0e08f8fc2a39f031c7c351cda1220f928e5c20f047947261b2838ea38f0b8c74d51c58c2a08ea8e1c21304ca08928e0ccc90d39324e12b8c92a37f325c0e28f1aa30f02148c3517987e645e2834c25720d101ee04c807aa2ff0fcc8bf4f118a823c427bdc04d1ef534360798d0c99ef097467b42bf86ea0afa015c2f50056016a858d0b116d13dd683b820f1ee946f60638b68a3770f0429a51b9808e0b22651cca30a393e760608f9ca36f0c4c1f24cf999f246928dacdc71a4e03cc6f351b388023cda8d8c4a31d9212128d1d01d1a76468c6a451af89ce13a405d4a3784d228da3e9c2690fa5432e222819908b12dae86581d095ef2bdc5b54b39804204ac89f482990520e6c1d88b38a2ff04b48bf51ad8466392a8adc04908ad3e0e0188f82830b13c40c2915aa35702cc0744c79803631e28d4c2a90041469e05280e29e23006c7884cc18c06086a599c50919812bde599826515ed46961348284a3470b846a0518f87e6463a8d0ce4b1ce2155473a518f86e204b48c7834b07d5463e1f983e7025a00822cbc4fd0b2e32b2552d18f1549467e1348a80a33b009c02d519b924e24fc132895296b3416c5ac8910a333262482f89a2a327464c735519785ce0c04691519593e60eb44f7505b84d609bc4944ec389fa3b0a583c4fd20b52a96583826f15492986134855b14c208fa8c9ce6f0aaa3922841c37720be0d945fa503b82760562543c0851f5520b6134903b047d2086134826b150d1fbe13287ee903f207c416840710412e0e8418b82906320c41ff882aa32308641564afb808e035a54ccafb04de2a628c7c26b04d22a428c6cad116323adc5a4518b87ee0ac28c4c0af016213d28c3c3f9067946161f983e4831b3ebc134818ca3073df47dc4f319e62435a8c0c2691e8945fe1b883e6a2fb081c0ef517b838a20725e8c34d094d2e262b284f496870714413c441103b129c1a684a29037207440d83b3073220aa40ecbd5103a0e9c5c0481b97160e74401481990320e6c1da88269003206c40083b3073a2e22526ca4d074a29ba407c3b1077a203a40ccbd1075220624f8cb4307620e6c4f84b43940e0e944f74829966e0e945a1481b97a6206c1d38b7e900320041cc8828a2f304bc1f551779c6a39a42628e74a0df09ac14143918a0e0e442ab4ee78a0e101c1b48ee70aad3ece2bc83c1059d135e1e0822c8893112483743919f660e421e8c4d707a11ab627e86aca2eb0e841d68a0695a714042818ad2a2e70834284867a9957140c65551718a0e0da42038ee70ab5438610690e0a2df0834287867aa2db33ac2ad516b8a0e14244ea4f319e62444a515c5070a1228aa40fc401080a207a8b4c5731fd9459e1428cf999f208728aec6010b99423e2b98f2906a6423a618c01718613dd60628f74a2b7115c024819c9707456c5b983a30fed1ff68ae8b83073a1ff2761cec30a3d45961698ea4a2c714542b55131a2623ad28b0ccb5079d457e2de8638a2bb0e641d98820a2b70e7c1dc880e996f0eac65b8f08a2b33ccc82f51578a6208ac1e25155880a14128a9c36907fe3c528a8d13d229f09f4126514d8036007c1b95119818a44626e7c0c51b9d449e1da9126a297160431782bca2930ff42b64bad87362eb27a1c5031e86417a787cf0f0a3d451e00b801f05913da61b38f68a237140c27f8acaa16b14242ac5089841a140c1125065882639c25c7cb8f211242d48a34c01a27a092a1ddcb8f21120eec40d906517a52e3e600911b171d30065e58be5074a2dda5c7cb8f073230028a3cbd3073e2dfa8a2cfc307fe32d28a1c34b069a445a8a0c48d11f144fe89e824c87770eec1d083b70ff144f610a821700413b7e0398ede867f0cfc19e513b8aee09d42b640e1809a038229bc48f0a6d408620283a10d52408289cc11d0499402e8058558a26f12041a8847ca26b435c135900a9e9b10141d08f4ca26704741ea505d86b20eac82e4681872e1a02192c2a9064944c63328670a22f15cc88b512f807e021a78dc4f10495051610680c11e360512896c0bd1f0d44ae1d08bd08b23164428e4fe19e1e3f82614c26b185144a62a783f7026a3bea5fdc36706ca2fea87bd0f70a353fb62a08fec9957083434a8caaa24f031486151258032018a891cf7506f9448600b81aca1bb10142ab50c187320d948605095832a0adc84a4cb1841a143426c445d88ba11641628cb097c343745f0511f87422962349c6790cce19742838365080a1a4a850d0a119e544761b290c11f0d446e1cd83b117051e560628794a037406c75c51199eea41da88bc5110ad144561cd8ad6a227083410d508787e60964843511184aa336a5fec39b075a2ff2887c4df0aa144361b1837aa217139c1f35109875a441e06390c2a20b010404450fd841a43f25cdc3a11735440e0fe81dea2030d0421b50c389a6430a85dc26b217543fe1e18e189e7f3e1c79f851aa0bb41741be4483818e134c24150fd832a086a84fc0c7213d1a062028680a1f72c8c35b507da0fa15b25efcac704d62f7a80dc20d203532962a08ca4a1f30a5c031815ca1ef1a743378eb4a1eb) (ReplayFast.packedGroup 6 0x17546a58163034a35741c680031a9a02440518093039616bc7cb80f1044635641478277025605ba008c0111ea5002e234800a802348cc2ea8d4b02c606946ae838d0122002c23484651ad2359c00881cb80e60d346af40118baa352c04881631aae06946ae838d014616bc7cb80f11dea088c6ac828d0bf5002e31f800b05b1000e0018d690126000c6b485d51a96056c037804d01223f2c2e281ca800706946ae81a31aa211a42ea8d4b0146000c93892330bb235846aa8223068a0d046ac8d571aca357c1458c1515fd000e0d28d5d0346354423485d51a96056c037804d01223ed42dc8f5b0c82308c6278d5506223fc4684801100060b6406f8f50989f17546a581a31aa2308c6ab82231ab206946ae815b012201bc0268fb50cd611a4145827d0aa612ba611c1a51aba17546a5815b012201bc0d18d5108d206a22ecc1a51aba17546a580a324e235841a283411aca319c6af41a58baa352c0d28163069e35920d2c1a31aa217546a581a50446356404885d908be355c6118d5505160d0c6b09271206a354c67e8d4d00de1a640bc90051a9d308e1a88d69098a187e1a18d608bb3007416d41a5869e35942ea8d4b02c60d0c6b09271014602441a48d5f00e63e5c1c18d631ef603c41a88d691aae13046118d6680bb017400181a48bab187c6ab4311a46611a47fc8f811a9d0c2e6278d5683970d441a9834d1aba35946af83cd061504a62b184f4812749c41a38d608123006c0d68d5103ee3564048827f03f235a41a68d5f06a2357415283531aca07c46a981f71ab2028c11b82491a9a0f3409485d9039e0c42048c1f91ad20d346af83511aba0a941a98d6503e2354c0f58d5503ee356404980910146006c25a81cb03a2074c11b82491a9e35340bc81290baa161c0148f52a4f7159424e84f4a4f315a427284a0a4ef007c16d52738caa0d72938c09f1ea549be16e8c36831f063c0e85233813a3d4a2f9c09d0be53d4e9338d088357074c10240e5870e045c6b1400d85420c32004d26f040d001e0b0804d0446001c7c58f971f3600340d54007800e002407245c786a635a22d8c38d24e1069e0b1815f1a9635342d88f531a11038e007801101c6171c0d34f539ab601446aa80a1005201742cd92331aa207ac8458d6906a60d346b28d5f1ea649960b1815f24c948ce6ad8d55014200a402e859b0c6e49cc22f92751ad20d4c1a68d651abe47a41c683811a96358c0839232a4eb13146aa5273992a357c1a6926ca4e303bc6a5526f852e355a936c4c51ad149ae2668d54a4d3027c02e526780d6044c6ab4d5b85d20b9416e8d091ac62a4c6ad5121a242019a81ac071206949969328d4aa11702840fc82e92115499667f8d4c88d711bc2355263a4c634ec1748e98a4c70b741718d44a4c309a44974af795e22d941328b2c8fe71fcc550826f16051fce135826915191fbe3e987ef0fe51f4e3e987e6954b2a9457b4b019d722bc254fca9f04de2c0292fd10913493d9604b8f64a4bb1714186525b808e036291ac7a10f5a031c3c84b8587362e1245ac04324691f5600782d489af14c426b85328f371e6c45a80c510f51f4e3e987d4830b06140cf4a8b84d209ac545519f816e04ca5a8c26b233d2d265688b1904ca2d22590cb2115b609945a84cdd99ba417a92cc2e905ba34f208cc11900d5495e00b801f05993f3e0238fcea4ab0d941cd83789e433ae47908eb6a4a70fdc2db4fd99fb2320a928cf2707a93bae0798dbe99f3083c67c4e97890e0bbc74b4aff9dd62bfc09452258a2a111c9125227887e489a89fc01d06de04cc63b45b78a7616da098c257026207046004131804204c489f524f8626102c1f2524d838a095c04481e4a487312c9218d00a4973f14348524987fa32e23e3c7c70fb2031c3c95247862a1282922c0c71081490e1748cf482ff05e40bf821a9eb3140c7ac91129857012461582cca48313e427b849a9473047c51c4c8f991e47a291fc179247b07ac0d3405f991e017a91dc6370c5d48e61988c74a46f05848d3402b813e00aa651c503194548d627c8b26a46703a400d81ae81bb037408d4823876a208a918c0c710a120c61ba897a857f00d415f481f903e20c4419522f888e128a916ce1d1bd6088c727522b84ea423a914c4470962128a881c2651d6e0a0c0db9102a44f47fc2425225896211ea911c31b1919488628a84b108f9487e00f801704b2300290ec3ef07ee04d290dc54f03c53fbe150830d1fde0af27a1c3ad1e853c7e1b28f1e847709bc109823a87c30714127824b09e202dc1f084a68bdb17b42d3807aa433025c02e5217897248561a9856c8c273adc13286129fb340247ec52139366484624489ae837300bc0dc807a815302a4071520f81e203a2906c24918a9482e0c781c8a4133d8c2eb42d7854a0b5a8c8c02500b518d600f801d232116b631a85aca40f097c8c5520582ca480e1b083410679480621f848f08b147fe0c481aca3fb00e406b400b8016004434c51fb863631da8fcc3ef081a0f9a803c0c5200d47de205910107c916562ca9044a3eb14f466d51f386460f928f8c049235147be1cd91c1195947b623484631cc505560ab81549f53012c7d451eb82c60e0c8d351e9854a0b520c8c1cd0392064425051e781660f828f2c2910512154215fc29f05be0afa8f1c441094547468e886248c87)))) (q (q (q (ReplayFast.packedGroup 6 0xe5474f4f51893230f279bcf731b753c9e79383d29e6b140c8214b0b96a22c2a786c3fd08353c2e7a392049deb47441424ebd87fa3f6245cc2650426459a43ec28510fa3ee2452c8b90762229274ac10502dd309e512887f018e2a12449c893018e2b42598c049184d225644a88a19d2a2cc44504eb39e0a496a598c26f11011f2e04b8b3084e309c440880c70f953a7e8008dba817702ec2244e9584d209944494e93a132177a57bcb17239e226a02cc59d00b1087e7b9821e8fe71fcc57b4db382660faa6b4c26f1e6d2b6e28184fd15b51a4e1cc86929acf141c86e4d6585ce496218bc317227d0f8612b83e09ac70fbc8fb4d4d80363532157c4dd055d0b3e2bd82ce86230fd41884d61821e1aaa6afcf6b1f4935761f7924e9ab7111c9104d598a7a481a6abc0972321355601292189aa703d48f54d5187023fd234bc5750d2d120629e853b09c613ac25c835109012ce612c8b389a9f096c7de4d0d80a634326a6c015231d20061f791288fef1fdc40044098812469a6a5c34906860cea6a0c351094102a60ad80a88597010c154832d059507a60f4926305da0b9416f8d3883d307a46a082f905e234fa6a0ce9305fe34da0f4c1e91d29344680c8e5c855f139427884eb055d32a61b28ca89a131014807414d829a414264ac4051fb131c621e914a87a315dc1e846839e1a4112323c6470d05319e2898fff0d1e4092627c4c5050d312628382691f8240242ad4c3587ea16da611c4ab1d89308625f8282859f144c1674c1589f215425e5c0c31d7a49525c1c87d2349199e2838365071e199c86a41e983d23a7a1bec0c706f92dde063814095ff0d647594a9b8956308243bc3f1062e0b0c19e4813882212d4869480f8962318a225c447089607423fbc7f70ff30e9440747f78fee0ea41da8b728fef1fdc1cd87f88ffb2e0c3fe8b7710260e9c5e54817808e0b320e3c0df0b5d064e0e3819287a30f442b642259e6a08923f7c27507a244ea2d6c8e1072e238a018c031057616b403c44d1887213447cf84a28fd33df465647d3874241123e7c2691f611e6e220806101ca3f7c02081d9010d1a6623981b28d2f145420784b70ad10f462bb83530ad508f630a866f07a208f233ec04721c60b3231fc09b004a31c464a46398036007c8a3845d0599187e3cd861f0186031c3e7461f902e030452f45fb808630d22ecc57d1fc9175628a856c8b8f09dc2b642d58c720b522dcc26504de2cf22d8c03f011116be06080fb22ba3e1a157c2af05b516264108a9a879f106c33e83ce864b26bc245895e8623136c2718ef6861709241ef42d9838a095c0f2427184e222c40608a5a84e3030c0628876844f37946e280f31a4907be8da81ef1b6603e468841ef81ee03d468541e9a4c60bd46a041cf84ba095409941cb841a3e720d4c0c720020df20d3c4a923c5062611383831e6d049e11d8fad037609c4093414b829603b48d74091838a129a030c31b094d0176196832480231f4c3f7826b04de1fa2005cbd109710026001800783aa0812002c31518c5000e0028d6100063574004835124d9001600183431ab9000e0038d510022358403092671a1200240f5800b246600141768d63000603a46a5816300b9002e00180ef001501862348060801700446b0800b00c30d1c6b4400b8012001c6a88d4b002235840f5923300160e3402e401185a200240488007802235841a08d5f00c2001c6ae40618022187a003c0111ac201740088d610012499c6848003000e0bb41a38d631ad201840b18d4b01d3041c0744061854a07bc919807324ce342402585b9039e0c32003c07300223584004923324ce34240c48d67068e35a40f780070b123ea422f80291eae353a003d2671a12000c0b18d4b000e03a42cd80f100c1062600492671a120d1c6b4846103de499434b4011801207f4008926b1acd0046004801108e649b2008c0111aba00240fe9275031206ba004c0091aa906961749268834705e40148c4924d102466ae8d5103d601449388003098a35a41a683531abe359403982a51ab6068c00181631a96499c0488d0923d219042d1920f00c106260fe8d69069a357c1a98d651ab60a94039805124e2000c0c081891a9e354c0f481a703473e2c7c485b105a90396220845a81270e1c4ac409180060e0407481071ac501761a28d64800f001c6ae801188f249dc0d740078c5a4152001c0111aca171c0088d6500ba355400185d51a96068c6a88093012206946ae8469000d01760d28d5d034635440088d6524ce0d14684908b1ac1000e0088d65012606946ae85d51a960e1c6b181a31aa200446b2800302c23564933842506a634246b483451ac2422c6aa828f02ea03946ab400385b2068c6a8805d1ab206946ae80111aca06a40d18d51000635342ea8d4b009a024481a86991aa605e41248cfd1a9e3c2c14082011aa906a623485c680bb06946ae85d51a96068c6a8804d0122028c111830b1ad2072c7c58f7b0b3e3e6c07881a905a641c402e83111a9d06a604881a303523542188cfa11a110c2e0d18d51034a3574048846903520b660088d6500e60d2c6af4093a4e20d146b040118022068c6a84011802235540d28d5d012635a423485d51a960c2c2ec822305b10c2e0d28d5d012635a423480111aaa17546a5838d0122001e00382d986163562049c0111aaa) (ReplayFast.packedGroup 6 0x441a5ddca2f111a2b245a7d115220d2d1e43680c714212b3656688ec963f09bc7a24acd921208345668503204e410c42b80c713092b362819027168e147434e86a50c0218ac566925912112b3656687e382d21f8a566cb47130a2f045dd8503204e147434e8601159a1a9431586a30cf2196430a825f075a24247ac819522063d0c5a78b1f19662fe25a7c365254a3c1a5a3c7e3169e2d1c0b48b5c968f140c81383a10a362d040428ca9168d3d0e1d683671e864a9665582b70872116a946cdbb2507417c05e8ab0a25b06547ac49fd874a27f25cdcb9b173d32c61b48cb095f34a3457c4acda25a24223f1c81925061f8c484912715994a0e3dc8909204e140c28d869d0c0243844c24871840e44a23e4cc8723522a1a3cac7c90f2a21c293dc2d31cc5482e29f91629887026c621445da32a1172662c3f319893c6e12b8f1a9a9b00746a6519588864a0a6bcc06f1af1160e2c180151ec6151c2a285410a7e00dc01c903a8313141c0c4414b82a6052a26bc57909ad3cfe29d927a98cf123c63341cb8a06072a31cc0170c712f567ae920a9417140c79f49f3a32a27cc1db8a0a87770eec7394b8b97160e941d88bd4a4cf15d420685c69d5709d49334e439c863aaa558c2b7156132ce1f98cc500fe106c1fe8cb2a547122442a52a18a2a408294fc85324be260288fc903075a447a612c5191849403e1a28347201d445688a8ac8a53b083469f528f8a02140c56b519b9f5e444c546512b964a0ffc58e4bfd875a44aa5f0cbfd17c11f9e06287e6a2832d648cd5027a28240a274bd27703bd34fe06391229a6f3a5c8138d3705e634fa8cbd1971a4a0bbc72e51c5a38a1ac28dfc4fd0ab14506947843f090e45042468459032a244c8df901aa53709ac4b3529989f230d294bc63505914a56493901b12194a4e5ac8558a5230e944bd4db387de36ca947c51920e548668de80c72432181a946c3a507622f321dec3bd07622052945c44908f94a2612f8c14a50f140427f8a6aa50b0d441a78568a5070b0c22b5281896a478a93fc43f226d3c4e1fb857d1e2549f62448906a4e312244a75029891a40a25d6c3ad17593ffe7ff9270a4ef44140f14cb7996e2642411cf8102350ea61d48823179949d61f78550832306442525231a46225fa6afd02f1abd332666486b0a4e325ec1d0897e9fe3077c7f881e28bf70cdc2fd833aa37f25641cd8956a32313f42008f0ea0430fbc8c843a987520e6c40a4ff98aea3fe2263c4c70976408210fc365018e087c1bc513384ae46fa5c2c28b20d12d4626484bb22692c2e0768de695f32e145bc4ab187f244ca2dccab1152a2ac42dc8af895632c2c1328b51156149b690a8c62a4d7211c48988f90f52071c4ac468387421a0a7f3cfe707a9071e1d181c6a4cf485c2b54ff99ff215a2932c2770add498e2628d2c9f5315dc1478fa8a4b3444c0ca90dea4ab3fe488b524f8636203a86fd0df225148ce0fe9128a44f097c042903aa3ef097c8fb47958f921e528a8c40d22a11f2606380c30f9148966288c968d070ffc3415221818e477a90cc65d24a948561a48484a41f0e5c20d4c5598aa0fa2906c283036e07f47ed513384be02148c38159061244ca8d8c4472361481612e83f923e947de04281e4a3e748941a4880e9883139c1a58c40a3db12d488b44e184ae138278dc1c51e3602428f5d1eb049247ea8f5c31b06a612928f0ccb9244613bc8e64b8b97160e6c5c051d192ba255c1cb8958a39b0fc418d8061241a0fa28e3c349244d46d680291f30041331612c8cc4a32310347fc8d02a31f130c141516789624762681c40d1a05458e1f88550834f06dc0d3515d948a2db406388a2a2a344ec27383ef23993dde2588f7689db0fc418d8cb907d213b4843c37102653cee79d841e9967421c65981c12009452e0e2834709493a26903816e9d0b083488c4e259d2238942328e889be33a146f8513f87421a0a79ac20d1e6944a612f808503cd023e047805aa13315d48b145958736165484c50dda3c2379a86ac5130a69433625890cc98e3407c2778cb8887710ec638509987363c1a6f7ce851bdd13862a081c504a2093c27084f10aa2158464b508b823e45125cccb991a8e471c7504d6589fe140c4904d43a416129a5cccb991aca350a838c3491975419e222818108b141561a584a0a0a323348838be89c8713042668e42a06b1a947dc5019a04a0b32807c27721a609fa6bcc06d00e635e2070c06f01c12b6e2808ada9d0b3a141c683831d053a1674283871d19402629f84f5200b0dc41b78020a00339d42628e34817713bc05d4fff87360eb44c64c43805a310a7fcc575068e10da022c04524b6116a7fac33518e93fc602081a0837705f40f881ba9dd7113c0e184a296373bac68f48a184ae07140f1489d80de2c6a44ac895114222727becf7d0a353f0613a8ec184aa092a73cceb91d82435a4f9c3b1075a27ca3f2ce7923da38723ecc7d91f821f941cd87da9f830e741da8ad88fb31f6456283a9159d3aae75584c31c793ed68a882789f5348542b54f9f8b5a282a612c91d124a0eb448b4a9b953630926c4c07100da36227cec1c523c53e6e87d8f449bdb0e041c18dec9f2f0cec83383369f17021419f4f7b87323c2432183049ee7097c42c4f6b8636318a77ac11d1de93d6e24c8c6e844b08941424f538a62)) (q (ReplayFast.packedGroup 6 0x9020d3cf85034e08ea23bc35923210e966379197074a15fa235d29112ad064e06384d32072146a011c023157e008c5d28193204e140c28e869d0c02473c011885683272424011c46b01ca008c15b9027032627c45598aa707622acc44181a91505064e4f6852103261a72235ca270047008c47d8fff0a06409c28e80e50d4619e434e86590c020adc2358f07239e229a235cb9f21da2db20c9c6590325008e813851918de126407282b70882008c27c857d11f611ac12d89f1242a207479581b70a06147434e85170c2a180423b91cf0762228a28bc5030a3a1a7432c86150c0211dc8e7905f115111de5d4823b161911ae4f690270a06147434e865901ca0adc0c9437da1e6473a0c9c9fb10c60df44e14059896a32ea011cacd18de14640728023058611040c9909b204e13e410a846b22f611dc4148e9b00b111ae29e831b203e01840e18021200a31dc05b900908d6145a23bc519204e2b340728c6f0326008c10a8adb0a361a6c75f869d0cb2185415b844122f646b48cc43a5a0ae1262156c31b203e0fc4048835318a904a629e831b203e01840e18021200a31dc65c80b70251065e92587ca8047008c4078acd01ca064c4f89027074a20a402cc87d1715008e0118519159a064c40780e513e209e415b8c6f204e2b6c759822f232e146c34e8659032e392c1e182ad007a010c02c419796923c1c2c44059943a38147078dbf01e200cc0bc8d1f1b22065c04b8058855b3c148a382c9200a36ca09cce471c920ba468f4023901e2b34072819313e2146413c82b718de110429e84f9228e3c1410c813917ba0ab423b846f045e32ec5528341069633548d48e4d1b22383c7248dfb1ca2008c0af804f1e9f07e42e44e9d8a9e079a4f8d24d00860b62407cacd18de11049308e9d206643322cacc6f058b146410ac4990882203a0c9cacd01ca0adc6378441204e14649309197042a415c46f82c3058a407c254846f03262a942ca8ec5171516567a785951311064e22084f9227a064c8044215959a039415b902713e2148434e865924da49d44704193842a064a93ad05f06fa2402936c84f20be212a4fec96920be25b2430c861139e473c4e049ed93fa27b27cbc31b203e0d1c7cb5261959a3ac663785190931068e68f8e0f1c92381475881a29d373a6c2dc49538d4a18ac34e8615124e24fc8818952832731bc8cb8192855b145c15652158afa207a8d6c4fd159a2d6494984a90946407c0db9215047608fc8d68840a42b24bc495893323f70ec482f51ad823e246a50ec3c90fee46b22cac5951439468e1f783e68813058c20443a58b120e942dc4bdd8a7a11045ee4f8d893211622f7c4b123c506ee2f78f8d037543261a383450add42461a59090a16f12d42b75067888e49b282bc4410a2a12c4936505586920d44252480f8a2a12c48199215101d40ce25891ff245d40760db830918653e2e28a84b11f16203a7f7c5771e553e2e7c58ef8915f3fbc4578369116102ee27880baa0070c6c1f891fb07d213bc2af901e9fdf0d9c1b288ba97c743245f141b18362465c8334fc987de10342ba8117086d3e2e1ec90d29eef0fe47c54d5b896209dc84c4a9f953e356a795cf770696203a6eac35f1ba92f967958fc897bb0ab422d4bd397a62f747e18be497f72fec1bd4d399a72257a7afc34d0ad13b2678084a68b1b10942e3455d89ca157425040598b1a016218fc31f034b12d4250402980520692156c2ad20ad38862b1905487770f1c1dd4aeb86b23fba54fcec924512a2e2448aea904320845458a9e97e70ff42548c7096bf09f41254aa5969216242ca8aa496570b4c1d38e5e802309e40084b21a16e2fca57ec46308c23882574c53f200520865958b5f04ca2ba22c4cb210b1209bc4108afc9d372a941d88b4996922a669308a98977b2ef45b84e8d8a7a154240fc53f24e900460088413103e3a326d9c3231b6537862038de89a8f0c642534d3d8696434a58dcb1b1bc134e62488d1085ef1a1c7af82f39a7a0bcc18182f705fa34e2175d1a3203a0bac8194d3d85e634f417c82f11a8d34f669e82ff1d3537de00e82cc9be70d644b74d139bee37cc6894d45896e15aa69dd2a712b90bce69d8d4505e60bd46a44d459a8a0bec75452ad86a2434a81fceb1207d201e1ac8806a5570d24954c35119754a9e2028966a32f47fc34c91e2a07b465c68a47f98ff240f286ac57b21a9411e70c80f71bbd404e82390129ccb4a9c23184651cc94a9e70984611c3d4a9600c82daa07f397c81f8d26a32f384c1748e168017002c2514e9d869211c465d45b39d3216cc0054e9998a2128a69dce9d1d320c0469d4cb7858e07a24ddc9a7130632dc4dd50a386720fea6f4ce4d1bd2088c70d4d378d0e3d92001c027004a000a5cccd37173140ce80e9032a07b1eec1d38994a04724ec39f82dd0fd534468cb90a2971b34445c690231a493ac67588d2505ca348a758c2ed2079390e7218eb11c82131475450a39a5639b41748e62a1270d3c1a89116a0274a9472b4c07922e037c4bd4bff891e3f525c6d01305ba34825c3cbe9072e301a5becbff170e2df41cb8b8c97ff424c851839917fd424e8498be2a54b349c1718e5e81a7011c40b801d01a5445629f83f318293d0e5a2839b1699060e8948fdb190e2a1c0c18049055247c459c90e6959b2b344914cb38762) (ReplayFast.packedGroup 6 0x5b406a81ef0fe92a560f98a95167637a2073c3510d5215e421b83f5037e2a6c63384b901ce3b544aa83f707ea153c5714cb791c244643cf4ae383d231d422a868783ce237a073c579086e0fbc1fa83f70a9e1a1c2988c3d12b213a47598f0501ce4874571816d04fa453c3274ae392b22b8c3cac79512ad2b8e6db895b080e259a54dc579086e0fd44484a81a536244a354c579086e0fd41a883f721d21abc7d3854f0d51224665b895e8d531aa40f489548d5340c43578ed518ea0b1c22a84b503ce280a353d1eb1121193e2dc85f79bda37ba2e9c4df1ab9121673c84bf20dd120620286a91acd03ae8928f4b05b60d0c00e80eb1a2508e68138a9a844736cc1f241ad8032019c0ae82230032019c29d853d0a82007400f81ad047212e4240827f08e202548d48347204508e60d682230032019c27584e3003a007c2e9902f15c60d248d48a9d090a1cfc17082388ba7006403381ad044614ec2a086771eaa2a3c27584e30032007400f8309069246a454e84850e7e130c11cc2df0ba21a9c4ee41ad803e06b2111c01900ce007c0d6815d0a7614f42a0801d003e187413f81d10ba6193c79785d70472039c54082230bed3d567aa80949933326465051bb84ba13e429d85771d952cf62bc91ba8a6f144c29b4b3b967a101c6b18b3aa32f144c8cb5247887e123c289868f226d48f68ef8958a44f475c3e75223832a1f8a833d22f23fe419a838d071201928f60cd8130946f28dc51e510f8336066401040038006016a624c4051891094e89e8252857b1eec3d28f7d0f410a7e2d48633053e0af22f6c1790bda48f287bc04900863ef2175c2f306860baa7cbc3a121ed3aee13a879697fb2ff418d9187221d0ab61f882ad1f2d33ae35b87ce98030e5c2028ceb1acd2e2e1a483431e960cda5c4c2570a8213e455384411f3a071484d8b8b180244f41288b5f1d762e2290bc279012947be2be8ec789f23b1a8f5c0c7159d47868848956a3ab473c4ab51cb8c5a41b23eac5c10c6e0e343ea8b0ea38b453477651b7978a2aec1358b3e9be30e741d1897e9bdb37b46f851b5884a04cc8d14667880e199a6fbc0151bed46b648880df128d449689282daa32f123c2994ab9840e079a43bc01d010a21dc55c4fe1888a3f827afceb31ebd46461ac8ffc9fc303947de445da19600840cd845c888b11140cc845a9e6710047998dba9e9b3d341d084bd1fc1461629f83f121dd45fe27b853b0ae63b3a8bdc4411f2d45e68e285589e2714f47895115856e0654072510f8882039418d8ec8a217110400550f3895243b6220901ea1a7100467150cd880a338a856c2af1e96115a671c41919c61412467c8cf14f6031c5f550a5a3520cea84cc1d9067941f61918db31c9119ee1078507023e0da47738fc3095219c433a867b0c3610e48ea505b856e3f7a82bc0c7130d40e61cb83ab12b140ce2838990a0070d8c9244f8589523daa205c11f23950c4e205831318a90c6618c918699930b1c5cc4a7786b22a92536ccc91acd298e53b8a6d14c52eb665c831b1b652e6e5d68b9a9edb12cc23e4191862a0642235c46b1ed30e6c1d8895897a32f4474c4f5f9e8e046a77dc1c1243d3a6e1a1833881030fe404090a49d0f070c8fb400589660012728c12b1df536ce1a984a09b2336cc2778d9097fb0fe429e825917fa443c6d94bfd825e400a5f1cbfd17c539261f9917f2369390e20891b69c470d2c7af4e05869e0d442b74dfb8926335a6dfc347069a2a1a6d9c31b22f1364680f83532445356e00f90ac9a8f067c3f14d43896a491a684c11f1ed131de74384691c452fce0e284b5062a1292041c257038a0b645c5808304fa30021b6c11f06d92f7604182cc968f435c5f98c829417248c5a38a0a954f0c6c0488f1b09de2a9a44ccb15239e22625afc1c516bd2ea601188ab14a62ebc65e8ba083133afc3058188973f098c0fe85908453459c6ad40dd841a3e1c11480bd01b911368618916863f113418f4b8b889a351a561c53d1a852ae61fc92268297059c0a54aa7a3d64782070c15b01c12a962838d08943b485c1a6835313fb139c8c249f1a216434a4f6c3b10325270e0e283e120f9254e106820f121d22a694f8904910712c484c4863a24e2e82414d12717d1203e8de8ba08fc7008c4b847979e3616561a691328a2f09747b6829c874b0974574427184be4452120c2710f2d01168c48044834f13e422c84eb0aa1068e1e18e428047068c55f90270346039415b8241004616545618fb90d3a19645598ab715720eb482f4023848214f4011851907e6145c0d383a52511145e01181a307e6039415b853d09f209742a8857715862acc8f78ab48483110429e81a30046409c27c8f130a2e069c12f881d24a606dc12045179686237a120c911121e23cc8688926834f27440d1c975034e03940d190271ffe0adc28182410a39069e46f81a3034e008c12f91150a320e920d3c02311be0fcc81385030a3a2d0c27c8ef9034d090634e865913f9069e34e8615125a069c4bc41a380461f8c46f84f90046097c929824107ee140c81385190a7a2d0c77b851d0d363afc13c844101ca31bc117919712a6416c94984a909420d241a08f470345134e19084a08483008c3f188df09f2008c12f9253204e140c28d83f70a7a2d0c789928904f21464117895320b610cc72542138426))) (q (q (ReplayFast.packedGroup 6 0x385c21881710052385c0698d8100f634540128097027a0d0c1a08e131c2a01e415285a501e718b418640dba3560562069c0f101e6324468a4029805203c4648802901a6036c6dc40d381e2034c68a40f381e2036c6dc80d381e6034a06dc0f106b500a60918ddf0052386482380f51a2a3bcc6dc40298aba38440918ddf01e2327464f80691a2a03cc6dc802902de05d40a88153176d00a6078855d1c22048c6ef80691a2a03cc6dc8047005205ac06d402980520a6c0918ddf193a03c42ae8e1100d234540798db9193e33dc0b8402981e200a4069c0ed1bbd00a6014813d1b0203c42ae8e1100d23454012809b01e636e40a880d31c3a0c04622926881a7034c266ce0d06a2148a069cd151b020d5c709903d01a6205c24a82a908be18fc70a40d388aa079c46e402981e2157470880691a2a38346c08357098a133470f8e1d06a2384c81e85d11bbe03cc6dc80d308aa00a22e8c0f11f9e1e546dc45a19c32411c07c85b51b711576078855d05ea01ac68a455d80f634546c0855d0b521a422aec55d1a2911b623682da8aff03a46ef407b81e201aa014ce0d1c0600a47e2807a8abb167c6aa45458b6a377a292c4c51c2d148e2628e1e805334540148e028a1b131470644eb8ae6144413b856a89c313dc8b4447b895241c20a6c31b203e2eb46d984df07d20d1c0a68e8c86e73d2463c837288bb143413584ab2015114e27c8eca816f0c6c80f84ef016d10d61a58345150d0d7e0ac8355836e439219fc12f09c10c6689481fd216108e66c888ec83df065491941ed8a260f220d3c5130a61060e42588fd01821eb205cc011005e02e412d8ec702e102e622c84e518de08b45668533137901f61cc901680bb03c40cb402f89d6426c008802f08b2115c02e88b70662059433b893b099a174202ec06709d6138c29d853d0ba2357c1848349064e2a7449d834d05ce11ec5c98a8e805f14f42a080b9005e06640e8402f8a8214f405c87d100223d8c640854709d6116c7a392090bf21874027805d03ce17a4817802f064e0d3403e893b151e057c7a7405d8a8214f43e8861d009e14fc02e833103aa235449d8677014207ac2628a8f06a20d4c3f589e7054a3b840af8c18817313ac2a3853f0a7a02e40f2845b03be01740f640b98a8a115419f80b906823d8404a40b98a8a115419b80b902ca0d3454740b9802222dc7c085a10ced02de1fc8a87068a0f92008c011030602e40d380cf016e05d205cc0b90882426c8878e87004102e616183188023060c5a1887704be0fe40428159030602dc29e8441213613e47468b43034e00442bf81292076341c05c84f5062a157205bc18307f213e412f8e8d0a7a021421a8fdc8023097c1fc808502b2060c29e84f91d1a2d0c22081a722fe356411c8871016602e409680b71f0213d42928523023607bc3fe80108307069c04283f904be0d5464382c30d52060c1aa8c870586033c11c4355834e0d7c1aa90cb08ba060c1aa87d722fe069c04283f904be13e40678159016604ac05c80b71f7a09ec7bb8341012a114c76584f50fea148c41147d786aa060c0b487f50fae0fe478547f583060fe40d3808504be042c354c15910e2443c354812b040e2dac7ed47d786aa1f5c0c1816907f2021412f845d019e056405983c302351f5e0d3835f8d5221c21aac18302d202141fc82c32405060e1aa835f06aa13e412f9253034e081c13e818286ab069c0ba4239834e443c43841a7834e1aa41fc80852252097c27c8167052a13ac7df8f1108b6006c57d8158834f1f5c04283f904be432c8ca845d047200546a781a705222ce211cc1670fae0fe427c8ef91f420d547ed829505360a5c6df84e309d6174454781ed0a660d2423d823886ab02148ca819b21961f5c1fc81d309f20d545b591e516711f5e1fc84f9010a097c74683151fba0d1c65d46a988aa3dda343d1bd0bfe3c8c7ca8c7d203a322a33dc67b017a2da42ff86011f2a18949068c2e8cf70fe4042825f1dea0562327d0f30ab108f6200811f047916e60e2910a88df13e478943cf99ba46ca125c4ef0559080e4d2820310a6263c1e78d6722aa26c425489af18c6476449b89050cf6266c18d8970840726944c7824b134a263c2028507040626cc4b8846f1ace45544d884a9135e318c184831b13360da48b084c11f2d11be4d9898f134a1acc34f87d2879f263c4d286b50cf21014125841a8407080c4b8424b872e2602101c9a5131e26044d8917f136a10141fc825f23ea253410186571d7e359c7d887cf0952098c8998936840702141b283971e0e0adc7ef918713360c241e741cb864e0b1a073c8b31592072c52e401d803a337c0738579003a10dc29c85790a6a11bc7c084e507ea0fdc03584951ebe116a00ec0e706a240fc07385390af214d423786a9086e153c1fb83f507de0d4427484b9003a13942dc824b12b2080c0b6828f01aa07bc40187d71bc21fea101c20304fa2d7c32745b9897206d4005401da18a03b4077816d002a0074782914f1f6a07a42dc89591c9a391c1c08e4a8497039c29c85790a6a11bc272843707ea0fdc2a7824b092a116c63a8686849715e4073853906a210dc1fa87f503d2092c4ac47f588aa0b1a125c6a901ce14e42bc853508de12e427484e706a210dc1fa83f70a9e1fd40f985f7152a16e412581c513f209ac4e747f584fa) (ReplayFast.packedGroup 6 0x2940018e151c260a94012903d068a386c587808da4ba170a044cd151bbe384c1c68e1b01120d1481e4089812636e401380031c2a384c1528025068a385c04f805b01e6166a03ac3451c2d00c60018e15004a00ac2cd800d8c5a0032016c63d0c823bbc2d1808f234d000e1a08e17005a00c403a8031011600940018e1101123454015859b0b822c3c084408b812636e405180a50afd02260448d81006204546484089800600c4644808906923f5a044c0930062000c6dc80891bf204fc6448d151c2200d406b4089868200c401b8ddf0696386c0498db9014a000c70880251c2e00b416e8b0f071a172c3208c36800700c40498db9004a33546c083491c260d0470b800f013604fc6fc8a931a2a40f4001859b006e377c3ea8108806f02cc0744031812e36040508037006233447084031806204f4050808b1bf20d2c70d80931b72029c04b8d811c32009460b808d0b7500c601880971b02028401b834b1c3638640498db9004a0224194832d1c2e3844178841706ea02b41df838301563b8c6ef40ad812636e4334808d8b82354c0464031812e360405080370696386c70c80931b72384c1c0803101120ca41968e171c2249bc91d82be80630d2c70d8e191c260e0405080931b72022c6fc80a7004a04f40568e110162385c018895881430d2c70d830901b20d0470b408d80ca377a045c109012e36040a4808b012e360418483411c2e036470c80931b7231641968e1106ea212a045c0971b020c241a08e1701b2386420b80931b7204f462c832d1c2200d41ba82f101160d7432986330581022e1a08e171c32025c6c0813d0612036462c832d1c220bc40498db9006a17ac20b811d004a023404580a11c1a03fc0ea88b71bbe382c701838302f610241b58fe681b3345404f80d8812f0c240808097021104061a48e191c26048c70880b11c2e0b9408041239c26386466f8ddf012636e416f812302020d1470d41239aa63bc46a841019c2638640498db9004a385c007809b027a04fc6fc80ff1bbe0d2c70d8417020104261a58e1a82031f5432840ffa3ce376c77180b3243a330a04bcd15012e036670c8e15012636e468a8027004a0d0470b82ff082e02ba03bcc8f00b500c6172802d8692384a007c031001e00940498db9005a385c70c80771e8e345203bc2ff00ed00c670b809b012636e40168025006234545948ee480eb17946ef40319526003e70b8075004a38446238d15001e0b741788e131c320d2419c80ab022a201a007ce171c2200946238d15012636e4016800f1c3200c470980ab022a0f12018c29f1f05003e7c185a90b7e026c1ba8c17001e00c206bc02500ed02c6154803d20a502b66a8915f182d02ae70b80ab015a3872055c0ab1662385c1a483511c3e3d2c64e8c9f098a383405883cb058e4aa4011848f178d02c6153804305920fd414a8206815f06f402d40ad89820d4470f40ab8156384420a8e170a46322468a40ab8156377c7088e171c320bc40498db906ea0d245b983831c362db421183368157337c7088e17082a148c68a40938156384409180d50212345404981251c2d024e04983431c25024e0578e190156384416f85b50126377a055c0ff1c2602bc70c8f471a2a0bb405780b11c2e3d1c68a81232472360407f8e13008e38640128d570b36170406c80ab015a377c6fc8387015102c607f8e13015e3864091802505ca02c4329859f020238540a98d811aae035a0a9c32d0b6102c607f8e13015e386417280b1082a3bcc68a809f06b904060578e1905ca3e248f483870a8903fe02380af1c3203fc68a80630202377c2ae83431c2e0a6c4ac40ff82b603fc6c08025015e386417f8f6481ff02bc70c8123004a48e470b81531a2a027c17f80ff024648e470b80af1c3202c420a809f05fe0d720adc3431c2d02be058815b015e09b470882a723720f2e1fa8d4a84db02c41e58d61024a3452057c0b107960d5c05881230b620fd40ad80af06920cda057c26d024600fc0ad82a724b63d2c057901884db02c409185b107ea44bc64e8c9f086607720adc0b11ac2345420a815b1c2e033e81e809f06ba033c32941bda4e6168a0adc4310161049605884150a45048e0918ef3027a02c40a3816b1bf2151468a8097009601b40928d15012e1694772412582b600942e081bd0c922c14092826d046e09dc70743cb8862385a0dcd11f14c5048e0a78d8081ff2cbc32940cf9a2a009459740b19fc638645c780b11c221abc06783451c2e3bcc20983cb004a3454015859b0c5a41b41a58e14819f033c70d40d79de63452067ce190162384477985b51a2a377c17c838312b102c602380b11c263f8c70c80d71c360e0406740d79fc638643fe80b11c260d1470b82e512b20e1c07f8dde819f256417681228163011c64e8c9f164e033c92d8f4b087e46242898b8f21fd02be05880af054e327464f846c819f011c59382a70592004406b8c79019e011c5938025037211043dc41b9808e2c9c1538c9d193e462422c847505b5035e0238b27054e0b2401080d7021a00442c283511c3e05dc1028e031c1a06e46c083310a49161670c8b311c3a3d1c68a830323a115761c1834f1c35148e012835b8056168c32a858485370bc417f8e111a2a054e023806682a3122441c412380ce3452069c2ed0053323c6ab402580f634542d080f10052)) (q (ReplayFast.packedGroup 6 0xab206ecd09080232d206dc48f034d03661fa8ca481af309c11040cfa2b61162066c3991cbd032e3538a32816b14047be40b3855e116a058c44308b502be0eb8fcc815b047c34340ab9cca1f92054c9bb12c1029e25991d88147065410f40a181860304514409f823e106c0a18403050a0a1c1338c5e811b13e477b408b97fa1e6a043c0110471019613e913280b7016c474805f145e2b2456b8cbd073622348228085195205a4572405b811a01942818af90a3e1a7435286010c56027c242808b120a140c28f86a50c562b34474902b17e6021c132805b0505027e5208b45239e227a049c26b16a221f2046c06511d2017c046816917c102360428acd0a06147c34e86590cde024c52e80750119024e281851f0d4a18ac34e86150c020214566902b2036496405e819500ee0b64581408d94d229c482d8f0680cb017c0b3805f01260194046808a812705b45f0408d8a062414474805f0a3e40ac828869d0c2a2fcc043808d02da140c28f869d0cde40ac049809b818e214a049c8b3179a25fc7e18bd6811b15dc12d83f124160c6c12583eb09ba0d54253408b94f6233c8154087962e031c44d406591d2017c0b6820280bf017c4e5805f00ca294a03ac36725190196032805f0f9a242452e8a7b076a32b434e865900ea1e647bc8a6880eb0ed4656869d0cde196427e808500ea29c405b8fdf09520adc583900306ed01d61da8fbb06ce4a0a032c05f14ba1f340328879179629a2032c05f14a624244e58085086a12d418a92791baa15dc0ba405f80ea021c046808b00be2fcc032408b810e01d404980650752022c05e8799012e20ec8938bea812f1fa465681950d3a185403b409381260ef45bc91270ffd024e046808700ea024c04b80e71029025e0468075010e07148fb819520362b22049d127218620ec05e8799154e32b4417869d06ce19643378ab106ed0236414883680bf0ea404580bd00be1e62045d02b0899017e03a8087041e0ea402f8195043618243528089a04e148202fc3a900ee44a430b861503fa1a7c31282870a3e017c27d8fa8810f1f048938a0c80ef0fe412f808506be47da03ac863101101963f69127162d017e5208b45224e1fc202dc4c9194501461fa82b08097491c9004037823e3eb201ac4891eb100c61f9833e805b010c593402b87ea0fdc5d44027a3821f4a006c00d1cda36647178dff1bd6026c0f880e0804b38a475684691d41003e71584651d45001e25589b68007001c708800d1a2a003c0018e15004a0d0c1a78e171c360bd4015835b12b2166c1ff91ca800f003468a800f0686385c1a78e1b000e386417f84170119001e007802d06a23d2c2f2800f069e386c1a18e171c3e117c6ef8027000e1432013c163001a345404f8e1f0096000c70a80731c1607d47f58fcb0cd617142578407061d001e70f800f069e386c6ef8163001a34540498db9004e012c61c8e0f03f6001c2e48d80805b00c40168e17001e0d4470f800d1a2a000c70a802512b20d3c17f8e1b1c32022c1e281071bbe058c76f84cd03f6081c1478e0e806300b4055800e801b3d1c6448e19005a385c0018e15012636e4708803505420bc41ba82bb001a18ba016c343001f00b466f800f006e00b470980931a2a00c41768fd71c32041c218901100a2016c19780da80b7003c68a80311c260bb470c843106c10146218833106c100c60498db9004e00c40018e151c26009402f91e8801f003c0168cdf2079003e01b813d001e360470b802d00b6027c028405b800638540188e1323d219042d18037027a003c6c0802d012636e4012919d00a3019468a4037806200b470980031c2a024c6dc8025006e385c0288ee31a2a40f4013809f00ed0146016841519be00dc70b80cf1a2900de018802d1c26000c70a80931b72009401b84150862386407681031a2a034c1768d8123d248e431e8e110c623b5a01bc031005a000c70a8e13054a024c6dc80251dc605c468a81071c32034c1768d8105aa48e42f382bf1c2100c670980371c320e0470d80751c2600dc70c802d0112025c7718d1505da024c6dc802702e205cc1bf838500063854152805100e6009464f8031013e0234708805b07420e5c2cd859d0c6e169c2de82d701de33fc00a80a31bf216040668c43087a08446c084d90d2a3fd404385ff0c1a43bc06e8ace812f384c01b8e190702386c0168415084e385c172808d19be3452046c0931b720094013809f015d00de044802d000638540498db9004a03a40838037016a09cc6fc8e1b07da0f341204089805a1794016808902ce03b2044c0891c2638641c08e1b011a04f4016800302ea3fa40778cff0146025c1f983ea812f38641c08e1b06fe0e1468a82ed012636e401380031c2a0a940288073004a104c1a286af1c2e06e404f805b0b36167431b85810b7a0b5c21e82110196136434a8397073617fc30680dd15cd023609e8c9d193e109c214800f02aa3602044ccdf005b384c6ef802d01120e1c6448e188113000c70a8e13054a0234044408f84920742044c0031c2a384c6ef82a5005a024c6dc80a500a201cc0128c9d193e2c3c05492371c3637e47078f811c0600cc186864d0b0e05dc0bd8e0b19fa31ec1248cfb051e0a241488411026e05540f3402d9bbe384c0018e15012636e40128d15004e0224047802d23d1023e0498db91bbe) (ReplayFast.packedGroup 6 0x4f41f8831b055a13bc27884e519720d142fd4273837214f4133823d04da10544dc844704e60fc418d8f6b175a12a426f84e709e617ec5c78357090109ce136840504e61ac46b48aee84e709b43378fc31825099e11e824112bd08f60dc823d04de09b4202841504ce0d64120839f09021064254867f0c0219bc7e18273052243b48388ae0852324248de8faf032a48045f642738cde18041398909237a2fc2139d0ed14ea46f45e94267837208f4137826d080a141c13386b122aa155c2548aaf088243b42518cbb036e0d24555811f1f8619d430d8c8b149640345244267837208f4134826d0c0219bc7e18273237a099a139c66f1f8606e411e826d046e09cc51b423d880a141c11e916c84e7292c5239185138108f67d886b70c561ac411e826d072e0e7c8d28267966e2dd45bf918513dd06e60dc922704cd06e60dc9227167d06e609e81b9080a0d641cf84190cfe18044078a5284cf09cc09e826705222cd41ac839f090211ec5a0429184ce144c24784150af6455c7ea427384da101420a8b71177a0e7c20c867f0c02295c8de8ba684db10142638f4c84cf099c1368b6f22aa1ac43008a45237a2db2136c267080a0d64120839f083219fc3008a55237a2e8a133c8ad114609061cf824081c31104070424b84be3a32124c5030d3e091e813851c847309bc85a42358306030c062883e821304243da421187ee4a22084c21109f208d42ba87ab07ea0424652879e8213042411c87bb0f5e05ec3d587a1091a1fe428087a5057a40b40ca923510e21e7a11ac23504731ee410887a102121eec0bd848d0ff211bc3c881930f5908d63de81090f7605ec24687af046a08e412387b709324aac93d424782121eec0bd87f90f461e9c73c90eb09521e948ec879e84732b343dd41098f56042402587b68213084408487bd01fe1ec40bd83f508be2e2c3d687af07320b4c27c85110a7615e43d0879f240e329411c92351ea61e92084c7ab04220fd40bd87af0f5a0e64084848f0f6e2e2c169879f0473084403587eb240e035491a8dd30a5e370a084c2110af204243d7817b073208441fa85530f6e42b4169848b09563a9c25c844101c2199c3d8421184221eac3c887b30f5a1ebc1cb823904921edc0bd87ad04721ecc3dc8441048d09269008621032a0adc84b87a0848f0d641cb8ffd04820ff41ff87bd21d247343d8421184221eaa120c359219908e63d587a10f761ecc3d691090f220846008879e83f72154490929d130507d679b8f8683ab150488841bd87e2390a0d3c4330b1905062728e20818303040a0417b91f225640bd892b002a06f43d4401592be07544ae8957207225640bd892b002a069c4b38167128209a462484cb1549069e00a81a707f225520d3c1a70ae614ec0fa801483ab00540d3857907ee07544b3853b12be07d694488dc83ab05ec49588f9002a05a40b587a9128233e40628956837b3dd44ab40fba00e173407d417b82f6237200ac01512ce06e44a0884712262a0447c8957239e17fc3008ebf0c4a308486b41b9834e23e40dc8957037a0f044ac87a91d0a244a0dec959002a259c4ae884711f2255c06381b9072a141c69d8cf30cae196475f867f21e106e60d381b9059e25844ac8913108e23e400a8967095606f44ae8d670d6218048ea41bd82da06e60d3857b24d6257446e825b12be25540178ec6802b06e447c801512ba069c28888470fde24ac4ab80c7247906e64ab88f9122600544ae8847128242cc26590a712b1005647c895f034e211c00a895b12aa23744b18bf312ae02b449541a792aa05de4af896502ee23e446e825b002200bc4238957221247bc4ae417791ba05dc4b38941034e2d4448941a792ca05dc4b38fb912822e0c495817b92be2d0c4b1417782f6211c0bb895d12ca257c94c88f911ba095c49589592432255a0b8c50304d605c20bbc41502ee05ee4af801111b905de4ae8965108e478447c4171a04e16420adcfb309ad054e7be8934829b047c9288cc680eb19643378074828712c48b384ea826724242548f9c8253144c247927e824b0c5c094412389f23be2003c007137d046e8968eb08213491c8124103818e25fa07fc69701fd005607f92a107de15d400a83c10a2a499c11684f7232e3294474410199ea0b8c67440ff881a15d41f780ff0202051c8fc83e909ce388a080c3ef081a15d408184e707ca440408080fe820703fc8108101821a035207fc0ff0202103487480150aea15bc25a8acd183d040607f8015081a15d41f78101068e0d341a88277086e32340b783c11f92045469c410181fe0fbc2068d0309ce0f941a491f9222e00542ba8d5d0682358c080811512be124466440ff89f20054206857507de03fc1f483e509ce15b42e38247103d03fe00a840d0aea0fbc1a691171a0615bc1a484e723f233fc67e91e3020604245668575045e03fc218811a821315d408a9100820710341a680150aea340c27391f9020305bc097926481ff10dc08a8b970932344200ac575002a10348a883ef02d60c4c62a83412286388c21b84e7236a31e45d48976802b10348a8857507de14fc12d8c1501fe05ac843810107ca0c841a681330ade006c00a9061051e074483a81e082030fbc2e98ef881ff10341f783e9069a27c2079c5d5143a15ba077c4b5244903a6898915281cf0d3c95640e1829a))))) (q (q (q (ReplayFast.packedGroup 6 0x35407d8103122e41dc7ba91190cbe243c10585e304aa0a3489c80c08207071c742897e81f7040c08440eb802a08ac0848063046a035405480eb01f6040e47980fd81be03b46da40fb802a08ac054806301d603ec06a8109046a31b407e83f521de2364742810881fb02a400a822b00c603ac07d810920ee197c30482351f0e245207dc1091096301c48b85af11f903ae00a822b021202a41d3817a80c7005411581090152018c0b58df08187142c287892080c7018c00a822b021202a447d891512d2083406f80c501f5018e12e801504560fe466d89dd0b06018a054c015045615ec084897b12d6030c12e80eb131e02a422940eb875e05ac4c640c3931e005411580d5109a23fc084897b123215ec06d80c3131a06cc07540c3802a08ac06a884d12d623fc084897b018a0fd406140eb818a3e1c30385cf075e16bc07e828d1a1903361d9817a81870054115810902f60ecc03581d51a1e254c69f82f505c637641a18dd281431f1c0508885018a21ba054c06b13b9005606688f3002a033447f4015802a05ec05480cd01861e84120816d1205030e06680a9018643540bd88ff01e2037c16983a701d637d42f88dd2819b0afc00a829f080e15ec76d90d5092a040c7a582a100d2033400a80a90186121c7c386050bfe164c75f8f45163e098c0f98357207e05ea0f9c4ab099e07f414e81f304ba095412d8eff13c645ec4f2429f8af643540818f4b05423b6c03480cd01520054255848712b240fc1ab829f0c0a17fc2c98ebf099e3d1458f81fd04c60a7412a825b13c10afe05480150a0a1ac4300829f819a030c7c340cd818602a408182a121aa3d2c066891302d6035480a8918819b43540818f4b002a02a414f80cd12250a7e86a8f4b056e02a40618959019a2b5482e8ac4819b0b4c066829e8543040c7a3857b02f6040c86a8f4b02da14d427182bf054240fa15fc17b01520054473824111c5005615f81030152030c86a86af1e960b0400a82c9059e300c5958832859f15ec35790d501860afc0818f4b0582005416480a90a6a138c1ac82cf10560ee47348361065e404466d42cf85a60e7c72f42c992b204245c880df0746379c2f88dc6802b0b0435780150592005416086af059e300c1cc897e859f00541cf83ab12f50b264ac8b91072e2e0200ac2c102060adc054857b1db6121c3578015135a265c1ac8aff0c8e107a160c0c302d60b040b680d51b8d0b06357816d10350afe3578926857b096c14e81d31d81040e2bd8edb21aa040c24a4203840626d2154c9b5040623a2081c6af21aa0aa40bd80c31f02040a154c17b20260d0c1a892ab1e82001c72d82f11cdd040e07280070972396c6e68e7505f23bcc69640a9a1aa040c4d382bf0af61abc86a80c3020602a415482bd0a6a13942748aad12b20b24131826f05822c22164cce116f50afe86a82bf13210b0612a8ec1053a06ac22d42bf86b21abc86a80c3020602a415e82bb073e120413184a91cd20d148d042bd981230745ca839f06b239a46e383431de6404a15dc39f14ed0aa686a89ae85430d8419790ee8153435415b81030d5e269c054818386b205ea081c103018643542bd853509ee060c1508abd1762280412d8b6f242a0e640fa8bb48543040c86a857b0a6a0c4450c89d902da3a143e1418397460c4450741038206435452f4103a1aa29ac06190d50d5e29f408186811205040e2bd90d50a6a139c06186af14fa28c4081816d10f628c43d080d501be3c741ce8db507fa10142038cff1206468c539410386ca030c0b58903080a33cc32b866102ce3c543d040c3818643544838103018643545d180c702060a8406190d502ce22b2081c2a1018643540b3818302da040a0c1c6af21aa030c1508167055210540c142a991a6031c5f74103820623220c1c2a102ce060c061857b0a6a139427390d50d5e101415480c7072e23445d690648553435406189828543030c2bd853509c6435427b861f054248147678a228543030c86a8ba3018a202a0c1c0c321aa2f3c86a80c314d6031c06288bf02ce2092061c0c312f6030c357898909560a84061813d030605b44bf84051ace1ad433c841b054b0e7c0bd42a18542030c42542a1818605ac0b3897f0f5a301c1d18b0a81870a8406280c701861abc3de816710b50a8606186af1219030e15082a902d620fc06182a485530a8406282a582da0422150c2a111fe031406382a105762132150c2a50542240a152c2a50af614d427d80c7017e032406282a90577059c08442a9841a21442558365072e10148aa824114da0e44358804d0d2a1b4421d42a5854a23cc15482bb122e031c44382bd0542222a15ec2bb11e6245c06380c502da1e4a15dc2a9054a05ac15d8ac5053f0a7c4bf42bb82d6059c15488f3054a03143ed82a10fb90aa647990d51596031c062888f02ce1f82152c6af146a224c3578a3502ce1f9c56842a18956300214fc24115510a6e5f1881902da2b3214acb6912690a46216808c84e7122454580df180905460a8883484cf11c41a79116828f051c06a423d971a05ea0dccfaf126903760dc80dd047a30445c3811f228a12f477341b981ba08f40dc826d183e2fa46768b63230a288206ec27305220374289823d12be0d641cf84810952419a06ec267047a303c4af8be706b20e7c06e429184e613dc0dc853d047a) (q (ReplayFast.packedGroup 6 0x1a243148557189e107200fc5090e5d006e1f886f500160b2412b82b10f0a10143bb400b8dea0024070801b003e002c11b82be803f1bbc00586e7003e1bb437c870b010b09ac037807307a63edc8d9401f8036002c4768d910dfd006e005801b003e01bc03886fd0df6051438540818e4609a4390401f8016006c383870b080a1c0a00dd1430016006c2b9853b061d006e28884f700e601b40388d8b1af2073400d90e91e520f7c78b8ac2803715cc288806d00e601c46c58d7909ee2f541858da9250a33fc6d08d6f071a1baa005c00b010202140688d79011e01cc03680711b1604ec00d81d123da01b40398d790bfa35bc6d4827b1b3a02dc1a8801f1b4102de039806d1b5202dc6d640d1811e0204005808509ee01b48a1834d069209ec0d781590bfa0b54683906b0a7a127c27a851301a21bc40da812d05ad007e1c6801e835f023c040911704f201b404280711b1e023c88b8d8d0102002c05b8d8682b3023c88b808100160214037806d1af635f405b8d74825b007c03680b71b4a0e346b840d180da367c6cd8d6d071a1dd43bc84010ee502de2aa801f0f120ffc3c0408f80160204042834b1dd213dc039806d18b635e409d8d0707be006c27a806d00e601c46c58353069e112c05b86f08103021406884e1011e0d2c04280d109c2097c04783f900de01b40408d7b02b20d341a48d7d1aee09f42da8d751ad615541c6877881030344270827d1df604ac04280d104be04b43e48081157104b62708341011f01cc03680711f56362c6bc914b0382023c1a38d9d1b5a0d146d485550f1d0346068807300da02140388d8b038a1d92068c0d10b2a1d92068d14304f902de62e81af1b05002e042806f00da01c4005812f198a35e46b981c11a9a05d4068831d0041002e0058085025a0c6c05b83471f5504b600580110f15002e12f84f7001615cc574400b810a01bc0368745001609ec1888d748017002c3b2401f8e921de413487388017021413d84f707e6092c0058017003e13bc1f18d41094212cc37881af00da01cc6ce82c10a5620845a48589072e369a00fc08507e6007c269825f00da01c422386f1025a079482a8d891b1e3d5c2348d7e825b111c37884f707e6092c039806d093e0f946d6834f1b4211846d5852d1b25007e039806d00e20c846c5849d0445002e0968c51003e00840e18eeb0966002a00fc12d18a2007c83e4085810a15cc0a48c81061f13dc0aa425184a2085c077430da10a1c7a074c731210a1c42042c085061a1d9c187875f00de01cc03880e90e890c3e0a4807f010a1d9412881c509e2085c5e8430d861a0214187874500de01c43b38735198e186c35b87cf0eb50c463b382690e690c3e0188764861b02143af40e98e6a1d747938cc68123314404840a780fe04ac0e280a7018216ca070c0e11ab203a490342d79b0a36c42348da285ab439c09d40e980da01c42a08c8105aa03a462942d59ee23202070c06d00e203846408f5d1ee2314a070c0e12315075606d88e881c305a407041458df2142453040e184b21ba437b86bb018a043437d4009801205ac07040e9a1ce3cba070c0090dea038437282c9002a0f0407481d5028903a6037806d0d8e1aec074870285933d8c64041d587ea43ba0a2c06f00da1b4c35f875b01d32f9465040e180121bd400a83c100de01b438b86c10daa0514392407d98fa19b4650400981c2075437a800900fa0b2436082c900e61da40748724859f0f1400a42c985921e84039871901d21c32164c07300de31f433a861b0ce2196c00a8395195e15ec27b8dcf018e421435e86b91fda1afa03ec07d0ee5043665f908480fb0024361871b0ed641dc32f860921c21ca2004c06f00da01f438d876b001248ac39d90850c321784650877d0eba46ec36c4009802a1dac3aa8773045615ec27b806d00e21e0420984050d261d7430c86b5210a3ec439d826304aa3fb414e810d0db2031c0048dbc80fb08ac2bd84f700de01b415086750bc6186c03e9085059e0b243b48ca10eb63fb436b42c9845615ec00a82a10cea186c84282cf245619bc33f83950592332c3b842c987fe0da4115857b002a0a8433a861b210a0b3c2f186710cca0e54037807300da3c9465082b705921bc479e81670da10b2627b86210dba3fb43b1407d854219c433287190e261c5c1ff807d05921c72167c2a10ce2199439b87390e660ffc03e873d0593465c37842a180de01cc63e8eb50ed1075607087870ef61dd41b4806f00e60f5448186750c36421449a922b0f121cac3ba8509002a0e54037807306d2101c1eb86710cb619941c7875712fe0b4c78486f1056e18843c140e18dea038415081d507e21d7a150c0e10af613dc15081d5074a0fc436942a183aa0fc438a875900de01b40638ca10bbe196c679875a81c3038437d91850e6903862bd84f701c20e94372806f00da421430c85e119420a82070c76f0af61d641f8918501c21c22160c07300da30b46c142bf8dfe138437d42a18da64614363429f838a3c6c2b084a4852b3adc34691c283e7101427e8610838f0fc477c418787ea47d202ac05502f503f614a890281f7150490b40c1889e0302075c1a1030e03060e1881c8153284489387c480c70d2474d401580c6005411581090152035411a80eb1be2030407e8840818303ac0548015045604246f88063046a) (ReplayFast.packedGroup 6 0x1224490400b8aee15ac25b84988013002c34e80650011002e30a807100fa002c00f873716861db2005c07d0cde01bc0398c7d00a2002c3be8071154e185400d400b80e601bc3378c7d0c2a1774038800b050201b43ae8715210a328439a80310da5014603e861500a201c438a90850259014600880711686014203ec6e90dfe1bdc039806f0cde31f438286150bba01c4036908519421bec6c886c680e3002400582811599019612380650011002e004800b00cb140c2808726801700240058246803f421438b401b8e3a421439e400b8d3a19bc30a801b00de01cc032807d0aee020409180851686014400f8271210a002a028c61500de01c4028870d04261c3a042c66f010a1dfc1f88764810b01bc039907e81031e2c38e90851d761cf203ec69d00ca002434d8ebf0c2a01f4396878b0f1a140c042873d038a02041318796810315647a28080810b01bc0388242810312a491786f080fb019434d8ebf00fa12a404089090e1a1c7c11c8b430e1d0206032869d0c2a42140408011003e2d0c3b240818d3a1774037806d0102420436f40818d3a2d0c028c615210a1774037806d00a101f604080650d3a185403e808481031104379407d8d3a185484285dd00de01b4040807d19421cdc64b876e810b01bc03889090e1a1c7c7ce82430e1d0206008801f192e1d9203ec6df1f3a1b32032c06f00121a7433786150bba01cc03687090df2019401186f70e0242146508c7d0df61b1c043870480cb1a74300819522261bda028c6cd19421cda00fc0110e69006e38886fd0e46002456687510036092430b80e917121d1200dc00900de01c45a180110e6202dc011400980121b8a005c71b18fa1c5a004c01b001601bc039806d00121c6c364871706ce3f9a004c01f0012006c028876b12fe0a843368c7e80a301bc0368ca100a2177c3948f19239d0146037807300da01f200fc0090036002c03780730db21b6c36a8c7d0ce23c640a2400980de01cc00485df0bb63c6479180510036002c36c871b0ed6031c7c387288013006c005806f00da002400f86d90e3632843b5400980160024037806d0d9e0344388401f80161b140378073003e014663e83d506d21da200fc6e90cea186c00f86f509ee01bc036807119421c3475b870f04ae30d438a401f8036002c037807300da007c3c080810dc1007e00f805100ca006c4bf877b00de01cc0368c7d0cea178c650890280a3019400d800900de01cc03680510e96021463e86750bc63284388408580121d1a028c08500ca04340708769021a0384037807300e231f41b38675029a178c0478050821b1bd42bc801b0ed604341fa875c821b006c37a84f7194a1cec38d80c702190386037807307ae19cc35a840706d201c40a68c8322e23b9c13184a922661c82028c6f500160b24037806d00a20384650871481c31bd400582c900a21d62047c2570e71021600d808500de01cc3bf83d70eed02163c586750c361bd42bc800b0592002403780710ea6331c3a082571d8e1d92032c00b0dbe02143398064810b006c00580850db1019600586cb00121b3c30c86b5011e435c2548064810b01bc03983d70dad007e00d800b0012007c36786e10db20214365401f803601bc039806d003e1e04040cfe706d21de200fc01b00de01cc00f8c7f0bb63c8c1e9871b0ed6031c85d8728803f006c004806f00e601b4388874b07a619d42f180d08037006c00f871f003e1bd4005800901fe1b24388890318fe178438b86291936020200fc00900de01b409d801f01c21d1c65080c71d25038609d86f502b215cc00f80e109ee002463f85df0bc23c643149113239e0a1c142819503fa098c874873704ae329476881e682b3007c09d801b18fe177c78c91cf0ee1007e00d81590276007c3c48c7f0bbe1dc432d80c719e61de200fc0e100361d0c12b86f500160b2400f415981fe1cac09d872518fe031c2ef865b19e61c9a09dc00b0d89038600d800b01c21b8407f86c90db604ec36a41458d96444c36b81950cb60d941cb916f1e0e10e415b845b0db904ee84286170cb6002c037807121561b5c0ca83971e0e0adc36e80e50dbd0386070806f00da051407f8903027625fa0a2c01b00de01b43b881450c321784650871e828b006c18640e180361bd4037807118fe176c7ca9085047e098c38b871f010331fc2f1868921d20ff490787188037002c004801b010203843678145154e1cc406e8748828b038400487448277326484240e180de01c40708c7f0bb63e546638ebf003604b45538b470e4104b639a8b430ec5038600d800b01c22a9c36940e180160204366808f0dae186c67540818dea13dc005800900de01b404086cf0e9a15e41f78ca50e621c4484286190bc2034665087468103006c37a800b0592020412b8aa7003e1d7a040c01b0016002406886cd0e721c3c28380e104d60202070c73500de01b439b8ca10bb61cf475f864e81a3006c068800b0d8a01bc0388cc70c361adc30c85e100da32843ac8b470e4903460378071198e186c35b91810de2006c38c8507105a3e1438a40b7832a42aa047c00b001201bc03886cd198e1b3a00dc0090036002c037806d00e21b7c3a08753198e18642f090811211006e00d8764803f0fbc158401b80121d4c37a83f100160b2412b82b10036007c36f878518fe176c2f185e11d7e))) (q (q (ReplayFast.packedGroup 6 0xa5c00f40b5810e14640b38231010e09742bb80b50539071e0de80870a3209d40b38efd051a071c25a8be1078e45da0e3c087037a059c14d828d0aee14ec28c83c719a63b3c5e041a58ad20d2c0d240c181820c7c01041bd82d6021e02d8ba9032a15dc0438f2b0a32484c5298f591575057e0b6805e816b096c1478297003e3ea2043c05b1781020602d8d4680171044043800b064227f4409400b8aee020404384ed1752065400580ff17c2022e529901b1575021e043808b00162f0204cd027175206547ac8aec81170fc477c84df0379021e0058a208103095413a8087082244ea005c0ff0a320f0c04580810aee13e41d285190132095413a808700150286484829b1415026614d80ff09f223b40e38023032a026427c81c7004606545d284831211022e04085190116008c927849881332e6c2438897114e02d4439408b8aee13e41d2808108aa022c4248081090e03fc2bb84f9074a065422a808b1736148434e86010132020422a808b11f502660c98faf13f62d0c100408181fe3ffc8138287088231bc0ca80810132018404240998882033c7e68c6e81030a1c63784f90aee096c09181c721963e2c5a18f570142074c0ec80810882033c802857709f20e9404c8e0107ba467c79f8cba813339046d780991c5a07ac0278441019e30f427c8281039a40242b38eaf02be06e2050c0a1050f0a1c2bb90cb09f2071c01182b1074a0ad415e828b1ce50af612d9276856b096c2bb8087082215b2158c1d104b615dc13a80871a8a3aaa143c287004640941f88b8b1d4a288c4fb82d314350a865058908850f0654484901b13b509fe8898faf150508de064902a815708dc712400f801e118c2308e26813f180405586590bba027c43f8a850326289204fcfaf145221bc04f8a2c84f73d1c0b28fe0813f027c82f42439242253c4c88939032a444c2ff8f950c16143c14a423f84d62c8a11bcafd18ed088e12c82b08433123c28984d6842714448ab8af4840b033c7e64201961a064c44b408d87ea00bc04641db8336426c011404589f201120e7c3b712fd0736782914704310026004858a8383002421d40138012004a0dcc009040106d672a84551c0d06be8f1849a831f111407281d082b314bc5c64153831e45340e841459336262c472891b1202268c29d8573042205ec427813512f904ee0bd8a7315c223145ec8135a39e031c86040df9202268c2888fb30f62266c00a804b123605ec1ca898b041a143c06f897d06ca401c331839305a62672098ce851eea2a22096cc0d118e44245ed407780ee166486f411b9eb22742086cfaf1eb22a2207ec257138503ce5d58ab7100a3a145ce40a381460392074c2e502f5038616f817a81a30b740bd40b7897216e413f40a1896a128c25284e51a7901f609a81cf0a2203fc03e8087014202dc3cb890b132a26ac42c8987018e477c6798a91213e197a05bc07d010e136c0e38511178d02862bb84db07e63a3420880f2811f14445c7408781fe3ffc26d807d038e1f8c0ca85110a2a13ec28f869d0c02021c93e91130035021e26d807d038e1f8c0ca808709f6007c04780a10aee02044848f7d162502ae0dc89028143136c0e387e303360fcc28882310aee139427484e71fee28f41ee83db211a409c2b783470226045c70282b508aa0bdc8ae8ddc811f01f426d81c70fc606540438511003e08c42bb851509f613a49098d5b011e3fdc09883db007615bc1a88347022e2242047ca531efa2c42043c4db0aee14ec2a8407d80fa021c2bb84db0a76458c50140878aee136c90587e3033e136c2bb8081896a14ec040856e810b27447ac88fa80fb14442bb84db00f9020665d83d90aa101f69058a0480e7444c065822080df054c4814051a0ae242a00fc01f001a15dc26d853b0aa203fc2bb851109f613a41f883f300a2274456087e3184a065415e851f0d3a180432c806f184e3ebc513406f81fa2ad46798ab280a30fcc07f85110a2a1394028848708b206545c7806f203649f2028c3f307e203fc2888b8f00a2065403785210d3a180488988fa80df26ac485899510b2261c063806480a314441f887e312ed007e48f800d01fe14540d985110926484c91680ed020e2e3c739400d8a2a06cc28884fb001a05b4076801f2426124c91689250fbe2b7c51790db1591007e2bb829d001a05b4288853b00a22654037801f040901be084890b041a44644c340518aee003429d829d0a2a05b407681b30a220814148808d003e437421190b70535007e0b5816d05221f6406a80a11b8d003628a851100a201bc0068903134a247400f89a680e30654758401f8912046c4d4400d80e2145428885770366014403783fd0ade0a7426d853b00fa12d42a88be3204e00342498073020e39ca006c57707fa15bc1a68e05068e059c07884e9003e0af40e981db026e00a47398107001900a622a90a2801b48b46f58e63001a399c6cc838d1a563444014407d8a2201bc81385110a2a12641dd4073a426124c9168adf0d062b5a038c577040a0a72037c9a113560ffc4ca40518a2a06cc0284065a3ba0882028c0510a2a26442bb85110a2a0192036cfaf126101460368051227e2662028c06d0d0615dc2888515093201444d3406d8aee144428a89b900cb1264028c0031c0a02ac2b18e7708ca398200fc5110a2a13947c6401b924a) (ReplayFast.packedGroup 6 0x2ea2036c059177501965a7888c80b3023c006853b08820114032807300b201b4437407380ca002c04782291d62065429d800d088201147ac883f00db002c04782290aea14641178eb109f203fc29d88fb07ea2d0c0ee8499026e36646e5813f1bfd0196047800b045240a202cc00b011e08a4758819500b2182435289210a3213fc00d851c80b33ebc1108b43184d009e9388f5912210036006811111f500360428065001a15d428a851109f6136c039802700da01640898fed1ed2048c0ca8f5a8247409c08dd01b1efa2732089c07300ca3da400680ff00ca01cc036808500b213ec037901b2056147c0ca80c70d3a0394457865919b101be86180c710b90166006806d010a01cc03285750a2a13ec29d821116863ac481481951eb23da402c90c280db01cc02d802780e601940368113004e0e6c50b402780e60194089839b00da002c042800d0aea136c0378027117a3d0c56b8b1d018e22e2089c06d00e60214006857509f6136c089806f004e2ea40ca8f992335044e03689fe81430654089406d80e6003429d857500da08440118195204e046a036c0730046065404280650a2a13ec050839b132200d45a1806d0c121a9483d40358046065401a89d08143008c0ca80a10227406c4e840a1804606545a1848320364a8c7be887e80e7144400680ff010a028428a80650aea139429d8499187a31bc06782b7250206547e6821100e6181c32e8bfb018e2162088c08509ca350a050c511178623a428880650a2a26e44af8ed32426044c00683f5171602841e484db186a0b4c7b980c71bae044473141138a222652050c39922c90216042808f80162b32032c51100ca261a038c25924a50196032800b13022b3428a80c100e201f64e28f5913a5019600689810a2a144427d807d00162b3403781b11d6208bc0018195011e147434e860100ca4a640eb84991c5e06ec88988fc811f2b34758927d0912090a032c51d0d3a180413f8a4e804f0fdc125400d80ca0034047802709f625144bf851501420306244848d16f5028628f86a30cf2107c26590ae804f02840608a5300ca030404780a1001a13ec28a851f0d36182c34e860115762efc5dc8761175e2cfc8e782371f0e009c8898113017e048c5d98c851622039e0738f20824732c41ff86110381030605088fb0142019427d808f0a3e1a7432c812306ee0adc06041238046065486c869c82272ea487e888c81cf476c8e140cb8c0219641bb90bf22250286032805b09f6023c032800d0a3e1a7432c80cb159a028406082b720be3c1c53391091176004450a40cb80ca003456680a1011e13ec28f869d0cb2420c15b805b01831444032800d159a14547a8406f89ca13a403740a189ca139c80f8563197101962888065121501be6498565192d019628889ab00ca14444bb406580fa01bc2888515011e02147ad819511de0044050806515b10286288820d132a087c42c40858a2226f203ec511130d01be28889b280cb2b3c0658064805305645cc400f801e25d2012cdf302f5003e7f78971001e12d48a18cba801f00a41b08441001626e45de849918de115c7ab8f4b096a003c0124029896a32ec22084f90aee14ec01491e50ad605042b740298846333c88b8498803f14ec94b400b801601bc2bb807d001a048c28c816d046214ec10880d5085a0a6c3ce8dc6801701f40378123001a00ac0cd853b0aee08440058b4302da021409b80d501da46bc060400d803e0034037807d04b600a40ca827a80530284813802912123ffc00685210d3a18047d7901b121d02867c0801e8053071c037401f80520a3c006806f00fa048c12d801f0046077c0f38335031d01667be8c26803f01bc03e8199003e003409185770142055c90d8e2300b20742050c01f001a01f4037819b0332096c0918519014207440f18e97066a0ccc07383c303d205da050c01f010b01bc2208577096a0692014c3d1003f01f4006802904b63bf400f402980de01f42728515010a096c09185190052078c24c8457066a0d84940829b014215940d140a18aee146428b9104805301bc2728515010a003428c8f67042a01bc03e800d09ca1454042800b1ece12d425081990246115c8f8832b07f601bc03e814b02450036037857700fa048c12d800b0a3209d475d902705361fbc27484e50a2a00347e090c91c0a08c484880f1010a074c0ec85170226045c0148daf1a6e3522042c5191f1901f6037807d2376021481380a0816b44245424085810a01bc05a81c79fde3ac20dec50309fe446c943888f13da2ab205ac06f088202d203ec07d00de13e42bb853b0046021450184411d92310477681c9250102d603e84f90016021e63c853b238a0dcc7e340858fde01f60378515010e3ac403e8f01250101f6042806f010e145427482750d0a3ac463c807c810b409c03791bb0046065404240878536409c0378a0323760a82037c06f1442021c2bb80b51d9a350a05acd4700df071c03780b5037a13942b28341094106f605a8275201e071a037c1c70aee01bc0de900f219106f63f7806f838e15dc0378275219101be0de82010536409c27d81cd038e0d5c00592230a361a6c330869d0c0201bc787912b1f5e28bc5388a6922a61e82100c167010d07360e38357037a021c813800b0536148434e86a30cf2107c605807512fd071e0e380b4803f)) (q (ReplayFast.packedGroup 6 0x2160bd848d139201644eb886706fa2822013c015004e0f0405080a3010a25f456f8e85105d028e0138bf9142a2eac12d8186810b006400a80270782037c05080a311622b1c408820d1f2217fc3058085173a2c54053c3f50bb1028e00c8027002a0f04050857b01e602341fa8fe502621efa050ca7114a202344e4402782f600541ca82cf045602840138a5b14ce29c45ff8a730482464448489a307fa47b2013c17b014200541ca83590146009c5fb88c30576120406e8263182212a45929133143d009e051817b059e0284013822b17fe262c34982410c0e23148e78ae08147262c167822b134614443f7817b0142009c2bd80a3232e230c9108b248147268c09d82cf0af6084c243817b01420d6401382d31ef60adc24a82cf0a221fbc0bd80a1004e00541ca80a31112488454440a3841a213c051899e804f08ac5eb8bc917fe2f640138241134502860bd890311822b744bf813517e9027e04f8b4d113e29048208944813f024c00d89b481072b340e28257049e020c16c80a71751023e2ff86011d7e18948c7855881173b148679183095a00cc2c740898912308a043c2f102f50176174817a80a70c040bd403d85de05ea00cc08709f213dc24d801900a64484625401989ba136c00c9241226d006600c805309f213dc1a8849719ea312c0b28f81068e00f200cc05302f613e427b805d092e484c6258f4700ce33a400c82db19ea0b7c682811919ad0176920805309f2137426d84f708fa44848398c4a80a701741a1805d0692153402980891a95014e920805302f613e427b82c7011e0bcc07883c3082a41cc680835b19d10176920805302f613e427b808b058e027c67a924305da0cc46828c6100ba0f2204fc4f9058e05ec27b830106060bbc6788cef07920cc4078819718ad022e029808b0201023e0bd84f70fee0f2467382fb1a09022e0458ce5187d022e17082ef1875022645a8336810f13e427b9072807b05ec2a684f91a02312c16e8ce9058e37dc31c803d21490216283826f1e5901b61fb806c80ef02f403b407d9e6212fc614406f8a763a240ba406d8a82088a01ad1d72301009e2bd853b09ee00d40138ba1141a3b3c4594035804e212c8dd8968804f05ec28887ef12fe0d6400a839512f624bc4708969230a422c4be401b811e006c4c0801b006a009c036925f10a5009e482801b806a002c037806d00fa3ac40ca8fff010a009c00d88d7041e40a485e4027804e23da042c93511ea406c05a887e803700d40378fff1d62065428c80852036083c00d90bc810b11040ed800b006a01b4037807d1ffe06c428c822f0006013c758819509f249f4290869d0d461a9433c862b21d6289c092809e80fb146401a853b0882003427c806f010a30cc1628c6f019e115c1598195056e2d0c89e8d6509ea0d8c5c7851f0d3a19641bb80c100f9021603781c5088214647588499040901be006806f011e12c42f791c7197501ce57b8c2680df01b401a88a880db01b4037808f11d201cc28c88e9042a023a039c44118de033c63c8fcd096a3a62037c259011e04f40058519168607148b3806f03ca3d5c2499211045e38bc6cc800303e205f42d58d2b007603aa037c07f04a204ac077406d811e01b4005800d096a09dc2b8406d80da00d403783fd251e2f8428f86a30cf2106c5dc406d80da023c20884b518e101be0368519011e110403780730636493c7648f5a80e701b4047844100de008c1908ec880df023c22082710022076c01181991c92157c1a58cba80db00d4036806f002201c601181951ffe022447d869d0c0209fa037c06d00de002c0388945154202147d14071810e121c037808f00e21a740394071810e121c036806f011e002c03886270d3e01ce75c91f3151501c60398070810f01b4037800b0a421a74352862b00e20214039c07315be01d455d408596aa01d459f40738c2a180412f807324b201d45384073811606548818b1080e318044a28ac914ba49645d0406f806a2f82036c8e9006a27cc81385210d36182c005806d128a01f44ef89d3138a140c79a8f21238600cc8ed406d8a42002c03689d713c643ac4f4406d8d3a196482f808f056e039400684f90882021a032c4b50321016e20c8aeb189901661d881ce806b00d402c805b0aea0fdc047824b001608a429d92890a3205a41198dfa80b715d41fb808f0496002c114853b251214640b4823302a203b41398c7280b300d407f805b204e0194036806f00b2287a037c0ff139101b607f805b1411019607f89d680b303fc0bd83b100b2002c569851d0d3a1804086869b0c163cd406489e301ce27a202dc8e100ca016c1b3806d0736016c047806f090e12342448a9f13e901be047808100ca016c28d869d0cb2417c15b80e5032a046c46b406d811e01b428e80810d3a11044ea89c71ed2032a036c08f090e122454f899080cb140428189d480b700d4040805989f201c201ac05900b600d202cc035011e15d429d8ec700160164130806524520914441406580b201944f79027037a147434e860110c101960478eb1091a01640ca807d032a12340de851d0d3a180402c83b111ae444c037403591f60164039806500da0e6c01a8697132101965d4819500ca406c1cd8bae80e701644fd406d81422ea202cc05900161464047822900da484c039805b14a501ce7ac819500b6) (ReplayFast.packedGroup 6 0x3e4c31d81b880e701bc12e853d0a82059c0398fbd002e43e2039c16719220482037c1671f4205741468095052e19dc1a0893b069a13145474069873205ea00ec3f50105006600e8425003100a605f82cc803300644748511206e14ec014828923de003a014c579003a144402580731e960f04034911700de05ec29d84d7045a11440149049003e01b42e34073803a0f0488b806f02f601cc297835100d62e32039c511206e2bd414684d6805305ec053835115f647f4014406f8862007600e8427085e495200cc06f222e0d1400c406f868e00668498018803f08d491a4019803e01bc03980190092007c8188455034203fc288853b01dd01ce0f4817a80df006400f864b0d5d007e00c83c11f4210c48498511084a40dc00f828904ae069a00fc53b003215e4216807301fe1444077817b182a00a416380491bee0fd48524019803e006400a82068033007c28883c102f601bc2a783f5084210ac88b91ed06a201ac1038029245600648a390f680df0184103401f81fe144429d801f03c23a742078ff9078247b4079913b00dd007e04c801f085e0076207801c813310b400fc01f078214ec04c83c1192214ec2bc821122fe0b1c21885110af21a5c0bd8495250a2e6200fc40f24a9007600e91168033006400f40f38032054a077c019238903ae00c921481cf00647f640df8032176206dc0190b6d02fe00c8634816b006476740a980320552053c0192311027e00c8ca481330064831408380323bda040c019031501ce00c81dc80c3006477c405f8032154202cc01909e900de7ce88f4806300c40158023006e0044566890902ce02a2018c05f004e00ac01180e5056e00dc008902702f601844e980730056409c0bd80e5056e017c0138061006e00c402c847712fd00c627e902708de00c44a240738056409c0bd80e5056e017c0138061004600dc008808280c30ec482691fa80bf006c56d90270a3a00ac011844100c200dc0088d91203e12a40db902702f61a7430a805f00e611bc4bf805900360d645098481140d01ce00d8b491d8a463202fc69d0cb200ac2208023175a0d8c07282b702f60ec41bb4037803205ec0158081204e008c01b8b4300be02641d880591f720fd42ec86a5128a08fc4e9405f8032008c220801b01ca0ab40138b43204e0adc290869d0d461a9432c86790c56417c4e98a1300e612144bf80a7128900de0158081204e006c07282b700be11ac290869d0c2a196404f802720be274c01b8a12813f11041568022806f219401b89de813305ec1d880838036284a02fc17b0056020481384410036008c156802700be0ec402c808d128a2d240418a4d114a2b441b68b188107409c43e405f805605ec040844101ca0adc0118c6f055a146402f81af036e020a02fc4410036409c01180e5055a148434e8659056e009c82f851906a2020c02f81b712fe30cc7a3808d064e08bc13c8b490271020e81385210d3a1964013905f0c2a006c011805f12fe02344a28b49016a463202fc5210d3a1964351867900bd02060bd8909130a409c1d8819310ad01d61f8802680e7006c6658a1280bf009c00d8ccb233100c628e823f0d49004e82c8012805700ac004c17b00be002404f888d145e32cc564400981e2006c09e8075128a1d3c5508a4116ca0ec4106807320561a7434d80bf0192180430a86590c1600c43f98b0321121ab4761859703f205fc0b1800880630ec4039869b1d7e1a7401889ea8013049c82f84070572002203ac01b00ea28bc53d8a5d04d60ec484e407591d2006c12f80750fe60204039869d0d4a180430a862b23360a0c0ca81fd03be06dc6178a8d047e2cb2040c01b07622fac58b848d011501d600d8acd00ea0ec45648503091a020c7ac4075803601cc34e869b0d4a3afc0188ac9047e2faa018cacd0062009c0e2836700ea2f1455d91b709a232aa039ccad160100ae040802b0016080a015c16b120a002c813802b15e2083428188cf208500ae00c802b204e15f412d8905119a02640509215004e036c7dc8f350d3a180430a803700e5036e576802b803215f412d8e8d07ea22ac00c857d04b63a340158195120a14640bd80db159241cc7ac40db8762120a06cc3611cb9032e245817a81830ee40bd4083832a41a45cf8082811709a404590d0804f266c4728027002225b2051c397154901de03b8318810b09ac301402791ca030405180270af22682013c0a3004e02844b64027804e252404280c1134102164cd80a3010a0f0406d899d126600d40a24085810a0422060c0271292240400d89a315a603041358bdf11123da488340c1848e02d634d86a51d7e18ac61091be810b266c078899f11ca2d0c04240a39202028c4cc884f02f60d6405a841f0cfe180449991bd12f902d61cf898a8147266448d884f004e028c51f8945018e42845a540a38146213c48d8901016a18048e78bd7109e246c0518901016a18048e78bdb1686239205ac6250cfe0a14131826b134605ec87483591fa1028e4278027014628fc5ab8b5322122512051c0a31236024c4d040a39346006c4d040a180320362042c10913162404098897c804f009c04289a0801b00343f74085920225b4042899b0016268c0469027025a3ee434e86150c0211045a1881d02f606dc02c80a104762262050c88903262b1a042c08513922824893816d0f7d)))) (q (q (q (ReplayFast.packedGroup 6 0x18400740eb805e488450740d9811a00dc0c1802f041e0364004802f002a0e5447088ed043e445404c40d98012040400a8395011a00dc0c1908b21260184004801901b100de00480eb006e03ec046804b002a0e5446688ab10d201847f7812f119503ee025884a806f012c4258009011a03ac0c1811f17fe012c0178015072a03ec468886b115a01841ff8037222a456207dc009011a03ac0c190930032003429d804b002a0e5409781010132397415b836100c201d44368cdb01ca03ec781411f801a012c42140eb80962132046c0090032003449a802f009625fc00a839510a2031c8de86070cba0de41b2898c809700240b58167059d00be47d8009005e4814484402f801200bc02589048113012c004402f801200541ca88d7025204e4075802f011a43bc4818075023e29bc0448990823f00240c18015072a04bc09d887b14fa047c2408133147503ae004813911ae00541ca8a6914f229ec0928903026e0fd4075413980120064006890311ae01840948183027221ec4c88a3b023e04ea09cc009002a00644818061072a23fc097c18307fe142c0808ffb239104a600488d7002a0e5443a8a5914ba297c017808d21de240c03a8183024a04ec532800d14710496202812481d7002406a90ef00d603aa092c18319c503fe004806f0526336a037c00909c63f4c115806b00de0354075c01f0be901be0378fa4810300240d9808109de42e206fc07521dd03260948008812b0d2404a40938126032469881191d05032607081231a69024e73f8d2f024239ea045cd1f1c96048408c8e471e963912044c18321a5020e4a6891f136a42ec48240739a4e395c0918e5e80e303ec2238c63094e12a40db917880b7031c09c4031a0720f3a010c441213601d407d8cbb094e00c401080df06a6025201bce9f1f5e03242ff86071e46197433c805b20bd00260448009006e020c5a180730022022c04980ad00e1026678386430131035e49a80ad81ae02b403a40318586426401840d78882426c8de80ad0bfe03ec7ca84a7036e070c645811d01d603fc06f802081330404065812680c301d403040298a5e277424787eb01d224ec0e580d6802f026492b8125002e151c12d8c2b0052010c10381d103c100a62898028802f017c00b81ad059904966fb85130a86152c00b82cd08920aac04090f481330b1c1a48343054e026201ec12f007a0494692412f825e34aa0a2c1451a420174729414581a2046c69141418222348a09fce551a4a048c72e413b854a4512079c24d004d03ae07580f301fd04e61b2837a826b342c0918dc280a305ac09a813700a2024a09bc3c1002904d60b5801e82630a94240408f9f0e09ac047412f80ba39b2096c3c903da14ca095c30702f5049e182817a824b0b9c0bd412385c605ea090c2ed02f5046e17a817a80af015c0bd411985f205ea089c2fd02f5044617f817a821b0c0c0bd410185a605ea013c3e7004d03fe1f5802681f70c6c01340f38646009a077c12f004d03ae1b7802681bf0dc401340dd87e6009a06dc3ef004d005e00b90f6812f096404b40d78a7603ea05fc0c70d0102f61358918816332dc4714097842e3942004c0091365014600480508127002442c408b801224f2044c00912ed020e00488ee80e7002448540718012261a01bc009137900c616180b08057444c7d780d68047444c7d789cc80370fd406f400b85d605ea004c01b001205ec1db800b0062065494a400b8056008c01b800b16862612005c02b006e008c5a18975001200dc011800b221201c40138aa7121101c61d68070801700ac01b80110016008a038ccad0d4619e46654037801209b447140238012008c01b8937003626044da83ad2212430c42980bd00e2025c474407192e200de0bd846b004600dc0048071195a1a8c039884b0d262132039c023006e01c4004817b221200240f9897a80e3006c004885b2212262201bc009006e00448ba80370022002400d817b091a148447088f10d461a4c4714037801210540384023920a23ec011883f0022235a011c8f511fe002400d80dd1219002e42b8b431079002601b80090046235c005895302f600c4246819504363d643049035124d00de01180090a3200dc039808312e200740b680d50462007c634408384b60234075802711f625d4424892d015a25a2039c083006f00240b589a5002225ba011c009006e01cc09e816b00462692039c037001201cc041c903123a21444bf80c7204e3cd2039c541003a1f8c47d8195122a409c7ac40378012239c0af82550a8247bc46f40238012008c0b58b431351008e0048851011a2122004c0ef017e2b34004808304be00445a18023032a03fc1fb80db104e45040db8979006e23cc0c6890e806f022404588f5006e01cc11c408b89fa444c0478f588107020c42082490d66006c079885a810702fc0048acd0036020c566890d124e26244bc80c7171222e449f4083812623cc5a1890f204e022a01bc4a9010600da07fc91d04921acc00d89ad01e705c425f90d6817f02fc077c8f7122205ec018848d225902fe46c801b012623c204cc33b17ba0cda04ac3e5004d020e2818eb70c26185c261907880e7140c35886b30c2a183c14a406f82ce01bc12e807303ce3244037825d00e6077c7c781e700fe44a433b815d0c3a013c0f58281051a418404a85d70696) (ReplayFast.packedGroup 6 0x47e2898008821f00344884103801a220207fc00d16c503ee0068aa281f3003454b40f7801a253207ac00d128903ce006894281df003459f40eb801a211206fc00d10bd0366006827881af00345ad40d5801a09da066c00d148503160068b5c818700344a840c1801a2d8205cc48f001102ce0068aa08163003410440a7801a252a051c00d129d023e2998008811b14d4004407b801a236a03cc52b001101de0068a7e80eb0034494406f801a2c0a035c00d04590196284808e80c30754004405580aa25fc00b800d045a05a400a405580c2019402a806b1309015602a801480d700240068061128a01342a9801704d601f40ca920118de14bc74582790b722382032c00d128a2b241358aa5179901860068415009a251448b807d032a01845068ba110e20052030c009240226147cf8b43001a2514497803513050156559801113a50136021804d11fa028c47f4051801a251a026c903001a23dc0068009002e08b41e088f311f600242bc83f51d7a10da021c8f304d600f600688f6806f096407780f2802f002400680171cba0d3c1a8911704fa015200bc0171f0234940ca82d1007a048c09f81b51855005e004800d002e4804021839500a200dc4a388ff12f6264c0728b43056e24c44b581a900ee213201bc009002e4804026804307820e5401b897f134e040404c8e5d056e02ca01bc051006e241c4c190a710aa00444b940518012013402183c111c6239c47580378012010c1ca8101024a3974849802e802f23a4703804d0086015c71980171b2a014408a8d24802f00dc0b28d250be6166c4b88f6f00c2117c0328017247e000a00bc009008614ac2398479027e0b2c19a8c63013e005a032c009009a010c1e08af50405018624a83251cd9015e006820680ab464c0174051806e065a021c009001a014428985350a96010c0b28f811572002402885370a26013459e8e690b5a2692021c00900a22bcc7348d250242397423c8003023239541a88e6f0a6e117c01b8b31164e381c0218ff31b2a3dbc2cd87ca80a339a402a805700a2349202bc055254a019a02ace5d1cd2048469280e11e8e3952028c1191e963952026c0370211012e57d867d0012149c22880a6808b0334060897e806f01ec02280f1006e03b41134045801a03c40ba4037801a00dc2f886ab01aa3794692813d00ae01548d68425029e051c7358d951bfa003402282071c65011602681ff00f222742d240379cd200dc6e285f11bca03dc7798d24806f03e407a8d2519be3792017c989132e243401b80c7005e26b48508926806f26d442d8979002223c2017c979137e00242bc89b5121a14f447892070142216c49f80ad1311006e5a180d6802b25ec00a801b001a25144bf8c95122d007e004820d2226330430382630cf23c34874401d801a095c0e2917c80370034004897b002a25fc1528989128a060c79d88e1122e098c13290e9125e0f844c24015801200644c48009001a25142bc89810432260c01a88e1125e02844b4400d80120054006852f00de15ec00f801d003609742298968803700dc00f801b005e245c425810312f5007600f89808037006c00f89688037002400a800d0a5e01bc00e801a806f0024006822b0211007e004800d045600bc00f80c50211007e00f88d900120054006852f005e0e5410681f522460adc01b807501fd00de4ff8c3d1405007e0048015001a14bc037822b005e0e54877801f041a07d48918075056e00dc4068c3d101100de004800d002a14bc03790ef072a00bc00f81f5041a448c15b80751d0a2ebc61e8974803f0024006802f002a0e5400f80751d3e36ec32f8609043a08841058195006e2bb45468b85192500de004800d04560054297857b0171007e004800d002a14bc0178395157e2aec63790951879006e004800d045600bc058820d11b10036025800d003e002401b800d0096035400d802f002a0e540358d0b008a370c09a810103f501167a583431b82046c6e240378036264447180090036012c006801f01aa032c6e5849518d2005414883c4801b0024006804b005e00541ca8137006e2634426899712f6031c0c18f3318ca25ac06f88e2806f002400d800d002a0e5402280610012011400d800d009600bc00a839500a233cc854803710b6433442a405180120114032850f00360034025802f002a0e5432b865f0cc218248e7885b10aa101408091c8808b00240328137005e00541ca804500a101960048137123a002448c801b001a012c0178015072a245c49389211082030c20281011e3e42a2030c983024a2622028d11d12fd006e0048bff005e260402889a5026e263c0848f7512e2006c49b405180122ffc006841505510116028804b246200ba01bc051005e060c918400f80121444807908e801b0184006818301190036004800d005e00dc57a804b002a26040638dc501aa1a84087849504ce205c11e400d811a060c0078061006e00340178045018e24ba030c0090a220f44006900e808b00245ff8af50a2214ec02580151b8a0354022810f08a20abc11e400f811a060c06c800f00c2002400c8361001a019450d4061801200dc288853b009600bc50d8a070882031c0228dc4801f00240468037030614441e88263001200bc00a8395001e107c030867f0c2a102a06cc009011a00dc0c18bff002a0e5484580d901d6)) (q (ReplayFast.packedGroup 6 0xd2439f802d1abd00a601f80290002000c82783f5000a0a6421b8019006e03640c3834f00e500fe0148172806f05cc000800301720a6405088e8805300040018299015202d41fc8d4b0002000c05c829901ce288408f84b32361009e0b48016800b000c05c8005068e047c8338bc0800b0d0c00180b9000a28840008029065e000c14c81bf0012017c05c904f002e0414002834504be027c0b9801901b2061c2fb801500a2009c46640298002000c0df80b90532413c01b817300320fd401f809f005100fe00080030532413c03040378002000c0df834501720a64827811f01ce05ac014c17b02ce024a004c001209e2774004873f01c21faa001c0010006045c0354003823e04a4092817300ae047c09480290006000400b810b0052047c0828037029201fc05d9136806f047c094854b0052078c8ff9137087e047c094854b0052078c8ff89b1023e111c7b64029823e04a42a18029068e0d0c040847e8053047c0008129024a06fc014818311cd00a609e80b1005223c402a88e7207213247544029805200dc71f810d1a3100de08881131a3900a668d8e3d00a63902005c12f0015009e482891f239e0064042802e804b071483a8800802f01ac000c0270002041c0768000801f031c00a40038a9647fc34780288003000c000803701122692001c001023e060c00b8003011e150c1a1800f068e11fa007c11f068e0202001c03f000200dc012802700f2039c0c180170006047c1ca8183068a3cec0b581868007000400180b901ed000e0c1801700ae014409f802f068a10140988e37098639da000c037004a00dc01f8001120624744d38003005e062c0cd4003814e12ac22e8f3103de239a000c03f008a0574013800f0306005c0bd834303660d1c001800100f2039c05a818723a623aa000c057008a009c00180471c9e37ac6958e39245a07dc0b08f39013a03c40004047807e032c192801111d5003e01f818d0306003c00b4045804e045401b83c5004d00fe01b8172807349144794037804e04bc0b780271912009c097815d003204240228039002e011c01c8017007e47fc013812f024a06cc01b8097025a11e457d823c807f0114013812f0212057400c803f008f061c68f8b1b00a6046c727804b1c8900fe0228027025e00dc61890e31672011c01f814505b6018c0648970806f0114013812f0212006401783f7163610946e4805d080e00da02ec0bd00a1011600c806d01b100e62188027808a009c01c4045808a02c2013c05d084e01140338027010604044754083808a238a013c04511c601741a18e611cbe049404684e7034e0e0c2038de3085e33fc013405d808a020c08f808d01620172041c0170282020c0b28f47008a3b7446f4083808a02c401c4073832e3d1c068404580ce011402b8039026e068424a404580ae019c0a08017068601cc022815d024a022c24a8211247211540aa81e704ae0364041408b826e0112033c05700cd01ce08c807280cf047c046805d824a00e60458f4700ba00e41b0801701d2021c7298e3106a213140d140398116059402e8f4700c600e40748067068a005a033c16501d2038400b8e591f020e0447183411d3a0cf201cc08b1e8e017472980670072370c0c988308117022c022c0450282005a022c05d06860d8408c83270662064c02289910196034c24a8451068e12845be40d39cce366473180d31a55022e09a805d011611c41a1801703320444931408b823e02340bf805d023230ac0aa805d0322005c1a281190a9600bc012833103ce022c09080dd1a51022e06e8e60804b00941b0801680bb0554045811f02fe02342a4854b00ba015c800801706c23c2c1a1834500e639c4198802f01ba30ac0f3405d80ae022c09a84711cbe11cc001845f1c6a063c02e8347002d063e0b28f811b2e17b4704408b811639c41a98057068a45da045c155011626440178405134d022e0d2808b06a2397a045c0cb1ce606940aa8699000612e404581a708ce03740d681a9069a063a0d6c389080a240c48e80a722e61acc82540dd91c61014473408b82aa00bc08088e3011606a406e809e8353055406c81771c95037606e8172834f055401741a59cea0554255802e834739d40438e5a8283068c02e8f4b0282397a0d1c1a3010e044469041a39cae046c693405d81d2017469341198346348c08c8e52834703840908d20834304940468f471f02329a0cdc01911cd066600b81111a2d065e0cc8197022203a469841999a663a040908e8a832f34d402e8e82832701a4152897e81a3064c7418e8b01a239fa0c9c1931d02038473e4193810e03a473d4191822203a4691408b88022632041c187011500360068082805300348be4009801a00a4004401980320022036c06d001105be006816e831f003414f415b82b600220a1c009001a050a0c6c4e10011062e8bf8008830f00348a0417f8a6e00220bec00d10e105ee006827c82ef00342c44173801a05ca0bac00d16b105c6006889482db003474a416b801a171a0b3c00d0fe5057e0068b4882b3480400441579ab200220aac6af0011054e0068a9882a3462c004414fa11e00220a5c6210011051e0068b66827f2bd4004413da062002209dcccd001104e60068f7e826f14e4004413595e60022099c00d04c104be1e08008825314c400441258af20022091c5290011) (ReplayFast.packedGroup 5 0x840048055000e06540cf8c79004617fc0058ebf023e10fc067819d03024a2c254916b0ab100860ba8054801f01540ba80550012001c0ca802b0c0e197401b80d90016047c007819f00421a2c00a8185087e052c0638c6b00b20adc886400f800e0654004802b0016015430086250bfe3afc01b80d9001e156425484bb097e38ec14181ab245e030a007c4d50a12005466080b3020601dc07d80ad01f1002e2ff8ebf00aa3d1401b80d9001640cc2ac400b8bfe3afc02a8f450c02189400384a9097612fc71d8283035603048f181468003002402a8007032a005c01b815b023e13ec00083f701b6002c007802b0bfe3afc2ad8f45008d002e01380010016005c0ad84e9023e001c01b85b90049009e00083f512e900060058017024a002402a8007032a00dc0b4809f02b613ec08f84e7025e0364007802b0bfe3afc2ad8f4507fa264400085f7080e0252007c15b09ca054c0bb8169005605c4303865d00b6431c0b3400b802e001c0058027024a056c271819f02663b1c46f400b801600dc0bd400b800e005c7a4800b1f9a0674004819500aa094c90f811d002a003c11086070bc22ddc41e400f8072003c03e80ea8043037c03e885c801700ec024800a801301444828909007a005c004890300aa056c08f88fd145600dc00384e3004212a487d8558804330f40248f57024a478c65d81b7015e3f340e28309069230540a880d90156036c066887b14760d9c0a640099212241461e82b711ae432c028841500aa060c02683610022008400a803111e5001e02e805f00c231bc02a8009006e001c02984c92269018602f805d00aa002448f89af0992117202fc05d0012409402a891f120a26044748065018e25c40be885280bb03dc63780c280a731bc491405180860152004c00900b900367cd89068013015402f800901ee09ac48f400980c2017c00b800d02b6138c08f8125006e014405080b501b2014c04d80091ba101864b8805f802e0034097812502750036006805100be31bc008897480bf0144006817d12e101464748c6f11d90036028803700aa2474428897f1206031c8e785ff1d7e00346378159018a412c60d4051802a017401b805500a2215c637820310790146063805f00a24284087405f818e02fc85d891880bb2424637890480ab00dc0174053806e03640af801502ae12e45908e90802705e40094037827a00dc00b404b81aa053a023c407132101167758257038a44cc61c8ff0807f049c76c812a800305b40004037822e0002016c299000100a609180008013042c0004005a09e0002001c003017225c40008005000606fc05c904f0052277449d8009010e))) (q (q (ReplayFast.packedGroup 4 0x247a003c02f01e2121c106850904d60a147ec8f9b044a18943138623009e180430786451d7e3e1c59990d70066058c05284ad1fe6004c7b780e30b3606241c5838d09b20a8c01f400380060024017800700fa24140018009005e001c135800101720032003c03d01ea002c09c8001005a001a004c001005a14ec004800f000f001c03d400f801200f407a800b80f603dc07980c3015a2d0c03a4009803200240058903001e006e428897f134a25bc00d89a8801f00640c5896e801700240018001005a002c0c58015001e008400fc183003d0086344862b12120a14131826501fa23d200fd039083d003e0018001041a444c3038679030600b40148cc122921072005c04b001225c45a189748013000c00c88e711ae16b400f400380062362003c0eb016a03ca001c8f3000600bc48b891f124624540c58b43108202b44874003923e000405c8553021e248400580350b72243a000c00300aa001c0ca80090002002e061807d124500060008007006e002c2dc8441019e3f34885400b8002001c0cf9075008a015c4508041069a0242000c0210002002402a8007032a003c8cd80250bfe002c284820d00fa3afc07780ff01ae01bc8d98070801f008c00780210012001c0ca80110006002c13f4025804600840078009157602cc33d8a8c8047) (ReplayFast.packedGroup 3 0x241c25588d70aa6010c0028e8f01b216e44844007800e002c00080091362050c24a4009800e002c0018195001225d400e804a801300040018195000e006400580090172062c006801b001e210449180ad003a243a007cf870c0e19e400f400d80320654063885110ae21540c1903901ca0adc04c884c801700640018195000223a447688e111ce16b405c80e5030623ac15b809911c5002600a801112d1001e003807b005e000407b810f0172028c00481751686030a004c4ab0a1203d42ac86b10c02473c075801101e5001e0008003002e001c017800912423e6c0ba88d9123e2d0c49140098002000c00b80070172)) (q (ReplayFast.packedGroup 1 0x241c004809911fd002615b80e51211001600389050aa6001c46b88fd00860014004806911fd001600080b9000a0d4405b834700e5002600380010172) (ReplayFast.packedGroup 0 0x60654000800711fa001401780191206241405c81832072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25868 : (runProg 6 (evenMask 217) (s25868,get4 s25868 0) p25868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h56 h64 h80 h84 h90 h91 h100 h103 h106 h107 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u16 := (R u80 Z758 80)
  have u39 := (R u103 Z1977 103)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s25868 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4847 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5263 u22 22) u38 38),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2404,(R Z5800 u107 107),Z2404,Z2404⟩,⟨Z3564,Z7393,Z3564,Z3564⟩⟩,⟨⟨Z291,(R Z4953 u91 91),Z291,Z291⟩,⟨Z1606,(R (R Z5419 u91 91) u100 100),Z1606,Z1606⟩,⟨Z2663,Z6244,Z2663,Z2663⟩,⟨Z3760,Z7777,Z3760,Z3760⟩⟩,⟨⟨Z574,(R (R (R Z5080 u20 20) u84 84) u90 90),Z574,Z574⟩,⟨Z1837,Z5514,Z1837,Z1837⟩,⟨(R u57 Z3021 57),Z6682,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4215 u22 22) u106 106)⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5151 u20 20) u50 50) u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2194,(R (R Z5671 u100 100) u106 106),Z2194,Z2194⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩,Z4647⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4869 u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5299 u22 22) u50 50) u53 53),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2481,(R Z5864 u53 53),Z2481,Z2481⟩,⟨Z3613,Z7598,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z344 7),Z4990,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1666 1),(R (R Z5437 u50 50) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2766 u118 118),Z6416,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3861,Z7825,Z3861,Z3861⟩⟩,⟨⟨Z615,(R (R (R Z5097 u20 20) u84 84) u91 91),Z615,Z615⟩,⟨(R u103 Z1911 103),(R Z5558 u107 107),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6840 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4315 u91 91)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5170 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2248,(R (R (R Z5711 u38 38) u50 50) u106 106),Z2248,Z2248⟩,⟨Z3357,Z7016,Z3357,Z3357⟩,(R (R (R Z4752 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5346 u50 50) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z6004,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3651,Z7728,Z3651,Z3651⟩⟩,⟨⟨Z452,Z5029,Z452,Z452⟩,⟨(R (R Z1738 u38 38) u50 50),(R (R Z5462 u38 38) u91 91),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u56 Z2884 56),Z6500,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4011 u106 106)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z5115 u20 20) u84 84) u100 100),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R Z5604 u38 38) u53 53),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6865,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4407 u53 53)⟩,⟨⟨Z1054,(R (R (R Z5196 u22 22) u90 90) u100 100),Z1054,Z1054⟩,⟨Z2287,(R (R (R Z5739 u38 38) u50 50) u53 53),Z2287,Z2287⟩,⟨Z3422,(R Z7129 u28 28),Z3422,Z3422⟩,(R (R Z4778 u22 22) u50 50)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4925 u22 22) u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1547 u90 90),(R (R (R Z5378 u53 53) u90 90) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2619,Z6094,Z2619,Z2619⟩,⟨Z3716,(R Z7751 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z514,(R (R (R (R Z5063 u20 20) u22 22) u84 84) u106 106),Z514,Z514⟩,⟨Z1821,(R Z5483 u91 91),Z1821,Z1821⟩,⟨(R u121 Z2953 121),Z6592,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4119⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R Z5638 u50 50),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨Z3246,Z6896,Z3246,Z3246⟩,(R (R Z4529 u38 38) u50 50)⟩,⟨⟨(R Z1125 u118 118),(R (R Z5226 u22 22) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2336,(R (R Z5768 u50 50) u106 106),Z2336,Z2336⟩,⟨Z3456,(R Z7248 u28 28),Z3456,Z3456⟩,(R Z4808 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4853 u38 38) u50 50),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5269 u22 22) u106 106),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R Z2423 u39 39),(R Z5810 u107 107),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3570,(R Z7527 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4958 u91 91),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u80 Z1635 80),(R Z5423 u91 91),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u56 Z2671 56),Z6272,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3764,Z7781,Z3764,Z3764⟩⟩,⟨⟨(R u80 Z583 80),(R (R (R (R Z5084 u20 20) u53 53) u84 84) u90 90),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1871,(R Z5527 u100 100),Z1871,Z1871⟩,⟨(R u57 Z3031 57),Z6713,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4231 u22 22) u50 50)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2200,(R (R Z5678 u100 100) u107 107),Z2200,Z2200⟩,⟨Z3322,Z6975,Z3322,Z3322⟩,Z4671⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4874 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5317 u90 90) u91 91) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u80 Z2490 80),Z5960,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3618,Z7625,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z398 1),(R Z5004 u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1692 65),(R (R (R Z5444 u91 91) u100 100) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,Z6440,Z2825,Z2825⟩,⟨Z3868,Z7844,Z3868,Z3868⟩⟩,⟨⟨Z625,(R (R Z5102 u20 20) u84 84),Z625,Z625⟩,⟨Z1954,Z5565,Z1954,Z1954⟩,⟨Z3106,(R Z6845 u28 28),Z3106,Z3106⟩,(R Z4339 u91 91)⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5174 u20 20) u53 53) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2252,(R (R Z5716 u38 38) u106 106),Z2252,Z2252⟩,⟨Z3375,Z7024,Z3375,Z3375⟩,(R (R (R Z4756 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4910 u20 20) u38 38) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1487,(R (R Z5358 u90 90) u100 100),Z1487,Z1487⟩,⟨(R u121 Z2547 121),Z6020,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R Z7736 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z460,Z5037,Z460,Z460⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5467 u50 50) u91 91) u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6524,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u80 Z680 80),(R (R Z5119 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5616 u106 106),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u126 Z3202 126),Z6879,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4435 u107 107)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5200 u22 22) u90 90),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R Z5753 u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3428,(R Z7134 u28 28),Z3428,Z3428⟩,(R (R Z4787 u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R (R Z4931 u22 22) u50 50),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1557,(R (R (R Z5384 u50 50) u90 90) u107 107),Z1557,Z1557⟩,⟨Z2632,(R Z6132 u28 28),Z2632,Z2632⟩,⟨Z3725,(R Z7759 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z541 u67 67) u79 79) u107 107),(R (R (R (R Z5067 u20 20) u22 22) u50 50) u84 84),(R (R (R Z541 u67 67) u79 79) u107 107),(R (R (R Z541 u67 67) u79 79) u107 107)⟩,⟨Z1825,(R Z5493 u91 91),Z1825,Z1825⟩,⟨(R u121 Z2957 121),Z6622,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4151 u20 20) u84 84) u106 106)⟩,⟨⟨(R u80 Z797 80),(R (R (R (R Z5138 u20 20) u38 38) u84 84) u106 106),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u57 Z2095 57),(R Z5649 u53 53),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3258,Z6900,Z3258,Z3258⟩,(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R u7 Z1132 7),(R Z5239 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2345,(R (R (R Z5775 u50 50) u53 53) u106 106),Z2345,Z2345⟩,⟨Z3491,(R Z7254 u28 28),Z3491,Z3491⟩,Z4813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4860 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1244 57),(R (R (R Z5273 u22 22) u53 53) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 Z2441 103),(R (R Z5824 u50 50) u53 53),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3579,(R Z7589 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z309 7),(R Z4964 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u80 Z1642 80),(R Z5429 u91 91),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6376,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3830,Z7796,Z3830,Z3830⟩⟩,⟨⟨Z588,(R (R (R Z5089 u20 20) u84 84) u91 91),Z588,Z588⟩,⟨(R (R Z1897 u39 39) u53 53),(R (R Z5536 u38 38) u50 50),(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨(R u121 Z3045 121),(R Z6754 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2212,(R Z5692 u100 100),Z2212,Z2212⟩,⟨Z3333,(R Z6992 u28 28),Z3333,Z3333⟩,(R (R Z4733 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5322 u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u80 Z2498 80),Z5980,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3633,(R Z7689 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z422 65),(R Z5013 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1701 65),(R (R Z5453 u91 91) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2862,Z6460,Z2862,Z2862⟩,⟨Z3882,Z7851,Z3882,Z3882⟩⟩,⟨⟨Z644,(R (R (R Z5106 u20 20) u84 84) u107 107),Z644,Z644⟩,⟨Z1963,(R Z5583 u53 53),Z1963,Z1963⟩,⟨Z3118,Z6849,Z3118,Z3118⟩,Z4371⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R (R Z5179 u20 20) u50 50) u53 53) u84 84),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z2256,(R (R Z5720 u38 38) u107 107),Z2256,Z2256⟩,⟨Z3384,Z7035,Z3384,Z3384⟩,(R (R Z4760 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4914 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1498,(R (R Z5365 u38 38) u90 90),Z1498,Z1498⟩,⟨Z2589,Z6052,Z2589,Z2589⟩,⟨Z3689,(R Z7740 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z477,(R Z5047 u53 53),Z477,Z477⟩,⟨Z1765,(R (R Z5472 u91 91) u106 106),Z1765,Z1765⟩,⟨(R u57 Z2939 57),(R Z6552 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4075 u100 100)⟩,⟨⟨(R u80 Z690 80),(R (R (R Z5123 u20 20) u53 53) u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5624 u107 107),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6888,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R Z4447 u50 50)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R (R Z5211 u22 22) u38 38) u91 91),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z5757 u53 53) u106 106) u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,Z7143,Z3441,Z3441⟩,(R (R Z4795 u53 53) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4940 u90 90) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1574,(R (R Z5391 u50 50) u90 90),Z1574,Z1574⟩,⟨Z2645,Z6188,Z2645,Z2645⟩,⟨Z3737,(R Z7763 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z546,(R (R (R Z5072 u20 20) u22 22) u84 84),Z546,Z546⟩,⟨Z1829,(R (R Z5498 u50 50) u91 91),Z1829,Z1829⟩,⟨(R u121 Z2962 121),Z6638,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),(R (R (R (R Z5142 u20 20) u38 38) u50 50) u84 84),(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,⟨(R u121 Z2128 121),(R (R Z5661 u38 38) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3263,Z6916,Z3263,Z3263⟩,(R Z4587 u106 106)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z5249 u22 22) u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2382 126),(R (R Z5784 u53 53) u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,Z7262,Z3503,Z3503⟩,(R Z4832 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4864 u53 53) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5280 u22 22) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5834 u53 53),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3595,(R Z7593 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z337 7),Z4971,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u80 Z1651 80),(R (R Z5433 u91 91) u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6404,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3854,Z7808,Z3854,Z3854⟩⟩,⟨⟨Z592,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z592,Z592⟩,⟨Z1903,(R Z5550 u106 106),Z1903,Z1903⟩,⟨Z3071,Z6834,Z3071,Z3071⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z897,(R (R Z5165 u20 20) u84 84),Z897,Z897⟩,⟨Z2244,(R (R Z5704 u53 53) u100 100),Z2244,Z2244⟩,⟨Z3341,(R Z6999 u28 28),Z3341,Z3341⟩,(R Z4745 u50 50)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4892 u50 50),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1461,(R (R Z5330 u90 90) u106 106),Z1461,Z1461⟩,⟨Z2507,Z5996,Z2507,Z2507⟩,⟨Z3644,(R Z7695 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z431 65),(R Z5020 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1714,(R (R Z5457 u38 38) u91 91),Z1714,Z1714⟩,⟨(R (R Z2873 u87 87) u120 120),Z6480,(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩,Z3975⟩,⟨⟨(R Z650 u69 69),(R (R Z5110 u20 20) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1973 u118 118),(R (R Z5589 u100 100) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3123,Z6858,Z3123,Z3123⟩,(R Z4387 u107 107)⟩,⟨⟨(R Z1044 u22 22),(R (R Z5185 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2260,(R (R Z5732 u38 38) u50 50),Z2260,Z2260⟩,⟨Z3390,(R Z7097 u28 28),Z3390,Z3390⟩,(R (R (R Z4764 u20 20) u53 53) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4919 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u126 Z1536 126),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2608 u118 118),Z6076,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3708,(R Z7745 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R (R Z5058 u20 20) u22 22) u84 84) u91 91),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1791 u39 39),(R (R Z5479 u91 91) u107 107),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6568 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4091⟩,⟨⟨Z703,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z703,Z703⟩,⟨(R u56 Z2047 56),Z5631,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6892,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4515 u38 38) u106 106)⟩,⟨⟨Z1108,(R (R Z5217 u22 22) u91 91),Z1108,Z1108⟩,⟨Z2323,(R Z5763 u106 106),Z2323,Z2323⟩,⟨Z3449,Z7163,Z3449,Z3449⟩,(R (R Z4803 u91 91) u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4946 u50 50) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R Z5403 u50 50) u90 90),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2649,Z6208,Z2649,Z2649⟩,⟨Z3756,(R Z7768 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z561,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z561,Z561⟩,⟨Z1833,(R Z5509 u100 100),Z1833,Z1833⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6656,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4195 u22 22) u91 91)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5147 u20 20) u38 38) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5666 u50 50) u100 100) u106 106),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3302 126),Z6926,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4619 u107 107)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5257 u22 22) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2394 126),(R (R Z5792 u53 53) u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3522,(R Z7322 u28 28),Z3522,Z3522⟩,(R (R Z4840 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4848 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z5264 u22 22) u38 38) u53 53),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2405,(R Z5801 u107 107),Z2405,Z2405⟩,⟨Z3566,(R Z7491 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z292,(R (R Z4955 u38 38) u91 91),Z292,Z292⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5420 u38 38) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2664,Z6248,Z2664,Z2664⟩,⟨Z3761,Z7778,Z3761,Z3761⟩⟩,⟨⟨(R u80 Z577 80),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1838,(R Z5515 u50 50),Z1838,Z1838⟩,⟨(R u57 Z3022 57),Z6688,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4219 u22 22) u107 107)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2196,(R (R Z5673 u100 100) u107 107),Z2196,Z2196⟩,⟨Z3318,Z6965,Z3318,Z3318⟩,(R Z4651 u50 50)⟩⟩,⟨⟨⟨Z35,(R (R Z4870 u50 50) u107 107),Z35,Z35⟩,⟨Z1358,(R (R Z5303 u22 22) u53 53),Z1358,Z1358⟩,⟨(R u80 Z2484 80),(R Z5865 u53 53),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3614,Z7603,Z3614,Z3614⟩⟩,⟨⟨Z387,(R (R Z4991 u38 38) u100 100),Z387,Z387⟩,⟨(R u1 Z1669 1),(R (R Z5439 u53 53) u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2767 u118 118),Z6424,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3863,Z7826,Z3863,Z3863⟩⟩,⟨⟨Z618,(R (R (R (R Z5098 u20 20) u53 53) u84 84) u91 91),Z618,Z618⟩,⟨Z1914,Z5559,Z1914,Z1914⟩,⟨Z3103,(R Z6841 u28 28),Z3103,Z3103⟩,(R Z4319 u91 91)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5171 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2249,(R (R Z5712 u38 38) u106 106),Z2249,Z2249⟩,⟨Z3359,Z7019,Z3359,Z3359⟩,(R (R (R Z4753 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4907 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1473 u61 61),(R Z5347 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2541 121),Z6008,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3653,Z7729,Z3653,Z3653⟩⟩,⟨⟨Z453,(R Z5030 u50 50),Z453,Z453⟩,⟨Z1744,(R (R Z5463 u38 38) u91 91),Z1744,Z1744⟩,⟨(R u56 Z2885 56),Z6508,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4019⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z5116 u20 20) u38 38) u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R (R Z5608 u106 106) u107 107),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u126 Z3195 126),Z6867,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4419⟩,⟨⟨Z1056,(R (R (R Z5197 u22 22) u38 38) u90 90),Z1056,Z1056⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R Z5741 u38 38) u50 50),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3424,(R Z7130 u28 28),Z3424,Z3424⟩,(R Z4779 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z4926 u22 22) u38 38),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1553,(R (R Z5380 u90 90) u106 106),Z1553,Z1553⟩,⟨Z2620,Z6100,Z2620,Z2620⟩,⟨Z3718,(R Z7752 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z515,(R (R (R (R Z5064 u20 20) u22 22) u84 84) u107 107),Z515,Z515⟩,⟨Z1822,(R Z5487 u91 91),Z1822,Z1822⟩,⟨(R u121 Z2954 121),Z6600,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4123 u20 20) u22 22) u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5134 u20 20) u53 53) u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2083,(R (R Z5639 u50 50) u53 53),Z2083,Z2083⟩,⟨Z3254,Z6897,Z3254,Z3254⟩,(R (R Z4531 u38 38) u50 50)⟩,⟨⟨(R Z1126 u118 118),(R Z5227 u22 22),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2339,(R (R Z5770 u53 53) u106 106),Z2339,Z2339⟩,⟨Z3458,(R Z7250 u28 28),Z3458,Z3458⟩,(R (R Z4809 u53 53) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4854 u38 38),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1235,(R (R Z5270 u22 22) u106 106),Z1235,Z1235⟩,⟨(R u103 Z2429 103),(R Z5817 u50 50),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3572,(R Z7568 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z302 7),(R Z4959 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1637,(R Z5424 u91 91),Z1637,Z1637⟩,⟨(R u56 Z2672 56),Z6284,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3823,Z7787,Z3823,Z3823⟩⟩,⟨⟨(R u80 Z584 80),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R Z1893 u38 38) u39 39),(R Z5531 u100 100),(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R u57 Z3032 57),(R Z6738 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4251 u22 22)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2202,(R (R Z5679 u100 100) u107 107),Z2202,Z2202⟩,⟨Z3323,Z6976,Z3323,Z3323⟩,(R (R Z4679 u50 50) u53 53)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4875 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1439,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1439,Z1439⟩,⟨Z2491,Z5964,Z2491,Z2491⟩,⟨Z3619,Z7626,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5006 u38 38) u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),(R (R Z5446 u91 91) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2830 56),Z6448,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3875,Z7845,Z3875,Z3875⟩⟩,⟨⟨Z631,(R (R (R Z5103 u20 20) u84 84) u100 100),Z631,Z631⟩,⟨Z1955,Z5571,Z1955,Z1955⟩,⟨Z3114,(R Z6846 u28 28),Z3114,Z3114⟩,(R Z4343 u91 91)⟩,⟨⟨Z943,(R (R Z5176 u20 20) u84 84),Z943,Z943⟩,⟨Z2253,(R (R Z5717 u38 38) u107 107),Z2253,Z2253⟩,⟨Z3378,Z7025,Z3378,Z3378⟩,(R (R (R Z4757 u20 20) u38 38) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1495,(R (R Z5361 u90 90) u100 100),Z1495,Z1495⟩,⟨(R u121 Z2548 121),Z6022,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R Z7737 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z462,(R Z5042 u50 50),Z462,Z462⟩,⟨(R Z1761 u100 100),(R (R Z5468 u91 91) u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6532,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4063 u91 91)⟩,⟨⟨(R u80 Z682 80),(R (R Z5120 u20 20) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5617 u107 107),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u126 Z3203 126),Z6884,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4439⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R (R Z5202 u22 22) u50 50) u90 90),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2295,(R (R Z5754 u106 106) u107 107),Z2295,Z2295⟩,⟨Z3430,(R Z7135 u28 28),Z3430,Z3430⟩,(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R Z4932 u22 22),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1560,(R (R Z5385 u90 90) u107 107),Z1560,Z1560⟩,⟨Z2640,Z6136,Z2640,Z2640⟩,⟨Z3729,(R Z7760 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R (R (R Z543 u67 67) u91 91) u107 107),(R (R (R Z5068 u20 20) u22 22) u84 84),(R (R (R Z543 u67 67) u91 91) u107 107),(R (R (R Z543 u67 67) u91 91) u107 107)⟩,⟨Z1826,(R (R Z5494 u50 50) u91 91),Z1826,Z1826⟩,⟨(R u121 Z2958 121),Z6628,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩,⟨⟨(R u80 Z800 80),(R (R (R (R Z5139 u20 20) u38 38) u84 84) u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u57 Z2100 57),Z5652,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3259,Z6901,Z3259,Z3259⟩,(R Z4559 u106 106)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5241 u22 22) u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2346,(R (R Z5778 u50 50) u106 106),Z2346,Z2346⟩,⟨Z3498,(R Z7255 u28 28),Z3498,Z3498⟩,Z4818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4861 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1248 57),(R (R Z5276 u22 22) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z5826 u50 50),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3589,(R Z7590 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z312 7),(R Z4965 u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u80 Z1644 80),(R Z5430 u91 91),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6380,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3833,Z7798,Z3833,Z3833⟩⟩,⟨⟨(R u80 Z589 80),(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u103 Z1899 103),(R (R Z5538 u38 38) u53 53),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u121 Z3046 121),Z6760,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨Z859,(R (R (R (R Z5161 u20 20) u53 53) u84 84) u107 107),Z859,Z859⟩,⟨Z2213,(R (R Z5698 u53 53) u100 100),Z2213,Z2213⟩,⟨Z3335,(R Z6995 u28 28),Z3335,Z3335⟩,(R Z4736 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4888,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5325 u90 90) u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u80 Z2499 80),Z5984,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3635,(R Z7692 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5015 u50 50) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1704 65),(R (R (R Z5454 u38 38) u91 91) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u103 Z2863 103),Z6468,(R u103 Z2863 103),(R u103 Z2863 103)⟩,Z3883⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5107 u20 20) u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1965,Z5586,Z1965,Z1965⟩,⟨Z3119,Z6851,Z3119,Z3119⟩,(R Z4375 u100 100)⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R Z5181 u20 20) u50 50) u84 84),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z2257,(R (R Z5726 u38 38) u50 50),Z2257,Z2257⟩,⟨Z3385,(R Z7043 u28 28),Z3385,Z3385⟩,(R (R Z4761 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4915 u20 20) u50 50) u84 84),Z141,Z141⟩,⟨Z1499,(R (R (R Z5367 u38 38) u50 50) u90 90),Z1499,Z1499⟩,⟨Z2596,Z6056,Z2596,Z2596⟩,⟨Z3691,(R Z7741 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z488 u106 106),Z5050,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1773,(R (R Z5473 u91 91) u107 107),Z1773,Z1773⟩,⟨(R u57 Z2940 57),(R Z6554 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4079 u38 38)⟩,⟨⟨(R u80 Z691 80),(R (R Z5126 u20 20) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5625,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z3211,Z6889,Z3211,Z3211⟩,(R Z4455 u53 53)⟩,⟨⟨Z1103,(R (R (R Z5212 u22 22) u91 91) u106 106),Z1103,Z1103⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5759 u106 106) u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,Z7154,Z3443,Z3443⟩,(R Z4799 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4941 u38 38) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1577,(R Z5392 u90 90),Z1577,Z1577⟩,⟨Z2646,(R Z6194 u28 28),Z2646,Z2646⟩,⟨Z3739,(R Z7764 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z548,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z548,Z548⟩,⟨Z1830,(R (R Z5499 u53 53) u91 91),Z1830,Z1830⟩,⟨(R u121 Z2963 121),Z6644,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4175 u20 20) u53 53) u84 84)⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R (R (R Z5143 u20 20) u38 38) u84 84),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R (R Z5663 u100 100) u106 106) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3291 126),Z6920,(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4591 u107 107)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5251 u22 22) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2384 126),(R (R Z5785 u53 53) u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,Z7268,Z3505,Z3505⟩,Z4837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4866 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5281 u22 22) u53 53) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5843 u53 53),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3596,(R Z7594 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z338 7),(R Z4973 u50 50),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u80 Z1652 80),(R (R Z5434 u91 91) u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6408,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3858,Z7810,Z3858,Z3858⟩⟩,⟨⟨Z596,(R (R (R Z5094 u20 20) u84 84) u91 91),Z596,Z596⟩,⟨Z1905,(R Z5551 u107 107),Z1905,Z1905⟩,⟨(R (R Z3092 u58 58) u64 64),Z6835,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4283 u90 90)⟩,⟨⟨Z909,(R (R (R Z5166 u20 20) u50 50) u84 84),Z909,Z909⟩,⟨Z2245,(R (R (R Z5708 u38 38) u106 106) u107 107),Z2245,Z2245⟩,⟨Z3351,Z7002,Z3351,Z3351⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4893 u50 50),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5335 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z5998,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3645,Z7703,Z3645,Z3645⟩⟩,⟨⟨Z436,(R Z5021 u107 107),Z436,Z436⟩,⟨(R Z1734 u38 38),(R (R (R Z5458 u38 38) u50 50) u91 91),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6484,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z3983 u22 22)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5111 u20 20) u53 53) u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1974 u118 118),(R Z5590 u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6859,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4391⟩,⟨⟨(R (R Z1046 u22 22) u53 53),(R (R Z5186 u20 20) u84 84),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2261,(R (R Z5734 u38 38) u53 53),Z2261,Z2261⟩,⟨Z3412,Z7103,Z3412,Z3412⟩,(R (R Z4766 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z4920 u20 20) u84 84),Z163,Z163⟩,⟨(R u126 Z1541 126),(R (R Z5374 u90 90) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2611 u118 118),Z6080,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3710,(R Z7747 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R (R Z5060 u20 20) u22 22) u84 84),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R Z5480 u91 91) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R u121 Z2949 121),Z6576,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4095⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2048,(R Z5632 u50 50),Z2048,Z2048⟩,⟨(R (R Z3234 u61 61) u64 64),Z6893,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4519 u38 38) u107 107)⟩,⟨⟨Z1114,(R (R (R Z5218 u22 22) u53 53) u91 91),Z1114,Z1114⟩,⟨Z2325,(R (R Z5764 u53 53) u106 106),Z2325,Z2325⟩,⟨Z3451,Z7167,Z3451,Z3451⟩,(R (R Z4804 u91 91) u107 107)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4947 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R Z5407 u50 50) u90 90),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨Z2660,Z6212,Z2660,Z2660⟩,⟨Z3757,Z7769,Z3757,Z3757⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1834,(R Z5511 u106 106),Z1834,Z1834⟩,⟨Z3018,Z6664,Z3018,Z3018⟩,(R Z4199 u22 22)⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5667 u100 100) u106 106),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3303 126),Z6929,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4623⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z5258 u22 22) u38 38) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2396 u106 106),(R Z5794 u107 107),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3524,(R Z7353 u28 28),Z3524,Z3524⟩,(R Z4841 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4851 u38 38),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R Z5266 u22 22) u38 38),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2407,(R (R Z5802 u50 50) u107 107),Z2407,Z2407⟩,⟨Z3568,(R Z7522 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z293,(R (R Z4956 u91 91) u106 106),Z293,Z293⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5421 u91 91) u106 106),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6260,Z2665,Z2665⟩,⟨Z3762,Z7779,Z3762,Z3762⟩⟩,⟨⟨(R u80 Z578 80),(R (R (R (R Z5082 u20 20) u50 50) u84 84) u90 90),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1839,(R Z5517 u53 53),Z1839,Z1839⟩,⟨(R u57 Z3029 57),Z6694,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4223 u22 22)⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5153 u20 20) u53 53) u84 84) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2197,(R (R (R Z5674 u50 50) u100 100) u107 107),Z2197,Z2197⟩,⟨Z3319,Z6968,Z3319,Z3319⟩,(R Z4659 u53 53)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4871 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1363 u28 28),(R (R Z5313 u90 90) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u80 Z2487 80),(R Z5871 u53 53),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3615,Z7604,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z389 1),(R Z5001 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1672 1),(R Z5441 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2769 u118 118),Z6428,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3864,Z7828,Z3864,Z3864⟩⟩,⟨⟨Z620,(R (R (R Z5100 u20 20) u84 84) u91 91),Z620,Z620⟩,⟨(R Z1922 u69 69),(R Z5560 u50 50),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3104,(R Z6843 u28 28),Z3104,Z3104⟩,(R (R Z4331 u91 91) u106 106)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5172 u20 20) u50 50) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2250,(R (R (R Z5713 u38 38) u53 53) u106 106),Z2250,Z2250⟩,⟨Z3372,Z7021,Z3372,Z3372⟩,(R (R Z4754 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4908 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1475,(R (R (R Z5352 u38 38) u90 90) u100 100),Z1475,Z1475⟩,⟨(R u121 Z2542 121),Z6012,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3654,(R Z7733 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z456,Z5031,Z456,Z456⟩,⟨Z1757,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1757,Z1757⟩,⟨(R u56 Z2888 56),Z6512,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5117 u20 20) u84 84) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R (R Z5611 u50 50) u106 106),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u126 Z3198 126),Z6874,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4427 u38 38)⟩,⟨⟨Z1058,(R (R (R Z5198 u22 22) u90 90) u106 106),Z1058,Z1058⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R Z5742 u38 38) u50 50),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3425,(R Z7132 u28 28),Z3425,Z3425⟩,(R (R Z4780 u22 22) u53 53)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z4927 u22 22) u106 106),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1554,(R (R Z5381 u90 90) u106 106),Z1554,Z1554⟩,⟨Z2623,Z6120,Z2623,Z2623⟩,⟨Z3719,(R Z7753 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z519,(R (R (R Z5065 u20 20) u22 22) u84 84),Z519,Z519⟩,⟨Z1823,(R (R Z5488 u50 50) u91 91),Z1823,Z1823⟩,⟨(R u121 Z2955 121),Z6602,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u57 Z2086 57),(R Z5642 u50 50),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3255,Z6898,Z3255,Z3255⟩,(R (R Z4539 u38 38) u53 53)⟩,⟨⟨(R Z1127 u118 118),(R (R Z5231 u22 22) u53 53),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2342,(R Z5772 u106 106),Z2342,Z2342⟩,⟨Z3488,(R Z7252 u28 28),Z3488,Z3488⟩,(R Z4811 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4855 u38 38) u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2430,(R Z5819 u53 53),Z2430,Z2430⟩,⟨Z3574,(R Z7578 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4960 u50 50) u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u80 Z1638 80),(R (R Z5425 u50 50) u91 91),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u56 Z2683 56),Z6292,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3824,Z7791,Z3824,Z3824⟩⟩,⟨⟨(R u80 Z585 80),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R (R Z1894 u38 38) u39 39) u53 53),(R (R Z5532 u38 38) u106 106),(R (R (R Z1894 u38 38) u39 39) u53 53),(R (R (R Z1894 u38 38) u39 39) u53 53)⟩,⟨(R u57 Z3033 57),Z6739,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4255 u90 90) u91 91)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2207,(R (R Z5689 u53 53) u100 100),Z2207,Z2207⟩,⟨Z3325,Z6979,Z3325,Z3325⟩,(R Z4691 u50 50)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5319 u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u80 Z2493 80),Z5968,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3620,Z7628,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z418 65),(R Z5007 u38 38),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),(R (R Z5449 u91 91) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2834 56),Z6452,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3880,Z7848,Z3880,Z3880⟩⟩,⟨⟨Z632,(R (R (R Z5104 u20 20) u38 38) u84 84),Z632,Z632⟩,⟨Z1957,(R Z5576 u50 50),Z1957,Z1957⟩,⟨Z3115,(R Z6847 u28 28),Z3115,Z3115⟩,(R (R Z4347 u50 50) u91 91)⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R Z5177 u20 20) u84 84),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z2254,(R (R Z5718 u38 38) u107 107),Z2254,Z2254⟩,⟨Z3380,Z7026,Z3380,Z3380⟩,(R (R (R Z4758 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1496,(R (R Z5362 u90 90) u100 100),Z1496,Z1496⟩,⟨(R u121 Z2550 121),Z6024,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3665,(R Z7738 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z464,(R (R Z5043 u50 50) u53 53),Z464,Z464⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5469 u53 53) u91 91) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u56 Z2897 56),(R Z6536 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4067⟩,⟨⟨Z686,(R (R (R Z5121 u20 20) u50 50) u84 84),Z686,Z686⟩,⟨(R u103 (R u71 Z2019 71) 103),(R (R Z5619 u50 50) u107 107),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u126 Z3205 126),Z6885,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4443⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5208 u22 22) u91 91),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2310,(R (R (R Z5755 u50 50) u106 106) u107 107),Z2310,Z2310⟩,⟨Z3433,(R Z7136 u28 28),Z3433,Z3433⟩,(R (R Z4793 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4933 u22 22) u53 53),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1564,(R (R Z5388 u90 90) u107 107),Z1564,Z1564⟩,⟨Z2642,Z6156,Z2642,Z2642⟩,⟨Z3733,(R Z7761 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z5069 u20 20) u22 22) u53 53) u84 84),(R (R (R (R Z544 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z544 u67 67) u79 79) u91 91) u107 107)⟩,⟨Z1827,(R (R (R Z5495 u50 50) u53 53) u91 91),Z1827,Z1827⟩,⟨(R u121 Z2959 121),Z6632,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4159 u20 20) u84 84)⟩,⟨⟨(R u80 Z803 80),(R (R (R Z5140 u20 20) u38 38) u84 84),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u57 Z2102 57),(R (R (R Z5653 u38 38) u100 100) u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3260,Z6908,Z3260,Z3260⟩,(R (R Z4567 u50 50) u106 106)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z5247 u22 22) u38 38) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2347,(R (R Z5779 u53 53) u106 106),Z2347,Z2347⟩,⟨Z3500,Z7258,Z3500,Z3500⟩,(R Z4820 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4862 u50 50) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1279 121),(R (R Z5277 u22 22) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2454,(R Z5828 u53 53),Z2454,Z2454⟩,⟨Z3591,(R Z7591 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4966,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u80 Z1646 80),(R (R Z5431 u91 91) u100 100),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6392,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3835,Z7799,Z3835,Z3835⟩⟩,⟨⟨(R u80 Z590 80),(R (R (R (R Z5091 u20 20) u38 38) u84 84) u91 91),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u103 Z1900 103),(R Z5543 u106 106),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R u121 Z3055 121),(R Z6808 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4271 u38 38) u90 90)⟩,⟨⟨Z864,(R (R (R Z5163 u20 20) u84 84) u107 107),Z864,Z864⟩,⟨Z2242,(R Z5701 u100 100),Z2242,Z2242⟩,⟨Z3337,(R Z6996 u28 28),Z3337,Z3337⟩,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4889 u50 50),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5326 u90 90) u91 91),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u80 Z2500 80),Z5988,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3641,(R Z7693 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z428 65),(R Z5016 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1706,(R (R (R Z5455 u38 38) u91 91) u107 107),Z1706,Z1706⟩,⟨(R u103 Z2865 103),Z6472,(R u103 Z2865 103),(R u103 Z2865 103)⟩,Z3885⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5108 u20 20) u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1968,(R (R Z5587 u38 38) u100 100),Z1968,Z1968⟩,⟨Z3120,Z6852,Z3120,Z3120⟩,(R Z4379 u38 38)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z5182 u20 20) u50 50) u84 84),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z2258,(R Z5727 u38 38),Z2258,Z2258⟩,⟨Z3386,Z7049,Z3386,Z3386⟩,(R (R (R Z4762 u20 20) u50 50) u84 84)⟩⟩,⟨⟨⟨Z156,(R (R Z4916 u20 20) u84 84),Z156,Z156⟩,⟨(R u126 Z1530 126),(R (R Z5368 u38 38) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2602,Z6068,Z2602,Z2602⟩,⟨Z3696,(R Z7743 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z5053 u53 53),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1787 u39 39),(R (R Z5474 u91 91) u107 107),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 Z2941 57),(R Z6560 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4083 u106 106)⟩,⟨⟨(R u80 Z692 80),(R (R (R (R Z5127 u20 20) u38 38) u84 84) u100 100),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u103 Z2024 103),(R Z5626 u50 50),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3231,Z6890,Z3231,Z3231⟩,(R Z4483 u100 100)⟩,⟨⟨Z1105,(R (R (R Z5213 u22 22) u91 91) u107 107),Z1105,Z1105⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5760 u106 106) u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,Z7155,Z3445,Z3445⟩,(R Z4800 u91 91)⟩⟩,⟨⟨⟨Z247,(R (R Z4942 u90 90) u106 106),Z247,Z247⟩,⟨Z1583,(R Z5395 u90 90),Z1583,Z1583⟩,⟨Z2647,(R Z6196 u28 28),Z2647,Z2647⟩,⟨Z3741,(R Z7765 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z550,(R (R (R Z5074 u20 20) u84 84) u90 90),Z550,Z550⟩,⟨Z1831,(R (R Z5505 u53 53) u91 91),Z1831,Z1831⟩,⟨(R u121 Z2964 121),Z6646,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),(R (R (R (R Z5144 u20 20) u38 38) u53 53) u84 84),(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,⟨Z2151,(R (R Z5664 u100 100) u106 106),Z2151,Z2151⟩,⟨(R u126 Z3293 126),Z6923,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4595 u107 107)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5253 u22 22) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2388 126),(R Z5789 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z7274,Z3519,Z3519⟩,(R (R Z4838 u38 38) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4867 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5284 u22 22) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5846,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3608,(R Z7595 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z340 7),Z4978,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1654,(R Z5435 u91 91),Z1654,Z1654⟩,⟨Z2758,(R Z6410 u28 28),Z2758,Z2758⟩,⟨Z3859,Z7813,Z3859,Z3859⟩⟩,⟨⟨Z599,(R (R (R Z5095 u20 20) u84 84) u91 91),Z599,Z599⟩,⟨(R u103 Z1908 103),(R (R Z5553 u50 50) u107 107),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6837,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4291 u50 50) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5167 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2246,(R (R Z5709 u38 38) u106 106),Z2246,Z2246⟩,⟨Z3352,Z7003,Z3352,Z3352⟩,(R Z4747 u53 53)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4904 u20 20) u22 22) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5340 u90 90) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),Z6000,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3647,Z7723,Z3647,Z3647⟩⟩,⟨⟨Z440,(R (R Z5023 u50 50) u107 107),Z440,Z440⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5459 u38 38) u91 91),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6492,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,Z3995⟩,⟨⟨Z652,(R (R Z5113 u20 20) u84 84),Z652,Z652⟩,⟨(R Z1975 u118 118),(R Z5597 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6861,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4399 u50 50)⟩,⟨⟨(R (R Z1047 u22 22) u53 53),(R (R (R Z5188 u20 20) u53 53) u84 84),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2262,(R Z5736 u38 38),Z2262,Z2262⟩,⟨Z3413,Z7115,Z3413,Z3413⟩,(R (R Z4767 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4922 u22 22) u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u126 Z1542 126),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2612 u118 118),Z6084,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3713,(R Z7749 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z493,(R (R (R (R Z5061 u20 20) u22 22) u84 84) u100 100),Z493,Z493⟩,⟨Z1819,(R Z5481 u91 91),Z1819,Z1819⟩,⟨(R u121 Z2951 121),Z6580,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4099 u50 50)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z5634 u53 53),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z3242,Z6894,Z3242,Z3242⟩,(R Z4523 u38 38)⟩,⟨⟨Z1119,(R (R Z5224 u22 22) u38 38),Z1119,Z1119⟩,⟨Z2330,(R Z5766 u106 106),Z2330,Z2330⟩,⟨Z3452,Z7168,Z3452,Z3452⟩,(R Z4806 u91 91)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4948 u53 53) u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),(R Z5411 u90 90),(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,⟨Z2661,Z6224,Z2661,Z2661⟩,⟨Z3758,Z7771,Z3758,Z3758⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1835,(R Z5512 u107 107),Z1835,Z1835⟩,⟨(R u57 Z3019 57),Z6672,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4203 u22 22)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5668 u53 53) u100 100) u106 106),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z6931,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4627 u50 50)⟩,⟨⟨Z1182,(R (R (R Z5259 u22 22) u38 38) u107 107),Z1182,Z1182⟩,⟨Z2401,(R (R Z5796 u50 50) u107 107),Z2401,Z2401⟩,⟨Z3545,(R Z7357 u28 28),Z3545,Z3545⟩,(R Z4842 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4852 u38 38),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R Z5268 u22 22) u106 106) u107 107),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2413,(R (R (R Z5803 u50 50) u53 53) u107 107),Z2413,Z2413⟩,⟨Z3569,(R Z7526 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4957 u91 91) u107 107),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5422 u91 91) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2666,Z6268,Z2666,Z2666⟩,⟨Z3763,Z7780,Z3763,Z3763⟩⟩,⟨⟨(R u80 Z579 80),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1842,Z5519,Z1842,Z1842⟩,⟨(R u57 Z3030 57),Z6708,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4227 u22 22)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2198,(R (R (R Z5676 u53 53) u100 100) u107 107),Z2198,Z2198⟩,⟨Z3321,Z6973,Z3321,Z3321⟩,Z4667⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4872 u53 53) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5316 u38 38) u90 90) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u80 Z2489 80),Z5956,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3616,Z7613,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5003 u38 38) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),(R (R (R Z5443 u38 38) u91 91) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2770 u118 118),Z6432,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3866,Z7832,Z3866,Z3866⟩⟩,⟨⟨Z621,(R (R (R Z5101 u20 20) u84 84) u91 91),Z621,Z621⟩,⟨Z1951,(R Z5562 u53 53),Z1951,Z1951⟩,⟨Z3105,(R Z6844 u28 28),Z3105,Z3105⟩,(R (R Z4335 u91 91) u107 107)⟩,⟨⟨(R Z940 u20 20),(R (R Z5173 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2251,(R (R Z5715 u38 38) u106 106),Z2251,Z2251⟩,⟨Z3373,Z7023,Z3373,Z3373⟩,(R (R Z4755 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1476,(R (R Z5355 u90 90) u100 100),Z1476,Z1476⟩,⟨(R u121 Z2544 121),Z6016,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3656,(R Z7734 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z459,(R Z5032 u53 53),Z459,Z459⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5465 u91 91) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6516,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R Z4055 u22 22)⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R (R Z5613 u53 53) u106 106),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u126 Z3199 126),Z6876,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4431 u106 106)⟩,⟨⟨Z1067,(R (R (R Z5199 u22 22) u90 90) u107 107),Z1067,Z1067⟩,⟨(R (R Z2291 u106 106) u107 107),(R (R Z5748 u38 38) u53 53),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3427,(R Z7133 u28 28),Z3427,Z3427⟩,(R (R Z4784 u90 90) u91 91)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z4929 u22 22),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1555,(R (R Z5382 u90 90) u107 107),Z1555,Z1555⟩,⟨Z2629,Z6124,Z2629,Z2629⟩,⟨Z3722,(R Z7757 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z5066 u20 20) u22 22) u84 84),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨Z1824,(R Z5492 u91 91),Z1824,Z1824⟩,⟨(R u121 Z2956 121),Z6614,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u80 Z796 80),(R (R (R Z5137 u20 20) u84 84) u100 100),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u57 Z2089 57),(R Z5643 u53 53),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3256,Z6899,Z3256,Z3256⟩,(R Z4551 u38 38)⟩,⟨⟨(R Z1128 u118 118),(R Z5234 u22 22),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2344,(R (R Z5774 u50 50) u106 106),Z2344,Z2344⟩,⟨Z3489,(R Z7253 u28 28),Z3489,Z3489⟩,(R Z4812 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4859 u106 106) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1242 57),(R (R Z5272 u22 22) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2435 103),(R Z5823 u50 50),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3575,(R Z7588 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z304 7),(R Z4961 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u80 Z1640 80),(R (R Z5427 u53 53) u91 91),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2694,Z6352,Z2694,Z2694⟩,⟨Z3829,Z7793,Z3829,Z3829⟩⟩,⟨⟨Z587,(R (R (R Z5088 u20 20) u84 84) u91 91),Z587,Z587⟩,⟨(R (R (R Z1895 u38 38) u39 39) u53 53),(R Z5534 u38 38),(R (R (R Z1895 u38 38) u39 39) u53 53),(R (R (R Z1895 u38 38) u39 39) u53 53)⟩,⟨(R u57 Z3034 57),Z6744,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4259 u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5159 u20 20) u50 50) u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2210,(R Z5691 u100 100),Z2210,Z2210⟩,⟨Z3326,Z6981,Z3326,Z3326⟩,(R Z4719 u53 53)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4877 u50 50),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5321 u50 50) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u80 Z2495 80),Z5976,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3632,(R Z7650 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5012 u106 106) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5450 u53 53) u91 91) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2851 u39 39) u53 53),(R Z6456 u28 28),(R (R Z2851 u39 39) u53 53),(R (R Z2851 u39 39) u53 53)⟩,⟨Z3881,Z7849,Z3881,Z3881⟩⟩,⟨⟨Z635,(R (R (R Z5105 u20 20) u84 84) u106 106),Z635,Z635⟩,⟨Z1961,(R Z5577 u53 53),Z1961,Z1961⟩,⟨Z3117,Z6848,Z3117,Z3117⟩,(R (R Z4355 u53 53) u91 91)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5178 u20 20) u50 50) u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2255,(R (R (R Z5719 u38 38) u50 50) u107 107),Z2255,Z2255⟩,⟨Z3382,Z7032,Z3382,Z3382⟩,(R (R (R Z4759 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4913 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1497,(R (R (R Z5363 u38 38) u90 90) u106 106),Z1497,Z1497⟩,⟨(R u121 Z2551 121),Z6028,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,(R Z7739 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z467,(R Z5046 u50 50),Z467,Z467⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5471 u91 91) u106 106),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6548 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,Z4071⟩,⟨⟨(R u80 Z689 80),(R (R Z5122 u20 20) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z5621 u53 53) u107 107),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u126 Z3209 126),Z6887,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4445 u50 50)⟩,⟨⟨(R Z1074 u69 69),(R (R (R Z5210 u22 22) u91 91) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5756 u106 106) u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3437,Z7141,Z3437,Z3437⟩,(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4937 u90 90) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1566,(R (R Z5389 u90 90) u107 107),Z1566,Z1566⟩,⟨Z2644,Z6172,Z2644,Z2644⟩,⟨Z3735,(R Z7762 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R Z5071 u20 20) u22 22) u84 84),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨Z1828,(R (R Z5497 u50 50) u91 91),Z1828,Z1828⟩,⟨(R u121 Z2961 121),Z6634,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u80 (R (R Z805 u72 72) u79 79) 80),(R (R (R Z5141 u20 20) u38 38) u84 84),(R u80 (R (R Z805 u72 72) u79 79) 80),(R u80 (R (R Z805 u72 72) u79 79) 80)⟩,⟨(R u121 Z2126 121),(R (R Z5658 u38 38) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3261,Z6911,Z3261,Z3261⟩,(R (R Z4575 u53 53) u106 106)⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z5248 u22 22) u100 100) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),(R Z5782 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,Z7261,Z3501,Z3501⟩,Z4825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4863 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2459,Z5831,Z2459,Z2459⟩,⟨Z3593,(R Z7592 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z335 7),(R Z4968 u38 38),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u80 Z1649 80),(R (R Z5432 u38 38) u91 91),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6400,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3837,Z7801,Z3837,Z3837⟩⟩,⟨⟨(R u80 Z591 80),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1902,(R (R Z5545 u50 50) u106 106),Z1902,Z1902⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6829 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z2243,(R (R Z5703 u53 53) u100 100),Z2243,Z2243⟩,⟨Z3339,(R Z6997 u28 28),Z3339,Z3339⟩,Z4743⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4890 u50 50) u53 53),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1447,(R (R Z5328 u90 90) u100 100),Z1447,Z1447⟩,⟨Z2501,(R Z5992 u28 28),Z2501,Z2501⟩,⟨Z3642,(R Z7694 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5017 u53 53) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1712,(R (R Z5456 u38 38) u91 91),Z1712,Z1712⟩,⟨(R u103 Z2868 103),Z6476,(R u103 Z2868 103),(R u103 Z2868 103)⟩,Z3886⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5109 u20 20) u50 50) u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1971 u118 118),(R (R Z5588 u100 100) u106 106),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3121,Z6856,Z3121,Z3121⟩,(R Z4383 u106 106)⟩,⟨⟨Z1023,(R (R (R Z5183 u20 20) u53 53) u84 84),Z1023,Z1023⟩,⟨Z2259,(R Z5731 u38 38),Z2259,Z2259⟩,⟨Z3388,Z7050,Z3388,Z3388⟩,(R (R Z4763 u20 20) u84 84)⟩⟩,⟨⟨⟨Z159,(R (R (R Z4917 u20 20) u53 53) u84 84),Z159,Z159⟩,⟨(R u126 Z1535 126),(R (R Z5371 u38 38) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2607 u118 118),Z6074,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3707,(R Z7744 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R (R Z5057 u20 20) u22 22) u84 84) u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1788 u39 39),(R (R (R Z5475 u50 50) u91 91) u107 107),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 Z2947 57),(R Z6562 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u80 Z693 80),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z2030,Z5630,Z2030,Z2030⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6891 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4487 u100 100)⟩,⟨⟨Z1107,(R (R Z5214 u22 22) u91 91),Z1107,Z1107⟩,⟨(R Z2321 u61 61),(R (R Z5762 u50 50) u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,Z7156,Z3446,Z3446⟩,(R (R Z4801 u91 91) u100 100)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4944 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R Z5401 u90 90),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2648,Z6200,Z2648,Z2648⟩,⟨Z3754,(R Z7766 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z555,(R (R (R Z5075 u20 20) u84 84) u90 90),Z555,Z555⟩,⟨Z1832,(R Z5508 u91 91),Z1832,Z1832⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6652,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4191 u22 22) u90 90)⟩,⟨⟨Z811,(R (R (R Z5146 u20 20) u38 38) u84 84),Z811,Z811⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5665 u100 100) u106 106),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3294 126),Z6925,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R (R Z4607 u53 53) u107 107)⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z5254 u22 22) u53 53) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2390 126),(R (R Z5790 u50 50) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,Z7283,Z3521,Z3521⟩,(R (R Z4839 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4868 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5286 u22 22) u50 50),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5858 u50 50) u53 53),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3610,(R Z7596 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z341 7),(R Z4985 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1663 1),(R Z5436 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2764,(R Z6412 u28 28),Z2764,Z2764⟩,⟨Z3860,Z7823,Z3860,Z3860⟩⟩,⟨⟨Z609,(R (R (R (R Z5096 u20 20) u50 50) u84 84) u91 91),Z609,Z609⟩,⟨(R u103 Z1909 103),(R (R Z5555 u53 53) u107 107),(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6839 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4311 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5168 u20 20) u53 53) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2247,(R (R Z5710 u38 38) u106 106),Z2247,Z2247⟩,⟨Z3353,Z7006,Z3353,Z3353⟩,(R (R (R Z4751 u20 20) u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5344 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6002,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z7725,Z3649,Z3649⟩⟩,⟨⟨Z450,(R Z5024 u107 107),Z450,Z450⟩,⟨(R Z1736 u50 50),(R (R (R Z5460 u38 38) u53 53) u91 91),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6496 u28 28),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4007 u38 38)⟩,⟨⟨Z657,(R (R Z5114 u20 20) u84 84),Z657,Z657⟩,⟨(R Z1976 u118 118),(R (R Z5602 u38 38) u50 50),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6864,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4405 u53 53)⟩,⟨⟨(R Z1049 u53 53),(R (R (R Z5189 u20 20) u53 53) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2264,(R (R Z5738 u38 38) u50 50),Z2264,Z2264⟩,⟨Z3415,(R Z7128 u28 28),Z3415,Z3415⟩,(R Z4776 u22 22)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4924 u22 22),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u126 Z1546 126),(R (R Z5377 u90 90) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,Z6092,Z2613,Z2613⟩,⟨Z3715,(R Z7750 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z503,(R (R (R (R Z5062 u20 20) u22 22) u38 38) u84 84),Z503,Z503⟩,⟨Z1820,(R (R Z5482 u50 50) u91 91),Z1820,Z1820⟩,⟨(R u121 Z2952 121),Z6584,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4107 u53 53)⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5132 u20 20) u50 50) u84 84) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u103 Z2058 103),Z5637,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3245,Z6895,Z3245,Z3245⟩,(R Z4527 u38 38)⟩,⟨⟨(R Z1124 u118 118),(R (R Z5225 u22 22) u106 106),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2334,(R Z5767 u106 106),Z2334,Z2334⟩,⟨Z3454,(R Z7217 u28 28),Z3454,Z3454⟩,(R (R Z4807 u50 50) u91 91)⟩⟩,⟨⟨⟨Z290,(R Z4952 u91 91),Z290,Z290⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5418 u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2662,Z6232,Z2662,Z2662⟩,⟨Z3759,Z7772,Z3759,Z3759⟩⟩,⟨⟨(R u80 Z573 80),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1836,Z5513,Z1836,Z1836⟩,⟨(R u57 Z3020 57),Z6680,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4211 u22 22) u38 38)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2191,(R (R Z5670 u100 100) u106 106),Z2191,Z2191⟩,⟨(R Z3315 u120 120),Z6959,(R Z3315 u120 120),(R Z3315 u120 120)⟩,(R Z4635 u53 53)⟩,⟨⟨(R u56 Z1191 56),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2402,(R (R Z5798 u53 53) u107 107),Z2402,Z2402⟩,⟨Z3563,(R Z7360 u28 28),Z3563,Z3563⟩,(R (R Z4843 u50 50) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25868 ok25868)
