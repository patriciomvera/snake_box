import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457387) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 1116987273641377836) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 828747003226963980) (lf 40136939708425) (lf 40136939708425)) (lf 8121016393)) (node (node (lf 900803497552822404) (lf 900814488306286603) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068262641749675245580) (lf 9150449853951027707962) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027432133) (lf 8781587009179482718228) (lf 14027432133) (lf 14027432133)) (lf 958517)) (node (node (lf 14161191059) (lf 1053965467436007520) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 139652204838996) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967005383) (lf 7453232293481722200100) (lf 14967005383) (lf 14967005383)) (lf 3244303)) (node (node (lf 18143888187405) (lf 14630469660) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272032) (lf 7453151213295266594824) (lf 106115624272032) (lf 106115624272032)) (lf 140202699612367) (lf 3391803))) (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1116994970222805044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 598025) (lf 882806691430170636) (lf 598025) (lf 598025)) (lf 130857656139978)) (node (node (lf 80999653353768227677749252) (lf 102258474139659) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 111063023042582) (lf 14027448523) (lf 14027448523)) (lf 16712122552)) (node (node (lf 83572884127876) (lf 17046683659) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909034) (lf 128657893703776) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1549291054011318296) (lf 882806693175001126) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3195163)) (node (node (lf 10805829787) (lf 426024) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 7453205256490795139080) (lf 14161633475) (lf 14161633475)) (lf 6913040483) (lf 3178821))) (node (node (node (lf 1409392645) (lf 1116976279532273688) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 15435874356) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 828747003763834900) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13503584176538450182190)) (node (node (lf 385055) (lf 12885426187) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 9371954905720602493000) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 7453223280784909303834) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140204310257855)) (node (node (lf 18143619768329) (lf 8265060162915189489688) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956087) (lf 909801899371872264) (lf 69823350956087) (lf 69823350956087)) (node (lf 14698504347) (lf 7453367404769078444074) (lf 14698504347) (lf 14698504347)) (lf 3227941)) (node (node (lf 87046201075363972919820312) (lf 1008911876090232872) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 117111478853765) (lf 936849886690279432) (lf 117111478853765) (lf 117111478853765)) (lf 59930162520133) (lf 3211601))) (node (node (node (lf 73735) (lf 3489988619) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 1008922871206674486) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 7453277320681902964756) (lf 44535388921869) (lf 44535388921869)) (lf 1007735)) (node (node (lf 3288473613) (lf 1026937269984591883) (lf 3288473613) (lf 3288473613)) (node (lf 11879694508) (lf 128656551526476) (lf 11879694508) (lf 11879694508)) (node (lf 5704933443) (lf 7453223284083444187168) (lf 5704933443) (lf 5704933443)) (lf 3547567)) (node (node (lf 32437673631771) (lf 327708) (lf 32437673631771) (lf 32437673631771)) (node (lf 140200551866527) (lf 909820591472197674) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701903) (lf 936856486981271620) (lf 69825498701903) (lf 69825498701903)) (lf 3178801)) (node (node (lf 12013838499) (lf 1026940568519524392) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 6272559594774731063308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 61029808136231) (lf 3473755)))) (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 119858310889516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 598087) (lf 828750301761896460) (lf 598087) (lf 598087)) (lf 8120999977)) (node (node (lf 221195) (lf 11543863340) (lf 221195) (lf 221195)) (node (lf 11068532859376786243596) (lf 9150539925943575281722) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 936861435992506508) (lf 765696601867108374) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523800679)) (node (node (lf 1220629) (lf 15301640199) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 125358956118106) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16510599378) (lf 828759099465662500) (lf 16510599378) (lf 16510599378)) (lf 3178773)) (node (node (lf 1279039888305586188) (lf 1117015860944044060) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 882780298318888968) (lf 4765294659) (lf 4765294659)) (lf 1843297) (lf 3211583))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 126455515504774) (lf 13422362676) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912455598217) (lf 7453367388276404027404) (lf 114912455598217) (lf 114912455598217)) (lf 1071985919098699946)) (node (node (lf 112711552835717) (lf 116557561364534) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 9371972915721065496640) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 936859778536783894) (lf 13893198023) (lf 13893198023)) (lf 1007707)) (node (node (lf 116558232961156) (lf 1035911484024258584) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276699) (lf 126459138850916) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 999900283486847014) (lf 1794139) (lf 1794139)) (lf 3326235)) (node (node (lf 14966579355) (lf 116553870131240) (lf 14966579355) (lf 14966579355)) (node (lf 46734412128323) (lf 6272640657369000624136) (lf 46734412128323) (lf 46734412128323)) (lf 15504023779) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3624108043) (lf 4630683653) (lf 4630683653)) (node (lf 58827831861283) (lf 954865381221548086) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206509478091) (lf 8781343814799604269076) (lf 129206509478091) (lf 129206509478091)) (lf 140203773485287)) (node (node (lf 1302667) (lf 954875280517398604) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 136352864600136) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632368042000) (lf 6494019610548032061466) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 140204243140798)) (node (node (lf 2214797333) (lf 9150539907251877609496) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705591) (lf 792710508485935116) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 8781559999676346351658) (lf 120410684874907) (lf 120410684874907)) (lf 3260711)) (node (node (lf 123708011454617) (lf 1144019866924613672) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182341) (lf 7674728314962298044424) (lf 125908377182341) (lf 125908377182341)) (lf 125909316706469) (lf 3342673))) (node (node (node (lf 1122439) (lf 116553870016523) (lf 1122439) (lf 1122439)) (node (lf 8633913991695749628042) (lf 14630469686) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928820162573) (lf 1071957876316946452) (lf 59928820162573) (lf 59928820162573)) (lf 679987)) (node (node (lf 5435957257) (lf 14228185172) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 119860995244116) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 7453250305681208459296) (lf 1745107) (lf 1745107)) (lf 3227913)) (node (node (lf 85232590957989897477251082) (lf 102258474139676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1144019871287591070) (lf 909831586588475454) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 105785658228184424664121374) (lf 936859785516154954) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309873)) (node (node (lf 15235080355) (lf 15033172008) (lf 15235080355) (lf 15235080355)) (node (lf 113812943986883) (lf 7231790286609372577804) (lf 113812943986883) (lf 113812943986883)) (lf 135805726941383) (lf 3211615)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 7010501415318493364236) (lf 5436416069) (lf 5436416069)) (lf 1621361843396739112)) (node (node (lf 1269899) (lf 116557292929076) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 125356808634426) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 909815090625380374) (lf 6376005711) (lf 6376005711)) (lf 16712130791)) (node (node (lf 46732801155093) (lf 15435874311) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886417560) (lf 9371999951612480929882) (lf 12886417560) (lf 12886417560)) (node (lf 6510256201) (lf 7453340379872779288612) (lf 6510256201) (lf 6510256201)) (lf 3326229)) (node (node (lf 4228128799) (lf 1117021358502264860) (lf 4228128799) (lf 4228128799)) (node (lf 97322144410151951708749891) (lf 5903651732698609958920) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 6510223393) (lf 3350935))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 14227767348) (lf 2751782949) (lf 2751782949)) (node (lf 110514207752328) (lf 8781559983183671934988) (lf 110514207752328) (lf 110514207752328)) (lf 7315693645)) (node (node (lf 112161729912970) (lf 442379) (lf 112161729912970) (lf 112161729912970)) (node (lf 7449600047) (lf 9372062987713613070400) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 6272613645666841002010) (lf 16040714439) (lf 16040714439)) (lf 208915397509228)) (node (node (lf 10256524826167014998022) (lf 864774695634141208) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 104466155389082) (lf 139653278580836) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765696389844703002650) (lf 7453376409769309945894) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3490077)) (node (node (lf 35736342749213) (lf 136347495350312) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681115941660810297348) (lf 6494019600652427411464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15772475619) (lf 3260743))) (node (node (node (lf 11074084997) (lf 116557561364508) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 1026926274868150326) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 7305631310497920057364) (lf 129207314768067) (lf 129207314768067)) (lf 140203773485231)) (node (node (lf 1433735) (lf 1026932871938015243) (lf 1433735) (lf 1433735)) (node (lf 35737416572945) (lf 116561923440716) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556937) (lf 7453277323980437848090) (lf 123709085556937) (lf 123709085556937)) (lf 3195139)) (node (node (lf 101715631349909) (lf 9150638986443679940632) (lf 101715631349909) (lf 101715631349909)) (node (lf 96114251527134608856825886) (lf 909811794976522266) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1794253) (lf 7453376415266868084784) (lf 1794253) (lf 1794253)) (lf 3195179)) (node (node (lf 1008911880453079192) (lf 13690830888) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 7674755336560062316552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 125909249589412) (lf 3490133))) (node (node (node (lf 79790579942186610048679940) (lf 125351036780555) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926672416811) (lf 1144039658134208566) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124496039062568972) (lf 7453367392674450538516) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2023603)) (node (node (lf 1204243) (lf 1008926172627337306) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 9371954912317672259668) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 936849888300892192) (lf 1728707) (lf 1728707)) (lf 3178765)) (node (node (lf 120409073868947) (lf 1116994970222805020) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 6272523563778688778248) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 7674755366246876266558) (lf 15101321423) (lf 15101321423)) (lf 3473717)) (node (node (lf 29140078338083) (lf 15435874344) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007486189767) (lf 8191020978444014092300) (lf 127007486189767) (lf 127007486189767)) (lf 1108016365720846534) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 139649520484396) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899512329) (lf 828755799320117260) (lf 4899512329) (lf 4899512329)) (lf 109412288176133265261609002)) (node (node (lf 24740957921293) (lf 1105972) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119165653132) (lf 136351925076026) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731147) (lf 909818389160312854) (lf 7449731147) (lf 7449731147)) (lf 2023655)) (node (node (lf 83418980732527781374738436) (lf 16643981319) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261784) (lf 8634103170363527299168) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120868889) (lf 7453250308979743342630) (lf 8120868889) (lf 8120868889)) (lf 3277079)) (node (node (lf 6375596059) (lf 1026915279751708712) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 6272613635771236352008) (lf 15235326147) (lf 15235326147)) (lf 123710025113761) (lf 3506497))) (node (node (node (lf 872488965) (lf 1008889888475185176) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 15033172020) (lf 26940786647049) (lf 26940786647049)) (node (lf 50033081294923) (lf 909808493555531796) (lf 50033081294923) (lf 50033081294923)) (lf 69826438324327)) (node (node (lf 385041) (lf 918836583665713163) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412365) (lf 6125057707475405668378) (lf 53331750412365) (lf 53331750412365)) (lf 14093884496544902529086)) (node (node (lf 1253401) (lf 10200875032) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 136355146301546) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070923) (lf 7453277332776530870314) (lf 14967070923) (lf 14967070923)) (lf 3244321)) (node (node (lf 53330676293661) (lf 981886979388424232) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571876035) (lf 7453277314084833198088) (lf 125907571876035) (lf 125907571876035)) (lf 15772442787) (lf 3195211))) (node (node (node (lf 13221601413) (lf 128652189450268) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 13422362678) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058123378647646346) (lf 828753600833699860) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1144045712696983726)) (node (node (lf 1695919) (lf 13691347020) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681310224) (lf 123158993305676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123159329751240) (lf 7453367395972985421850) (lf 123159329751240) (lf 123159329751240)) (lf 3293443)) (node (node (lf 101165808427156) (lf 105557411561500) (lf 101165808427156) (lf 101165808427156)) (node (lf 140200686117051) (lf 909817292937314340) (lf 140200686117051) (lf 140200686117051)) (node (lf 123159933780172) (lf 882809992917844030) (lf 123159933780172) (lf 123159933780172)) (lf 3326251)) (node (node (lf 2885984291) (lf 1053958868151468072) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 5682263784414951669772) (lf 56629748359235) (lf 56629748359235)) (lf 7449927751) (lf 3277145))) (node (node (node (lf 79791760605869320014209030) (lf 1138728) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 17046683702) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8191246162823429537812) (lf 114912724082829) (lf 114912724082829)) (lf 135255098540210)) (node (node (lf 1812127763) (lf 14630871130) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703188) (lf 9371972926716181774420) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5704818709) (lf 7453376406470775062560) (lf 5704818709) (lf 5704818709)) (lf 3293453)) (node (node (lf 8043618172539877081226) (lf 13690830876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389089) (lf 6124985639985762959368) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862815) (lf 8191291226307494019142) (lf 140202833862815) (lf 140202833862815)) (lf 3408183)) (node (node (lf 55528894308389) (lf 17046683688) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 6051225687487578062860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1108016365720617126) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3162479) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 109962706092076) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416071) (lf 7010456379322219577356) (lf 5436416071) (lf 5436416071)) (lf 8121016361)) (node (node (lf 109961364447366) (lf 954857684640038923) (lf 109961364447366) (lf 109961364447366)) (node (lf 11068532859376786292772) (lf 109963645616186) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724033677) (lf 8781650059574266019860) (lf 114912724033677) (lf 114912724033677)) (lf 8523817079)) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 9372062998708729348180) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716423) (lf 6494019616045590200356) (lf 16577716423) (lf 16577716423)) (lf 3260687)) (node (node (lf 1279039888305635348) (lf 1117012562409111580) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115624206496) (lf 8781316786604770230280) (lf 106115624206496) (lf 106115624206496)) (lf 17114587343) (lf 3440955))) (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 95668720124038) (lf 12885426228) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912455614661) (lf 909828289194442764) (lf 114912455614661) (lf 114912455614661)) (lf 130857656139946)) (node (node (lf 81000833945388945089052676) (lf 112155286749195) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 9150593972437638709312) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 909831583300042774) (lf 14027448519) (lf 14027448519)) (lf 16712122552)) (node (node (lf 954846693886673028) (lf 17046790270) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909018) (lf 136354475212896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1549304248150851608) (lf 891813892429758502) (lf 1549304248150851608) (lf 1549304248150851608)) (lf 3244315)) (node (node (lf 12819112095) (lf 136347495333928) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 6272631650169745866760) (lf 15235375299) (lf 15235375299)) (lf 7181475939) (lf 3195205))) (node (node (node (lf 2483134469) (lf 9328459804) (lf 2483134469) (lf 2483134469)) (node (lf 25841543503907) (lf 15704342580) (lf 25841543503907) (lf 25841543503907)) (node (lf 99740291179273090748661770) (lf 7010456383720266088468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503516619794991923246)) (node (node (lf 647199) (lf 13422878792) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 6272640667264605274138) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140203773386943)) (node (node (lf 2214797335) (lf 9150503878454858579992) (lf 2214797335) (lf 2214797335)) (node (lf 69823350956063) (lf 909801899774525448) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066955) (lf 7453376411968333201450) (lf 122610245066955) (lf 122610245066955)) (lf 3162407)) (node (node (lf 87046201075363972919787536) (lf 1026926274868150312) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571875973) (lf 7453340364479616499720) (lf 125907571875973) (lf 125907571875973)) (lf 7315693637) (lf 3244369))) (node (node (node (lf 188423) (lf 9328574504) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 1026937269984591926) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 909828289731313684) (lf 42336231399437) (lf 42336231399437)) (lf 1007699)) (node (node (lf 5435957261) (lf 1026937272601968724) (lf 5435957261) (lf 5435957261)) (node (lf 12886352046) (lf 9150639015030982262860) (lf 12886352046) (lf 12886352046)) (node (lf 6107586627) (lf 828753601639006240) (lf 6107586627) (lf 6107586627)) (lf 3383707)) (node (node (lf 50031738724379) (lf 11543085084) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299262110) (lf 111063023394890) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825498701855) (lf 1071964475802632260) (lf 69825498701855) (lf 69825498701855)) (lf 3211569)) (node (node (lf 15235063971) (lf 14630469672) (lf 15235063971) (lf 15235063971)) (node (lf 12027736542807803314182) (lf 6493920523659648335884) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 131407143526599) (lf 3490139)))) (node (node (node (node (lf 286727) (lf 3309935) (lf 286727) (lf 286727)) (node (lf 125355399856260) (lf 123156845821996) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528713) (lf 7010483400919983849484) (lf 4899528713) (lf 4899528713)) (lf 6778593321)) (node (node (lf 352267) (lf 3624304651) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 119859250413626) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 101165404733462) (lf 1695823) (lf 1695823)) (lf 8523800631)) (node (node (lf 29139004465171) (lf 15301927012) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 8634112174264247173210) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16510501062) (lf 7010555471708161441828) (lf 16510501062) (lf 16510501062)) (lf 3195157)) (node (node (lf 1302559) (lf 15301640220) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 891787497707847688) (lf 5033730115) (lf 5033730115)) (lf 6510338129) (lf 3244351))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 1117002666804314164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362699792580) (lf 7453376395475658784780) (lf 114362699792580) (lf 114362699792580)) (lf 7315742821)) (node (node (lf 94567463469188) (lf 119856096297014) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449468971) (lf 126456722931776) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 999910174259494934) (lf 14966972619) (lf 14966972619)) (lf 1007675)) (node (node (lf 116558434312324) (lf 1116976278524887064) (lf 116558434312324) (lf 116558434312324)) (node (lf 105015911211163) (lf 128658162139236) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 1071957877524906022) (lf 52232909840411) (lf 52232909840411)) (lf 3375389)) (node (node (lf 14966841503) (lf 125351036895272) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 828753600028393480) (lf 55531042086981) (lf 55531042086981)) (lf 15772459235) (lf 3162439))) (node (node (node (lf 4630814725) (lf 9328574492) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 1026922976333217846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 6272613642368306118676) (lf 129206375243971) (lf 129206375243971)) (lf 131407411994831)) (node (node (lf 1433739) (lf 981896874993221643) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 139651399532616) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858317001) (lf 828755800259641370) (lf 114912858317001) (lf 114912858317001)) (lf 140203706269886)) (node (node (lf 1677893641) (lf 9150566928849641881624) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705567) (lf 909804098395127820) (lf 69823216705567) (lf 69823216705567)) (node (lf 999919527894007962) (lf 909828291610361904) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309863)) (node (node (lf 105563922088088) (lf 1035937872303685672) (lf 105563922088088) (lf 105563922088088)) (node (lf 8412670172896167502018) (lf 8781532959386884407304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15369781444) (lf 3277139))) (node (node (node (lf 1368199) (lf 116557561364520) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 15033172022) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 7453340371076686266388) (lf 59928551661581) (lf 59928551661581)) (lf 111830139851395718072385586)) (node (node (lf 3288604689) (lf 14227767307) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 8412724220483030745172) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 828759099197227040) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 85232590957989897410068490) (lf 442396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019321196232862) (lf 5460866824533992112136) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913288357932668928030) (lf 999910180299456586) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3375413)) (node (node (lf 12013887651) (lf 1144037459110920232) (lf 12013887651) (lf 12013887651)) (node (lf 13490512067) (lf 7305577262904345001996) (lf 13490512067) (lf 13490512067)) (lf 135805726941351) (lf 3244383)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 126455380754476) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120437257) (lf 7453223273088327909388) (lf 44535120437257) (lf 44535120437257)) (lf 1925227)) (node (node (lf 1400971) (lf 116553870114827) (lf 1400971) (lf 1400971)) (node (lf 96768634470564) (lf 9371972912422530613306) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449747535) (lf 765702099425329174) (lf 7449747535) (lf 7449747535)) (lf 2040055)) (node (node (lf 29139004465157) (lf 15435874315) (lf 29139004465157) (lf 29139004465157)) (node (lf 16644571321) (lf 136354072559706) (lf 16644571321) (lf 16644571321)) (node (lf 8120967253) (lf 7674755351953225105444) (lf 8120967253) (lf 8120967253)) (lf 3162391)) (node (node (lf 6375612447) (lf 16643981340) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 6272586614173472079880) (lf 13356277955) (lf 13356277955)) (lf 1585320401457250336) (lf 3375425))) (node (node (node (lf 1597603) (lf 83571943637016) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 1117009263874179124) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362699792520) (lf 693635708220522516) (lf 114362699792520) (lf 114362699792520)) (lf 7315693613)) (node (node (lf 139275) (lf 1138742) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 8043699260418551283784) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 828750302701420570) (lf 16040845519) (lf 16040845519)) (lf 2089087)) (node (node (lf 10256632912558071889926) (lf 1008889885857480728) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 102816283967642) (lf 128658296356966) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765696389844702937114) (lf 7674755353052736733222) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3522845)) (node (node (lf 35736342732825) (lf 139646432886824) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681115943859833552900) (lf 7010528434717234380808) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15504007363) (lf 3293511))) (node (node (node (lf 13221568645) (lf 119856096296988) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 1116998268757737526) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 7453205263087864905748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140203773452495)) (node (node (lf 1695879) (lf 1026932874555457612) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 9150539935839179931724) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322191048) (lf 909828290133966874) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227907)) (node (node (lf 101715094446217) (lf 136349643374616) (lf 101715094446217) (lf 101715094446217)) (node (lf 96114251522628260181950494) (lf 909811795379175450) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843413) (lf 7674755358550294872112) (lf 1843413) (lf 1843413)) (lf 3244331)) (node (node (lf 123158188531864) (lf 1117004865827602472) (lf 123158188531864) (lf 123158188531864)) (node (lf 8412670172895966150788) (lf 8191264170624869285896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369535652) (lf 3539285))) (node (node (node (lf 79791760533807327459983364) (lf 327687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 15435874358) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531337228) (lf 8781532965983954173972) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1859795)) (node (node (lf 1543675923) (lf 1026940568519524363) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8486529211176512684116) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 1071957877122252832) (lf 1728659) (lf 1728659)) (lf 3195149)) (node (node (lf 837756402512576650) (lf 1035933474257109020) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028256) (lf 7231754255613330292744) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114603743) (lf 8781560010671462629438) (lf 17114603743) (lf 17114603743)) (lf 3506485)) (node (node (lf 55528894275619) (lf 15704342568) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503794375) (lf 8781316788803793485836) (lf 15503794375) (lf 15503794375)) (lf 1108016365720846502) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 102258474139700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 663625) (lf 7453250294686092181516) (lf 663625) (lf 663625)) (lf 109412288167125515646877738)) (node (node (lf 42333143965709) (lf 425995) (lf 42333143965709) (lf 42333143965709)) (node (lf 96768634421388) (lf 9372062984415078187066) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989319) (lf 101166478606358) (lf 6375989319) (lf 6375989319)) (lf 2039929)) (node (node (lf 83418980840614172431630340) (lf 16644104312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 125359358771296) (lf 1531963) (lf 1531963)) (node (lf 8120967241) (lf 828759099599880230) (lf 8120967241) (lf 8120967241)) (lf 3293463)) (node (node (lf 4228112407) (lf 1035922479140667432) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 828750301493461000) (lf 13624729795) (lf 13624729795)) (lf 15101206689) (lf 3522881))) (node (node (node (lf 1409359877) (lf 1008889885857349643) (lf 1409359877) (lf 1409359877)) (node (lf 3288670245) (lf 1117015860944044084) (lf 3288670245) (lf 3288670245)) (node (lf 50032947060803) (lf 1071938082556788756) (lf 50032947060803) (lf 50032947060803)) (lf 69826438324303)) (node (node (lf 647185) (lf 954865381221548043) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 9371900862525073948744) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 6272631660065350516762) (lf 53331750412361) (lf 53331750412361)) (lf 14093884496544902398014)) (node (node (lf 18143619768341) (lf 94568200896536) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956091) (lf 139653681234026) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070875) (lf 855785095679164458) (lf 14967070875) (lf 14967070875)) (lf 3277089)) (node (node (lf 53330676293657) (lf 1026922976333217832) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182403) (lf 882806691161735176) (lf 125908377182403) (lf 125908377182403)) (lf 8634112179769926238370) (lf 3457357))) (node (node (node (lf 11074183301) (lf 1105948) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 1117002666804314166) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 7453232284685629177876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1076488969238724782)) (node (node (lf 927837191354269830) (lf 981901276328181844) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11215908654132547092496) (lf 9150593979034708475980) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123159329734856) (lf 7453376403172240179226) (lf 123159329734856) (lf 123159329734856)) (lf 3318163)) (node (node (lf 101165338624136) (lf 123151745089564) (lf 101165338624136) (lf 101165338624136)) (node (lf 140200686117039) (lf 101166210785318) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 909831590682116158) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 2886000675) (lf 14227767336) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 5903624713299868942348) (lf 56630151028807) (lf 56630151028807)) (lf 7449927719) (lf 3342681))) (node (node (node (lf 83572078723204) (lf 136348770959400) (lf 83572078723204) (lf 83572078723204)) (node (lf 59926672416805) (lf 1144050653250650166) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980293) (lf 7674755343157132083220) (lf 13758980293) (lf 13758980293)) (lf 991349)) (node (node (lf 5570256915) (lf 1117012563415990362) (lf 5570256915) (lf 5570256915)) (node (lf 11363716796102272647188) (lf 126458065109076) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308434414017740820) (lf 7674755349754201849888) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326221)) (node (node (lf 18143888236565) (lf 1117004865827602460) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 6493920521460625080328) (lf 106115691323553) (lf 106115691323553)) (lf 14967070927) (lf 3424567)) (node (node (lf 55528894341157) (lf 11543150636) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 6125012663782550487052) (lf 1646665) (lf 1646665)) (lf 9076870067985174806694) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 112161729380396) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416071) (lf 7453178237092054122508) (lf 5436416071) (lf 5436416071)) (lf 6912811049)) (node (node (lf 1138699) (lf 1026915279751708683) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292748) (lf 112162668904506) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027432077) (lf 720660604922314774) (lf 14027432077) (lf 14027432077)) (lf 8121147495)) (node (node (lf 14161240211) (lf 15033524320) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161687) (lf 123159932829786) (lf 65425170161687) (lf 65425170161687)) (node (lf 135254830104774) (lf 7010528450110397169700) (lf 135254830104774) (lf 135254830104774)) (lf 3293455)) (node (node (lf 1279039888305635340) (lf 1035951066443415580) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115221553312) (lf 765686706262425608) (lf 106115221553312) (lf 106115221553312)) (lf 17114587295) (lf 3506491))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 954873077803057204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 936849886958714892) (lf 110514274869385) (lf 110514274869385)) (lf 130857655943338)) (node (node (lf 81000834017446539126980612) (lf 112159514787894) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 8486529200181396406336) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 909834881834975254) (lf 14966989007) (lf 14966989007)) (lf 1040507)) (node (node (lf 116558434312338) (lf 83565568294936) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104749883086422042) (lf 139653010145376) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1549304248956157976) (lf 909828290939273254) (lf 1549304248956157976) (lf 1549304248956157976)) (lf 3277083)) (node (node (lf 14966595743) (lf 102258474139688) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 828752500516749320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7181492323) (lf 3227973))) (node (node (node (lf 4630618117) (lf 94560953008139) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 16643981364) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 7305604288900155785236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 13503584176538449985582)) (node (node (lf 647215) (lf 13422911560) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 126457259802696) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 828753601236353050) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 140204243271902)) (node (node (lf 1677910025) (lf 8412670144302153367576) (lf 1677910025) (lf 1677910025)) (node (lf 34638576148527) (lf 666609718516678668) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066907) (lf 7674755355251759988778) (lf 122610245066907) (lf 122610245066907)) (lf 3211559)) (node (node (lf 106113677910169) (lf 1035933474257109032) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377247941) (lf 7305793433487435923464) (lf 125908377247941) (lf 125908377247941)) (lf 7315693605) (lf 3260753))) (node (node (node (lf 319495) (lf 112159514787880) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 14227767350) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710733) (lf 936849887495585812) (lf 59928551710733) (lf 59928551710733)) (lf 1007667)) (node (node (lf 2214731785) (lf 1035944471588290644) (lf 2214731785) (lf 2214731785)) (node (lf 12886352044) (lf 136353133035596) (lf 12886352044) (lf 12886352044)) (node (lf 6107586579) (lf 7453232291282698944544) (lf 6107586579) (lf 6107586579)) (lf 3178761)) (node (node (lf 85231410240267290920763402) (lf 426012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019871287689390) (lf 111063023444042) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825364451407) (lf 909835988728627270) (lf 69825364451407) (lf 69825364451407)) (lf 3244337)) (node (node (lf 11476983971) (lf 1026943867054456872) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 828743704692031500) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 131407143526567) (lf 3539291)))) (node (node (node (node (lf 155659) (lf 3342703) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 9150593961442522431532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528713) (lf 7453205258689818394636) (lf 4899528713) (lf 4899528713)) (lf 8120770601)) (node (node (lf 614411) (lf 102258474123275) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 9371927876426256826426) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 909811792090447894) (lf 5436465227) (lf 5436465227)) (lf 7986798647)) (node (node (lf 29139004497941) (lf 15301640203) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 126458467762266) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16510599366) (lf 7453277329477995986980) (lf 16510599366) (lf 16510599366)) (lf 3227925)) (node (node (lf 2214846491) (lf 15435874332) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 909801896485765128) (lf 5033746499) (lf 5033746499)) (lf 6510338081) (lf 3277119))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 13690830900) (lf 26940786663461) (lf 26940786663461)) (node (lf 936859236700815496) (lf 7674755338759085572108) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315742797)) (node (node (lf 112159649513604) (lf 125353654517814) (lf 112159649513604) (lf 112159649513604)) (node (lf 4228243495) (lf 136352327729216) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1071967769371164694) (lf 16040714443) (lf 16040714443)) (lf 1007725)) (node (node (lf 30238650343447) (lf 774702701744554008) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466155454634) (lf 9371999957110039068772) (lf 104466155454634) (lf 104466155454634)) (node (lf 50033349713947) (lf 7453340380972290916390) (lf 50033349713947) (lf 50033349713947)) (lf 3391773)) (node (node (lf 999903581619609754) (lf 128649974431784) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 97926090784102505085681668) (lf 7231871349203642138632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15369789635) (lf 3211591))) (node (node (node (lf 9463472261) (lf 112155286536203) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1053944574500094006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 828750302298767380) (lf 129207314784459) (lf 129207314784459)) (lf 131407411994799)) (node (node (lf 1695883) (lf 981896878281670732) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 9372062992111659581512) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573325) (lf 7010528444612839030810) (lf 123709085573325) (lf 123709085573325)) (lf 3162371)) (node (node (lf 2214797321) (lf 8486511163792654336024) (lf 2214797321) (lf 2214797321)) (node (lf 69823216672815) (lf 101165002874900) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843419) (lf 7453340386469849055280) (lf 1843419) (lf 1843419)) (lf 3326247)) (node (node (lf 123156108132504) (lf 1053952271081603112) (lf 123156108132504) (lf 123156108132504)) (node (lf 7822338331541218279556) (lf 7453376393276635529224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15369781412) (lf 3424597))) (node (node (node (lf 1630343) (lf 119856096297000) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 1117015860944044086) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 8781505944386189901844) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2023651)) (node (node (lf 5436088337) (lf 1117009264881107028) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 8486511196778003169364) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 7453277327278972731424) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 102815008776339) (lf 136347495350300) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581121) (lf 5682227753418909384712) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 7453367415764194721854) (lf 15101321435) (lf 15101321435)) (lf 3391797)) (node (node (lf 15235113123) (lf 15301640232) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 7453151215494289850380) (lf 127007083520195) (lf 127007083520195)) (lf 131407143297191) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 128654404042796) (lf 56628003282983) (lf 56628003282983)) (node (lf 598085) (lf 828753600296828940) (lf 598085) (lf 598085)) (lf 61030076604459)) (node (node (lf 1663115) (lf 119852807651339) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 126456320278586) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 909817289648668694) (lf 5302214727) (lf 5302214727)) (lf 17114783975)) (node (node (lf 46732801187861) (lf 15436177510) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261784) (lf 139652607492186) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510256153) (lf 6494019617145101828134) (lf 6510256153) (lf 6510256153)) (lf 3211543)) (node (node (lf 2080595991) (lf 17046683676) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 7305604282303086018568) (lf 13624713411) (lf 13624713411)) (lf 15101321425) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 83572212285464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 14630469684) (lf 3288670247) (lf 3288670247)) (node (lf 114362699776136) (lf 101165002047508) (lf 114362699776136) (lf 114362699776136)) (lf 7315497005)) (node (node (lf 139271) (lf 136348502523958) (lf 139271) (lf 139271)) (node (lf 11879702695) (lf 8412634141893413404744) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 7010483408616565243930) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69826438225983)) (node (node (lf 10256632915856673923078) (lf 1026904284635398168) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 855786745484361882) (lf 136354877866086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765696388194831515674) (lf 8191264187117543702566) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178785)) (node (node (lf 53328528777241) (lf 864793387331960872) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681115943860034904068) (lf 7453250292487068925960) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15504007331) (lf 3342663))) (node (node (node (lf 10000375941) (lf 123154631229468) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 954873077803057206) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 7453223277486374420500) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773452463)) (node (node (lf 1433759) (lf 1053954472319729740) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 119860458373196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912791199944) (lf 936849887898239002) (lf 114912791199944) (lf 114912791199944)) (lf 3252619)) (node (node (lf 101715631349897) (lf 94560953106460) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691405487) (lf 101166076616740) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843405) (lf 8191264192615101841456) (lf 1843405) (lf 1843405)) (lf 3260715)) (node (node (lf 1335331) (lf 1026937269984591912) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 8781559980984648679432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1892455) (lf 3178841))) (node (node (node (lf 79791760605864921497911300) (lf 1105960) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 15704342582) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 7453376399873705295892) (lf 114912724082885) (lf 114912724082885)) (lf 1859763)) (node (node (lf 1812111379) (lf 1026940571136852058) (lf 1812111379) (lf 1812111379)) (node (lf 102266595197074) (lf 8634103163766457532500) (lf 102266595197074) (lf 102266595197074)) (node (lf 1744981) (lf 7453340377673756033056) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 981871590588432522) (lf 1116998268757737500) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926222913568) (lf 7305541231908302716936) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321375) (lf 7674737355146901635140) (lf 15101321375) (lf 15101321375)) (lf 3522869)) (node (node (lf 29140078370853) (lf 1144042956669141032) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777987) (lf 693631310174011404) (lf 15503777987) (lf 15503777987)) (lf 1071983720075411622) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 442420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416009) (lf 7010555458514021908492) (lf 5436416009) (lf 5436416009)) (lf 131407411962059)) (node (node (lf 42333143932933) (lf 1138740) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 9150503900445091135552) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 909820588183601174) (lf 7449731143) (lf 7449731143)) (lf 991351)) (node (node (lf 117108257235091) (lf 16643981323) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576050203) (lf 9371972933313251541088) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510157849) (lf 7453277330577507614758) (lf 6510157849) (lf 6510157849)) (lf 3326231)) (node (node (lf 6375596055) (lf 11543085096) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 7231844327605877866504) (lf 14161600707) (lf 14161600707)) (lf 123709957996704) (lf 3547567))) (node (node (node (lf 2483101701) (lf 1035911486239457304) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 15301640244) (lf 2751766537) (lf 2751766537)) (node (lf 58829979623499) (lf 6125012668180596998164) (lf 58829979623499) (lf 58829979623499)) (lf 69826438291535)) (node (node (lf 385035) (lf 12482723851) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 6493992588950267789338) (lf 53331750395977) (lf 53331750395977)) (lf 140204310388959)) (node (node (lf 13745439023113) (lf 1116976278525083672) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 9372063010803357253738) (lf 35738356211759) (lf 35738356211759)) (node (lf 14698569931) (lf 909828291207708714) (lf 14698569931) (lf 14698569931)) (lf 3178789)) (node (node (lf 87045020344130017658339344) (lf 12482723880) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840344261) (lf 891813890416492552) (lf 125907840344261) (lf 125907840344261)) (lf 1876069) (lf 3490125))) (node (node (node (lf 13221666949) (lf 1138716) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649251) (lf 13690830902) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 8781397857995132813332) (lf 1679437) (lf 1679437)) (lf 1144045712696787118)) (node (node (lf 1140957193) (lf 1008922873824018516) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 125358016593996) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 7674755346455666966554) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 101165808427144) (lf 125351036780572) (lf 101165808427144) (lf 101165808427144)) (node (lf 140200686117023) (lf 101166210834470) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034767) (lf 1071961177267748926) (lf 53332690034767) (lf 53332690034767)) (lf 3457325)) (node (node (lf 11208532131) (lf 1117009263874179112) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 6051198665889813790732) (lf 56630151012419) (lf 56630151012419)) (lf 7986798663) (lf 3359067))) (node (node (node (lf 900803497552822404) (lf 94561490010123) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416781) (lf 8412580091001303466042) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 8191264177221939052564) (lf 112713566560397) (lf 112713566560397)) (lf 958565)) (node (node (lf 10403094675) (lf 1144034161448697946) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 128657088397396) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14295802005) (lf 6272640672762163413028) (lf 14295802005) (lf 14295802005)) (lf 3162383)) (node (node (lf 18143888236557) (lf 14227767324) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 828743704423596040) (lf 106115288670369) (lf 106115288670369)) (lf 17114587355) (lf 3522871)) (node (node (lf 88253503491431971867082756) (lf 1116987273641361452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 6272586616372495335436) (lf 4899528773) (lf 4899528773)) (lf 8121016421) (lf 3342697))))) (node (node (node (node (node (lf 286725) (lf 3260783) (lf 286725) (lf 286725)) (node (lf 125355869642914) (lf 116559775957036) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 6272613637970259607564) (lf 44535120453641) (lf 44535120453641)) (lf 8121000009)) (node (node (lf 106507) (lf 11543085067) (lf 106507) (lf 106507)) (node (lf 11068532857727317475340) (lf 116560715481146) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758931085) (lf 738675003700232214) (lf 13758931085) (lf 13758931085)) (lf 8121147447)) (node (node (lf 945853788618653843) (lf 1117015861950873696) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 65424633159703) (lf 8634103167064992415834) (lf 65424633159703) (lf 65424633159703)) (node (lf 14899888326) (lf 7453250307880231714852) (lf 14899888326) (lf 14899888326)) (lf 3326223)) (node (node (lf 1279038238836817932) (lf 15033171996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 101164196741128) (lf 1597507) (lf 1597507)) (lf 9371954918371161129118) (lf 3522875))) (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 126455045701766) (lf 1008916274136809524) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455614601) (lf 7453340366678639755276) (lf 114912455614601) (lf 114912455614601)) (lf 129207784521898)) (node (node (lf 81000834017453136398098442) (lf 116553870131211) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 909835981346619414) (lf 16040730831) (lf 16040730831)) (lf 1007723)) (node (node (lf 954846693886673028) (lf 1008889885857382424) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 9372063005305799114848) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900407449651839000) (lf 936849888703545382) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3293467)) (node (node (lf 12819095707) (lf 105557411676200) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 7453223270889304653832) (lf 1613893) (lf 1613893)) (lf 6913024067) (lf 3260741))) (node (node (node (lf 2483200005) (lf 9328558108) (lf 2483200005) (lf 2483200005)) (node (lf 58827831894059) (lf 17046683700) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 7453178241490100633620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13503584176538181550126)) (node (node (lf 81605370723245044590002182) (lf 954875276826345483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 128656283091016) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 7453232287984164061210) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140204243271870)) (node (node (lf 18143619751945) (lf 8486457120597125791768) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576148511) (lf 666609718919331852) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245001371) (lf 8191264189316566958122) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 123708011454623) (lf 12885426216) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 7453367386077380771848) (lf 125907840311429) (lf 125907840311429)) (lf 6778560549) (lf 3293521))) (node (node (node (lf 581639) (lf 116557292929064) (lf 581639) (lf 581639)) (node (lf 8633913991695816810634) (lf 1117009263874179126) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 999900282278887444) (lf 44535388872717) (lf 44535388872717)) (lf 811091)) (node (node (lf 3288473609) (lf 1053958870366240852) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 9372062994310682837068) (lf 1466419) (lf 1466419)) (node (lf 12470404363979179180050) (lf 8781397864592202580000) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3211529)) (node (node (lf 85232590831888008332066826) (lf 136347495333916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287689374) (lf 909831586185822270) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12913153249393756454942) (lf 1071965575314260038) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260721)) (node (node (lf 12013854883) (lf 1053965465221333032) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 7010429357724455305228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 127008828350631) (lf 3162463)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 125355869642884) (lf 125355869110316) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436416069) (lf 6272631652368769122316) (lf 5436416069) (lf 5436416069)) (lf 1621351947657871400)) (node (node (lf 1155211) (lf 112155286732811) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 123157785346106) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 101165807435798) (lf 5436465223) (lf 5436465223)) (lf 17114800375)) (node (node (lf 46731190542357) (lf 15301959780) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184537) (lf 128657491050586) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830104774) (lf 909828290805055524) (lf 135254830104774) (lf 135254830104774)) (lf 3277077)) (node (node (lf 2214846487) (lf 15704342556) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 936823494652641288) (lf 6644359235) (lf 6644359235)) (lf 53332689952801) (lf 3309887))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 1008922871206674484) (lf 22542605918217) (lf 22542605918217)) (node (lf 936859236700815496) (lf 8191264172823892541452) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315742765)) (node (node (lf 918828891447050372) (lf 128652189450294) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449468967) (lf 139650862661696) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 6125039693076896153626) (lf 14966972615) (lf 14966972615)) (lf 958573)) (node (node (lf 84022336846697872777953286) (lf 837753097467265048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155454618) (lf 136354743648356) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765696389844703002698) (lf 7453367402570055188518) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3440925)) (node (node (lf 1318945) (lf 442408) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 7453232278088559411208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369789603) (lf 3227975))) (node (node (node (lf 10000343173) (lf 112159514787868) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 1116994970222805046) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314800843) (lf 7010483405318030360596) (lf 129207314800843) (lf 129207314800843)) (lf 140203773485263)) (node (node (lf 1302663) (lf 1008918476045942860) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 8412670172889455689804) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573321) (lf 7453250302382673575962) (lf 123709085573321) (lf 123709085573321)) (lf 3187075)) (node (node (lf 88520954912905) (lf 9150593950447406153752) (lf 88520954912905) (lf 88520954912905)) (node (lf 96111964126363120197550110) (lf 765696606900404250) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794261) (lf 7453367408067613327408) (lf 1794261) (lf 1794261)) (lf 3162411)) (node (node (lf 123158188531870) (lf 13422362664) (lf 123158188531870) (lf 123158188531870)) (node (lf 8412634141899923931268) (lf 7674737322161552801800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 125909249589412) (lf 3473749))) (node (node (node (lf 1122313) (lf 123154631229480) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 15301640246) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386380) (lf 7305793440084505690132) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023635)) (node (node (lf 5436219409) (lf 1144030862913814612) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 123159530176596) (lf 3959873587) (lf 3959873587)) (node (lf 1794259) (lf 909828290536620064) (lf 1794259) (lf 1794259)) (lf 3326217)) (node (node (lf 120409073901723) (lf 12482723868) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 5903588682303826657288) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195679) (lf 7453376422963449479230) (lf 123710025195679) (lf 123710025195679)) (lf 3424565)) (node (node (lf 1351717) (lf 1117018059967332392) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 7674512144379207122956) (lf 13893181639) (lf 13893181639)) (lf 135805189808295) (lf 3293535)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 136350985551916) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899512329) (lf 7453232280287582666764) (lf 4899512329) (lf 4899512329)) (lf 109412288176133265261609034)) (node (node (lf 1155085) (lf 125351036878859) (lf 1155085) (lf 1155085)) (node (lf 96768634470540) (lf 128655343566906) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989323) (lf 101166210138134) (lf 6375989323) (lf 6375989323)) (lf 2089207)) (node (node (lf 83417800140907063963435012) (lf 15704612970) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16644513944) (lf 8486529217773582450784) (lf 16644513944) (lf 16644513944)) (node (lf 8120868937) (lf 828755801064947750) (lf 8120868937) (lf 8120868937)) (lf 3227927)) (node (node (lf 4228112411) (lf 837764092583575592) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 7453178234893030866952) (lf 14161584323) (lf 14161584323)) (lf 15101321377) (lf 3440961))) (node (node (node (lf 1089541) (lf 954846692946640920) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 1117012562409111604) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 891794094777614356) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 253969) (lf 136348770959414) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 112163608428616) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 7453205266386399789082) (lf 1712209) (lf 1712209)) (lf 14093884496544902529118)) (node (node (lf 10256632915856606773254) (lf 1053925882802274328) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 139653412798566) (lf 1564735) (lf 1564735)) (node (lf 14967070931) (lf 8781559997477323096102) (lf 14967070931) (lf 14967070931)) (lf 3211553)) (node (node (lf 35736342732817) (lf 954865381221548072) (lf 35736342732817) (lf 35736342732817)) (node (lf 112713432342723) (lf 828759097586614280) (lf 112713432342723) (lf 112713432342723)) (lf 15772442819) (lf 3162443))) (node (node (node (lf 11074117765) (lf 125353654517788) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 1008916274136809526) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478226456714) (lf 6494001592850987663380) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1144045712696983758)) (node (node (lf 1695903) (lf 13690830859) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 8412724216084984234060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159329751244) (lf 7453340374375221149722) (lf 123159329751244) (lf 123159329751244)) (lf 3260675)) (node (node (lf 87971199090824) (lf 102258474024988) (lf 87971199090824) (lf 87971199090824)) (node (lf 106115691405471) (lf 909817292534661156) (lf 106115691405471) (lf 106115691405471)) (node (lf 1745101) (lf 8781560002974881234992) (lf 1745101) (lf 1745101)) (lf 3309867)) (node (node (lf 2617548835) (lf 1035944469373550632) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 666609712141336588) (lf 1630279) (lf 1630279)) (lf 6913024071) (lf 3227993))) (node (node (node (lf 79791760605869319544422404) (lf 327691) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 16643981366) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432139) (lf 7674737328758622568468) (lf 14027432139) (lf 14027432139)) (lf 1728691)) (node (node (lf 5570207763) (lf 1053962168901124186) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460461703204) (lf 125358553464916) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5704933397) (lf 7453367399271520305184) (lf 5704933397) (lf 5704933397)) (lf 3260685)) (node (node (lf 981886983952621706) (lf 13422362652) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691389105) (lf 7453115184498247565320) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862863) (lf 8191246189211708604484) (lf 140202833862863) (lf 140202833862863)) (lf 3359031)) (node (node (lf 55528357437477) (lf 16643981352) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 909804095509020684) (lf 15503843527) (lf 15503843527)) (lf 1108012517094375590) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 12482723892) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416009) (lf 7453277316283856453644) (lf 5436416009) (lf 5436416009)) (lf 131407411765419)) (node (node (lf 42334217805837) (lf 136348502523956) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 116561118134336) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 909823886718533654) (lf 7449862223) (lf 7449862223)) (lf 2040054)) (node (node (lf 117108257235077) (lf 16644137080) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439015923739) (lf 126458870415456) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120967193) (lf 855785095410728998) (lf 8120967193) (lf 8120967193)) (lf 3162395)) (node (node (lf 6375858207) (lf 1116987273641295912) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 7305631303900850290696) (lf 15235342531) (lf 15235342531)) (lf 1859683) (lf 3457347))) (node (node (node (lf 4630585349) (lf 10201653272) (lf 4630585349) (lf 4630585349)) (node (lf 3288670217) (lf 1117018059967332404) (lf 3288670217) (lf 3288670217)) (node (lf 58829979639883) (lf 6272586620770541846548) (lf 58829979639883) (lf 58829979639883)) (lf 69826438291503)) (node (node (lf 385031) (lf 12483387450) (lf 385031) (lf 385031)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395921) (lf 7010501423015074758682) (lf 53331750395921) (lf 53331750395921)) (lf 140204310388927)) (node (node (lf 1677910037) (lf 9150449835259330035736) (lf 1677910037) (lf 1677910037)) (node (lf 35738356211743) (lf 139654620758136) (lf 35738356211743) (lf 35738356211743)) (node (lf 14698569883) (lf 7453340383171314171946) (lf 14698569883) (lf 14698569883)) (lf 3195173)) (node (node (lf 87046200935750735069642768) (lf 1144016568389681192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377215173) (lf 909828288926007304) (lf 125908377215173) (lf 125908377215173)) (lf 6778806309) (lf 3178833))) (node (node (node (lf 13221798021) (lf 136348502523932) (lf 13221798021) (lf 13221798021)) (node (lf 129205167055019) (lf 1117004865827602486) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 7453250299084138692628) (lf 44535388921925) (lf 44535388921925)) (lf 1144045712428351662)) (node (node (lf 2214731789) (lf 1008922874092453972) (lf 2214731789) (lf 2214731789)) (node (lf 105564995961004) (lf 126457528238156) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 6272631663363885400096) (lf 6107603027) (lf 6107603027)) (lf 3449251)) (node (node (lf 1269787) (lf 128649974317084) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 909820591069544490) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701915) (lf 909834889216999492) (lf 69825498701915) (lf 69825498701915)) (lf 3522861)) (node (node (lf 11476967587) (lf 1144030862041055272) (lf 11476967587) (lf 11476967587)) (node (lf 12027628456416746422278) (lf 6124985642184786214924) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 6912794663) (lf 3391835))) (node (node (node (lf 109960357789828) (lf 94561624227851) (lf 109960357789828) (lf 109960357789828)) (node (lf 59926403915789) (lf 105565599039546) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980237) (lf 8781559987581718446100) (lf 13758980237) (lf 13758980237)) (lf 958549)) (node (node (lf 12013707411) (lf 1026943869671735392) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680279) (lf 136353669906516) (lf 34638307680279) (lf 34638307680279)) (node (lf 117112082825364) (lf 828753601907441700) (lf 117112082825364) (lf 117112082825364)) (lf 3211535)) (node (node (lf 15944730714125) (lf 1117009263874179100) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 7305577260705321746440) (lf 106115624272048) (lf 106115624272048)) (lf 14967070879) (lf 3359035)) (node (node (lf 88255274378863047984037892) (lf 11543167020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 6493947545257412608012) (lf 4899528773) (lf 4899528773)) (lf 6913040425) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p29461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bee2c4856a9df339fc3a946dd81ce125436e4ef7891a01841c6840707c11c0638080c69deb1efc26147018e0239fc03a47078e0e031a779c6b506a53bc613582e09ddf01840a081309ddb1854223422381aa033c1114eeb9cfe1f0a36ec23f081a1b5603086d4860b1b741f242ff860a0bfc3714ee98dfa031a107c20f04393b9e06a865c9dcb086c3a587f10e3604da771c33b13493b86030822f007a01c276fc31d069d3b7673f87649c6f38dc3724edb8282039411982a11c413b66030803f083201ca76bc36f05b139762c784c69c43018472e87f10e96086c00980071c41397603086ed0e3639723c6c8090f193b5606a82e29da709ac16f4ed185220b92767c0f9032a022c18e830302ca3aec72a87229c5f00640638e2f0da13b363f887568f4b204c3d24ecb83be0a5a3dac7910f693b261bb82e29d8f015c1478ec583be0812761c6ff018d369606384c71b4a1bf2760ce8103793afe03080dd014201cc75ece7f0de93aee07c812e84970c741254e0980d6382275cc08b04953ade4168781903e1e0275ace550e713ace40487549d631f243c886fa9d5f1d5c3f886f89d5b0a4416f4eab856a0b8a754c26b05ad3a9e04782911ce11b6e36d87c89d4b161c257850a8db31fc436c4ea385220b82750c2b504453a7e1f9850e9c130ad47044e9d849a389671287528fbf207c3ef4e9b8d0e0c2411a83709bfb39543a9477f9bfa1dfa382c705018d3a6634082eb05f137363a78dcd05a539b60ed8e6d1c2538061b88e010efd3a5e17582f69d2b0bbc1a483229d27129c32e470b8e1620643734e91894e036a747c1a706d539ee3408e7a9d1b05541bc81ca9cf70bac73d4e8b849a3a260638e2f0ea13a1e40b874e9d0b0db416c4e8390261d1a740c7391cff204c3744e7580ca08cc73a4e7d80c604c2727c0631c9d39ee17b8df3064539e6415877e9cef035c1b54e598ea2396416a407d809e01f273ac03b00e11bce40c86f29b1b384416a46e38cd61ac46c688108d771b8c35d4e738cf61b8c3b74e7180ae02aa737c08b00ca076c7308e6d849a1d14735c8190ea139a60328e609c97023c02680aa8dbb1ed436dc0c70dba1c1a367c7430e961b3c36d86e50f66392a3d7c701018d1b5606386fd0e021b3c36a86e50f5e392e72580749ccf204c3d74e658e961fc43d94e638ed20b52730c1db0439397e1c683e69cbb01c4002812e9cb7028416986f31cb320643b14e57812a128406d4e539ca6031a728ce51018d395640987169ca71c5c40987009ca31c0c6e2812e9c9f031c3808e4d8daa1c5c09b47698db61da2725c00907c1392602b82049c1b023c7064e47902e1c4a714c0631c51391609c807a9c87018c01e80e5028239060388e0f818e383c3724e3f858238f603582229c7720243924e1d9c3a1d0a71cc195025d38de3678713026138d640b87429c67206439047ab902e1eaa718c0c70e021b543d783de9c5f206437f4e2d8e6a06fa715c36d091606f40638e0f0e6905de0488176870b0dac15b83849c5303e4713c0c70e02389636a87170261388e0a9807a8e331c6440487489c4304bc0388e1f8e26387640b86e49c371cdc70cc8190e1536f604a8dbc9c2f1b6c3a54e15809a01ea107c74b018e1b6c3824207840e00841074e1383b6086a708c0c70ec2383e40b86fc9c1b01540554e0b80d60b04704c1dd04453676034808090530adc6d4481b80a636723bec6b90dc720a4371836790361ac20bcc09102f10d961b380d506c91b86370877c9be737cc3bf4e0783ce07a433c418382c6060a3b7c6830edd1db640f876c9c0b0b1c1b847f58d62164c3fa881c9c0736fc01a4e018dc61e4a6ffc68b0d7537f6371879306e537ee1b9830b1bf31e4c3bbc82b0eed1fd640f87f49bef06e41b9476f8d4a1aea36fc76f06e61b7c3cb4df5905237ce415876a9be30be46e0c6b11b821dba3f1c2e9042e0c223e6c8150f991f763ee882b0e551e163f187f90f0937be41587dc9bdb0cbc19882f104c937ae3978de9902a1dba6f3c2bd04c5379615d82649bc7137c27283ad00321e8440b86cc9bc31a2c1a083089bbf007c01883cc9bbb0cbc199809303be0af41324ddb8a02041a6ecc06900f514361cd850c9baf0254254839b08b5375656e8ae50bfa2b7a6e9ca950c0626f26e8c2d51b9f1d0c6e6c8170ec11a8e34986a29b97370c2854dc980da1a641fc407d80d2053c03e400180120014000848f08060f7c0988dc78f62371640487189b87069434b85869b8320544104dbf83c2078c33c4dbd8956116a6ddc6930d3d36e625980da9b6f19b433985089b6b01a46d9c15500f51f9e40b87e69b6316646d7c4a509b136b617180d5039d36ae034807e9b530df41714da789821eac6d2c8170f7d368e15c865e8a1b025425484528a0f143433785069b4306942cb81cc9b2b02541ca8d949b3f128c036842307260fe26c9c4a31b253676034842900fd366e0d28599094a161a6ccc0690946109c1fc4d9780d210a403e4d9588ea12842294d93884e13626c8c6b106e2207440f87949b1f14bc35887dd1b1b20ac40d4d8b83ca098a6c4c2831b0f1ac43ae880f10453616354843d0a69360e2f6822a9b03133c06d4d7f905620a26bec10502e913b6339866f0bee17c4161822289d713ac27680349af71aac1778339064108ae0f282bb0455) (ReplayFast.packedGroup 6 0x3ac0c681db01120a8403280f5028e05ec01d8e750dca205c366871f0e861d3c00c8e4502ce3984709824d0b4e138c18f868d04e21b8a760cec100e13d4613582049e8f2e040bf8b769dff022c60b8c5b04de03d40bf824f0e4a059274ec14d037d391604480f502f60592711c48309a9365e3b8875d901e1d726a6c08103791d8e0738e748eaf023c056855503991d46248849b1a8a109c6a147218e4205f40bd8bec8e4330340bf8c528e2f022c18e82510eae1fc437c80c7000a028237fc24d0ea220643b182d306da072a098c26f04da304a063c08b032e0c747a381648103022c39d8737101220643aa87211dfd01ee098807b1a5a353466b8d3f194601941508089032a076c38b8cf501d6388c613826f02fa09343a8875710321fc437f86f9018e028401b8045008235b46358d5b00d2054c0408d97084a35c42478d6e9c47335c07c819501123d2c02680691c8a076c15080651d391c5e38b8c271c463d3668880511dbf36d46ad4e23854202240ed826f049a1d4440c876301c236ce11682d48e2f01a40268db31ab50b461358e0c80f701ec6688d1d1a72327c0448197063a03e403282ad03b60c0c7a8407b85460b4403d8717199e327460d819701f20c0c0708e231a0e3b7c674836f02fa050c772c1971d763ad40de4edf80a23d32711c06503ae08b477247178546022c0ed8717191a2fdc0cb831d01c209bc12887510eae20643f887630df21c9c6508e23192205f4050800502c9388e13780e11e4a055464a822d05a61d1e1b683108e2f076c04580650546066c18187471dbe301465b826f049a1d4c40987171e72311c0278e229dbf0c0c0cd81db01160a8c18e82510ea61d4440988190e2e1e2475d8edf02720db41b78ea9862233ba3a3c30303b6022c03282a31d523014137824d0ea6204c3a38e13045a3cae795805119813aa6181819b03b6022c03282a3063a3d4a03dc2a300d234646638c99182e022c0cb831d01f209bc12787570fe21c9c0b2817d02fe339462d804f029e01ea653c49b0e2734cc2138d3085a301a40268ca705a2333c64e8e45009a0a8c75d8713102e1d847a68ce901d60dbc7548e4a9e9b36d469e42d185a23d346464f55809a01a47224f4d8606066c0ed804d05463d2465b8f4d1026388e7118cd29e9b022c3a9824d1e9709ac7254e2380ca01a438b8f391c46311a7a4c04d1e5701a46d98cd285a3076c04580650546065c18e82510ea61d4440988190e2e1d1c39b87891e5603ac7a483031c260b4476f4f49809a01a46508db319213cae02680691c8a065c02680691d7632847948c9106de06f40bd8e2318713aee0cb806506063aea653cca7198d393607c8e4980c63892653c04d00d2391464c80f900c6065c68c831d0546389465341319c9a04c46968d4d19ae34fc5e180e703b6022411982a11c9139c607c81950dca205c3898eee9cdb03e40ca8e3781ce019471b8e749c933d2c047826b04da39c468846e981123d22098ce4d0dd2347468c8baf198e326418e819701f201841518ca70ea6204c38b8130994f022c128824f03aa07641358e491a01159672781370aca1c6c3c783528dd3393403282ad1cda3cfc1818c8d193e2e3464e8089032e08cc073831d03b609443a987511026206437487470dfe1d8c10e85d5194e32ac7958ed719213cae07381a51e560db40e5813902a239d461c4f4581ea30e2795c0e704660ab4169826b1c1a30e40a58e74994f039c0638f2b093632a46538d9f194a00fc20b80749d6701540904e6d855a01947598b9719a2333c64680e70466022c0ed819b1c2638843a3813d1026311c3a98e0d04d60932726cf4d1c9a39b468e8d19175e331c64c8c170546022c18e819701f209bc127875310261c5c0308131828a04c2736c3031e8a3232726cf4d1cda3d3404481971d66347468c8baf1932305c151831d00c203e41378e4d049d3ace0cb808900ca0ab47598d39193e0c740ed8f5381f23d461288e4d9c9a1d4a759c2ad00ca065c0448eb3063a076c128875310261c5c3a38e1304662e3407c81369d670ab40cb8c9d176a08cc7594f4f9caa1e2a7a6cd2d1a9a335c69f8bc3184e0a8404481db0466039c1378f4b9cb20932736ccc7172e33446028ccf00ca0ab4119808704de39b27a4c16b1e8f1c941284eb381ce051471047259d661c927a2c089055a0c0c64f8b8d193a2fdc11980e7063a076c1378e5904a11e3e3f8878e9e830ab403281971dbe3d047094f43855a065c18e8e1306a63d063a388130f153cfe6928f3d8606328279dc0511bb11d2e40b871e8db3006436c874a9e7303cc09d812e9e6f077479ac2c31c793cce15a82e09e6300cc1e94f2f87e6142a381c0c70e0620243f685669d133a241284f2d80a6365a03fc06900a201fa773c0d71dcd3cae0778491018d3ca60268db49e4f1c0c0634f2580a236d2767c0651d9d3c8e25180da9e43129406d470f90121c3a78fc36f03793c760458e4e9e371eac3724f199d6a070a78bc38d1dd93c561538e129e271eb43dcc8190f713c4604982b301b5115e04a84568dfb018406386fd102e1b9403a8007041d3c3e15b836a88b7025422d4f0d8f7e131a785c9f113e618e44fc4f0980d60ad406d4f0788261302781c19701123c0a782c3031c413c0e07c8f018606393a77fc2510026059277ec0390149)) (q (ReplayFast.packedGroup 6 0x2c0ed829f01163c8c3898c0d174209bc12687431d9a0db437c8f951f2e3aa27cacc0d0e423e54629471383b60a7c3898b7704de09343a98e55171a3e860ca8f9f81f239f2389ceed1f323c94611826f03b60a7c3894f9d858a3e6e25880da9f33076c0988f828e2709343a98e550e253e5602080a09e47002c03d8f231f2a2e847308f9782a633ba7cac1db0116068c706826b0e860db40e5814f02a22efa791c00b03b63c8c5d08f4b1f053e4e10281e30c4d3e4667c8f8d884e01fa72cc1db053e09b472c4f2380163c8c7c64f8f8f7e13027c6cf8504d609b47c5cba700ae02aa7c4cdc51cf93e1e36182c506d13e160ed8f83853e3962791cf4b1e453e0673a87191c713dfe16280da9e47002c0ed829f049a1d4c72a8f290e27318c65080f5032a39f2005c07b1e463394389800b047e2eba7bec41d1a653dee02b8f79890a02b2005c00b1a493d6605080070499002e00581431931002e14f80eb1eb2305c137817d1ec63404028800b1eef054c6ec4eff86da0d8a005c29f01d6305c137817d1ec606340458c5b1dfe03d402080a10dea1bc437b870d0e963a1c39d8119022e059c12681bf09be379c005876b0ff23dc66f7855d0a5d1c4e7918ce50e263dc45d74f75853e022c16987430eca001c73f80709ee706340bd803b1d2d3dc60758c991edb05047b68f6f8dca108403c4f6d81f2391c40a4f6b890602ba7b4c39307a13d9e3a387429ec3076401e8ef9849a3be403847139e46339403d8f61182e05f47b388430e25396e137829f0116396c00387429ecf339460b826f1932050c7b2c29712593d8e02181d91d5f0284757824c9ec333947acc08f1cc21c4e09c80eb031a0a7c0458c9900c603e47ac8d0100fe1c4c7134f59853e09b40ec8ca79c920932389c713035634d42488ca69e470a7c03d8f23182e09bc0708f59175e00e46928f5b0272054464c8c5b032a03e47afc17f01421bd47aece551cf93d6e1bc83109eb33bb462d817f008202843788e87049a07646808f251a493d5e14f81d91cb339641264f538d621e6c1b9439787320e5c33c4f2380f63bbc5d78f2304723404692837900ae068c0568555039d3c8e6928eef175e039c03d81a31e46316c7a1c1511d293c8e7918c989e731a5c2b986c49e4700ec07a8195027a3c5e0388f158dca3c1e7238e7c9e070c2477ec7770ed53bbe7948d248e831d043a94eed829e3ba60278dd89db705fc7394ed78e92371409b4ec19d0639d275fc1411c713a862cd84d89d2b01543ab478984a239ac3c44e7b9caa04da739c0f5018d399673283e09cdf03e409b4565833e1592712c19d1c491d0e14f87428e2f0aa438b4e5b810e396a107c065041d1aee35286ba9bc7138c6f146dd811a1b72367c0670d9d390e0c78e42818f0aa40634e5f80ca3d0a125c08b049539760748f069bff124472e482b85463b5a413c08d1dd920960468f1690470ab47814821892e397a40fc6a51ce520760438ebe9033063c79c481780da3c8a40ac18f1ddd204e0c78eda901f021c77e480d854e39ba405c6ab1cf520263558e9490071a946ff407580c201d2038c06100e101de030807680e70184039407980c201e230dc6a70c35186635386188c2f1a9c30b45338d5214ca297c6a90a5d059604481648437019410d40a5810e0292126c08b0499059e044816682d702240b543e380ce0f8a1f0c06707c1028604380a08887023422143df80ce0f7a1f3c06707cd0f9603383e482d302240b4422180ca088210ec0650439087e032821e826f018c09b413380c604ca09ac063026904be031812e888302342204445811a1112051c0870145029e04380a685f71a0417d42f98d020be217ec68105f913ee33f84fa85ef1a0417b425181160942223c08d088d1ade35286b686431aac19045358d5214d2298c6a90a610c96355832486471aac19146b98d4a1ae2127c08b049d1dee40a877a8f97207c3e5475b903e1d6a396c81f0e591b4e40986d28faf204c3eb474190261d02386c8130e191fe640b8ee88d9b205c36647b7902e200a3cec8170f6d1e6e3ce879a8f0f1e743c347758f3a1dd23afc79d0ebd1cce3ce87328fef1fe43fb47d18ff21f423dec7f90f791cc63fc87308723203c1c84801901e20023ddc80f0f7519ae415866a8fff20ac3ff47918f2220323fec7910ff91fce3c887f28fb71e443ed47c98f221f223d4c7910f511fc63f8880a8ff71fc43fd44e79012139a3f6c8090fd91f6640487d88e77202439d46d190321b423d1c8190f451cfe40c873e8d63209c3584811904a1ac23e5c81d0d611e7e41186b08daf2084358466b902219aa273c7cb09cd0e463cf839080331b5c00c46d38da60062368c6d100311b3636680189d2f03940308ec09d1b0c740cb82a9069d39d60328f149c7303e40318e389c8b06347224e61809a3762709c06b1d41379e3408e969bcb068c7464dcd812637926c5c0931bcd114e04a8452815f023c0574d8380d6360a22ac09508a9116604a8458844f01ac113422580d60892114c06b045109a6049826884c7024c131426581260992133c09304cd35f60498d8a87f301b41fc408380d2020a056c08f015902ae04780aa8163023c058474f812235f20bac09102e905ce0488172845701ac115471380d2122c06d82c51a6e124c24e87128e873734126471f8466) (ReplayFast.packedGroup 6 0x355c047807b1ce208b41198ba7172e2f4402b8fb5031a03bc5e64e719f82076c6ab8e4901d639c45cb8763188e0154646814116ae3e0c660826b1f6d1d8e0ed829f028e1d8c5ab86e519823a1c02b8fa69ce339247e08ca71ce2015402b893b028e050461c4e71829a39c449b8f5b1ecd39c65ab80eb1a2632547388fcb883a01e27adc26b1f2524ee5ab893b02f63152724c07b0dfe3d6c65b4d57809a355c7248d1d19a234e403281db01123ca46768e610272054c630817b01ea206c6d58d4f084e012427c870f1aa139266ab804d00f639246678fcb19d206346ec813902a6317c64e817b01ea3eec6d54eb58b1a06fc75a8e7c9fa30a842ed8dd19ba208727ddc4291f7635027e7c21d1f9b1d343da83e29f9701340d1837902aa07446ce8599084e141a724c04d053e3f040ed8fcb1e5232dc6ec813902a6311c7a58c8d01e609340c78e489f973f040378235194d3f2627c80490e1d3f060058cc69aaf01a4047807b1f8234746688d391aa6019415380891aaa398409c815502a633b4630818d01da3f226aac4911aae06ac6aa4d578916124c06d82c51aad3f06034808f00f63f0468c8ccf1a8a0194150808901de3f14730813902aa054c6748c5f031a3f260bd85911f8f1fe47164fc589223f140d58d469deb1fe477a4fc58916124c06d82c51a913f067e08cc719ba076c7a582351f8703bc7c14fc1853e022c0268069011e01ec0058fb500ca076c0758e610272054c7d38fb9831a1d4c3aa8e6b1caa1cec7dc8ec29f7f0b1432f4f8589f204627b3c0eb1f0932ae7d680eb1f05329e03d800b1f6a32ac0c68e451ece04e45c680f900aa3eb40ed829f194d3dfe047808b179b2f343828ecd1f4d3d9e03d800b1f6a32ac0ed805501d6022c055826b1ecd2f362458491091e124c5e98bcd17aa06ac0368f7e9c8b01547bb4cab9c8a04e407581db053e32ac5c080f51cb22e9c02b8fa51f4d3ef60df87390e1a3a0c3698e690b4e3aa27d2c18d0ea639547d24cab8272023c0ed829f009a32ac7d34fbb809213e408c8cad9e0e1c22655c0eb031a019414f808b0ea61d547358e551d0638ec39d8ec31cd2122c7dd817b01ea06fc0b3855d195a06ac73e8caa995b01a406d82c51cfa176c6564fbb9f3e30e27dcc18d18fa05ec07a81bf0b2239f46544c7d891631ec248849318fa31fc0d58f7e9c8b3ee47224f919f220d8a7dcce611f1705245c04e4583b60a7c722824d04da3e2a387c38902321c3c00c4f8b84d639847c54fb79f2624da722c0eb031a019414f808b0eaa39ac71d873b1d8639845c0817b01ea39140df8167037a0c6c2ae836d06ca2f4c3618625126d3ed600582350dfd33de0a883108eaf05440e5471399ee1c9237fc00b03b61c4c07387570dfe30347d9c26f1f053e5e038803918453be60ed8e871cdb094467bc31b06c51bfe3ab871301ce002c0ed829f00f633dc37f813902a2308c13780391df11bfe0ed81a30dfe3e5a67bc7570e26002c67b813918ea09bc5f68e6d17ed31d60ed829f101a09342ea87531cfe31d267bc00b03b61c4c03d81a30dfe1d5c7cb46ff81ce0a7c045826f0dfd1d5e3ab871319ee3e660a28c9099ef1d5c389800b16ae338402b80e7053e32440ca80f91f3209ac64880af01f206547d98cfb090633dc01f8f169f6703e40ca8fb1883a3c5403c4f9983b6329a392c1650e4a09423abc71301ce002c0ed808b00f6068c3ab81391f323ebc706826b03960db43a14faf8296318a7ccc1391eb53dd60a5814518712d66258839307f11d5e0d180e703b60a7c3ab8f9916b238341358f75049a0db43a98e7f00f23ea67d5841d1ad12d663ab8f9916b2015c0ed829f18c63ea43b14ea9822e3aa408c4f9996b2015c07381db053e05447d787451c2e39ac376824d0ec601e47cc826b083a02bc2418c7a9f5f076c14f8e690baa31d47d4c6e51d0e3e9e7d6824c98eb039c3b180791f3210742058c7b1b3e31d25accb571a1e2d5c0a88c551cda32523abc1a30eae2d627ccc0e70ec601c401f8c708eaf015c3ab4b599eb6343c5abc0e7053e09b47b0493b83b6019414f808b127609b462a8b5716b203d43b1803b0dca1b9c71a8e870d9a386410d8e6904a2169c08b81190d1a0c7c754cde709c23a56335876a9277039c0ed829f1ec2093462a87531cfe1d8a389c00b03b6022c03d871302723a5449d8c0d04de03843a1836d1d5124ee09c893b01c23e5e7ad8c22927704e40ed808b1f2e2ddc137893a9f2f04e479d8f989d2b1c4c74a8f5517413b0676087529f230b143624e9580f6068c38981391eaa3a54791cb81027e2e3249dc74306da0c445df47138e2603847918c0d16ee24ec7928c229277038414a81311846055449d4f238e2603bc05b800b053e3e5c5d08cfb1e4633847c88e690e9237147cf8c909f23177c7c84f2383b60a7c136824d0ea633bc72a8e6102a6314c7918c909f2f002c03d8f971f52015c7d38fad84d602aa7d3c07b00163e5c05b81db053e09343a98e551f4e2efa7d5c59b039d3e9e0d18f431f4e2e027d4c1a303b63ea45c08f43177d3ea614f8ba704da09343a98e55016e3e9e07a8fa59cfa2e327cbc07b034603bc0268f9700fa053c0568de5039a13446b44f979e963e5c0054fa38d2e1b127cbc1db053e09343a98e55016e39840aa8c6319423c8e07a8e7c8e27))) (q (q (ReplayFast.packedGroup 6 0x316c60b8d1906fa3c9468081d91db634b45b2c2b705c501ee0058cc71a323bbc6728d2500f62d946964a4d8c4a29321abc35701b5078e31381e30b56082a68ec2b719db06ac7904cd1856e3a8a655c1ab060d1d060ec824d0e8207fa653c65f0cba327e2d8862698c33bfc0de4c2b8b221302614c18d1a992ee61c483de96cb0ddc15b82df04d601a4044808f1c2a013475681531b56340462d8c9903b2011c07a806316ca02e4076824d1a661d4c21384290da634c41c48d2e96cb32640318c5b02f603d415b818d00d2022475a8d3503563c841838d3705563ee4126407b863a0aa40c680691c2a01340a98c5b01ea05ec39281d503b234041488204801701ec0058d4a969717541fc4737837e028c3798736801701ec0058d3c926f00e40be8e968e3f0a842ed8642860f0b146dc42718b56189a098c70d0de9002e03d8cd304e204e400581db054204c4137824d1d9a0384045806500f63ed40c6817d060e1c144968037008a2efc6af8f2d1ad2123c6b284251b3909c603d8cd30016076c150813104de093476686f90eaa1cec070808b00ca01ec7da818d02fa0c1c0df8705125a029c02285890916117425c8d5f177e35a421484d2826301ec669807b18463ed4005807b02622efc138823303b60154655427196c62d9438f8c6282633d5403d8ca100163ed47a5818d0542076c726824c80f701ec13881311a3a334469c8c1f126e33b40c680df16962ee46538039193e03e411b8f1696c3037c375873b1b2206f25a5cc1f1a3a0a9c6688ced02fa037c4aa8d0d16962d7e0a98f3a9697307c68e82a719a233b40be80df12aa318402081491a3a0a9c0c681db01ea1c9418f83371c6e391c73e8c9e92ab09cc7b1493799a2307c6f28bb901ba00e464f8195046e05146a8492d80720374757430182fe03d401c80dd03b60224153806500e21b943738e351d0e1b3470c8e751cd20934128868d0b4e09cc18f8ea8826309c403d800b0542353c0758131199e30140ed826f049a1d4c73f8c8d06022e5c1198039028201c2180c2a1199e30140ed8301188e1d1e0278f76860303ac0c080411aa504c6098830118361d1c0a08c9c8e8f00e40be8b5f16c208cc0c680eb1d2e01c437286e70e961bcc050827d0d621e1c64e80f9102635ec0b2474385d60c82180c2a103b60c0401c8306860303ac1198f6d17ed04c6098830102863272387c14918bd0c060988c9d046a0c0237fc46701450c060988c1b02fa2ed407582a100ca24940a98c5f10860c04683807f062303e40c680891f7635142c886ff1f8d0c060f78279052a2552098c1310272050c5fb817d046a03ac3a38e5a826308d40ed813106022e34188815317ee09bc7b243118e8601045fb43018262076c150830717ed04c60ed80eb05420c0401b831102623ddc0ed8fb317da012440d8c28862303e45bb826f1f4a0932098c03703b60224075870f02a60c4414a813112590c460a983108e1f076c0c680eb035e0a84390870f0e8601040248c2d182630a40008c2b084a01fa3a1c0eb1f662fb2387c26d1ec6011c5f6430181f2076c04480eb035e0a84032830716ee1d0c390830117da3964609807f1036109c6148c2b09f21c3a3a1c1db009e054c5a58c1306230c4449b836d1eb61d0a5a5c1ef04da0a54496430781d605f46a943019f020c1c18080f903b6063404480eb035e0a8403287210e4a1aac6a98b4b185a2fb472c85911f79354e1378eae9a9f002c138807b1a9e333c6028cb703b609bc0708de5172e08cc7c14d4f801609c403d8fb5183633a46f28bb51a9e051464e4d4f9bca2ed411980e1193a00e4038893b8dca1d8e7238fa08017331c0058d1884e301ec6ab82711a3a334469c8bb90ec633b4653893b1aa608dc6a74e499e0e38de3848735022e06f46aac2f70eda1e541b84d4f994e03940c680891a9e327c6a8c0f91e2d353e15381db00ca00dc01f8d4f090602bc135824d101a1d4c73585d51cfe3b0c6cf807907b63542653c141193d24ee072818d1276327a652c591037d24ee11b80f91f611d8e66880891a72068c1bc893b193e31840ca813d00763eac3b14c759b8a00625abc4a309a51d8e1538065011e354c074876300e61b943fc8d55091e01b46a84763883a354a138cd5700f609c468c8bb500ca0a8411980e70ec6317c02a893b19d22d5c7bc8d44974f3c547704b57993a333c0ca8089011e1bfc0a087f90dca3f2a49dc1a31e851d8e66780f5193a065409e8e368dff3f14247806d1a8509c66ab8fc116ae09c411682331ef62e9a138cb571f82076c14f8d5700f60cdc37f80eb12762d445a98b970ec6311c02a8c8d0282204c0c7830118ea09ac13880af0906336401f80710dca3a1c738825092772d5c37f8fc1194e24ec0a68055031a3eb463ac0eb03b6019414f808b049a1d4c7358e7f1caa3b0c03880790916001401f83fb09aa120c40a8ca49277053449d805718ea09ac7c989f28dff1bfc7244e7186462f3673c836696af3f040ed8065053e355c03d8b57045a08cc5d38b9717a2015c7da818d01de3dfa5abcbcd1f82076c6ab86ff01d639c45cb8763188e01545ab4e71979a1bfc09c8fc1194e39c402a805712753d9e07c88149ce303ac0ed8b579f5a3e0a37fc1391f82355c37f8b97196e2d5c0a88cc118ea015c7d64bcd9f82076c032829f0116) (ReplayFast.packedGroup 6 0x2d7c5df435186ee068c1c887571e8d03ee1a882de814f03ec6a782a703b601941ee80a70e2e1c4c0d58ca101f233bc75a8d6a952f391c71647139a9e01940ed82a707ba029c38b895500d21c4c650801d00560adc15381db01f21c9418d8d0f19de0814135824d0eaa1cec630471387ba0adc15381db0116019406d848b1d8639ac128831b0e2520662d585ca8e2f05f467740a7812e0adc04583770e8e0b7c390826b049a1d547358ecd0e763b0c37c8f950142029c0df8041008a12e4638881b18f513860bf81cb029e318a07dc0fb054e076c03283dd0e2e2fdc61180f9056e0ddc16f826b049a1d1c390872509c20c6c69c8c2e8e2f0f745af87171942023c03482b7054e076c03280f90e4a0c6c38981ab1ad61384778824c8e270a9c04580650e2633ba38bcb5f07ba0a9c0ed8bd504d609343a98e551f3e3282389c0db1c560d8a270c0f91c490f760c6819519210ea615381db011601943828ecd1cd90e460d1837b056e0a9c0ed819501f21c4a07dc1a3056e379465082a703b601940ca80fb18450d46135824c81f701a4045808f1c96036c135848b1d15020603d808119ae2e5c6468351180a03ec65b819116a62d4415381db011601941818717188e01040c0881901e61c5438d8dc500321bcc70c8e6b1c2e3c9c7ac80a30232088413b83a909c2169c1ee83910f3d1c5e1818351180a03ec65b81910e2e330479d815319a51c5e15381db04e609343a98e5502690d4607d8169996e0a9c0ed8e4b04d609343a98e55191a01941818819188e391466940fb9e9230146468303033603ec7768c4681f70a9c0ed80f3025e1c54735824d04e63caa040c07b054e076c045806500160d446a98d571c9a2a5c5a08b4317862e8418e80c70e2e020412880fb04ee06fc3aa8e6b1c763b0c1b38f7102d12a5e1538955058e39646888f3b054e25546ab81db194603e4392831f152e328c07c8cf51aae31ac0208e489cb30a9c4aa81db1db63b3c61c8c951e76054c6504e4d854e076c0be8d8f99ea0c7412887531caa3aec6484d539b5a354c6c74e3785720b7a6a9c2a712aa3d340ed8edb1d9e354a6d6c2a703b605fc6148d739ae631ac0278ede9ae70a9c0ed831d04a21d4c72a8ebb1aa73bb461c435180f60d446a98d8f00f635cc03d8dad19460a9c0ed8d571c9a3d2c1264dad83b6031c76780f5187239146504d5386a201ec6a98d8f97863b3c5c64d73984e3b3c5fb44bb9ab6076c06380f518c50d46005807b054e076c25d8d7318520a9c0ed8c2d1aae0a9c0ed808b00ca392c135824d066239ac76182e303b60a9c725826b049a1d543c68d5706da39841a88cf502f631ac54bc1531ab50d4624582a7063a0d443598ca70c4a2a5a6b9c07b054e076c6148d5380f60a9c0ed8c2d054e076c725804d04d609343a98e551b6a356c75d8ca0949b065c0ca8ca2897701ec15381db001612ec5268c2997860c7412887531caa3aec5c64a4d854e076c0328c29149a30b66968c26949b355c15c808b1c9629341358d93049a0cc43128e6b1d862a5c18e8d73093a35ba614c2b9054e076c0328d53185230b26a9cd5705720a9c0ed808b00ca392c135824d066218943a98e6b1caa3b0c6a98d329aaf065c0c68cf49aa7124c6b9831d152d34ce6b88d2f9d7632a2696c31d04a22fdc3a98c319caa3aea5eace4b01562e8402a817b170112ee00582b901aa0a9c0ed808b00ca34b40e784bb0b3230c45e18bd517a60c740cb849f1d1130c600582b901aa073c2cc8a4d184e30c46178bf7093e208a526c04d1b56134405644bb81aa072c0e7800b0572022c5268c291a5e2f0c25d8bd49a5f01342aa80ac949b35c45e8831d02aa3cfc1988a4c9a5b0b741be8c231c962efa614c08b184e30c425dc31d032e124c744407b801612ec03d424f85561eba03dc07b175e093c60b80dd00723464663800b1a5a0aa418e81971aa634bc04086f10dca0284051807304d611741fd841d1a66355c6728c29037e0db42c482df01b2134a6abc07b175e346469682a9049e305c06e8d530072331c69786e500e61bc405180a104d6107469983fb08ba065c03080890016135406c848b05be3c9c3c688289aa7331c1278c17001605f40bf8ce518b634941be8151039603546d44d358b32073a414c36d06fa3cfc746424f8016093c25dc2b71d923492127c8291a32331c6968d35198e34641278ce51a5a0aa4414807b175e039418e8c2906da063404081bf1a5e1b94005808900e612ec7688d0089770fec2c4806103b209447358ec3091612ec26c8d329aa334b46a7c2b71a970dec1714829801634945af800b198e093c672817b18b60154055826b00f62ebc7538d011a32076469682a904961d4c72a8d4a849f01ec5d7800b1a4a3464663837d1a9a34cc074824f105234b2127cea71a020764154831d04a21d4c73f824e9a9b166c6d6424f9d4e340401e8073049e3df26a5cf67193134e60d583628abb01843fc8f610aba09d46c74d35800a001c0634d2f863a0aa43a58e871a5e004c1284d3186f60adc7564d2f863a065c0b2424f87f60df417180d91d4101ee663800b00f634bc6728d25182e037c0be8d19049e34b45afc37716c9093e154824f12aa316c5af8d009a5f34bc692424f82fe03d4154831d032e3b6c0b281d503b21c9c6808ecd00a23d441274d2f9dda)) (q (ReplayFast.packedGroup 6 0x5442cd81d2814f0204023800b0382029a1a8cea719c107060728d4f01f72d7c67740a78102011c07480e500f6076c05980b900ca002c0538cf518a633ec18e80f5007609443a98e7f1d061b4c753838719c208bc03b8e6907f60f642ea80fb19f1029e023807b010202e400580a7045e15742d340a78102011c07480b3017201ec00580a70382318c07a803b1ab6076c032831d04a21d4c73f8e830da601dc734838707f60f642ea80fb1ac9070605c80e9014e05a61be8d4c81f7128c1fc40a783b635c418e82510ea639546974047810201ec00580a7172e03ec66b8047180a037c5a040478e2e03ec66b8cd119823d241188cb701da337407d8cd719a23304623804719a6334466082b701720ddc40d82df19b209ac2e3874081f703ec60280e301be337465b8cd31e4a05540418cc1084e09cc66d85df0462203207dcf4902d1029e040807b0016029c0e080fb09762ddc06f8ba1177e0d445c644bb8e8e3bb427040fb838212ec5df8b8d01f20adc1bb81db016e03ea389c1a30ead12ee6a78e4519de03b46b4839180aa3de20e0c1c109763d1c5bb80df17420e445c644bb96be12ec270cc2301be33ba25dcb5f03460dec61184e1072232820e0c1c117022efc05b80f503b60adc1bb8b8d01f73d7405c875301f5070604782b703b602dc05c80691a9e2d7c67784bb1a3a392c6b58c6304d60b8c0bd824d06da1d5439d858d038112ee67780ed1ad1029e040807b014e12ec389895f16d22d0c5bb80df17412d0e3a38b4292bf12ec053807b010202e44af8e451ab62d0e7678ca08e27029c03d80810e2626b67768bbe8e2702e43a3895e8977029c084807b010202e425d8e4d0e262ddc3a38c228e2701ec04080b9014e042425d89ad0172042425d8e4d0e2526b602a8747174203b47bc8bd0897736b46b989ad177d029e03d81db010202e40538b6109762d0c5b1cb6301ea031c5b4cc2701be33d25b1cc5301be2fb25a1c1db016601940268dab168631ac67a80f501da35c440d84271ada3f246b74b4383b63b3c7a280c6897701ec04080b9014e2d0c25d43019ab6076c1804b4380f6076c00580810172029c5a18b61978639cc5c04b4382aa0c7e1be8ed50395029e0ed8b43014e0c7412887531caa3aec18f4b439b5a26b4389c1db0e26257a4d6c1db12be3ca4616495f83b630a249bcdfd04a124b676082508e27308c725826b049a1d4c6ad8c3119410c7e648817b1871029e635817b19e902060058081014e2d7c69e416589be14ba053c08100f6029c11b81648623162426c4165999e34fc0cb82ad1e0a3272053c081199e01ec0058bb5014e34f415b83770e8e059416f8c9d18be306c135819501f201047af428382fe05f462f8eed19d105963a38c5f1a9e33a40bd8c9d01f206540348065011e01346d583111d6a0abc6a38cab1a91029e0058081176a01ec69f831f1a7a333c0cb82c70e8e029c62f8c1b01ea01040bf892d0de6386471987130142028c08b81650c6a379c6cb8282925b1c5475d8c9c8e2701043798e19014207d408b431f810234fc0058bb500f60c7c69e41e380a2078c4d6431f999e1d1c62f80a7183605fc18f82e3057218944af431f999e1d1c62f80a7183605fc1b6837d19d23b9464e40a78e8e317c07a8197009a36d46d58c9d19d23aec0bd8e471f761cd46528d44810301ec0058081014e0adc38982b7063e06344968d4b19dd24b618f818d032a2d841178b63056e0a9c0ed8377125a30345a18b68925b0ddc18f818d032a2d841178b63056e0b7c13581db054e2fdc49b892d02fe30e25b1cba71a1e34c46774b61863e0f745b08c2f063e062c15b82a706f62d8a5b0cc2f063e31545b083dc98ab06340c582b7054e3b843728ef906f633ba617c31f032a062c15b82a706ee3be43728ee100e200e45fb8ba786ee0adc7568c94863f0a9c0ed831f16be308c15b82e3056e0dec677817d1de224b25b4ced312592d8e77c86e51f2d0c7e15b8d4f063e08bc5b4431f854e2e9c37281db1d0e093413582510d5630bc6778e0d18c62d8c18f4c2f974e1b9415381db1d0e093413582b717ab0ddc16f4ba7856e3b845b4c2e306ee3a8c6874b619a62343a053c0a719ae2d840cd8c8c96c30204053807b19ae08dc5b04b67845e3a9c6604b61854e3c146464b538d2e15cc3644b519d7a028a5a1cbf702fa3242053c08100f608dc0534a4d84d60b9249bccf719410c061808c228e4b304c76d8c548d9b2fdc76d8c388b4f3a9c688455d83b60c7412887531caa3aec7538c94814f020403d80a700150c7e15381db0116019407a803b02f601c439286e50dce1bac18f874b1c6a1b3470c873b02ce39d473485a7037e138c346855d1d510c0676d8c62814f0a9c0ed80a719460c7412887531cfe3b840388c9500722d0a053ca4d054e076c1638e2106062d9c5b4830119ea029c613803902fa01c4496827716c1029e1538a4d1c420c0c07c8ba71a22029c7684301854e293471083031ab603e45d38d1116d22d9c0538ed1184e0c0467b8c6a814f0db415381db014e328c18e8f4104a23cf43a9837d1cfe32447708937192a2d0e7538bf6814f0db41538e210606356c1be8cf51ee631ac49b8c271c1a09ac1488f611a21020603d800b0102029c15b87138e260b8a5a0cd4f196d1c5e3a38cd28e270ddc66940a7814e) (ReplayFast.packedGroup 6 0xf9c789844685bf0df416f4cd389320e342f083e699a317841f24ccf88aa154422d4cc7811a125c3fc4cc1855a067c3d74ca98b1615aa651c1a301b532860d280da993b0acc1704c998946135264ac2b3051632460ef8262991b311c06d8091066531f6230845f17d131c60a28bd698d701b428346f98df20f92630c615008d317e2f6822498b73af40504c5580923e12629c6150c89311e04982bd01b530e63118dd68e17105c27c870b00e530c607980f917b11c2e3858118985f18d47a94c2d80c6389a614c1d904e63ae2613c49d0bb20f8260bc0d9044a00846d543d589520f52606c18f1ca604d2602c1a706560af41b14bf78656362a3cbcde90f2d2f4e522812b9342182451e41258256007c0924bd18cfe1e7a1eac39b07f10f2e1e5802307a92f0e1ca83cc977f0ba43ba82f6976b1f4440847898c561e225d7c3bf174f13a427f4ba185d20d041854b978f3e200430d4b8d8f0637a474c4b8184b60cca5bbc5ab0c412da61df85ca96cf16bc01a4b638b5e16b401a4b61858a196a5a1c115030d2d0634b86c8935b39e4395495f84b6188a4aac36705d639e4192492d8afa1b22414c25b065920861758324901b077c1324789811a022c2d1861a8eaf137c29a4755857a0cac747475180ca1ecc7338e170f5e003c10e4741811a12643fc472580b202b2390c05b04151c5e37987ac8e270e34206870f87c21be678d80748de3069479046d980c620846e381368d9b0604050455d85460dbc1a744e1807e039c11f841900e912ee2d8862087bb0134056431f8572129c32d43018a8a1d3a141c5d90c85070634b86c681f7066c181812e818f03f40d0817280f7038c02284670149011e1368f568017002c023807b1a32327406381451769031e0638ce91a7a1d1c38740c7827201a407d8d45018e038c70a8c1a81f704e46678d3d1e76341c7968d41009603ec0eb808900ca1d1c6a78c5f010634fc07a8427055a350c2ef83890db20872063c139199e351469e8069011201947948db51836353c00e803700a60a0c0418d3f1a820ab40cb846701461bc43fc848b0ea2124c6a38d49010306942d3407b808e002c040807b01ca03a406e80c719f630341c881c083c70a9c0ed831d060624b20e0c14b18a5031e06381c10272078c2ae8c2283c73ebc0e0c1c11ee9031e0a28ca880f702040238139097601ec5cb8cb700d2037c70a8c0480f712ec040807b008e002c0f180c7177e0f7402340c78e8e2e845c68747018e0c7a0f1c1db0602078c09c80691c2a1c845af8b628977138425d89ac8acb0dec0e544bb808e12ec00540818aca011c36680808dd3178c2f486788d9b05347cc45a78572036a2b2c081008e15940a28c8c8acb002c023807b0aca3b5409c81ca8acb0a9c0ed837b06fa169c6ad455d80aa02b42ab812a814f03540e5408180f6011c0058081014e2e845df8b97063e031c5c6431f96be2f0a063c1db054e0c7412887550f1a03e418180c703663a32180cf8b1741029e03d804700160c040538717063d029e09c8ee9054e076c05341e398c6052467740a782723cec0348e151bb2020c390801d084e029c0f18d1d0a0d0c06005804700f60c041eec1391dd10c06180831f996e311c09d8c8c860304e479d82a703b601941808f550e421572180c1391e7601a40458e151bb21c8400e8037014e078c15b837705be0f74135824d1cd63b3476186f918fa3e54050813b17ed020603d82a703b6011c09c800b01020c047768b970d9a072c15381db00ca022c0c581a3034a2f0c5c68bd3063a03e418185650dd10c06791830102720c7c669430182720c7c38981cb03a6068c180804d015a13446ce471386f639841804081801601ec15381db00ca011c09c84e11dda2e5c5e8808103961b361bd8bc30b4f0c743c488288abb308c4aa8d0e89c3002c02384bb177e002c02384bb19a6002c023807b097604e47aa830106f6068c0e544bb82720c7a040c18b034606945e1808117a5078e61389551a21029e063872501ea25545f6407b808e01ec5d7814519310206248808080f701ec3a38d248103022c154831d1d1101ee0238c5b00f6339409d8c9880f7002c02381391e76340462d8cc703b23bbc60b8edb1aa1011e005807b010202e402380a7176a039406e8ce91836333c0f18ea71a0d078e6a781e286a3387410e41e3845e075c69f8c9d02d30c0c75d87190435029e0238081016e029c67480df01da306c6a281690e8e34f20b4cce9199e317c07a817b009a36ac7dd8c9c814f01ec02380fb0016353c05340fb9a7a3c941188d06814f011c6678081017201ec64e8d3f06063aec38d8e170436075c0f18d06808f020405b80b900f6002c02380e501d203740538cb719ba301407d8391188d03ee5b3808f007603ec15b837b0346205c77c8cdb0dca102c03b40fb99ae323418180f31cea1c6409740a78102011c06e80e5017201ec00580a7181a03ec0b48c271846068c1bd875682d3076c69640fb81f6353c61340fb83b60c7412887531caa3aec36640a78102011c07480e5017201ec00580a702d212ec07d82b706f6068c70687131df20a4468786e5007a3ea403b4169845e0d4470682911a1e05a468944bb814e020402380e901ca01ec0ed80b90016363c0ed8e0d04d609343a98e551d0639d469981c107b33cfc6ad41c186fa)))) (q (q (q (ReplayFast.packedGroup 6 0x32414286910d2a0dac065802b1c7a033404a8093123e22cc43c892307b218241a4890f1a7609c448b865d0c2a3572142c0cb005638f416f86a1123e21e43068609118a243c13bc5a9048b0fcc2fb42098dae37a417b41ed877e10c204cc35100e9002e00588be805b1a342d286e28017002c48f82df0d45002e45982df1112002c42e8cdd0cf6032c0478093005602440b182ef0d56332c6008c8b04ee1ac43c38323060638f4662400b85be222404c8095012600b42a68555001609140f68853068e213a0f6c2ef0cf6091431786ab03da1ac45a783370ebe0a1465e400b9112026416f802d0aaa153417786870cf61aac005809501260824428885310b2137c313859f0dc5002e17786ab011e024400588d511ee0d12005c6870cf6032c04a808f012600ac04886270b3e16c4112800b0e8e18d404f86e3180214b447c4747989e232437184df119900b617786870cf61aac04a809310aa237c016855111e2137c0b18747120209c431388ff0b3e18cc371474785de18bc61f402d85be2154467809f11be0254047802d003a024c0488c1918020914608827111fe0f4c1d58c20868f10f469e409981322172104c095012618bc319885904e2215a04cc8890cf61aac16f8513013222b445486b10a9e1ccc45581630a3e20d42ab88a5013e061c0c28109035e056204cc5130b12222433d86ab05be0bbc04c86330d621e1c1a3874710d633dc0b188af10120cdc10488ee90d702540488c4309de23bc67d854a8e8f0b7c44485130cf61aac04c86330d621e1c17787470646058c66e47478a9e30f416f88890a260d1c04c83370a9e162406680cb0192025404984e90412161c2848db70d32197c314420991120bbc3198b4f0b7a032c047801d0056024434b86c70c9208941048bf4868f19ec04c82ef0b120d1c2a787470d5618cc1b387ff05de09142d181ed169e186419b81630c6e070447e43478d5618cc358875f11ce09140f68b4f066e058c46d855111920a161bf809f058e0a1204cc5890cf61aac04a808f010a024c048886b10221fdc28f80990e8e09c4471854f11ea155c0b188d3068b027c600409985de09140f68ccb1936306469e8347068a02640be8e29091a125c2c94747811e024467a854f11ee155c3a38c0090d7025404986350c5e313c48782710aae239a432c6370d711c866268c4102fa2f9216fc2df117e222443180cb005638f41be8377012a024c45988650e4209c448b885d019a343c2a788f902c6154c2ab84d7120a236421e8cb68e430ddc1be8865011e024c01587210531219642e8c0718160c745e64863811e024c14b484b85d20be216fc2df117d211e34c8f2e90871fc43824747813e235216fcdbb123e023c049809117260b7c4218747180e343c2a7855710da21940b1809f17f91d1e421801d06fa0de46da886302c621b42a7854d10d6144c43742df805609ac00e82050e8e032c0158e3d04d600740498091197633f416f8ba31a050b7e04880931976032c0158e3d06ee0b7c6434747819600ac71e826b012607d45fd8747108e2ea411c82e11a29211e065808f012608bc5d88b8516e20ddc16f8bb317320c0c0be884a8e8f00746da8747180e211a5fdc26b0196023c049809118962ff25d1c233174636d46074bf990f218244874b93819609ac1708b9297eb2fd41398c33197d2fd65fa8bfb0606300a5e6c08f01222f346054b93848a36ec48f80cb005609ac0648095003a024c5c9838306d630745ff8ce917f130765c98383048a09ac04a80930122321460886250c4e1b0c339854b195e32f42ab855519ee058c6884c1191ee153c2a68cf4972709ac047801d00560de45c9831d183a08146084b9384d600740158cb890c7032c0158e3d012602446448cc3199233345c9830310c52ec6117822d1761218e1198862983b09cc1368c1c99d30824138891699bf37046f34cdd8a9e23e2607cc0f10b9321e6438c0f109532f64278163119932e65ff820517f1312e13c82e119912ffe047809104e609b45ff4c11982209bc6854c3f848a2d3a603c093187e301c0be817f1895301e61f808f01262f840bd8c06981f023c0498c0f02fa337a657c8f910ba023c049809102c6027c5fc8bff04da2ff247bc8f710b1313e04a80930c5e18cc6274c93887a185a643cd0519260c0c67e47d38eea1f4a5fcc08f012602445fc8cbb04de32f2642c01d00560812619ccb90606321a5e6cbcd060630cc642818117e930f60b188f8979b023c0488caf187a06045fd4b4f8d56024c0488325169e2f32658c30f0d4530fe047809301222ff46588181187d32de04a8091196e164466e48fd91fa0d244554713892a1c4a65ac01d0056082a627c8d504e2234a47bc16311ed310e04a809109de15f42a541ed8d5607b2605c08f0122310c6748c4f02fe302a621cc431969344642a851310a1343e014801d025122be33d86ab0a2621440b18e70915b0254049862f0c6622b44574d0185d637c267dc55b0692207a407c03900e63af440748ad84e222b267cc68705de0be477e830a99ef236c28988f099eb239c289890099df1a1c17783391bf5310e6218181180533a60bd817d17cd339615a8cd699c301640574cdb8d021db43e5827f05f907b6317824506ce39e419041eb83d607b433c4cd981160a7c3824cd783ba0892223c495071a) (ReplayFast.packedGroup 6 0x327e0728e9c9937124465446d9833a1b62141c49d050505a61568168991f08d47e84307811e0c1a052c04301492dd60328b7491b30ad446c486d833221b2645c49d19a11bfe07186fe99130adc65146cd80821b32125c2a90495321e0768dfe905703ac4154c858932209a412c4951049207601c881c8883123422048dd83522372419c1a91065034e2a980d28d3f010434f4c79857236a263bc2c318bd31be1a0880298b706ac7c34c51834a34d22a2c1a90a89313e0268daa860306a41804c4d857635f2625c5e10d9d3116044808b1041310e2598c3f857e036a61ec32b070530de338832c986707ec1434c1d83ba38f23cfc79f0f7611ba60cc3590d8d304615a8228980f07741134bff8b5617325d1c14117452fd61c483e28e1f12b415f861f0cb51b3e38786ce90ab076c42a4bcb8d2e2f26277857d0a092f1e02d8128975b2eb4595863115c12eb6316862b15b92e76199828b1bb92db601c8b6c8a8b04142a2430780d20c1a5c7c41d0b22131a5c4c71902692dee2da803488830e2c22f844096e7187c6674b6f83ca37325b6c0dd18b601c2483c04b0822171c1d748dd8956151c2c346598d3217c232bc65701b2196246dc25b052522ce15180ef1b490f6e17486e2861f1784459402787b60c3c205806908060ff45c78b8917ea009a41ec1d717fd20e63a2821c9067151c0ba45f9831e30621edc3db08160c3a069c06d0a0e034c067883887b70c3c034840307fa0f6c5e485f9004f0fec06980cf00da009c00d850710660f3441cc54f16de161a2fcc30f07fa100c03483db180e2f221edc5f9061e236c1ed48338aae36ec46e85110a2e241a1edc13f07fa03cc08483fb00da01a40ab8507107215b44198b9d031e39f438a871d0de61ed41ed883c906730445bd8832907320e46dd851b108120ce0348b6d106520f6036850707fa04241fd80d301a201ac0348ba7175a20dc28888390ae62dcc41e85e10cbe2f2a5b9c0d300d217541f384d500120e3422e869f178e11e45b943db80da01ac1ed883d0d32142c33985f6983303ac6164c0787f6301a608c0d31c452f3e0c78bc581e639f25dec19d1cf90c3e210830e973f11d46ca8b958a9e0f325c5c4d30aa60f3246dc8db0b3231aa187c06d00d217e41878bbc8d3f060434f4b758116076c368469f81be028a187c06900da0fec067802700362dd427a851109f2145c5e283cd0d3e15540e781cd061e241a34fc06900da2e2c09f8109019e00940ab8b9f10722e5434f850696eb01a40368b8b027e30646088b75003602b40368069090a121c5e7840f17892e7e034806d171604fc0848b9f02ae05ec4194c1180d201b45c580f316f62e540ca8cad18213066036854f0a0e15b46dd88dd91ba146c4764c11808205fc08c4c07804e006c2a98c068263010406f8130981f01b403586990bed204e181881298171a6428740a584f202925fdc5670fe61c7236dc6db09892f0e3ba82fc8bf317e42ad8c6a8bf32fec20585f896ff076c10745f996fe17e45fd83fb00da2f0c20b841d181635d25e1cb7f0bf22fec2ca8bc2981b0a9c7344bc387f601b420b841d1aee2f0c6bc4bfb8bf22dfc1fd806d00d22fec6068bcf081e302c5e24c0d80d20fec20183fd1792302e013801b09fa301e2aa83cc98073a0c10e4bff845a233a5fec55302512fee2fc8bf58b2a31aa34fc56d02e91a3e347869e979b050c0c781c29787009c00d848109fa0f322fcc5f912052dfe204806d00d22dfc5e1841d18ed2f0e034806d08122dfc63c83fb11b6105c637806900da2dfc61b81450b32055c62880270036154c2b683cd16f6120c6228beb02fa20ca5d9c7b11cce37143d7800d1cf92ec62d485cc975319cc336850a97470ab478245f99b76146c48d45f58bf219b42fa48db87f6236a098c18102612e66226862097270c0c1568c0c97230e342204b85832a38a25bdc0cf004a05d25b7c69712092db65b68b6f02fe2e425b6c18102f62db2098c0a3026204625b8c6df1d311c3e00b80070e1d2d3e1d789238f461b9a48bc6e50f560f7a38bc7170145243e1748d5491ff034c067806d11fe161a482c06d120313a428548ff89de142a47ec13b170d04f609e8141028e30d209ecc4d027a323a47cced7044123de1a0880311eb0dc4478c79b106123be1ac838291cf10f423748e396f608dc62b422f846608bc68448df8b5217da46dc0d309b123666ec88d5804238f2469c6eb0f62101c1ef800900e515760c8855c919f0a8410746cf8d9e0872466c195032e37ea464c38907fa0f7a45fc1d711670abc10e48af809a3672456c4b107f122ae2d88628915311f4452c39508a5222607a817f02cd15162a2817890df381c71e486d8a5605aa435c19f05623bca42ec1951cdd216627883a30cf1215e2a3850c90ab0a9c1104853833604da3acc24d0eb21e4432148439086190a428c79f1002185a3f0c8010fc11f7603481c902ad06163ee8184909f1a5436248358346311a3afc5a90b951d1e2e685cb00be2f0a350c5ab04aa188a348c635013e11ce3cf87bb08e5167e2af852e8a5b0ee41e18034880318cc0fb82cd05110f661a0837286a302540498c9e868f1a0466f4345975634842008d2285bf345c69286151a550a1616f8285068a1a8443c89150c06247a1a2c28510f224543018693123d0a1645f82df0196)) (q (ReplayFast.packedGroup 6 0x1bac038800704392e160448b8499b7387413ec6ad04fa336c7124e1d8f961b5c3ca8de91c3a0dd26d2c67d1b490b7616e80da9eeb15cc2ce4f738d2a19543634f71863e1b2a7b6c1151d3137ae02e83cc8307060c6f58e989cb31b1c15f8e590662040c0ba4f6b86ba0d6c06d4f67967218b45724c4d8abe200a2fdc623189a17ea7b2c6ff05c13d8e3378671020d0eee2d683bb0b952e6e71986e6956317ac33c4a5389be13ea517ca53145d296e2d782010b9923f652d8ab0827b04f45cd88fd16f934361368370951b1aa43558a8c99f71a6467d4d078122024c1994c13982634341378d069eb702547ad4f6183560cba37fc2b30572188a102c0450dfd078633a81e104093d7e0d381789eb70e5401a4f599cfa00343fc4ee3857a09a2664c615049929861d0845294a7298428d8a528dbf1b7c17b4ba18d02332247fc8ff18d52b3625783f895371a2c5d04a5b95360ce453d4a57863a24ba52acd6d1dfa2e82529ca5514ae144c52d4a4f949e294a560c6350511269e5668ee3134d08be5608ba5045e33fa7abc1f51bcd2ede02c8f6a95832b045db4b27894a134a566c341069226d2540c2c30449294e540834914a52b0611c822d17552aee5668ac1157525563408954945f28bc5334acd959a2c0c2888b269583145c2898ac0976f346c1178bb6872f0bd41cb4a4f86820cec5274f558ef620ba7a8c0ff020219e27a4cf491a3608dc5db4f4d939e2b143018ac89e9713c41d24df59bea32da7a4c235047e2eaa2bac5750b391afe35f867886af0d541ab4f478c1226727a2c6990be535362198d4d1bb129e6341868714f13d0e2fe8a4096db09e45b646078c0e18244e74f3f87e610c279ec2b706d13cd630489c69e5f0d645a94f2b8f721f0272cc35f1cb20cb2266c4cd01b53ca67688e609e471a6433c8b7b8b662dea4f5c60913d53c6e33485309e2b18244fc4f0786d20b1416085f49dff0fcc2154ef981de130a779c6750cb13bc62c186c4935318244d447d38fa613ea760cec10ed53816702862f0c56283a777cec30f721102772cc6f1beb37d46b64b078d521a9c5834ee190de17d2587c6a90d4e2c3a3f0c7e10c2d3b7e0368f9a9db710f42364ea59d4a142276bc2c310dd08162e5805f04093b5634a86c6918713c46a04027804e230a769c4f107d60e92432cd7f10c93b4625584569d9f38643d64ec19bde14c275ec52d0b950b3e1738d5085930b3c1648f269bdb0d646f64b3d8d4a1a9c59e4ebb8956115275bc51314613ad62d48e9c848b1a641224eaf9e6a1962756c3f308653aa61748df09d4316a42e74e9d87e6196274bc55b0d913a5634b8e4c9d1f0acc1c14b118d4e2c42657cafd0c5e281a578c9e90c1a2afa55dcaf10a362aea51dc2f1065928be536851114b528ae17486870611289e1668370944b28945158a3b0a2228ca512ca27195e146c5124a27944e145c5174a6194c2145c52b4e8b9cd20cb2744c9a10c1a28a2739c603148139c61978331012639a2737c09101260cc2736c4e91a8139a617882f3006937b6198832f012619c46f64df18d0237c2730cdd70a1d396e1ac83809bdb0d646f683311cb30afc3634e538232386c0df4e4d86b21b22724c39508a9391617885af0cf12b86570862d0c5e2812716cb390c5e285a47ac8f50d7138ae3178a0a8cbb197416185f69c4f1a047134b118d4a1aa45884e2983ea35b2713c7cb1c4b1e541ba4e23837238866ff81888f3f027c3cf4e1d84f20bf2570cae10c6a285270ac39508b138165958633142937fe340872f0e6637a4358866505f137f631981fb1b5937ee0fd81f9133d3796199832f057a09926eec675065937360dc83d89b5b1a045df4da986823642567c62d0c562b3a487c341121d34ee69d85049b4b18cc3e54d8f8fe21eca35bc6390d121ada6bec1b91a2135e6017826484131a041044d778ff61eca5b3c2e90d1a19aa1e3c5d30b9a0f1c5b34d75866e38122a4c5490cf135ce35286b09ae31a6474f4d6f83f635b617482f697872f0c3584bbf977e1ac26b5cd87050d11c604f88110f7a11c26b2c057015935760dc8f529ab70d047a94d57858e0a4a688c3411a21355633484fa9aa718b43158ad69aa307bc17b46638ee61dd43e886b10cc613ea6a7c39b095211526a6c42b00a610ca61bcc370d91352e1998d49865a069c0ba48518d4e168c31588509a8f1a6433c4d459d320be41748a4a9a87035c1b44d418d2e19e269fc67b0cfa28fa69ec2b304d134ee33985f09a7313c401a4d35858e0dd24fac60913e932de34583410d711d0e65b87429a6737cc3a14d318d5634063408d0087470e8c1ca85ca9a5f144c28b8abe9a5b0ba474a884a9a3319cc33685049a2b212c6fa86b89a270ef43af4d118dbe212a687c1151a1706e40c44d05976a13ea681c1b90fe9167e26f859e8f2f04543cb4cfd806a0bcc67dc4f30cf133de27981068f2f06e4425879706e933d60778ef499d3008c1054cdf87e62f2a66ec8211be6379a668c3c7199b080c2e84ccb9326045457f4cc98cf619fc5194cc38342036a660c05f05352e5e33e8b96997f079415d8268997b03f40944cbb83722ab265cc1a1039d32de75b86b8972f1a9c3158b9692ab1aac4aa4b978b462e5a657c5110a2628aa5c7c0e9171d2dce2568b7291a703a44694cad81de0b62654c0651981) (ReplayFast.packedGroup 6 0x19c3d98e670fe21ebc141808b0c262dbc5f047898f1208fc11a823b16d62f945ef8bdd1e4a382c5ed836f17cd1e2682985d9080a0a94077848f00ce2d145a382d520aa0f843d98e670ff61fc43e1860f0c220a0c3238d8f098e36941b3882d0ffe1e243d783430ac61dba82ac2a501de414c16a85d9080a123c033801107ca1ecc73387fb0fe21f0c3d786110c8e363c26383430ac6207a829c5d9080a123c3b28b8d9cce0f92575c64719361fb44034a7d8bc20e2424e83e683fb076413681fd1d7229c65c688e488e718d42394a3f8a32147c5754721947e1c82528ca7115520ce45494a4b949629441a48a7c94970d0419d8a4a949f14042818e0691fb293c47e4c7ba0a631ec2318beea0a7119c22f8beca0a30c74128504f8712309a826ce55179d412e24785910806131a824c02307f1411e0c78134901f0374407504580aa04a2821c45f207a1854820c7c10f72110a81fc05d025140f622f8fb6a06f0abc11b86fca06303a420e84c71dd601ca62bceb10985314e24f8e42974b11e46a74b798556314a4e0cc2d1766256e00a83de92b3256411b82311749256667f823d175524c619981a7065914ee0d4853b02ed12162428b26924b24c449249338cf20c9c3134931926206ec0da8958926327040d9895a924b24cc49881b91249238e5bc88e282e7040c0b94b7998ae08d45bc42878c6a0a1a6aac0531b5511ee23d85391fb1351e08a8d551be12fe62748d46922b108c2e54879a0622fe481b88790b52032c0158e3d07e603340658095012617dc2fa8695194d21e681888790c06245281bc8c5206e40c281dc1ef178540e608a8df0a06f183443c48f18d061df23f0c8f118dd14be21e862d0fc214ba81ac095012602442a586730c4d315e11b823f18ad214633e88509157025404988aaa067329c31250319b76247a005c0cb0192002c1b1502f97ba171c5f4502d82fa06fa815ce6707c13ffe34a85b11ffd40a6019803105e9409e08e815aa04b1a9c31687caa0470a3415b8333034e036a61ecc3d052d40862d5803104b60bcc4af8271066612b40b88452999b024c04a827087930f24666501f84b640760568298a03715f47d142ed85da042c17c5019895a3efa80bc253065940567e98072a0271eac3ea501188f2128426a500f8de61a7a6d3cda71f31403624187248e2f038c7cc84610e2d38960cd8bc495db03a4712494795da147c4a3500b8a2614644a6496792fe04444b3500995ee17f457d4987930e144c4be4f9380923e4a708c0ef1c21401e34586a506921df2802c5b10c45400e2d886490c45400607e88329aaf0ce46bd83710482355a1d0c3a10a86116a7ffc6490be13ff60b1880a810312cc0404ffb8d2e16143644f6183523d827fcc6950c9217ca7fbc4ef14c1227e10b889e9feb039c11f898485a73f5411c82d29ca703cc0c78e529fe715340ba4ff186920bbc19045498a920cca600c25b06620cb433a81031066189a51fcff1147e30027f8c18118013fbe156821e989712746254b4f807e0e2c2318b4f01ba01d27f6c19101da1c1a7f5c6570cb612cc3644fe9857e09a2700cd7b067238027f3cfe7047608c468d4fe79a1208d467f4fe19ed61b22478c8f107b132ce0118daa98132fa45ef8beb093a075c1c483fd1cc93006604817b180128fe0bf8cb293473f947f089f6933f27bc4d181fb133d07de0fa81f7147d3f967f189ed0bfa27c27f1c6030c122ca27f0cb2f0bfe2cd2305c60b165d3f5601e8fd49fbf08fc03c4fdd807a01ca01cc03901413f6e304896084c707ac1314fd98956229276ec52902e90b4e76e82d29faf0c0c09a4fd5847201c27e9c6eb0fb214827e8c03900e53f2e06b84d49c9312847244f1985de0c8a708c2a51c2232b20f1cbe717ae2f645ef81e317c10e5e0198031072d04be0c78f19025d3f2609d8be4930b0a7c16c404382fa010c05146fb8f521bea4b9c0510b96082a494c985125206ec4b94ca581da32927e2c1e5057638f27e0c4271b553ef62ed88bf0e9a1ff43074fbb8ea20f847dac011002e083a615c4031855363e317864296eb363c321430d80c60194186483996ea20e263ac30d1f6a018c63a4fb9858608a2798c05f1e6208327dbc48d09853ed6184830d033639f27d9c4ab08a53ec633b86710a111fa62b381671c661fa27d7c4f30a1539866de8e608f0b017c7ad45318f0a14c252ac68b14a93eb64f98fab8c5a27427d4c38b00960062380c0610e012e6e01d80f502f603940b38b9b00e5241e22f89069f4f06745e24fa5893623227cfc48f119133b60348cec9f37024c15d80da9f3312541c683de9f2f03d40c681668e1700ec3854f95833a04da7c9c38907fa3e2e27c83ac9f0f128423c80ad0046114a7c2c5ab0c453a5e19b8e969f07039c03a4f818dd601ca7bfc5b112bd3df608a884a91cb0bac191489f85de0c22433c0d310cd224644f85131121219e34c89031efa219c28988e490cf144c30188669efb1a4c48d4bc98d2e01b45e44f7b85de0ce41844f7992be096c6ee4f77877e1d7a469c48f11a532b61528cac979f04ec5e7430783560c1a052c0e101491b3606f86cc951b1a945464d3f8d0234fa1edc68107b500b6353802c9ebb04fc7ae4b9380ca2e4a728c0631ca123360c688cc9767018c5d94e658bc239941874e25882600fc0394e1d8e92))) (q (q (ReplayFast.packedGroup 6 0x5565f28db500420df45f58d8f17de206c792902f02aa08b47e288d9044e3a844cc437d845a0df45f281551e4a2f7411d88d917c50df65f2822d00d20df45f881a510f212bc7848be31f362f847928cf486fb2f5c403837d0baa08b446a8be717e61ad40cd8aeb0fde326c5f78c4b884e32cc6cc4aeb845a08ac5f0880717e6127c46a8be70d6a1fc457584a916f22fb2575c22d0096089a403c22d0962012c63b437d97e6127c11688d517ce1ad41588bd703360df440384a315d62fba403c49f045a23545f386b5056221e40348f091f36191c40387ed19362fbc213881b00fe40bc2e9899886fb08b406a80d7009638f2116cbdf045a2fcc6d28f3b010637645ee83fb00a608c48178fbc845b2f7c1be8be3046a312c5f5822d17c2369479d8cf597ba0a54136899c9897369411a8d8f17de206c5f483890812177c1508f3b17ba075c7e7437d85720df246acbe5058223546da47fd87f610641fc839317d108b62588069012620d415f8be701b60ab40d08bd717b20c0c42e871b1c2e1ff40eb821b045a2f9463c8be291f321e42ef85db17d63e745f947fd8ffa2f7228ecbf3092603bc2ea829d07e62f5c031819b00262f7c15d85e717c233643f886430c8e185435a8bed17e2147461c40138336018c181800d0f5e393c741801304410036006800f11f11b6e077829d05820af45ef8be1189608d45ee8c0d1b9e35da182c5d507f60fcc5f58067060914761fa824120b62fcc2ea808b053a15b42a38bd717b2018c0ca86db17c614745938ebb17de184c07788428a3b17542a38bd90db62f8c045829d08ba14746d78bee8db70a7415a82b717be2f9c0ed830320b914760ca806301de33d436d851d17094176110871910b9416e5f98493093a127c24c8bef17d62fc45f6900507e6375c2b68daea0b30a7c82bc26d05a939960a08bd697170cac29d41fd855e39945c58beb094607f42ed905683fb01a43a287491cd61cfc6e281351cfa0c0c00280f918622f9c048807f034e311c5ee80db17c20adc0fe8be2a0af22fc03f8bdca0ab005400b8e7d0e3208725c5ce65055e178424e905319a629f41f38bed17d20e1c250847500a62e2a829c7b10f66371470b8e7d00260872732c3fb084e10a45f58be90712127453e8e650f62004c7c44fd780d22f5c0c7887910362fa481b842717d6141c11a8a7d17c61ec468e8fd6a06f40dc6d54fd79b8a3f5c5f3503780a208c45ee4f598f861efc72a8f589f1b01a406d4f0583220a8c3fc4ef981160aa43d74ef585420a9c5f18f1117c13a1615080ef096612b45f88e8517d93aae73384031f313a16046848f00ce100c7cc8e670d761eba724c5df07c1382e1bb8be48e7b00840f281dd052a37645f08fc117de2f940aa8bdb17ae1644031818f1d562f6c076813906da32c40e1873506ee2f6c076808b17ce0aa44d185ed0ff215d62498bf2809700ac0ee8bdd03ca00846d581e9084a173c81789991e122fa4025842717c20754705826b03fe1cf47438575034606845f3824b17b115d65f78bdb0b2215d44f24e0b83ba07940108dab03d210942e7902f1e6626665f08bdd17c60a54136823b13310df6171837d17c9379635a8c9a9b6703a403a4d8f87ae12dc6c7842b010636960aa8be49b1f014c6da8be49b1703bc2634d7784da36ca307c5d917d240bc1ff8c271aee183a676c077046e08f45ef8cad983a2f723acc2ab0eb1329e1c6838b17d62fa45fbc4251aa92dfe0458b7e900b30145ec430f861e0fec03f430f861e03ac5ed87fd9e4a2f92187c2af093a178411a830f100a191c3b280691f760b640c5834317ce1ff45f884a5188e2fda625c5e1093a03bc2038b6b17ca3c945ed904b08062e365c687c2861f178424e8e671d060f8400b830e880f03bc1578233080e312a647c4751c912fde5f082a703b6178410e8bf70e99322e075819304cd2fde3da840919151b0e0d584a500d2311c16286c31956025465346118c222f84606874d0f22190c309861517da22ce2a38dd68c2312bc0d58069188d115605b85db046a30343a687910c22185422a8bec8ffb127c13386bb833a2f5a320c06d095e06ac6234611866e176c11a887905421c7c3208493093e1acc5f78bf10356184400381db17c20af46768b6b00ea1bb43b48e8506d118462ed823505422d14647821d0e9a1ff4308860f0d0618cc35d42678bb608d4150820f011602240078be117b2323c10e832b057a09ac3a682670f22184c321420f8542019410787051b1a07540ed87f104d62f843218bf71b16184c1938de48133176c04c903688ab08d40c580c308aa1fee254806d0bb608d41508c4717c2076c6068c8f0e9a38d413687910dca2f7432186131a9e11d45f484e11f1a2daa22ac5db0186062c1508bef05062fac03684a907361fec4598be7188e2f84606874d0f921e4477c864308ba184c22a48b3833e065c5f8854717b11fee1cd84a90a1a116c22e861309861c7c3f887c68f1332ac5f340998006003c04c46fd811a123437e42d797ae31c47824283854a03bc2478067080a414c3c48cad047e08d411d8b6b17ca2f7c5ee8f251c162f6c5f3819105ae309c1c38011071a1c1c4598ef517da1e442c7845d05062fc43098eba85af414c3c48cad04762f7411f8b6b17ca3c945ed823517be382c5f3819101de0a9416b826b091e) (ReplayFast.packedGroup 6 0x2dac06483fb01322fbc6aa840f17d104be0648099083a2fba064c18917be02645f780c909222fc40d58be717ae0c0c0d28bdb035230c40b48591028607a409740c981322fbc0c581ad17b603245f381a703562f5c6188bf1028639f438e87c9190d032604c8bef02d203240ef8bd683d303541b6836f05c62f8a0efc18917be02645f78169055a004a0d6c09917de05a40c48bdf031608b40d081a316d62f5c5ec8c3117ce0224156830318e239420b4c0e901da0cd2067c15517b503262ea80c917d602645f7818917be05a45b5815517b606b42128be90bb616445f980cf01922fac04c8bef03122f7c032818b03be07a479387f90fda1efc260845d0a1a14a42bf856717e107a60648beb073606245ef82a716e62f820efc09917de06245ef8065031603545f68c7b071613043e187c10f7e1e943dc87f9120e110c15382a117ba184c5f08be303be0a2c13241ad82aa2f6c0648beb01322fbc0c48bdf01ae0fe41ea802307260e745f684891b3a023463e813917ae2e4c5f381a703562f642a58bf10a562aca0b4c16903122f7c1568219042a2f9c2f585f3035905a60c48bdf18e208dc18f80030da9033e045808d17c21c3c5f640c997ae02645f7848f03122f7c0648bdb045a06840d18b6b17b22f9c0748822819302645f780ed11b205a204cc18917be02645b5815517b603241188bdd00fe033c5eb87b11b8a05a2064c09916d605545ed80c90e3a2f5c0b4c14303122f7c82382290b6903263da80c9019f02645b5818917be0fec213842917d62fa42ef8bf4819302645b58dab0046007c03f881b205e033c0648fcb078e27b204cc18917be08dc04c80e517b606840d18bd717b22f9c1818c7103d205a438d8dc5000e385c37582d30baa3fba04cc3e303122f7c11b818b01322fac2ef840d1f760ab45f385eb045217ce70f8078813331c404c45eb834639945ed409981322fb404683e3063f06245ef82370bd62fc421080790dca39fc7238ca904522f9a04cc18917be08dc1f1818b0be60fec2118be9007e02645f986d5054e0a845f08be30c3e0fcc18f46d598e206245ef8065031639040448bd9034e1b5204cc237055e02622f9c39b03122f7c11b80d707aa37242ea87fb17d200fc20c80750dca38d46068be1199e16c430f85f28ff7035c39e43e383122f7c11b80d7017617ac5f8849717da0f8c1fd841917d21cf623a84d487c702ec1f187338dca1c7e63880788bd706245ef818b035606945eb85eb17cd1b5616b8be68b6b0c0c5f343e39c8e16d41f18be68bd72e8c5ed45b58346069c5ed8bd7186220521f1c0bb018a06245ef818b05ad09d620f8274871f03ac073833597b605545b542298316069c1148bd6863b0a9416c42d380e201dc0748419081a2fbc5f48d9f17d507a60d08bd71c722f620d6c1a3034e2f6c36a8bd6831316d45eb81ad17e607a45b58c7105a606220d6c0d5035a38f20f3c155038b050c5ed41ad83d207145b58bd7035e05040ab81ac838b07740f28be103ce16d45ed81a103462f6419a8be717ca0c7463c81c484eb124438041c597c22f745f1829504da265a0c4c0d51c7a2f6c0d18be703422f642da8b45168e079c0ee81e517ba2f8419a831d125e07144ab89b503121ccc39886b10f3209d44cb8d35052908a66188e7c83d316d40c580d701aa2d145a382291c7a3f1460e85d5004207540f481e700962f845ee8dd91b562fac09c83fb17ae17ac0d581a917ce2f646188335063a39f44d287150e3a2fe42bf8e6b0f6a26dc4dc824b07c6137c13a838f05fd17ae2da80d51c7a035c02585068b9f31c45b545b581aa38f40ee8bdd04762f8c06a8e3d1f8a077414c8f32835b2dac0c581dd17ba00f42da81ad17ce068c0d38bdb17ae30c40728f16835b2dac0ee85b503ca2f840f38337035a2f6c0d08bd9066a295a0d6c337035a2f5a2dac23d17b90e867d2856b0fda1ec2169c63701aa38f47e2822903ba2f845ee808b05560b4c2e785b516d50b4e06a8e3d03d208a431b80d7035a012c32c41ad96d6035439e82d3035a2fcc5b580e517ce062c06b80d500c238245ee803d1f7238f47e280710baa17ac2f681d517c21b9473f8e0717d60aa477c8e870e26126c5f68bf1074206a4309905117b11b5675f8bd885a706b45f980d517c62dac11f8be706de0a8c0728c1d17ba00f4169826b04da2f840f28d83045609945f585d50c3e1c4c5f641ad96d603945f380d5035a2f8c11f882b0eca307473f8fd517b906b65b580e5035a2f640d4871f01aa1b5439ec23d19591b565f8849f1c122f747218fc501162f82111c28b05c106b638f818b16d602240d68beb0bb2127420686d5044608f40ee8bdc835b06bc0af81ad149e088a38fc0d505562f840f28e3c88ab01b443c80db188e0a7416082b717c22f7c5f1808b03b623e410e80e7119e1d3422a8791083e1c7c5f786150ff62fb22b1c2af046e122c25784a30952191c5f88bef17da107c07486fd0ac6131a2e7c1a303562f6c6298bf08b6b07940ee82c10b6a00840aa8dd91b562bac5f584250b9e40bc0ac873d17aa2662575c0211b560fec6ec81e517c22fcc15585d5093a0f945eb813902aa2f6c160818f176603ac5f182e306ee056246cd04b0f921c7246acdb3047a201e7048bdc8fdf12341c584428c1f123c3e18e6711910df65f483890c1d)) (q (ReplayFast.packedGroup 6 0xfe407d8bef084e2dac5eb8025005202641c7823f0006066c5f38133995611545f940fb806200341fc8bd7017e009401480fb17e204cc5b58c71038a030c0c7819b032a2f6c5f38bd919122f8c5c58be116d605a41fd8b45168e3f7c11f86ed0dde1da43e48ff505aa30bc26141c5806200340998b6b18e205a41fc83fb17ae03c473e80031b8a1bac1258079031708dc5ef4133806200341fc83fb17ae02fc0788155084a079c5ed8be9031e16440c58e7d17e61c7418f87c90fe62f8c188837c81f705a4018800d07f20fec5eb8063017e0674248800316d605540f38bdb1eb2321a001c031001a0fe41fd8bd7017e03c46388e7d185a37140018f80801b2f5c05f80f1091612bc25484a317e22fb45f7819d011a05a46168bd703ce173a003cbd7017e03c4003848b095e12a42518bf117da2fbc0ce808d02d2393a003c01f066a15fc0038be3071e31c40998dc50dd610847ef4007800e2fbc018833507f20094014809901f608b4788905a800f00c419a83f90baa2f5c05f8169001a2fc40648b6b04ca04cc638841d17c61c6c6e285431c2e1bac5ef8073000e0882064c155038a0322132c1331b8a31c420e86eb0bdd00360b48031066a0fe42ea84f317ae02fc078819d0922393c044800d17b22f7c0818264866b0fec2d38dc50dd60cd45b5857517be150c5f18c710bdf0e3c7ef45e7884631c476c8be8849700bc249824a8a8700bc04c80fb056a150a2bac33516d6169c6e286eb0e36385c1fd80bf0bde179c5f180bb01f50cd62d3871d0f920fec0aa8427084a2f6c5f78be90b220df419a8be301f60c7c2ba45e787f602fc11b85e700e917be119839d0bcf001c10d45a797ae169c0c78bdb02aa2dac099cbd701e231c409945a797ae03c409b40fb97ae018c05f80f1006217bc15c82b5056e0acc5f98bdf17ce2f840cd808b1cf61ebc0b48bef0b4e176c42a8e17084e1c6c5b58c7101f5169e1fc85d510a610fe38c885483c7078c5f1843f0b4e2f7a2a1c54318be2fca2d3c2b5019d10fe5eb819b0116018c05f8303087e122c25784b11e4e2fc45f9878d10d510fe5eb830303b6078c5f1819b0116018c05f80f1004a00a404c8e7b0ea61e2c3d7825106a618ec2d38bf2849731dc5f941e383c62f64082810304962f7c13286c284972f5c0cd80bf01e2076c1818e7b0ea61e2c75c834f059a39d43a48dc510a5078e5eb819b066e0904078815f049605ac29485e717be10fc5f68dd70c2608d40f1443f81e22f5c0cd824b02d602fc04585290bce2f7c18181db1c9e217421f89368bcf02fc5eb819b00c609040af864119b21fc40178c7717e61b0c2ea85e718722fb430a86428d8700bc1134641805e31dc5f9849f09322fc45f68c390cea376a125cbd7033609040458063017e00c43918e3b1cfe3c9c1258bdf0c820b0c5f9849317de1b0c6cf8d9917d213845b546c38586416a320c48b0bdf0094014809901b5092e393878f1d9a1c8c74181db0606092c10d82cd1d19179670582e28ad3026411b8f8d16d50a9e0128029013205a406d84a717dd09962f385ef0cf102fe05f829d019f00bc71e40c18bca2ac205fc29d004a00a404c80db17be0ab45f3829d013202fc1b582af17e612b45f684b117d60e342598bf1004a19045f782a717c20ab45f380c501e20c6c1958bd910da1c8c73384031c9102fe1578bf3095a2fb42588beb071a12cc5f880250c822fbc1538be105422f8c1568be7018a030405f80bd053a03c401786b30c9e0994134828b06360cac5ee8bd903ae14ac43687230e521b4c3f9803d0ad22dac2c780ce8c830abc5f98099094e3bd22f9c6c50cda18822f5c58b092240c22dac493096e2fb463d837d0c2a0e2c820457f9b562daa2b1c5db055e08dc10e874d0f921e442b145438926127424c8bef17d62fb404a88168837124c15887ae87c72f9c1e3c19b17ad088e1598222873b08cc7c143358fe61ed45f483111f3e2faa188c3fb0b2205a419a8bf10922064c260845d0622143219ac3fb0b2205a425b84351b161324249845d17e6353c28683350c26187c40c854317ba2f8402885031b7e31dc1068bdf04d608d40ed8fc286fb05a425b8bed18f612342604335847621e403687890b2205a41b7882b0ece1cec5e68bd6863f12c404c82b910f23e32188c5290acd0b4e1628ec8845b0ae4748422981ca0534039421997ce382c5b24215855633220fecc1117bd07a625280c917d605545ed8069013221e420480db03d22f8c07581fd0d860b0c15f8be717be2f840c8836f206e177c60687490e760c440e141fd97c62fac5f9881b00fe2f7411d837c83d301a4252809910f2036c5f58f0905722f7c2ef85f5206e272a0d6cbb307bd032665984af02aa2f6c5668bd701922f7c2f68bf310f2077c0c581ad17dd062e249818a83bf02640ef41ad90f201a404c881b00fe3e6c7848ea1205e26620c5c18f00c605a42c8841b1eb2131a064c18b01922fbc257815517b6026443c9037035a077e14e8f8c835b2b342ea8bd7031e06245f3816916fe19045f0418b81922fbc0aa8bdb17ae063c56685d500d2124c2468bf317da025481b878903130c0c5c48fee819305545ed84af17ae063c56685d500d202640648bf30d862f9c43c830301b604d415f871b17c204be70b8854819305545ed8bd7031e3f5c0fe4099825e) (ReplayFast.packedGroup 6 0x1a400187650ec23a0c3a0821d117e2fb40ea8bdd0736014401a418b90f2077c03480991e223e345f082b717ce062c0e2c30317ad062e60687490f1a1d143dc8003013207140f38e5f03160d4a0f3c36d181a1d1473581db0676293475c41c5800602647a0834f03172f6418d81790a52151c5f68499194e209a008c48f031e050c201818b002227020c5c1430806062a0d6c4ad05723e320c5c18f035906260aa8bdb091e12cc5f884030b1e362a0a0cbeb17be3a141418bf2826f2fcc2568bed09662fc4201838d011a019c0b4848b03ca2f8414f86bb1c6104be5f1838f096212a45f98bed044a07740f28bdd17c208ec630412d949e089a082c233071e39fc38f40fb97ae066c16b40cf8b561742009cc7117ae21e40b48bef013201bc05f881717d6103405d80b70172004c5f88f21094a01ac5ef85690bbe415482983e0802731c45eb887902d22fbc04c806f017e205c5f5840d0176033c00983e500d6177c5ef40cf881a1ec43da8dc50dde2ef40028cec817f2dac5eb8c71071e2f8c15a8bdf056e2f9c11b82b917e6176c05b8188802702640b48bef10f20e3c5f1822d17e6205c06d8beb0942004c1c68bec80271034613400d813201ac7cd8be10dda1da437287b700c221e406d8f0905860b045f18bf317ce0e3c11f84990e820c741a18b78800f11dc26b4003813200a4012803117ae000c5f580fb17b2040c08280070916127424d8495091e2fcc5f88bed17de151c22d84530c3a19e435e8d9b11ba2f6c26684d105860ae4162814317be2f8c5f381e910262daa003c025005202640038bf1001a004c6dc8bf2802700340038bf100262f8c5eb80cf17be050405f800317d617840e2401380062fac0678bdf0bc2001c5f8800d02822f5c05f8025005208d4096818f17b605543788b6b080e2fba006c0cf17be000c5f58bd7017e062c00681e717e617840098be7056e0af45f18be1046a1b6c6068bef0e9a1ed46698a7d17da36545f4400d81b2033c5ef800717e2000c5f58bd701e202dc0b4838f17de2f8c00682b9056604dc5f98be10e36178409741e7819e2f7c5eb80bf01e20b1415f8be717c2066c1818f1c8317033c5ef800717e203ec5ec8bd7017e03c42a38bed011a062c0f38bf3058a2f9c0cd8f0083cf062c07d8bd9000e2fc42a38bed0a52033c5ef800317d62f5c05f85e10026111c5f38615057a2f820c5c0d9000e2fc45eb80f1016e05a41c78bef17c6003415c82b3026e2fcc5f087150f72062a067c1e717b605545b586c30baa2f5c03180cf056a2f8c1c780bf05762f8404582c117ce066c3d78e6700062fac20683e483cf033c36182bb17c2022c05f82b517c60e3c5eb806305822f9c0cd87af1caa03c400f8c2d102a04e45b583051b39062e07d8bd900062fac2948547104a2fb20a0c025005202640b480db094a2fba003c00717be000c2ad80fb17b204140178c0b044d001e0a08be300062fac0c58bf30bc2001c5eb80f105660adc5f08be7060610fc7ca400797ae079c00383030431079e0018beb03162fcc2f0814117c62f5c05f81c5802617945f3418b82822f8c5eb819d017e03c404c82b9054e062c6168e4f038a04e41818bdb0aca2f9a0c5c0fb17b200c4017808b011a2f840c58bec838b05045f182b9054e2f5c0ce80bf01e230b47278fc906060b4c5f3414197ae067405f80f1071e05045b5815517b6079c5f981c5028630b20e2c02f011602345f08bed038a187c7f441e7871e2f5c0ce800317d602fc0f1c5e1046a04b20e2c0fb17b22f5c078831b06562f9c1818f951e9e15720a0c38f17ae06740018beb01f62f6405f8031005e08cc09685e117e60504045808d17c22fb415f818b895a187c134817108b505065eb80bf033a03c46388c2c825b1d447da83e681f7057c7b180031f5d001e0018beb17ae03c40128029013205a406d8bef094a12845f886d917d9000e0e28b6b000617540038bd7017e009401481e317be0c0c5f38be501f602dc0ce818f032a04b45f88bdb17b212bc1bc8c0519122f845f181db0466087471a8f6e81f7078c5ef81c516d608dc0188029004a007c5eb800706062f9c05f80030baa062c0e28b6b03ce02645f280fb17c60ddc1b18e69102e2fbc0b48b7f17c2301467b40fb97ae001c5f2830317ce07145b580030baa02fc078838f046603ec1bc8bdb02823e2470e40fb8006083c2f185e9017e062c2ea81c516d62f5c003830317ce079c018801f004a00a4017809901f5083e05f838f0316000c2ea81c516d608cc5bf8be117ae001c1818be717e6083c125808906da2012125c38f041e0b640078c030ec9079e15b82bd17c62f841c7823316fd078e0e28b6b0316001c5eb8063005e384c7e28e3d17c62f84160838f047e2f9c0cd81e319b20ce43b48984838b000c1f9801f1b55062e0e2818b17cd0716001800717ae0c0c5ef85ed1f8a416a0c5c48b00060094014809901b6311c162905a81f733f41b1400d97ae0094014809903cd000e5eb80f1006200341fc80fb17de109c5b58c710006030c05d8e7d1c3e179a001c031001a0fe407d8bef084e2dac2118be9007e31c41fd8bd701e200940148099038a2fc40ce8e7d0006371407386eb01b62f8c03b82b50315071607d8bef001a001c5eb8025005202640e28be303cf34745f38f0906062f7a0e2c031001a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fa427086ed0ed220ac16c8bdb06da314203ac04b16d60e3c1fd808b00c2184c30a8bed191e2fa401f80750dca1bb43b4882b05b22f6c1b68bd703361fe424f8c5117e1011e01e823900ea1bb43b49058801b032415d8be105862fcc009838f00962dac11f800d17ba011c82c86130c2a1d945f68e7f191e13845f4400d8026012c5b5823f00d6000c0ee800d0f0a2fa420c89ce801b0774009804b16d608fc06482bb17c20b0c5f9829d01b2032c035800317da185400684e117d2017c01a839307322fac314840d13990326035809901922fbc72b8bed026e04bc5f5413781922fbc0358099094604da097c0c917de01ac04c812f17e2129409bc87901b504be0648bef00d6004c0258b6b013221e406d84a717e6176415286bb0db903260358013058e026443c80db019204bc5f58283026e0892064c04b16d6107c009823f01922fac1f889ce81931754245804b16d6107c009823f071e02641418bf3096612b43258bf117da3bdc3d98e670f6a1da43e186ef1b16321c7ef858917b604e40e8836d1fea0b6c5f0826b16dd004e0098be2817f07145f340659f8a382414c4013802617540fe801310f202642ed85df17e62fac15c8ede80272f94032801301a23b22009c04b16d601ac5ef823700262f9c15680fa80cb012c5b58065046e08f44038bde80cb01945f9887900962dac04c815517be032478880db17c202fc6068e350dca1c7c025842116d505560aa887900962dac04c8f0907ee2fac7048bdd002605a20aac15503f905a60258b6b081a00f424586f882ab01945f9887900962dac04c82af01923c4406d8be1017e303471a86e502aa2fac24e814082ab012c5b587fd00961c7c5b540c9855e21e40258b6b0132036424580c902822fac40b84af09522fbc5f88bed083e1bf42b18199033e076c5ec8be717c20cac64a81d717b9050620686ce8193012c0098b6a80cb21e40258b6b013208b415c8bef01b605a420f848b096212b42598beb17da2fc477b808d0f66399c3da8e170dde03240a08713007a2f746728bdf195230340328be717c2193c64a832b064e2e720a0c04b16d608dc11e8bdf19ca2f72064c09910f208b45f7804b16d612b45f684b117d63bdc3da86ef1cce02342598bf10916107c0b482b90ca601945ef88d500962dac01e880680cb012c5b58099046e32a403c8be71cca0da41bd8bda809705042ea804b03d22f8a025c1410baa01945f5804b17e621e4034809901922fbc253881b01b62fa416182bf07fe0e245ef8be1046a3f3460640c9828217540328beb00962fcc43c80690132123c20280c90586036c256818917da1f0c1c6902a828301945f581df17be177c0258bf310f205545ed8069013203240d68be281932f7c032804b17e621e403480990192036c253814117dd032611a806517d6177c0258bf302aa2f6c15f82c517c22f9c0648c0c83d301945f5804b17e621e40aa8bdb00d202640d6c22d057206b41718bef01b62fb41b68169091e1014259838d17e20f840c9858f0f62399c39d87c30386130409c8c7d03cf014c6ec41df80963ee45f941d5806a0e4c1cd8be917da104481e418b80a23b12032c04b17e612c443c80690132019406d40c99d061d94415406582aa2f6c0258bf3058a2f9c15f8be1063e2f8c1618bdf046a20ac3b28e83038a39d2025c87900d2000c02585d50bb617645ef8beb04562f846258bef02d2124c0648bdd00a2077401a838707260e6c0328be917da0fec82140c9809617542ec8beb18962fbc24981690bb62f7c1158be1055621e40aa8bdb013201941fd842517d2164426385b50f8e12a43b48f0917c608ec82b40659b56305c824404b809601945f7881b01922f7c0c58bdd046230220c5c06517de012c5f5849d10362fa41ff838907c21ecc70b80c917be0abc0c5830f17c62f945eb830316be2f9a0c5c21f10aa08d41188be117c6088c5ee40c9819208ac5f08c11180e2f8c14a8bdd047609b44cd40c9809618dc43c8069000617d4064805103ba00d42d98658819318dc02585f500ca2fbc40d8ea11f8a01945f7881b205e2f740258beb093a2fa41ff838907c21eb4735887901322f844cc81d91e120ad42508bed05c209ac10a406580962fac2028169093a05545ed8b8d2095012e02584a309522fbc5f6806507e201fc6aa8be9091231f4750902f08222ad2032c04b09462fbc0aa8bdb095e2fc42c7859d163d012e43c80690006012c0328be3046a08ec5ef8bdd00a2077401a8393073e25ca032c04b10f2077c0aa8bdb00d202647888f8d1e122f8415b8bdf0116076c5f38065206e2f5c0c8842706062fbc11081691d06106a025c879013203245ef804b1e122f8a025c0c917be012c0aa8bdb03162fc471f8be703220dbc0f38bef092607520f3c427010604e40f441d597de21dc4398e10831721e40ef815517b6062c71f8be68317127c35a882b0c8e1edc3b040c990f2077c0aa8bdb01922fc40c9818b17ce079c5f1838f03aa20aa0f3c0c917e2062c5f386b502aa2f6c0c9849f10f2077c03480991e222f846068b7f0e9205a43f68bef084e3bec26c418b893e21e40aa8bdb0132322c5f182b71f19032643c81df02aa2f6c06480c3032206345f3861117b1032643c81df02aa2f6c0c58be3071e07544158be717ae099c2498bef084e03220eac06510f2) (ReplayFast.packedGroup 6 0x2d02087c43f12ce043c0868a32887f252449581151279106e19c8f18882704546804411950e25bc08a8a1e855b398c38d42a9855a0aa468b440d964632ec4c94407893e1d62202c80914390ffe5258a5087e33c641908fa10e3230321f3c3491a290f8e1a4880287c3047408f8034860706341814225831a0892008c0ed00210f1e076904a8087037c02143c181ce3f7a1d4c49517210e7622f87ee87331654242438f8b623fe21bfc0dd1fa10df609f8fa686f305ec7cb43778d4a356a1a9c35f1cb10d3e0798f5c869719fc33141e583ca28ea1a1c63318650cd65fd8bc4863f188431384b1187d0c761038ecb04150c4633d8681146d0c3e2118b56860b016c701430381be40b201cc26f00710b6e250873c85b3151c6de42d7857e187c40642d387fe413a161c9d90c122bd2160c77b06110aee346889e856b06e43f042b3823e0f0427f42af8d320fcc69d42a787e61a642748504853f2c540b18994852b2cd431c8b388513129c26c42838d32142a13ac0db0b02193c2f94267813e361c14442658c9212ea125c6270c4208fe15f865e847b08446f0423b9bf20c2210ec359043a393211cc045075a1bec0514233831e06fa0a4c14918a908960a38b9a84471a542bb82218ca61b1210fc3bd0ba508761c0837f01021b1a10dc76f043320b43c087df1e360c8a0c5c28b0315085624d858d07be404c290420f9f221b220fec23d0b8e01dc49183b083d305246528e1b18a9078e07a870a83bf040469c41db84b640846a541d581fa06840ba41d180aa02b20e2c627053212b445441ad865615120cfc25b053106260188023024104460c4810f022225920c4c97d021a28c20b4d00b128d055604a84ab194105060a08c3502962e1a0a0c145027e2df209bca810c4504ce31a8470825f18d404f8d6a825b0a046cb82f6820b19b45b440fb9b8238a2064c341144d02fe4f58b1c8133096c3134075889a189a025c86711fd011e1628ca2806f03f40ba40138cae197c2568626801b163c2b54003801a2fac0238003095e1aec5f8400380ea2f9c0238037001a2fac036804b16d6004c0018bdf046602645eb8195033a2f645f88091026501d61e38047808e2fbc01b800d17d601b4009800317be0a840258b6b04660e3c04c80fb17c203245f4803f082601d438086e5011a003c71a8bed043612a462380be819303ec5f08093008e2fbc01b800d17d601b4009800317be0a840258b6b071e018404c839301921ebc0468bed0952311c06d8be7057e2fcc28e800317be176c48940c981f62f84049804717de00345f5806d00260264064810507f2311c06d8be7057e1472082c04b16d60184009838f00062f7c150800d17d612a45f68233095e2fc4663876105b20db406c8099020a2f9c09686b306d104b6009800317be0a841c7804b16d6018401b800d17d612a45f6808d0e0e1fcc0238bef095e326c5f841058026000c5ef82a1071e012c5b58061006e00345f584a917da023438387f3095e2fc40238bef096237945f940fb808e2fbc01b800d17d6004c0018bdf0542012c5b58233071e018404c808b03b62dfc66c87af0baa3b343f88e7f00ea2fa41c980c907aa22b41fc8bed17e6036430a8e1104a219141b6833b07522f9a064c04b16d6004c0018bdf07f6041203ac03f082636ca023c037001a2fac036801300062f7c150804b16d608cc1c780610132128c023887901b60afc5f0808b00ea1ebc5bf8e7f0baa13846cf8be880eb011c0068beb00da128c04c887901b60b141f1404797e6004c0018bdf0542012c5b58233071e011c07d8be6808f00345f584a3006e012c5b5801300062f7c119809908a900de0068beb00da004c0018bdf0542012c5b58233071e026424580fb18e22f9c6238be1006e2fbc023807517e6367c5f4803f00e21b9471a85db181900de01b8bf10026000c5ef82a1071e012c5b5823301f62f9c0068beb00da124c2468bf317da02546554075813200345f5806d008e122c009800317be0a841c7804b16d608cc07d8be7188e416a023c03717e2004c0018bdf05420e3c0258b6b046603ec5f3800d17d601b443c8caa806f004c0018bdf05420e3c0258b6b046603ec5f3800d17d601b404c8491093e125c5f78bf317da0b1472b400d806e030c006403780062f7c2ef80130542012c5b58233071e0502006c3d70026000c5ef82a100962dac119838f17ae00342ea803717e621e4206814109362fc40238be719562ea4607404784660c0c7f787491c6a37143728853000a0e7201bc01300062f7c150838f006d0036009800317be0a841c7800d17e600de24e81e2801b004c0018bdf0542012c5b58233071e177c20686dd17da1c3c5f08c0d1c6a1cca001c003002600345f7804b16d608fc20f89ce800703241618bf3002600345f7849305762f8404582c117ce0a74065806b071e012c5b583fb008e2f740ee807505062fac0018bf107e604b2001c04b16d60184001819f04ea1fe401b87bf03a901d60258b6b047e004a006c0c90026012c5b5800d047e0a741618bf305762f841608be700ea0fec06c838f00962dac097873301160e3c0258b6b00c20264743879d0f6e1fe47828645033e065c5ed86b306962fc45ec85990b0e094446e8529002e32145f6412f853a0b0c5f982c117ce012c5b5838f093a127c5f58bf10846)) (q (ReplayFast.packedGroup 6 0x3b9c2da462f904e209431780270cf61ac43ba882b03de35b4514482b8d362ec42f3482794b220963f78553104920162d48804904b146c57845b59e8a38246b285b490471a0c35c47ef8fde2ae474487ef158e29644bb82e9004e40e4697862d0aaa2ada3f7c60d0fdd205e0f783a71d41000e09280028c5f2b1c3178a02847b0ba40fd8d6f1bea3b943b586370ab61ddc11e836a902b3e14138864f08a5204e4ed860315f51e2e49286030f15203673989a09013271c3018aaa900f201c3018fac900f2ccc3168ade900b0f142e547fd83de174a3fdc6a50d4e2cea3fbca2d148610f451a47ef8a2e276a3eec60314251ede3018b368f671e3c3018791963e144c57d478f93b6144c4f4460181b2135a115c22b139e180c562422b8c1a18044f84137845604da3c6c8790a5a1bec2e54785877e1e123c5c929036606e44a647899aca0a5a3c2c3bb10f2172c33985af0bc5078633a81e10b991dfe2d681ce8ecf2a9430189c282d305a430185fd147e24d23b2c9df0c122be23b0c9c90c122aa23a8cd5502ad14f6149853d052d0b0e56782c284cf18d4133474d8d4a1df23a4c6a50d4e2cb23a2c3f31ffd1c0657b8513163513c627887008e8303f4091473d86ae1bc2399c6d917f1157e09d8e5284330d24626855f02c60862394c34902c61c9c2e2880a8e4f058c1b38e791011192e325864d01b506160c285348e3f1a5c496471b9fd61b1a38cc68f0bcd1c4e1d38ba68397035c0e545818b06036a1bdc37b0b011c2e385871308c2117c61047139abe119c611470b984a35a42318d608d9715e432d86ca84431a5c2c1822082f33d7c7fd8178872f0e5c1e743298d2e0c5c10e401b80360ca22f6c01b0bd9087600d821c8bc7006c2f14275803609d2182c01b0609160600d858087c3006c1f0431f80360c7a24ec01b0939055600d815483bf006c0ef470780362dea380c01b1e4508b600d822c808f006c02346fd8036408a37dc01b16c51be600d8fe08de3006c74542dd80360b7236ec01b1ed5020600d80808db7006c7ad435780360d5a36cc01b1cd11b5600d8e708a5b006c29646cf803620d2361c01b1e211af600d8c468d77006c64646b380363222334c01b1955198e00d8d1c81b7006c06d46118036360201ac01b006913ae00d84ea89db006c27645fb8b6e230a2c9c1b3021a2dc222ac01b0d2a088c7f042638a02098a15ec2691fd20af4363439f8b6217ea0f6cfff0a1a09920a0c163013e061a093c67518b6188a090c25b1bba0262034c0af19c2015c06740278d4a2b2c01386a7158d009e034857d00d2009c02584ef0d2e2f2c80d86c907aa22b41cf893281a719247bf406d86be1944363406b8ae6012a034c6a91579012e324884e804f1aac541401b9b7621d400d8026804b18b4649401b80d6012c5e4806b10ce240c482889100d6006c481802511da23ec09087730fa21fdc034811510bd01a647684df00da01a427d8c6b074e156c21684b70b2606bc0694121804a22d44768f7d10bd009603581211205006e18b806b10ce050409c8069003600944828126828301ac4338903120a115441b85131081048628988e880d701ac48d860903da242a035c121062e01ac3ee801b004a04a2090c611107e006c0348141004a1844090465f891e0f7a323c52908a5191619c8d0d1af518ee35486d683db01b403481ec81a701a4012801b0c7501ae069806b11d10346317802c80d701ac42d8115113101ae27a801b004a04a406882e300d601a44718874816f02dc039464192760dfa31dc12902ad18462a98454824f049c0a0460b84c20cca10ec3591cde0872303c6750ce219dc2fb8ed71de517ce3bd8f7a86970ef42e5421f83de087a17cc34b05f219943348d048bdf013c6d545ed8122330a2f3c5e70bd3181c561860d13d9179e564860b13ed077604f800280a301440ee8daa8b6b18842da45e5859a285a0eec1dd180d178e1f084fe876313e402483b08b6b32fc14b41dd8b6a07742f0c051041616a44b945cf954e3cd455645b59e6e0774603842500a2082c2e486588b67124c26344b18b5612c412545a7978e40fc2e84487890e1c922bdc099095a257a29ec057041514de7b68af6898716e412c8622889f096c14b43d38d0204545e1436b9b6e3d12194c093188505ce0d3832902e509d62db85b907c1073e2618db68347014c1e9400b82be002c15e82c50c46189429c853d0cda1422005c1a300d215340e7837b0a6e09d406d8863001509d603480cd089e09d41b5453780d214dc277844f0af6152a29bc0db191a025481a85370ce219d449945818d8e0204364457f9b8e3e820a3c03b01ca051c038457586960be22b5c295167d0ea61d48f131f3115a612d8f848acb18cc3188a048ac712b4452455d83de1b7a11dc23b06e515160d481768a87212c6f9841a8a630ce43bf841a8a3b1bfc17144e187262b3210dc33b04350ab60d18ffa85432bf43168ad0828712b422940f98d0e0ce41778cf905f21dac3b687771cf21e545158f191d360dcc1b882a1119a03e40a180eb055a39f2107c1a3041d133654286311521115600d802500d21152261cacd175112c632684ba893b296c75e449982c63b0474c4447888e1ce2242c5311e31086e0b1821a88e31434530850a88b7286c4b4811514911156094815a888f39547d0443f8ab6) (ReplayFast.packedGroup 6 0x2c2421e84e30c2e186c2ed81d918e9087e21e84e3172e214463a82ab107103061138733079102fe0608553017d04164c685fd131502fe10f880d018202fc25b83c9020a0efc2a78557161e19ec570846d102227fc4b58a5d14ea29a43de809f11cd041605f821f018204141e48e050bc21a5c274854f05d220146f88109174e108c285421f8182155c15380c08223153c58740c18792030426884dd0792030426880bf079204442e1821f044d03461e988171a8d030608283c90182133c24085be8183044426e80c1017e2b8408284b7079219ec1b385c30eee07bc253859b0d0e0ba43c8830d130e0ba457086b10eea20443de8f7d05da2b445038afd11d6027c0f8869101a211bc1c5843d09ce3ea2253c5a90d2a3a8421185f1094e135a060c4ed0181178653785fd14e513b62f08104818302fc57084b70182044635384ec820b04442ab81050792044426883648b8713b433d85c30d621dd46b6859a8b8732bc2898e2a88db19ec2364111820a04442a78b11017e2b8425b867b0b8627ec51689650fee1e7a2e1c7fb07920efc33d8baf0ba6042481d446d8d620ba43ba87fd05ed04461e480bf0b861fec57084b70cf620443de85f5022227ec5168965013e11bc2a687f682232b8433d87fb0d621dd440887bd06ce1ddc2c48a7907f60ba47548d6d061a044432a897d12f2263c27c846d087a15344c046559efa0bb450388eb15a214840f88691013e1f647d4846e8beb1ef457084b713fe25ac52e8a75013e11bc21e854d14d1170e2cd84dd130e1fec570867b0d621dd47be8a071c521e3a2cdca6b0a262992082c59b0aae04122cdc105017e195470284b70cf620443de859b13f628b44b2809f08de153c3fb459b817e381433d865510221ef408284b70b863aa4084854f0e26381433d859b0f1228545028edb1411166e56e859b1315170e70288110f7a12dc4ff896b14ba29d404f846f087a153c53441058caa0412060c67b0bea170c4fd8a2d147a030451845c38cf61ac43ba88110fa20ba46b685c303f6171c317c9631a8e281a2faca6f0cf627fc317896b0eca29722cdc691141d041622a869b17a60ba405f8e050b8618246fe899c81831d944b240bf879221e405f80c1099e17d436e81050b3616547b883828beb0f242fa80c10aa613443fd82c3101a201c1ff82e9102640e4300c9610c0626321ffc3ff135d17d61e480c1099e02fc43c85f50dba2d4a2fac0c10aa619541e480c109a22eb434d8bd308aa0ba42e1860913b640e44b045c395ee40e44c5445594de0c5630489ae820b133c36e84550af23dcc30840c18792030416187b309d2155c082850b04430fbc26b40c18d36089c0608221134503061e482270aae180434d8e930182268a110c5570442135a113c7010c121e3a060c3f30d3219642fa867310dd02fe06085530182155c34d80c10792180405f8a5b1eee1e141138809062a074c3c582e319c633ac11a89390a3e27a205fc601018202fc25b85c30d3637545d6867b0d2e153c40286d7102237a43de865d0bfa3d0c5998a73161a35b421e85c708d9197633d87cb0f2a2c6c553898b1bee0cdc38d45c381820a9e1e482a703cb129426b40c1817e12dc1e480c109a207941b2cd130f6507961b283c919be1c040f2862b09db2bf42898b20818302fc1e485c3099e178452d85bf0d2a16a448a85f10c0e237c27680c08bc30f2434d84811345170e34d8313017e12dc30082e30b86296c71e83c90f1e180c7f38f49085217843c845c38d360f244d18bad19be07922dfcb5316c23ce2240c3f30ae6141a0f2c69d079219ec587870103ca120426eceb71471120636b8de91d520ba46b685bf0dc6137427b8d71153e25f4577855b1a050796317851314d502fe1e480bf03ca13442ab87b287ff180c53943658f2217f438041e5817e195c1e4869b03ca268c404831314b6089c2a987850c02074c3c582e319e6338c67582351e15079605f87b3017e1a6c4d181e5074e172c2ca8db683cb0f2434d80bf1346079462584290b96165468c41e58d3602fc4d18a5b044e0c4c2ca81e51b3e141a0f2c6571ac62eec69082371e1502fe05f8557079202fc274869907e6154c3008e931dc102fe34d831307920fcc161865503ca132c268882506ca0ffc05f84810ec235642e1870083cb0f241f9869903ca133c28586730cba19620f2c3c903ca0b0e1f98a5b0b523abc13b41e587920fcc30082c31d26209c2fa8f0703ca38f2412c60710563b9c412482b90f23c1c80b80da904f0fcc30386991ec224c412b84ed0a1d209677985f51f8a24c2161c655079202fc3b082c30a26354c4f386091631201635486a7160e17f458547678ece17f430489c48fdf13bc423476587561a423b0c3ff100a207c31b855b055d0ffe1ff87650c121d843f783391365201633d86830efa1d964d3860907fd02fe05f85130ec91fbe4df860915251e266fe854f162109de34c82768e931dd45aa86b08e6713a4423457585d204541d585748cab1a9435389f50e9118be4d48a6287930f2411545b58f120a4a275c2e920710f2643c87ef0c5e17a42d483bb0792154c39987ef0c5e17a42d4880514b617341dd8879079213ac412854f08b21a5443c82210a1216d42c2865501b5209631785e90b5217343f783c914b621e41dd84eb100a1a642a78e611d4a))) (q (q (ReplayFast.packedGroup 6 0x6c40db882b103e0a9424f88428aeb18c42ba44eb8d4a1b5a190c321147913361ee8725085912c62db865a88331aa439443278d0234b20fec38b03f9049e1938126880f0364258403d883200f20ddc6e903760f9e34d802d13460dae403880c864318c4516430b84b6300461b41bb86161ba40dd845b0d0600b434d867b07ce17a43b2836b043d0c2e3748321005a1a6c4d185e706161c021f3c87904b6407c01189a30b623dfc2bd85f70c960d5c0b7833086431784374855308b61a94190860908aa276c4b087fd09d50c860dd85e10dd221041f383210ff90f9e016869b0bce1a0c33d8a9106d70dac22a43218d0600b42a9861304d6180c54884cd08aa2bdc4c582eb0ed60d2408a8d7f0eee39e43b783211456101c1f3421384261d62420c1bb005a1ba434d819f0a320f744d18f3f0bcd20fe30489e8906f1ba438047658c121ff22fbc0990af6114a29bc5190eca2e9a266c4cd0a6e262a2f0c6e9025506ee37488370376116e78a8b3083771a9441c81bb0d362f4c6fe84548377159434d802d0bce06ec185c3f30c0e17820ddc69b17a619ec35283671afe1ac43ba86830d3600b42d885e70d320fcc0dd86070bee18dc7e286b9066e0cb41858d451c523d5c22d48399e8e283a41bc6e91fc920d681488588cef07d468445e38c6a2b522b1c4e90bc5143e2b18f8489e33d442d343f589e200d433b83f50a1d20ae33d88f0864b0bbc1924827839216723bec4df0ef91f4e2be8e948efb04543e98f7c8e4f276c7be8960838319240e045db82c628d20e2c25b038913ce27983f08a33407c02c819e87e31a5c285425d84ba1cf21b5c6ab06921df431b81bb13450c2e352867b0d621e1c3708683137626ac4ae87270692401c4f0881f0a9e156c31b82ef06120c2c10885db07e20dac28c89d68dd32ffc0164335833a0cd2217c6e9085e1c62412c259038917962f289f6902f3bb421948158c923e12409c94b087a250a408c74f0a1117962f28aac901b0e3c7f248098ca2193c06d40af80ae02ba3fec7fd13d90af60f582bc86b70d6c7b948078c923f14802480584821ffe21b82708a6306e429847fd8c6227423fdc99d0c6a27423fbc42b0fdf128426b47e9903200b2365c0d501ae0d7436547dd8efe285a1b1c649200a012c76a825506c51ef659c862b165d1ede31386210ca232423cfc815072a09c21b1c57906c51e2e31186250b6e114a3c4c177034e06a4364477f8c6a2b920efc1df0a111d9680f8055033d088611084348ec32c6c3188ad88e7f12cc125471b8c66284a37ec6fd0c66144c50341bb8b623a720d9c1b30e3606ec4c4471b927e06cc4ba47138f961ac43ca87871aad0da6196893106d11b7636e892a8dfb18cc505466f81b2350a1d2c66f0cda0e92378c6f1165d0b0634586b9058220ba1f4c39b07d2092a378c63115c906d68048afe836706d40d98aa28dbb253c0dc893e8d772b347d8469d8d2e193c77846739602144c592465d8ce219dc0d5850e8cb7112c31345658aca283c31a8adc8cb318cc59746558ce219dc74f462f889609c230dc09f158117d61ab8ee289e333ec27880348be30f544568b768bc316c45fc45df82b222ba0a2c145192d170e2e185db0bbe359a2e1cd230bb234aa009c0130c450f4602e83d084e733fc60a82731a2d048e0188023024512f625e8ae48b7f036473b45b38572196a2d1c093011e0a622c1cc4f17550cce074807284af341c1f082f104ae0ccc4988036880f084c20341f983f235b22c0c5a917f1147e14c8d3d053513b62c2858083ff1cfc0ff43478b4a0d1a273c5a90efd129e07785b28073037401c400d89220032176c0ed05d912063408cda838b071431141fd891a410a01ec03d03f911be0318f5888db023c37e435381aa0d4a1e4c1990fd1078e0a581e2874303ac782400d832600321b2c49b07410d1e3408b6685db123c61542a78d560d1a150ce6f0de10a461b0835f0d75083e10786c884db07042c186dc844f2a542fe8a90843f26f43048a9082231edc4fc40c183563c3a057c291015d02fe4e8860315bd01463ee899c805b00b4406802d12ca0f24016869b17a6344c05f8a2d1d5a0b0c13b8eff0fde0f744fd8b6f1e66014470a87f7013e306c609826d183d00b60168553018200b4409860107fe3df43ba81110aaa201a088c02d0cf6087c35840d1822a2d3481c40c1805a0f2406085a91a2619ec06882e9043e0a84113811112c20b0c35889630eea38a2150c67b05421ac43ba8d6d03de1732113c1112071087e2a68b0e8223344c1618ae081a30f240608d130cf629944b58a7514ba1a9c3168bb501a1030622a80c10c1225844f989db0d4e18ac27540c188aa0ba40168af71656262c35390390aaa2eb2016c0bf079200b406083bf02220f2421583f3101904460608557005a0f2406083bf043e201c113811108d9089e1ff821f805a03047bb83c88183137401683c906ca1ecc01680bf079219ec77f83a70f1e0b0c3f78ae1161e20442e187d103ea18ba016c69b17a6089c06085570d3637545d681050bc20ba43438fe30cf600b42fe8b1f1666244c28f86a70b46409436b8ea90dc61de46f4854f0216044c6b68b0d03e6087a016c69b1baa2eb42f082e90d0e19ec5948b1b165624342d2802d0a3e1a9c81286d706ce3aa43bc8de90ffe153c08581131ada) (ReplayFast.packedGroup 6 0x155c26d830f0a0234941fd8d21071613d409c8391182a011423183ad0f421ea43d586ef1f320dfc6918427175514062ab87ee861f155c3f7850108522eac2ab830f1a46349409c81450a33074460a4503a026148a280c55709b513fe7d08cc489132e1464b4145881604fe1c68495122e0dfa09cc1450272338c09f8eed18b10afe15f8d16827f04fc64b41b788c2369a0a6ccb5036d028e0718c57014505160a28baa8103124c2488d2b010234a209cc139029a2eac64b813b1dd2316211cc467047111060ea85290a8e110469243a180c20e8424444cb891a3492113cd250a5212341138440897f05f466242d783022a5c5e740a5901e0294135826f19fe0b5c68b44bd8b1a34a2244c7bf171d072e0f786e8814f072c05385ed020d11ce57f8aad148a29dc4c98797164511966658a4488973db43b58def1cf21d5c4028820864f137c08a832687771bfc2da42f98cfe0be2184c25b0025084e1848ff10ac2084a164c2410ffe14d2127c6a51b51090e346868914f508662a38fb283e31bdc2328497011a037c3668f27037a07c412182c91b1107de045824e83db267c0f681f71bf627f20f6c9ef03ee2842013c9771452112c6dd8ac908e601ac0f78ab70cf62314013802d14b217a46b683bb1bd2122455f86d70c6a280c20c8f4d2042153c54181ed157a086456544898aa6112e6dd8ac91572144c55f802d14b217a440c83a70a9a112a239cdbb1592155c55c85130aaa2afa22dcd331d31112e3be8abc83ff16ac668825b12be026431782a10db240640ff8160838b16ac12d80cf038a01d428c44498d160c247aa880288770d6418586c71c9a16cc6d0838288730d2415d433986722a9a20dca09059a278a20cc203040200d2203cb810cea02621f6c271080e32421f4c3bf019d0f9e1de80cf0b56344c125827109963b1c24443218aa216ac2b4825b19a212c415086d9058a2e0449883210e9e1afa1e7c1ef054d0e3e28185011b7d0e161bb8f2b08810dde246845f1cb90dae72387ab0936256c5de433d9a46126c694433993da0b34507431f819e147a18ac5af040217420f5cdbf03d50c362d2852e802716ac009430589520c7a152c163146d0a7e0b188e48523155c1e784fe847b2c8c25e8ac883d707ac80e421b8e7e1882108c44b0069075e1c2838083770fb41f441b7860a042e0198ce8820b16f4085802d0d3604140db81b581a6268a0d8d0031f8a0e3a082c5bd03ae042c30485fd005a184c0898a79036a06ec18a821105d204141b481ef1ada1dac3bb830d08b609ac1748341121e29546fa8ee50dbe063c31b82a5093e03ac7bf89131b19041608281b114322c543548dfc836316f411e8838820b17f42de8b37020a2444489871b0361084634d85bd17a506d62de81d706ed042e08583150b7a17a408981d7005a08443a285fd0d3616f43b38105152a154458681630a8604542ab81b48423042c18a868703ae00b4089867d1fb608442d8821b0aa22a341488339067a0a7c20d880b0f0e1714358433d8c1219f420c89e2852316f410f421b8cfa29fc557841906922a845cc80750c6e09043a142118226154419e410b83ae00b40898965143a1a1c0858f431446287c148838f0f0608442f9410b8226075c2de85e9143a1a1c4b2802d02163d0c5118a1f0522291c51a83390f0e086c418855b0d7218dc157410b889a3d0c5118291148e12ec3c3863702150a465118a1f0aa2176c20d419f84b6067c05484b1011e1b64150893105222024224862486d3096c46d819f0962023c05486d9054219bc236433f85ce07bc1b5432184b60da20ebc02d022616f42f4855503ae155c3a2832083af044c2ab81d6867b17f433e8f43166e29cc5868a95083226320ebc113005a06dc2de88790bd2155419085b10aa2075c0ff857b06ae300432a41d78c12166c339896103ae278a190c5fd0f2106de0db85bd07cd06de08981b70aae19cc304869b0cfa16f435286fd0b361b5c6f4872717a508c61ac830a844f1e747c741ff905215ec1ab41d7907e08644de41bb8aa2044a0dbc555022716f4089416184b63dfc3268368826700c40ba41138c1227441f3812b0c6201ac0f7867b08aa116c3528bbe80d706dc03586e915b9042e4188cb680d700b403581d703fe05840dd81b70dd219ec085853714de2a443558712821706ec0db86e90cb6044c0858a0e8227196c0db86e903722c6a085c09f0cf638840848113021629bc04f8b1b121224342a78ba716120e9c354863b026611cc6ae8de9087610e425f833f067a35b40f88e2e82c306ec0ff81d700d618d40db86e90cb6159429b876114de2a4419c859302c203e20ffc6e9036e28f20ebc55300d700b42e781d70dd206dc4c58a3d14de2bdc174887920721a94355845b16a63ce4035822706c220220ebc1bb0c6a0c842e74161822606e41748687067214c4677823b0dbe05845e281d7046207fc38a45cf836e20da190c1b70dd2196c341832115ee29bc08a80f9152215342e74683836e1ba4507465b836e1ba44c545cf8b9e407c33a80230bed06ee0dd86e9036e2a9a2f0c1d10a3d173e80f8b811052007c0d38ff286d720a46ba88da836f18240db436381a60d8a0dbc9d1037600b430986e90c6217f41bb8961135e27c41b581b686ef1a6c2e741b793f221dc43981b18cf61a941bb83411b22)) (q (ReplayFast.packedGroup 6 0x349475587c3032a2eac6aa814f076e338c392822705d90656000858901d2097411384c0827f348c201848f0002162409f83950aae34943928c1501c606da09fc4f51a46100c24780010b1204e429087d50fae1eac3e18f991a4a141c2b684ab1f6622a422e8c1501c61302078c0f1207e154c00040f18002162409c80f101fa325c66280630112065409f8c1503a2403469380791cfa1c743e4825d05a335545d5425da01a349c0e880010b1203a420e80fe80f311f4692848d02720fec2128bab01d203fc3e187bf1cfe1fe403c829d061d04fe64b80fd198a04e403e83fb084a19045d5407d992e03f4662819501e200042c481391cfa39546e287390dd60c0c671807d175610841bf41358002162409c81348227206c5d540ff88ba11f426584c0818b345c01c8d1a814b108c64c40779a4e10745d54009831e08cc0b48734800b143428240018002001423b800880870dfc06e8b50801300043f780059a4a0024690804307f6001402a804f00b630545d58cff12b2171c5a74005992e349403b813900860fec00084271a463e643d88dc51f4233140048d2102261d040a78ce3031e39f400280a50177117423183dd1829029602183fb1f321ec43ec87ad0f460024690838b02720ea41d78529020a00dc29281a9097901de64b80091a42010c1fd811302722eac01f80110dca391c7d080fe80232eac09c807706fe3d244ac8ea7182900368068c148013000400484750fdd002669280430002108c691842917560fec09c900d027e3052000c879192e00240218d270002164440b8ce28013010c693800d1a4200042c88ce300220fec09c80c50176124c247848d097202046958d231a4a346c2128f4917560f0437386ed0de61da405282d505a23052000c00d1a42349c0218009192e0004247848d1a463494212809501023d244f4400180120034690805d022600446918001032a03fa113c461182900461138d29034a0034690805d1a4e010c09c8393084a12bc5d5887901d2036c14e8b85198a03f40638cb904ba00d2000cd2700860fec09c800102d21b940088333175500467768009801a3484693804307f604e467180ed001210946918c97091e00440c7829d02d21cd43df8bcd1b160db41a6c2e31a3505a63d58e4707be005473e40099a4e338c1138d29001a348402e804307f62eac0048c1502ba05a2004c0ed0272023c70681d108ba11f4692808d091a13043e187c11cfe1ee41148fdd001233fc2218ea7051e0b7c68d86690742347a113cd270922162c2ad800d1a42010c1a68ce3192e0fe41c7822717550e3e1fd838e87f3067409c8e470fce3e842b38cc50a5207521c7c0e90922162c786434d9a4e12442c5855b001a348402e804307f6044c09c80ed0326325c031834d10761d042838cc5084a0e3c7d0434d835e156c0ae8227884a141a0b4c11302721d0425f8926801b349c02183fb044e34a40b48ce3001a325a09acaed0dde1f241f88e5c801b064c07684910b1604e4215800d0ace14a409a8cc51f421c743e483f8826b04e407e83f102ea13040d387c308de347c72a834d026910ae07687ed0f8a0fe61f884c082d3349c1138d290922162c09c8c9702d2067466281d5034214a40e68567029e1fac5d58e7f15d905a61138d291a4e325c248858b074e010c1fd8113027206647d083f90e3a371469187db0fe61bac292856715da14a42958bab1a4a053c6eb8eff103205a2113c22719c63bb41138ce3192e349c09c8bab15da1b94723879d088213fa113cc971a4e1644076804307f60fc42158cc501fa06a4419822702e910ae69380430b220fec08981391f420fe438e8d230fb60fcc3d9852487f315fc7cf43f188ba119c28c438f975604e472a8dc50f5e1bac14e837f00f23054187cf491d462562021c0430bde34845d58269882e009a0b5c5ef175503fe65e8cc48087010c07f8d23022604e42158bab081609a40b58dc5071e349c247830f0f6a1bbc1e8c37f208a3052187c04301fe348c02e811302723e641ef8d25070e1b6c1e885af061e079a1c7c139090611d460a81451a4909a607f8d23022604e46f583951a4a0514080c7251829010e07f8d23022604e408080fd1bbe325c662845d032a3e8438a871d1caa371437987c90e72141c1f8850b0ab61a4c5178abb144a05ac5d5807d19c60bb46938483182a010c0be80df1dca06f20b5c6eb0272102c469837f1a4e120c60a40ff80ba044c7b48393079a11741c78cc5207e00bc07880ff192e05ac2d48cfa82d706541c9813907aa0fe45668b590be2349406c848b1a523e8429587151c661ee40b58445063609a416f438f822601747b4809101fa1bec2d3430f81fa169a089c4fd0a622eac1878d270226325c29784f5027234842a78aed0dca391c29a8591071d14d609c8fd315d914c608985ee8a5f103c20e8d21175610ae02e8daa871f338c7d081d51989079e6628fa1192d044e1fd830f1a4e13d409c887903ce155c35181d1182a10ac1f583e1071e1f64375837f175610940a7854f19c616443c28112871f04e429085230b1601ac1c78d2888571a8c274842b077e140642389a282270f74286870b15b6044c56b41e7861e155c28083bf03ce3ab435189a283cf0c3c2ab81e70a03349c09c8d210a9e10ac2868d2508be25042c8858b19c634a40d281cc861f) (ReplayFast.packedGroup 6 0x464694858b01c104662a384ab0602372a08bc1390b1203842cb8d2881c3123c1b58f0c80e310dc03e800118b2010409c80df032606042c68737001606fc22e813f0e7234847338fa51a46109c03840a388ee01c203ecbab01ba001a038c4a909a900560008c5908f22e94286854f2022108c2138d2110322eac27c80e71a3602bc67f89590b8e2752003cd25000231645d5803b0272001c2f58d26800f12840038bab002a134423a804784d2348200ac00118b22eac01d8139002a01c437280439c8e0df464b40159756005416d8f4912b2108c0578d23182a038403e8cc4802b16240008c59007604e4690841709f24052005c00118b2002c0798c9680170054693800118b2010409c81a3072a06dc0058bab00860dfc40e845d0dce386408c84f50146011c02f84330799028e0008c59008204e46938015034606dc0058bab06fe1b9c70c811909ea2074135804308ba353c023805f1e6217247b28d1b04de3b1468b404784d6025c0c68c9d04e5002e00a8bf70015005e1ca8b950a19002e6938015034606dc0008c59008204e4051845d002e046438487110e961f6c0058d290b161482005c3950002316410c8fd91d76331429483791112338c0cb800b1a3d005e69380e3034600541ca8d23091e028c0ea800118b213dc2348d271a46123c00a81a3036e0e5404a80e300023164020813916b62d7426381950f861f046718e670e1a1f5c73583e50cbe045c29285d50b86175c2ee8017005a12b438780470dc6184c68b8d1f05d60aa412841d588ba04e42c8858b19c634a40aa8219053a122466240a39a4e348c2478015034606dc0008c590082028a0dbc40300ee348a0d1c0151a4e000462c80410272349423081a3175606dc1fd8d54836f005409c800118b201046938d2508c2068c5d5871717ee348a0d1c41d008500566938d21081e349c69081390002316410286f50e1a038c27c8c55002a08e20ccc09500023164020813906fe010c22e850d043214a40628cc4832b123c0008c590082100c05184611a4a117407181390b220f1c3e2873b037e0c0c0c98cc5043234a20c6cbab19fe04e468d822f16d905ae23e872480ef0fec6aa807682cf021c0008c59027203cc0ce8c2d178a0a7438a85ed0de61a7c671407787f6059c23a807682cf0f541ca850d0a9e0f341e5805f176103160008c5902fe03d437286e70e961bcc0b3800118b205fc0cc81971a52347c25586cf0d6603120b4cc970033063c0008c5901e6018c0c080df0082023409c8b5b16ba2f3c16b87151caa37142c486f31c321ce434f8119022e117423184f51a42014c21483cd164e0e1c69481f1003105765e78c96827f0e540298429173d03f60c6800118b203d464b80fd175603941a781e30e4634840b381358a52365207ec1af0002056464b8c5901ea04e47968d2118aa1d8c38440f181d63c7a070c4a10b1203c467181a10bda0a74070819d192d038604384a1012a03f406e80e11756346c11686c30d6634ac68f86b506ca34841ca8d95191e11d42a78f85034503f624d80670f5e1c0c73385291f4a365469040f18002316409c819301be06040df87391caa2f1464b407d800231642c4817f0002316407a849b02720f242948d951a423e947678c54808b000462c8139034a06a464b8ce3198a05ec119403f95da3bac1bb40018002325a01bc55500d500060788d21027200dc07e8cc5026a00045d5803f12760042000c037008a00040788ee9029e338c69380ed1a420fc409a80fd198a162409c8fa10e3a1f242644045800200dc0228d23084e01f460a855503a104d607880c7882a348201bc0f11a4200dc1fd841702d500de0008037198a031c09a8bab009e2ff209acce301e234840008589027201bc091815d0dd61cec1818eb31829031e01b8cc50002162409c8fa10e3a37143ed86eb0a4213d40638eed1755031e09c83d0806f018c0788d21006e34a40ce813f03aa153c092814f1756031c69384910269031e06381d50a9e04940a78bab063614a40228d23094617b4094829d0002162409c805500b6305467f808706fe037437287031d0e127c61482bf1a5504fe01b80451a4603c469080010b1204e4671859d027e2eac0ae81230dd61f6429084f5024904fe0278fc0806f024403180451a4603c46908001095e06a4419803701b634942a98529053a0234092813f19c605740c7804f1b56109c693848d01da3bba09fc0f11a4200042c48599029e349c1c28baa824700fc11440458002154c0228555000101160918d25092a074460a80f11a42118c022838907fa00042c4813917721eb43d887a30fb20ebc08285248247074460a81231a4e0f5c00085890272325c09f833d0b32338c0b49001198905a62238302827f03c469083fd0002162409c8bb90f6237143ec8fa10a4a331403580fd178d048e0788d2107fa00042c4848f07e2038c30784c081e3048c69380f11a46206c5d5840b0246349c40d8bab201a305402e813906fe1b943758e470fb204fc27a812901fa079a09fc0010b1204e4290412381e2348c09c848f0806048c3e187bf1cfe3aac692813f182a0dfc5d58ee9029e325c671818f02d104fe23e81d0824703c4691813f0246100c24784b7000216240ca8bab01d2130422e84331bd506560788d231dd2053c1e38ce28247100c24783950246)))) (q (q (q (ReplayFast.packedGroup 6 0x33140ac80f502f600247968d210b8e0e2c0a483b10f521c42004c00118b234a40208d2b0072347c03380a7009a0aa400d81a9198a05ec07a8c97032206bc09c8d27001616440f48c15001234840558d2280cf34a425981af0002316409c80ed01be03ac6938c151a363a9c0ac881b0b2a33fc2e98d2109ae171c2ab84f91289013669480411a5612cc01c8d1f0322001c692808d0002316409c87af1d861fe43d286f30e6a014c60a808f009a019c0bd80ad198a11740d480db0572346c1b781c30b1216446d58d271b2610a46918f931a41019e0c880071a4a023476186f30ff21cd40298c150f5e1e9409c8fc701e232942c48d1b1a4e0a2421480811a41014e0c8800118b204e40c086cd01e206f41358d1b06da38da020c0391a3e06440038d25011a000462c82b100fa34840338c150082037c00580530226029603080b080a7000462c8067182a037c01c8d1f056206440038d25011a014c5d580610f5e0d3c64b405387f6000403e8d21035e014c0ac8d9c80cf01f469081af00ce029403b8baa814b10742058d271a46120c05240678072347c1588191000e3494046800118b2019c5d5806100760394058ce0f0451019e03e8d210072347c1588d29035e00040558d2300ce02c469384a5090610a42ca84d28163001c692808d01da16447f687c9015f03fc39240ab884a177a03ec07d014f018c64b40a388c604c203ec0071a4a023401c8d1f03220ac40388bab0002316403e80a1182a037c231900f1d8502861fd8c4e80fb001c692808d0072347c0c882b100e22eac694807d01da037c0758d27182a346c04087a10f560b4c6918427073102060038d250716000462c84f900920ec41d685c708ba02bc67f407d800e34940468191056201c45d5838b0002316427c80490f5e1e9405d83ac80e3018420b80e51c1e048a01ccd29000e34940008c59035601c425286bd1a2e00e4690804909f20e2c03e8bab00c2105c07281230dce39fc3d183ad08c6305404786691a5607dc0c78c9680fb000462c80391a4213e469480071a4a04e403e8d2b060e19a460a809108c604c407a8cc480fb00e469481ab00e2129435e8d170556001c69286151a42105403e8d23084e009a03ec2d30bb22dd201cc07102261084072800118b200ec69481ab00e2129435e8d1704521b9c379900d182a0604050803904d6346c15b82e080e3000462c81391a4e16440388bab007640c2038cd271a52002c60a808f0cd234ac0d7807701da16440388d23000e34941c68c271cce1f0c1e34071811e19a469581ab000e3494257807101b61af414e82b71a2e346c25387c703fa1fc46908643072610945a5407780020fec2ef4071800e0c1c0d586bd05bd01b66278c148017000462c81810015010e06a8d27175603a4030806d1a3e066c02180810d863be468b40438272010a036c1390d66010e7a48938802b2ef438e87b51771001e0368c15000e01340388d290002316409c80ad08f211f46938d21081e162c27c85210002316402187d4800f01c4694806d182a10dc5d5800700ee039c6938d1b08f200540578d230816000462c8139201a01ac69084f90a063e92038c06d182a11fc0368c150162000462c807d1a4201242558071198a03d4044806d182a04e413580a30046013402b84531d762eac67f85290c26018420b822519c6055414e82551a2e076412687531cfe1b4c57680730712349c00a8d22814701b40568c1480fb01b40b58c1480e301b460a809500e234a425585470352036c4198177005e007c018810301560b6441482530cd20adc350853c80e301f40368c15086e01c46938077000231641ee847d1a42155c27c897c80fb01b460a843700e2349c03b858b0922000462c813907ba117423e8d21009213e4207807d09821f0c3d287d7076a0414293407d80e2349c0368c15086e01dc1ee847d1a42103c0008c5900921174725858b0922057c09c80b5016603b40778d1b051a3a9c64b8d1719fe076419a8de3030901de5d580e9000d01c62a0806d1f0e3052036c00118b204e4020806d19c6037c0c08071001634a42508077198a151c6ca8d2109f2325c079855f0262162422e88dd0d2e11c203bc06d19c6000462c818101fa002a036c0950002316409c806d1756037403b8d2308160dfc03e8cc502fe078c062800b026a348203ec06d175604e403b8d2308160dfc37587d90dce1e8c37287ab086e01f4694800118b2151c0518d951a4213e41c4819517e9028e21b806d00fa34a42a38bab00ee348c20581a509560374693874f1b96045c64b4077886e01b403e8d29034a05542558bab012a00041cd8077198a151c459874f02ea05dc00f810304be056c39e80a680ef0e6c06e800118b205fc0f1819900ee3482036c0c300da109c051406d81862fdc69084a900023164693800b08ce05fc66281a10bda325c0708d2910ae22cc2a385551b86161c036854481c3038c24881668187348c0618d21027e349c20180e08187348c0618c97000231641fe811901c206366d88d2881870fec07084b7027e348464b8d230712000462c84f9035e04e45ad8b5d023206344648bf501862f1438a871d0f461f6c0cac3b10bfa148a0c6c4f900821eb43d887a30fb20eb4290846b0fe904661be8dc71f490386691800118b204e4693800b01c605fc6628c97022e) (ReplayFast.packedGroup 6 0x1dc43b58773100237bc73c87311b0a14cc41081870cce138c27282470492027404d8617093e38ba039d0290bf501c60aa826480df00e40e2406d881a01b45568e27148901b6556840d0d521aac33286a716262a6459c8a450aa20dd423987950a6e1db46a840318a9e13a401884e7023a01b433886bb1f5d01b601881070cf214ec0bb850701ae3722033cb3f06762ab2031c3bf0fd1018608a82f880a726444c1843d12f50136409895080930cb419882f31fe5011e5718ae7153a18e434488f4808b18d436b404382c6112a01fc357065900ee13f82fa806f192c7bf4003821e000a00cc64906b6012c34a80188037001c50f803d146a259450e89a102c6006c19b803a8037001c50f82ef005a00dc00d8a31007a28d426f84850646156c3c1804b0ef60aec520403b806e2d4c01d4037805a04ac003803f0dd20fb421b8036807f2684095801b1462145c01382c31ce500de5238007143e00f451a801b146225940b187570fca1e1c2024007807a04ac44e803f148616ac01b80990af6001c0ff88a50fd1001e01b812b007e290c0e289a1040216ac04c869b01a6290409b8a1d042e001c118831280832d4c34e836106be036a01bc03b12ca27ec095803f148600f451a86a90cf6155401b8a2d03de04bc12087e90a1e09c201fc613005900f62a6803b8036137201cc5ab01320804101902108a200d200dc105147a1fa41df8e888003085c0004019902a098c1cf40059fee001200ac68101f500461a088f4801b003469f820710722f4c1898455002218cc6b781fb0e91004617283390cee27b2006c2e50bca081c0f683131a11002e1368fa280131a141214001800211740068d21001600242118d27000e00546924001827200645d5800907f6000462c803b0016003469084231a4e03a403986ef0f92001c7db8d24801b00241fd800118b200645d5803b001a1b9c008400d8002316427c813900322eac0038d250716002401d83fb007a33fc3d183ad08ba118c6b28c14801300645d5804700322eac00580091a4e367c64b801b182a10840008c5901e621e400c8bab000e04e41bf86e51c8e39f47d08e25033a331468f8d290cd2198c0068f490976273200dc4831931002664b813900322eac20f800118b200ec07480730dca391c73f84b710f2002c0048ce3178a3e840ce8cc51a5212bc2f6815b008500660058bf70032349c0038d250002316409c8d2100920e2c207845f09f20eb43d087a70f3a1f641ce8613005a148a00cc81b192e3484005842700fe33fc036800118b203cc03180071a4a0e2c024800919c6023400d86d10e2a006200dc0071a4a0e2c231800118b213e40248039076603cc0048ce3027207cc08d801b0e1100e60008c590012338c3d0801b9c8e00661be818c802b1184080400b8016325c0038d251a4600542048f98801b024433480070c26003200ac00118b203cc0038d25071a125409c87ad0f621ee46e28443177a3e8471286131a52331468f80910cd2003616f81ad0eaa0cac36082bc8017000462c8c97000e34946918495027211740058d2108c630541ee8bab068a01245dc87b10f6a371437780b71789002e0058d2708ba348c0048ce3001a305400a8bab0852141c2cc8b26802b001c692813902890036005900d1a4d002e22e80071a4a118422f8c150e4a3482004c00d0016305400a8d21001211743924009992e000462c8009001a349c2c780ed000e349424b84c5209a1f0a00ac015001a002c60a80091a4e163c0038d25027200fc2c1401580120034693858f01da001c6928497000231641fd80151a4201241c5845f09821f0c3d28f8a802b0054691800d001630540048d270b1e064c0038d25011a10945d5806100f21c9200ac3fb001a002c60a80091a4e163c07680071a4a0e3400a8d210cbe399c3e180ae802b001c692838d00120034693858f01da125c22f84c10f86399c32f400d802a001c692800d1a42002424b8193011a01c45d58041000e3494046800d1a42002424b8193002a01c45d5800118b213e41c5813907f6109c10a8d22802b325c0038d25001a34840008c5900122f3c00d8bab00323054627800118b203cc0038d25092e04e41fd8427002a348a00dcdc50dd6395439c80b9053a000462c800d1a4201240048193027201bc0398147068a0fec25184d90b1201140e1400d8012064c0008c590272003464b8bcf1caa371439c86eb00360a7405c81bd06da206c5d58039028d006e0048c9700023164079801b07f6001c69284970326023409c8c2d01ca0b42022c36d00730b2c1a6401b801a00240c9800118b21634089803b04523a0464f400d800231640c0800c801306bc0038d2500023164004848d1a4e00e400d8bab007608a43728e4702b9006e0d780071a4a002424a8d23091a349c000842700363484020c00118b213e40d780071a4a04e464b815901e622bc0518c14807300042108bab018e006e0ac8f2c801306bc00484211756006c00580771829006e00484211756001c69280a102d23052004c0411a5600e468f81911a52001c692808d000231640048bab0076039411480a50dce1bac15182a90de61cec68d801b00a601140d48c150b2233141468d2702f6078c5db8d208013010469580391a3e34a40d780071a4a000462c8067014e013415182a91a36006c0c581a919fe)) (q (ReplayFast.packedGroup 6 0x2d0c426404d811a02243ef875700ba1e0402f85bd011e223c4658c450099017e0478085010201ca02ec07f00ba07bc05c805f03de1d6c00c808701160a04166807c81731d6c00c80870116220c14082cd10d101fe3ad8019010e243403f8883080221a203fc90d0eb60064043808b00be0d0c200886080bf21f4044872d010e017a02ec6e9006500e601980a700720174374890c80bb1db43ad81ef016e21f46b6887e8073117402e81ef007101760358032807311743b6872d007235b403f40398fbe1e040478019010a022c44b888b00ba35ec01c888c816f021c0458286814f0414019408f805a00ca00cc033011e00cc03e8603122616a400c802d0c1a1fa401383bd0772038c02dcfc504ed014e75a8f3704ed00f61df8026803300cc460810500fa00f43018913121a00cc044808b005a183437487e9004e07bc1de8cdd00a6235c44380190c6a016c4904095988a224a047c105121901fe044808710922d0c453405d8112023402e40738f020224045807311160c9444640738f0231143b68033014e2282032c25b0102004a02fcb431089017644987571129016e01986a50cf6021c0458d6a80b30ba4043808b059a07d40964053917a01bc486404d917201bc46840339b76247200bc69b002d00c6049809501960334819402992f62a740dc8ada802f011c2f3400b8016005c324854f1ffe12ec2ab850c802f002c00b8863006201cc34b84e90a9e00cc02d802900a60f82019c0470099005e02380170066013634b80b9018500ce2748697001600cc01880170a9e014c0398047005202dc02640539b7e16e4412402980a6002c01880730d2e011c2748557052207ac6668028802f00cc029800b006201cc0238649115612ec26180350aae005c279403380a600c4005803300e61a3c2a98697008e0164736805b0c92400c45584c305160a3401a85631b3a040c7a8831903a604f42ab872100d624aa02dc047001600c403980591cda014c34b84e90aae2e9c0f580b705e901662d881ce80a7011c00584e90062008400f804d85ea35042d587188067002c06a801d01cd00c600582310aae153c005825b0d2e1a74185878b06c2316c4088005080d00a6018804c80171a3c016891f005201542a9855700160b1c7b3806c8017002c01480330a9e014c34b84e900b214242c284ed06be094c0704059804633042b140558d2e3a541ac857d1cde0d4c27640538052002c0198557015a023c01180590ac500ce34b804709d200840198e4505e20a442a782568053002c014805b00a6015202dc69709d20af202ac697008e13a414c8dbf00fe01545d3855700be0e5c2e483131cda409c17a4055823e1a5c2748dbf041613a408e86971b7e047c43c804c80531a5c02384e90aae0af40298299052e36fc014811f023a0534142804c805301fc34b84e91b7e2e9c02f83970b9239b417a802906f6055a029c55703a20312027c5570b69013601a82f50df6230a005c553008e155c26d84e90d2e03042ab804701d2153c79480650042007c17a81790aa6002c18b823d19aa35a4632805301be0132005cd4100460074010805d00b60154027831f0b7610bc00540e986520302032c31700c9038615081330661019606085570aa61a5c02384e9043a153c3c48f2901c208f426d80ad19aa35a403280e91849038615681cc81bf04341528a208183011c2a9831903a603842ab806589b608f467840478e6636ec02383bf1345011e2ab8047174e154c77482210861011e2ab84e9056603bc5d3854f01e603d4023886300ca158c18a80c11aca0c72060c1d1053501961f580df02160a6c1c884cc808f011c1f983eb09d20acc2ab80ad01de03cc0328dbb018200b459a80fb0ac60c544d140fb90f6000445b40c1818203bc5d381530869030602383ef0aa6155c26b40478aae011c2a981e50a0d011e27482b30aae02b416380ef174e153c07980f5085a053c0a986a3108e141c28586710d2e0e9412b80c1070200b459a88fd0e16011a07ac50d1da2141a079c54f0aae03cc078c03301e103ce07784e90566039c2b180ef0aa6155c1f58ba709d20acc073827501e5039e0158ccd01cd03ce3fb8ed281e316e412c80e281df36ec1df80ed89d21402074c17d00a5039e10585a281cb025410840e38c46050c31340e183661b7206fc5ad1e9503765568b231a16264a06ac69d0d2e1be4005865109d9031e1ab832e81773f146088292817302ec05c40c5890e2e9a061c4e9174e142c2708508817706240928acd09d2142205cc901024902de0e78f50802716ac1dd8012816b0ba4781884a815f37a4053c1cb1ad902060ff8231064101f603e8dbb13ee029c4f4810513da146c04040a780fa029c3c789f6814f029c658807d13b602bc4f440a780fa1a3c4fc89db134227a405389c681631aa419340af8a2a24e2055c511004d029e4b081b9022a34444d7406f999a01ba01fcd07007d029600d8a4481471a641fa40a18c5a3b6a04ec5b70375026e08a84df02c6126474b8a7080fb268403e89610142026c08a809c8143154c2aa854d12c2276c3fe8fab13e616ac4f187fb008626f42fb83a30131027675489ae81371aa42a689e2812309e413d8e228103018c013407d8aa6276a03cc1cb121d00962d280248033192434a8c19003101de21e862d02c6060c5388e990322) (ReplayFast.packedGroup 6 0x42098c53f002104be2b78010825b14e4008412b82e20042091c4ef0021024e04985f481a7034c0b0404d999a013208fc68d0fc500de1a8803681471c1c0514081999a0202058c68d016104762be80108237359429b4089999a0222074caef153e3574035402980523d4c074411987de12d2043c1b9010d00160028b2e814f00140534117800a254a06ec00501b900a6002802880cf0014033406d800a01b2001c0050005044e00284648223001459a410f800a332a086c0050efd042e002823c820f00143ee4105800a1bc2081c0050cb1040600285e481ff00142b540fd800a0a5207dc005167903e60028e2c81ef00143de40f5800a247a079c005123103c60028aac81df001456940eb800a297a074c0051539039e0028ae481c7001456d40e1800a264a06fc00514cd032e0028a0c8193001459140c5800a29b2061c005167d03060028ae6817f001453d40bd800a2c0a05dc005153102de0028a88815f00145004095800a25c2048c00513a5022e00289b080ef00144b64071800a2772035c00512fd018e0028afe80a71554028c0051ecd010618b8070805b001459c402b800a29da00dca17000b01f405b802d005601440318553000a010402980130482021400d806b0ed639e408883ff1fe2374a035c09500d5018e015804700a61eca020c02d00a201042d5834a80a3014c7f24045886e0f9a015c01b00a601f40828045040e01ac028860315e615540154051808a081c0454045808a00140318040808b014c04881110d4a0144029867b00ee02bc02280be80ef014c1ff405180a2014e02980bb00ed014e2aa8053020a02f205dc053020a02ec2aa80bd8aae1c0205dc02d017601042d8869909de0fcc3038678817700b402085b101e209142d88fc51c7a193431140b98cf215ec04c8a610132096c2a4407780a601da05bc60d004d014e02080530dd102463f483bd0081023628e8292810f021c2408e22810f09f4685872f0e6237a43cc82fd01220dd203fc11514e101e62a6801080eb154400840598a9e0042020c0270c1a01f2019cccd006606ac01ec6a101b500e63528681007900460088dbb1625004601c8aa10082016451a8011000a2c54534841b00f1010602c802d199a28d40088005162a1a9433d826b15d201d45348981022a07fc07c8a8a8023154c008403d8082021a008cdbb14d201f401c8b1300222c1428987e90c1a00f457440399b7600e402c8b12807336ec5898a351b760c440468b150d4a00e403aca69015e1b5c03a807d0c1a180c01382c3161900e63f483c5077a00e457440758bc6282200ec5b9005e0984178801d00ea3522008c105154e0044002855700220014005807680230414598802d020a1a6c05c801100fe31bc3f082b5105a20bc0d7876d0f021dec4d18339163602dc80280bd18b6300403e8687046a3dec10f40b78482096c6bd8a9080ff03040168105016e00441a080bb07b203ac30986870d36268c19c8f7f00fa242410f823505960bbc03f40c1820a0d0405c80bb07b206bc6e6855b0c6e208c416876d163602f634d85e70b3a134403581ef1ada2f4a05dc3410d0e1e4c43280ba80231a1c47b80110c6e02ee2ad869b13460abc2f340b9820a262a03fc2c10476112424f864303261fc403f40b78baa3f92047c2550dfe0a5a043c7cb0d6220b4043408580620192020c67d0d621dd43e5882d0ef21a242d083db196e212c1a08a9b1ea6093c07b863f0c7a04ec042402b8a2627943018b16800b00143d981b100590076178860a800b1554047806b005a0014015801d199a0832002c02d00820012059c36101b50016047802d0d3a15cc035854d0d2e00146db87b6812b07bc6f3841105f9023e047808d0d3600b41b189a2811f00b434b85ab09e2023434d831306c61ba4666854d011e1fa430080890f3e1e2414787210b2e083a026c0810099012e02588ee80e3396c025cf2f009601c4005801e80e30d6438f855880970254025835b00e1029e0528a991ffa264a04ac0951b76268a04acccd01a9023e1a5822a811b00b402a828501a9022e2ab806a811316ac810825b04e212743a34087996e31bc24f834105d21e6c3ba86e106e20dcc6b68de101d6064c0434077840e01aa00fc6971d2a37b41ac87d306a616140ba8d79003d001e0038076810f001c41e4085800e17e203fc0070e0901ce73c8def02c60b24410406f980e02ea02fc58d19cd016e04f8d0e80b3041458440338cae3efc16283090b7d007e0bb8175003e038200cc3a714a5005e1ac825b186e3de419881a91011003e81c833f07a5001e03e8007124200cc00c801711621834304808f0c06244c2d8800f105a1e5465b80c90c6e257c311888100b62212003c08f003200cc3018913001e034c003888700b222c2007c8bd1136022c00c88b11af61e0c6f480331c02005c34387791ef608d4059800f017a017c2fe8d6f1ba1017e0458033003222c46bd8783015e005c3438e010ef23dec11a887080bb067c1b440398a2e009a00bc89b0f02311445e8039002e00cc035876d0eb607bc6b688a3016e21fa01cc5570071005e047876d007200cc00b81c503de0bdc1738557009b01bc0ed40398f02023c042803900ba013446380951176029c04088e0809b00e43ef8033011202343ab804d00be154408288f280bf02243968087111e))) (q (q (ReplayFast.packedGroup 6 0x184c02880e1021e03c40158d7d0aaa0322013c04d01f6006605280e1022a006200fcdf5005500560058062801b0294005810f00c6006c070802b001a03c442587730e620054064808700b61aa403a80e6802b006c01c8ea90aaa0432006c01b001a00e42aa8014801b00ac00580f5014a043c4258de9003e009c06a801b02060294006802b0016043c425876b1bde032403180c3007e167c02280aa804f1a04754863b0d4a009c061401f8056002c052810f003e03ec0a7403f80ea041a013c11d1d29002e6dd800b007e179a005c00b007e36ec013811103c21602005c041008e2e9c02c8553007e36ec274800b004e044434c828307ee142409f81a50ea1011e6dd83171b76045c01f80410aa6155c08584db18ca011c0a58bc0808f00fc041404189fa00fc27385ca807f36ec01f8109008e0164052868100820bf442580af03ea022a020c6a91b76011c2ab81071b8100fe6dd8baf01d900e63548078801b039c340801b0072003403e82e5020207d40708069013e2d24133403980fa006c0fa810701ce1a0401c80bb0056038471487710eea1d7430d82c7009635cc0614039803607d408382a680671b1432986f88023018c08980a501c2039c0108061075600140088029805a1a9c00ccea90055004607880a5003200a40628077002201a42d580390d52016401940398372004434080210d621e6c08083748053006400886810042038401c80590d5236b40f780cf07d20e9c0858029066e00fc0dc843f0fe900fe06580e28053357406580288073004403485ab00671a5c27880388023008400886ab05d60f3c012824112aa038481c806302c60162008c0190b5633340058143002200be81081c5013204cc20c40118032002c0a186970b56025454780330372048c08e8d410d8a1b2400882e7066e187c2ae80248033029401785530d2e01e4010803f0d522e8435887750032010404a8115016d01062d580b9059e071200ccba10d521b5c3e686b10eea16ac6f882fd05ce07bc05c80cf003202da01fc0a50b56154c34b84f100d200e607380e1021e077400d402f814a01e42a9803c804304140838051014a0084120825b017600bc01c8079007b0384021806280731a5c052814300720cdc08e86c88073044c22d40338a7604c436481730cf100be0058106804301440838105004a002c01040258b560232010c10500a23e14328864f01ea041c01080bb01660c2a010c105020e07bc34b805104e210dc0528021025a1b245b285b48043379c3b58def06361a5c010855b0d920cdc053402182ca14cc0b1806a802b041c015807d002a029200bc0ab00c5004e06180f1005600e405240039346056c0018079002600846668595013a005c0424021934600840528681002615546b282030402056c25b80790006051c01680530aa621e4031878d09be00942ca802f02aa19b42e583a709f61f3c3e687bb01420532017c0030026056c43c89a300420804101878d0aaa359401280790222154c03184df005a169409e8053014a1a0435481470b2a05540ab80ff03be00f40ac8c7f034e10f461d8c6d05fe03aa012c02505e6341c01f80c7051630f2010c15b1346000c2aa85d317fe168c1e183b90e4a407452d829b0a3e14b404982dd02da1b52009c9a300f2000c0ad85550026154c019802f0526090402081570042033c5bb83b90c8d00864d180790aaa051c0298111005a1694354815701fe008430c80ef10022f42017c0330026168c2a98079000615540a382dd005e16cc365802101cd00be4d18013006601e4001815b0b56033c04e857908f6092a010c02d027a03fc21e8c7f0bc2008401781288067268c00985a3000600940a483570702173433a8f61104e0c5a012c1c706ae036c12980488027000c4d18555028e01040ab80250aa60494009808501fe0c5c6344013804a01044d180a5000615540a380330b3a00ac0098317025e075a019c15b0aa6049400181c71b4200f403c40258082268c05280030aaa051c0e488270aa601e4038802b002707bc17482fb004a004c0198c95070501c62ad807913461554001815702220214037802d027a03fc073830d087a137c69b8071042e037a012c0ff005a04443b88801004a039a020c04103923dd2020c6970006056c2aa843b0ae60552001c15b0aaa133c2b888270082268c0a3857101ae056c26788271e76154c09280790aaa359400180d919ae0334016848b04d6162407f8657190231745c1807b18e60ee409d823718fe10f4048407b88ce01ec7588e5c81af056c2678555104e035c020c04102a9035e066815b099e268c2aa86570b9a16b403c813b023103364d185ab019a15dc255821a819b268c2d580cd02b6133c09c40cd81ae0334182415b804e044209cc8271a9902764d1855502aa055c5bb8647013a141a01ec9a30aaa05540ab8147027200f40acc0ff027a3124641852b18fd00f6018803c82af195c11f801282ab051c03c85530d2e0a1436286c9058a0d743088139104e0c5c0928c4118ce14ac63184ad0289054e2ff8110829f03e4754414d89d603020a4c0db06aa3a3c02441478aa636ec08940cb8d22032a013c02700f9051641a8646804f181401341438a52156209fc5290b0d04f62948456827714a422c41398a5205da008c54b002104de2268010826b05bc008413388a2) (ReplayFast.packedGroup 5 0x1e02881050032033c3af81ef0222021405280bb05d60bdc77e8438800b02940008007000a02ea003c001020a0224028400580a200f408240018002155400340018002001403e800d01860294031800f09be01d2007c07d0056000400281f90ee61f443b582e90d16018c35686af0cd6170408984fa801b18ac016874502a50006052800101c2018c087807509be003405d8163093201fc2ad83371682019a006c06300ea137c006810f0d5a02042aa802d019200ac425876b0156344c1a38110801b003407c80bb007a01d2000c0e100c602940898001001a006c07c80bb05d601d426f816300e61cac3b5803b030d000605280e100c6000434b807500aa026c05d4001814a038403180010102003c05d40018aaa00046898006800300b406185550192044c05280e100c6195c07e8111005601f40378f7d042e00043b58c5d062e35fc0a8805f0d6d003e0218074800f005c064400380fa00ac003800f014a002c03180f50d2e000c2c480e102863db408e876b0d9200cc3bb8337023e0442003c0a5001e006435586810d621e6c1b38e7901e2001c00d800f014a0bac00c86ab041207bc6ab802a800f003c05282eb00321aac10486450055000e005801101922d4c19b80e700f2029400781470006006c070829f135a0502001c0e7019201e405280f3001e051c00180e1003e001c016401f828e01e418d86950c92088c0e085b1066e116c12081450c51003e007801d801a02ea007c00f001600b400c80a50d4e004a007c01d0d5202ec0058019014a08c434086b10f360384078800f00c5007600e81b50175007605d8ccd0b5600ba00cc02100a203d406a40158b56013401f8098802700ac0898ea88013004c12d8031002a001433e801f00460cdc3378025003a1984004811101a616c401b82f305e2049c313865d01460e6c0548647020a006403c80e8803b009400a8013003e096c0188005004e236c2da8057003a12c436c80351702034c09581110b420294070802b0162018a013c025004619bc19b80150026007c12d80050cfa11b475380a50cea017431181050c6e03843a680bd017e15d406040258046004c5b2844e8047004c0908f790c3a009c12d832d05e20bcc7bc8121095a0cc40128135004602a40724023815a008c323402584b60cb41798f79024212b419880371dba368c09b85b4803f007c0128038807f04cc36c40398cea009e227808f05c500962ab811a803f096c41489311e7a013a009c01501ee004c0024015802a13d400f80e1004e0b9c338867509e2029418980d0803f030c07a80a5007200b412d8065200a0094078863703de007a01cc4f5014a)) (q (ReplayFast.packedGroup 2 0x24001855500da03741638097089e00a2002c0a5021e0004698801c80030004083800500f2032403180ab00020064061802b0d16001403c80c900a2184c08280f500fa001c1e1801501760d240068bb10222029410b8113016900361a482ef0d1609ac0f780a505ee1dac6bf87771cf20f8c35c811f0425) (ReplayFast.packedGroup 1 0x36ec00580030002001402a80c28003029405d806301c21aac0008412800b1a9405280010025000e05280050002043c6988dff0176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29461 : (runProg 6 (evenMask 217) (s29461,get4 s29461 0) p29461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h44 h52 h56 h64 h72 h75 h78 h84 h90 h91 h107 h108 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s29461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3806,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,(R Z5220 u91 91),Z897,Z897⟩,⟨Z1822,(R Z6922 u28 28),Z1822,Z1822⟩,(R u52 Z2674 52)⟩,⟨⟨(R Z191 u84 84),Z4207,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1097 u30 30),Z5519,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u110 Z1961 110),Z7166,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z422 65),Z4660,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,(R (R Z5787 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u107 Z2226 107),Z7495,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3385⟩,⟨⟨Z663,(R (R (R Z5033 u56 56) u78 78) u120 120),Z663,Z663⟩,⟨(R (R Z1655 u94 94) u128 128),Z6742,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2441,Z3591⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5338 u90 90),Z943,Z943⟩,⟨(R u52 (R u44 Z1838 44) 52),(R Z6993 u28 28),(R u52 (R u44 Z1838 44) 52),(R u52 (R u44 Z1838 44) 52)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z268,(R Z4315 u91 91),Z268,Z268⟩,⟨(R u7 Z1135 7),(R (R Z5629 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R (R Z7251 u28 28) u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4727 u56 56) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),(R (R Z5847 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 (R Z2264 u43 43) 44),(R Z7589 u28 28),(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,Z3443⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z6787,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2509 57),Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1023,Z1023⟩,⟨Z1893,(R Z7058 u28 28),Z1893,Z1893⟩,(R Z2847 u56 56)⟩,⟨⟨(R u7 Z314 7),(R (R Z4459 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z5692,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z7314,Z2052,Z2052⟩,Z3256⟩,⟨⟨Z551,Z4852,Z551,Z551⟩,⟨Z1560,Z6005,Z1560,Z1560⟩,⟨(R u110 Z2330 110),Z7661,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3491⟩,⟨⟨Z781,(R Z5120 u84 84),Z781,Z781⟩,⟨Z1753,(R Z6843 u28 28),Z1753,Z1753⟩,Z2566,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R Z5466 u91 91),Z1067,Z1067⟩,⟨Z1928,Z7122,Z1928,Z1928⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z337 7),Z4567,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5747 u56 56) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2091 57),Z7405,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3339⟩,⟨⟨Z602,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),Z602,Z602⟩,⟨Z1595,Z6471,Z1595,Z1595⟩,⟨Z2409,(R Z7743 u28 28),Z2409,Z2409⟩,Z3545⟩,⟨⟨(R u65 Z845 65),(R Z5166 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6889,Z1788,Z1788⟩,Z2632,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R Z5289 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 (R u44 Z1826 44) 52),(R Z6936 u28 28),(R u52 (R u44 Z1826 44) 52),(R u52 (R u44 Z1826 44) 52)⟩,(R u52 Z2681 52)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4244 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u30 30),Z5549,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1973 u118 118),(R Z7176 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3029 57)⟩,⟨⟨Z440,(R (R Z4681 u56 56) u120 120),Z440,Z440⟩,⟨(R Z1363 u28 28),(R (R Z5825 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z7512 u28 28),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3412⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5040 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z6756 u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2454,Z3608⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1857,Z7010,Z1857,Z1857⟩,(R Z2771 u125 125)⟩,⟨⟨Z292,(R Z4332 u91 91),Z292,Z292⟩,⟨(R u7 Z1143 7),Z5642,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z7278 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4746 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1485,(R (R Z5854 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2295,(R Z7594 u28 28),Z2295,Z2295⟩,Z3449⟩,⟨⟨(R u71 Z746 71),(R (R Z5092 u84 84) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1717,Z6806,Z1717,Z1717⟩,(R u121 Z2535 121),Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4063 u78 78) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1041,(R Z5421 u91 91),Z1041,Z1041⟩,⟨Z1900,Z7067,Z1900,Z1900⟩,Z2862⟩,⟨⟨(R u71 Z324 71),Z4516,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R (R Z5705 u56 56) u120 120),Z1184,Z1184⟩,⟨(R Z2056 u56 56),Z7332,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u44 Z559 44),Z4866,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1566,Z6059,Z1566,Z1566⟩,⟨Z2339,Z7677,Z2339,Z2339⟩,Z3503⟩,⟨⟨Z803,(R Z5126 u84 84),Z803,Z803⟩,⟨Z1758,Z6858,Z1758,Z1758⟩,Z2596,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1075,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1075,Z1075⟩,⟨Z1940,(R Z7136 u28 28),Z1940,Z1940⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4578 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R (R Z5765 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7428,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3353⟩,⟨⟨Z623,(R (R Z4952 u78 78) u91 91),Z623,Z623⟩,⟨(R Z1604 u91 91),Z6579,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2425,(R Z7754 u28 28),Z2425,Z2425⟩,Z3550⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1792,Z6893,Z1792,Z1792⟩,Z2656,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5301,Z917,Z917⟩,⟨(R u52 Z1830 52),Z6950,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R u52 Z2691 52) u56 56)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4274 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z5574 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z7196 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z456,(R (R Z4697 u56 56) u120 120),Z456,Z456⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5834,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2253 44),Z7533,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3420⟩,⟨⟨(R u7 Z713 7),(R Z5052 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1680,Z6764,Z1680,Z1680⟩,(R u44 Z2472 44),Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z974 52),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R Z1868 u108 108) u116 116),Z7026,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u62 Z2789 62)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z4359 u56 56) u91 91) u120 120),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u7 Z1149 7),Z5652,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z7295,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R Z515 u43 43),(R Z4755 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5861 u56 56) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2318 u46 46),Z7612,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3456⟩,⟨⟨Z761,(R (R Z5100 u84 84) u91 91),Z761,Z761⟩,⟨Z1736,Z6818,Z1736,Z1736⟩,(R u121 Z2544 121),Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4084 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R Z5437 u91 91),Z1049,Z1049⟩,⟨Z1914,Z7075,Z1914,Z1914⟩,Z2866⟩,⟨⟨(R u71 Z328 71),Z4531,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1199,(R (R Z5714 u56 56) u120 120),Z1199,Z1199⟩,⟨Z2067,Z7347,Z2067,Z2067⟩,Z3319⟩,⟨⟨Z584,Z4899,Z584,Z584⟩,⟨Z1577,Z6269,Z1577,Z1577⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7712,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3519⟩,⟨⟨(R Z809 u72 72),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1762,Z6869,Z1762,Z1762⟩,(R (R Z2611 u118 118) u122 122),Z3713⟩⟩,⟨⟨⟨Z162,(R Z4167 u84 84),Z162,Z162⟩,⟨Z1080,(R Z5498 u91 91),Z1080,Z1080⟩,⟨(R Z1949 u46 46),Z7146,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2957 121)⟩,⟨⟨Z387,Z4624,Z387,Z387⟩,⟨(R u121 Z1279 121),Z5773,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7448 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3372⟩,⟨⟨Z644,(R Z4977 u78 78),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6719,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z7782,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3568⟩,⟨⟨Z869,(R (R (R Z5184 u56 56) u84 84) u120 120),Z869,Z869⟩,⟨Z1797,Z6898,Z1797,Z1797⟩,(R Z2660 u116 116),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R Z5311 u56 56) u120 120),Z935,Z935⟩,⟨(R u52 Z1834 52),(R Z6972 u28 28),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2741⟩,⟨⟨Z261,(R (R (R Z4302 u56 56) u90 90) u120 120),Z261,Z261⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5584 u56 56) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R Z7221 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z462,(R (R Z4721 u56 56) u120 120),Z462,Z462⟩,⟨(R (R Z1445 u84 84) u91 91),Z5839,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u44 Z2258 44),Z7572,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3427⟩,⟨⟨(R u7 Z720 7),(R Z5067 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6781,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2489,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4022,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R (R (R Z5400 u56 56) u90 90) u120 120),Z982,Z982⟩,⟨Z1873,(R Z7047 u75 75),Z1873,Z1873⟩,Z2836⟩,⟨⟨(R u7 Z305 7),Z4379,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R (R Z5669 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2032,Z7307,Z2032,Z2032⟩,(R Z3233 u64 64)⟩,⟨⟨Z546,(R (R (R Z4765 u56 56) u84 84) u120 120),Z546,Z546⟩,⟨Z1554,(R (R Z5869 u56 56) u120 120),Z1554,Z1554⟩,⟨(R u110 Z2323 110),Z7637,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3471⟩,⟨⟨Z774,(R Z5107 u84 84),Z774,Z774⟩,⟨Z1741,Z6833,Z1741,Z1741⟩,(R u121 Z2551 121),Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4108 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1056,Z1056⟩,⟨Z1922,(R Z7097 u28 28),Z1922,Z1922⟩,(R Z2873 u120 120)⟩,⟨⟨(R u71 Z332 71),(R (R Z4544 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),(R (R Z5735 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2081 u72 72) u120 120),Z7371,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,Z3325⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z4908 u78 78) u84 84),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1583,Z6379,Z1583,Z1583⟩,⟨(R u110 (R Z2396 u78 78) 110),(R Z7733 u28 28),(R u110 (R Z2396 u78 78) 110),(R u110 (R Z2396 u78 78) 110)⟩,Z3525⟩,⟨⟨(R u1 Z817 1),(R Z5153 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,Z6885,Z1768,Z1768⟩,(R u52 Z2619 52),Z3729⟩⟩,⟨⟨⟨Z166,(R (R (R Z4180 u56 56) u84 84) u120 120),Z166,Z166⟩,⟨Z1088,(R (R (R Z5507 u56 56) u91 91) u120 120),Z1088,Z1088⟩,⟨Z1954,Z7155,Z1954,Z1954⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),(R (R Z4640 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5778,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2151 44),Z7468,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3378⟩,⟨⟨Z651,(R (R (R Z5009 u56 56) u78 78) u120 120),Z651,Z651⟩,⟨Z1638,Z6735,Z1638,Z1638⟩,⟨Z2437,Z7824,Z2437,Z2437⟩,Z3574⟩,⟨⟨Z879,(R (R (R Z5191 u56 56) u84 84) u120 120),Z879,Z879⟩,⟨Z1814,Z6918,Z1814,Z1814⟩,(R Z2664 u116 116),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3818,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R Z5255 u56 56) u120 120),Z909,Z909⟩,⟨(R u44 Z1823 44),Z6923,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u52 Z2675 52)⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4215,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z5529 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1963,Z7171,Z1963,Z1963⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4662 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5788,Z1358,Z1358⟩,⟨(R u107 Z2232 107),Z7501,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3386⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5034 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6747,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u107 Z2444 107),Z3593⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1845,(R Z6995 u28 28),Z1845,Z1845⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z269,(R Z4327 u91 91),Z269,Z269⟩,⟨(R u7 Z1137 7),Z5636,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z7259 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z488 u78 78),(R (R Z4728 u56 56) u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1470 u30 30),(R (R Z5850 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 (R Z2266 u43 43) 44),(R Z7590 u28 28),(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,Z3445⟩,⟨⟨(R u71 Z739 71),(R (R Z5086 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),Z6794,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2512 57),Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4052 u78 78) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1024,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1024,Z1024⟩,⟨Z1894,Z7059,Z1894,Z1894⟩,(R Z2848 u56 56)⟩,⟨⟨(R u7 Z315 7),(R (R Z4502 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R (R Z5695 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),Z7320,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3257⟩,⟨⟨(R u44 Z553 44),Z4857,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1563,Z6007,Z1563,Z1563⟩,⟨Z2332,Z7667,Z2332,Z2332⟩,Z3498⟩,⟨⟨Z783,(R Z5121 u84 84),Z783,Z783⟩,⟨Z1754,Z6850,Z1754,Z1754⟩,(R u52 Z2572 52),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4132 u84 84) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R Z5467 u91 91),Z1070,Z1070⟩,⟨Z1931,(R Z7131 u28 28),Z1931,Z1931⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z338 7),Z4568,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),Z5748,(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2100 57),(R Z7413 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3341⟩,⟨⟨Z609,(R (R (R Z4934 u56 56) u78 78) u120 120),Z609,Z609⟩,⟨(R Z1600 u91 91),(R Z6545 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2411,(R Z7747 u28 28),Z2411,Z2411⟩,Z3546⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1789 u43 43),Z6890,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2651,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3824,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5295 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u44 Z1827 44),Z6937,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u52 Z2682 52)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4255 u90 90) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z5563 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1977,(R (R Z7178 u28 28) u75 75),Z1977,Z1977⟩,(R u57 Z3031 57)⟩,⟨⟨Z446,(R (R Z4682 u56 56) u120 120),Z446,Z446⟩,⟨(R Z1364 u28 28),Z5828,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z7513,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3413⟩,⟨⟨Z705,(R (R (R Z5044 u56 56) u78 78) u120 120),Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z6757 u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u44 Z2459 44),Z3609⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R Z5361 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1865 u108 108) u116 116),Z7016,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u62 Z2777 62)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4340 u91 91),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u7 Z1145 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z7280 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4749 u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1487,(R (R Z5857 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2310,(R Z7596 u28 28),Z2310,Z2310⟩,Z3451⟩,⟨⟨(R u71 Z751 71),(R (R Z5096 u84 84) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z6808 u28 28),Z1729,Z1729⟩,(R u121 Z2538 121),Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4064 u78 78) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R Z5425 u91 91),Z1044,Z1044⟩,⟨Z1903,Z7070,Z1903,Z1903⟩,Z2863⟩,⟨⟨(R u71 Z325 71),Z4523,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,(R (R Z5706 u56 56) u120 120),Z1187,Z1187⟩,⟨Z2057,(R Z7333 u28 28),Z2057,Z2057⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u44 Z561 44),Z4881,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1569,Z6077,Z1569,Z1569⟩,⟨(R Z2347 u125 125),(R Z7691 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3505⟩,⟨⟨(R (R Z805 u72 72) u78 78),(R Z5133 u84 84),(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,⟨Z1759,Z6862,Z1759,Z1759⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4152 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1076,Z1076⟩,⟨Z1943,Z7139,Z1943,Z1943⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z4579 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5768,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R Z7434 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨Z625,(R (R (R (R Z4963 u56 56) u78 78) u91 91) u120 120),Z625,Z625⟩,⟨(R Z1605 u91 91),Z6713,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2426 u43 43),(R Z7756 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3563⟩,⟨⟨(R u65 Z854 65),(R Z5177 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1793 107),Z6894,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2657,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,(R (R Z5304 u56 56) u120 120),Z919,Z919⟩,⟨Z1831,Z6953,Z1831,Z1831⟩,Z2719⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5576,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),(R Z7203 u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z457,(R (R Z4699 u56 56) u120 120),Z457,Z457⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5835 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2254 44),Z7552,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3422⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6767,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2478 u46 46) u64 64),Z3614⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3974 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R Z5380 u90 90),Z976,Z976⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z7037 u75 75),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z5655,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z7297 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3211⟩,⟨⟨(R Z517 u43 43),(R Z4761 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5863 u56 56) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2319 u46 46),Z7618,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3458⟩,⟨⟨Z770,(R (R Z5101 u84 84) u91 91),Z770,Z770⟩,⟨Z1737,Z6820,Z1737,Z1737⟩,(R u121 Z2547 121),Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4092 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1051,(R Z5441 u91 91),Z1051,Z1051⟩,⟨Z1919,Z7076,Z1919,Z1919⟩,Z2868⟩,⟨⟨(R u71 Z329 71),Z4532,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,Z5715,Z1203,Z1203⟩,⟨(R Z2078 u72 72),(R Z7356 u28 28),(R Z2078 u72 72),(R Z2078 u72 72)⟩,Z3321⟩,⟨⟨Z586,(R (R Z4901 u56 56) u120 120),Z586,Z586⟩,⟨Z1579,Z6271,Z1579,Z1579⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7718,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3521⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z5146 u84 84),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1763,Z6871,Z1763,Z1763⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3715⟩⟩,⟨⟨⟨Z163,(R (R (R Z4177 u56 56) u84 84) u120 120),Z163,Z163⟩,⟨Z1082,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1082,Z1082⟩,⟨(R Z1950 u46 46),Z7151,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z389 1),Z4627,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5774,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7452 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3373⟩,⟨⟨(R Z646 u78 78),(R Z4986 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6723,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),Z7786,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3569⟩,⟨⟨Z873,(R (R (R Z5187 u56 56) u84 84) u120 120),Z873,Z873⟩,⟨(R u107 Z1799 107),Z6900,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2661 u116 116),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R (R Z5313 u90 90) u91 91),Z938,Z938⟩,⟨(R u52 (R u44 Z1835 44) 52),Z6976,(R u52 (R u44 Z1835 44) 52),(R u52 (R u44 Z1835 44) 52)⟩,Z2744⟩,⟨⟨Z262,(R (R (R Z4303 u56 56) u90 90) u120 120),Z262,Z262⟩,⟨(R (R Z1128 u94 94) u118 118),Z5586,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R (R Z7228 u28 28) u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3071⟩,⟨⟨Z464,(R (R Z4722 u56 56) u120 120),Z464,Z464⟩,⟨Z1447,(R (R Z5840 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u44 Z2259 44),(R Z7578 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3428⟩,⟨⟨(R u7 Z722 7),(R Z5068 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z6783 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u110 Z2495 110),Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4023,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 Z983 52),(R Z5401 u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1876,(R Z7052 u75 75),Z1876,Z1876⟩,Z2839⟩,⟨⟨(R u7 Z306 7),Z4383,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z5671,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z7308,Z2035,Z2035⟩,(R Z3234 u64 64)⟩,⟨⟨Z547,(R (R Z4781 u56 56) u120 120),Z547,Z547⟩,⟨Z1557,(R (R Z5870 u56 56) u120 120),Z1557,Z1557⟩,⟨(R u110 Z2325 110),(R Z7643 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3472⟩,⟨⟨Z777,(R Z5109 u84 84),Z777,Z777⟩,⟨Z1746,(R Z6840 u28 28),Z1746,Z1746⟩,Z2556,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4110 u56 56) u78 78) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1058,(R Z5452 u91 91),Z1058,Z1058⟩,⟨Z1923,Z7101,Z1923,Z1923⟩,(R Z2874 u120 120)⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4560,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1208 u56 56),Z5736,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R Z2082 u72 72) u120 120),Z7377,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3326⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z4914 u78 78) u84 84),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1588,(R Z6409 u28 28),Z1588,Z1588⟩,⟨Z2401,(R Z7735 u28 28),Z2401,Z2401⟩,Z3528⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,Z6886,Z1771,Z1771⟩,(R u52 Z2620 52),Z3732⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4184 u84 84),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1089,(R Z5508 u91 91),Z1089,Z1089⟩,⟨(R u110 Z1955 110),Z7158,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z405 1),Z4642,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1312 u28 28),(R (R Z5780 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2161 u46 46),Z7474,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3380⟩,⟨⟨Z653,(R Z5010 u78 78),Z653,Z653⟩,⟨Z1640,Z6737,Z1640,Z1640⟩,(R u107 Z2438 107),Z3575⟩,⟨⟨Z882,(R (R (R Z5205 u56 56) u90 90) u120 120),Z882,Z882⟩,⟨Z1818,Z6919,Z1818,Z1818⟩,Z2665,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5265 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1824 52),Z6926,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u52 Z2676 52)⟩,⟨⟨Z194,Z4231,Z194,Z194⟩,⟨(R Z1100 u30 30),(R (R Z5539 u56 56) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u110 Z1965 110),(R Z7173 u75 75),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4664 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1360,(R (R Z5820 u56 56) u120 120),Z1360,Z1360⟩,⟨(R (R u107 Z2236 107) u108 108),Z7503,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3388⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5037 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6752 u75 75),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u107 Z2446 107),Z3595⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5353 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,(R Z6996 u28 28),Z1848,Z1848⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z270,(R Z4328 u91 91),Z270,Z270⟩,⟨(R u7 Z1139 7),Z5638,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R Z7266 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4733 u78 78) u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R (R Z5851 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 (R Z2267 u43 43) 44),(R Z7591 u28 28),(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,Z3446⟩,⟨⟨(R u71 Z740 71),(R (R Z5088 u84 84) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1706,(R Z6796 u28 28),Z1706,Z1706⟩,(R u57 Z2518 57),Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4055 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1032,Z1032⟩,⟨Z1895,Z7061,Z1895,Z1895⟩,(R Z2849 u56 56)⟩,⟨⟨(R u7 Z316 7),(R (R Z4504 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R (R Z5699 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),(R Z7322 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u44 Z555 44),Z4862,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1564,Z6029,Z1564,Z1564⟩,⟨Z2334,Z7673,Z2334,Z2334⟩,Z3500⟩,⟨⟨Z790,(R Z5122 u84 84),Z790,Z790⟩,⟨Z1755,Z6856,Z1755,Z1755⟩,(R u52 Z2573 52),Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4148 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1072,Z1072⟩,⟨Z1934,(R Z7132 u28 28),Z1934,Z1934⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 Z339 7),Z4570,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5750 u56 56) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2102 57),Z7417,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3351⟩,⟨⟨Z620,(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),Z620,Z620⟩,⟨(R Z1601 u91 91),(R Z6547 u28 28),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2415,(R Z7748 u28 28),Z2415,Z2415⟩,Z3547⟩,⟨⟨(R u65 Z849 65),(R Z5172 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),(R Z6891 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2652,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),Z5296,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u52 Z1828 52),Z6940,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u52 Z2686 52)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5565,Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z7182 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z452,(R (R Z4683 u56 56) u120 120),Z452,Z452⟩,⟨(R Z1365 u28 28),(R (R Z5829 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z7516,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3415⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z6758 u75 75),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u44 Z2461 44),Z3610⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R (R (R Z5370 u56 56) u90 90) u120 120),Z971,Z971⟩,⟨(R Z1866 u108 108),Z7022,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u62 Z2780 62)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4348 u91 91),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u7 Z1146 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z7282 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3181 62)⟩,⟨⟨Z499,(R Z4751 u84 84),Z499,Z499⟩,⟨(R (R Z1495 u94 94) u125 125),Z5859,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2313,Z7599,Z2313,Z2313⟩,Z3452⟩,⟨⟨(R Z754 u75 75),(R (R Z5098 u84 84) u91 91),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1734,Z6810,Z1734,Z1734⟩,(R u121 Z2541 121),Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4079 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5427 u91 91),Z1046,Z1046⟩,⟨Z1905,(R Z7072 u28 28),Z1905,Z1905⟩,Z2864⟩,⟨⟨(R u71 Z326 71),Z4524,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,Z5707,Z1193,Z1193⟩,⟨Z2058,Z7334,Z2058,Z2058⟩,Z3317⟩,⟨⟨(R u44 Z564 44),Z4884,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1571,(R Z6131 u28 28),Z1571,Z1571⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7699,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3506⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R Z5134 u84 84),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1760,Z6863,Z1760,Z1760⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4160 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5492 u91 91),Z1077,Z1077⟩,⟨(R Z1945 u46 46),Z7144,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z343 7),Z4582,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),Z5769,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),Z7438,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨Z637,(R (R Z4964 u78 78) u91 91),Z637,Z637⟩,⟨Z1606,Z6715,Z1606,Z1606⟩,⟨(R u107 Z2428 107),Z7770,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3564⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z6895,Z1794,Z1794⟩,Z2658,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,(R (R Z5307 u56 56) u120 120),Z924,Z924⟩,⟨(R u52 (R u44 Z1832 44) 52),(R Z6961 u28 28),(R u52 (R u44 Z1832 44) 52),(R u52 (R u44 Z1832 44) 52)⟩,Z2735⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5578 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),(R Z7209 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3055 121)⟩,⟨⟨Z459,(R (R Z4700 u56 56) u120 120),Z459,Z459⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5836 u56 56) u120 120),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u44 Z2255 44),Z7567,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3424⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u110 Z2482 110),Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3992 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 Z977 52),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z7043 u28 28) u75 75),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z303 7),(R Z4362 u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1161 71),Z5657,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,Z7298,Z2024,Z2024⟩,Z3231⟩,⟨⟨(R Z518 u43 43),(R Z4762 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1499 u125 125),(R (R Z5866 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2320 u46 46),Z7620,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3469⟩,⟨⟨Z771,(R Z5102 u84 84),Z771,Z771⟩,⟨Z1738,Z6823,Z1738,Z1738⟩,(R u121 Z2548 121),Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4096 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,(R Z5444 u91 91),Z1053,Z1053⟩,⟨Z1920,Z7089,Z1920,Z1920⟩,Z2869⟩,⟨⟨(R u71 Z330 71),Z4540,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),(R (R Z5729 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z7357 u28 28),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,Z3322⟩,⟨⟨Z589,(R (R Z4904 u78 78) u84 84),Z589,Z589⟩,⟨Z1581,(R Z6363 u28 28),Z1581,Z1581⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7720,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3522⟩,⟨⟨Z811,(R Z5151 u84 84),Z811,Z811⟩,⟨Z1764,Z6873,Z1764,Z1764⟩,Z2613,Z3725⟩⟩,⟨⟨⟨Z164,(R (R (R Z4178 u56 56) u84 84) u120 120),Z164,Z164⟩,⟨Z1083,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1083,Z1083⟩,⟨Z1951,Z7152,Z1951,Z1951⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z392 1),Z4628,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5775,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2136,Z7455,Z2136,Z2136⟩,Z3375⟩,⟨⟨(R Z647 u78 78),(R Z4989 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6724,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),Z7798,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3570⟩,⟨⟨Z875,(R Z5189 u84 84),Z875,Z875⟩,⟨(R u107 Z1805 107),(R Z6901 u75 75),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2662 u116 116),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z940,Z940⟩,⟨(R u44 Z1836 44),Z6983,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2757⟩,⟨⟨Z265,(R (R (R Z4304 u56 56) u90 90) u120 120),Z265,Z265⟩,⟨Z1129,Z5606,Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z7232 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u52 (R u44 Z3079 44) 52)⟩,⟨⟨Z470,(R (R Z4723 u56 56) u120 120),Z470,Z470⟩,⟨Z1461,Z5842,Z1461,Z1461⟩,⟨(R u44 Z2260 44),Z7582,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3430⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z6785,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2505 u108 108) u128 128),Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z986 52),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1879,Z7055,Z1879,Z1879⟩,Z2842⟩,⟨⟨(R u7 Z309 7),(R (R Z4411 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R Z5684 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z7309,Z2041,Z2041⟩,Z3254⟩,⟨⟨Z548,(R Z4797 u90 90),Z548,Z548⟩,⟨Z1558,Z5871,Z1558,Z1558⟩,⟨(R u110 Z2326 110),(R Z7646 u28 28),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3488⟩,⟨⟨Z779,(R (R (R Z5112 u56 56) u84 84) u120 120),Z779,Z779⟩,⟨Z1750,(R Z6841 u28 28),Z1750,Z1750⟩,Z2560,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1060,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1060,Z1060⟩,⟨Z1924,Z7106,Z1924,Z1924⟩,(R Z2875 u120 120)⟩,⟨⟨(R u7 Z335 7),Z4562,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R (R Z5740 u56 56) u120 120),Z1210,Z1210⟩,⟨Z2083,Z7383,Z2083,Z2083⟩,Z3328⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z4915 u78 78) u84 84),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1589,(R Z6411 u28 28),Z1589,Z1589⟩,⟨Z2403,(R Z7740 u28 28),Z2403,Z2403⟩,Z3531⟩,⟨⟨(R u65 Z840 65),(R Z5155 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,Z6887,Z1777,Z1777⟩,(R u52 Z2621 52),Z3733⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4191 u90 90),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1092,Z5515,Z1092,Z1092⟩,⟨Z1957,Z7160,Z1957,Z1957⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z418 65),Z4648,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5783 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u110 Z2180 110),Z7489,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3382⟩,⟨⟨Z654,(R (R (R Z5018 u56 56) u78 78) u120 120),Z654,Z654⟩,⟨Z1649,(R Z6738 u28 28),Z1649,Z1649⟩,(R u107 Z2439 107),Z3579⟩,⟨⟨Z885,(R Z5206 u90 90),Z885,Z885⟩,⟨(R u44 Z1820 44),Z6920,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u52 Z2668 52),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3822,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5274 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,Z6934,Z1825,Z1825⟩,(R u52 Z2680 52)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4243 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5548 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u110 Z1968 110),(R Z7174 u75 75),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z436 u75 75),Z4666,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1361,Z5824,Z1361,Z1361⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z7506,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3390⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5039 u56 56) u78 78) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R (R Z6754 u28 28) u75 75),Z1659,Z1659⟩,Z2451,Z3596⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5356 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1851,Z7003,Z1851,Z1851⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z271,(R Z4331 u91 91),Z271,Z271⟩,⟨(R u7 Z1141 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R Z7272 u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z490 u90 90),(R Z4744 u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1484,Z5852,Z1484,Z1484⟩,⟨(R u44 Z2268 44),(R Z7592 u28 28),(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3447⟩,⟨⟨(R u71 Z745 71),(R (R Z5089 u84 84) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z6800,Z1712,Z1712⟩,(R u57 Z2521 57),Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4060 u78 78) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1038,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1038,Z1038⟩,⟨Z1897,Z7062,Z1897,Z1897⟩,(R Z2850 u56 56)⟩,⟨⟨(R u7 Z317 7),Z4515,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R (R Z5702 u56 56) u120 120),Z1182,Z1182⟩,⟨(R Z2055 u56 56),Z7326,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z557,Z4863,Z557,Z557⟩,⟨Z1565,Z6031,Z1565,Z1565⟩,⟨Z2336,Z7675,Z2336,Z2336⟩,Z3501⟩,⟨⟨Z794,(R (R (R Z5124 u56 56) u84 84) u120 120),Z794,Z794⟩,⟨Z1757,Z6857,Z1757,Z1757⟩,(R u52 Z2576 52),Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,(R Z5471 u91 91),Z1073,Z1073⟩,⟨Z1937,(R Z7134 u28 28),Z1937,Z1937⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z340 7),Z4576,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z5752,Z1235,Z1235⟩,⟨(R Z2105 u43 43),Z7422,(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3352⟩,⟨⟨Z621,(R (R Z4950 u78 78) u90 90),Z621,Z621⟩,⟨(R Z1602 u91 91),Z6577,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2423 u43 43),(R Z7753 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3548⟩,⟨⟨(R u65 Z851 65),(R Z5174 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),Z6892,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2655,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5300 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u44 Z1829 44),Z6947,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R u52 Z2689 52) u56 56)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z5569 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R (R Z7192 u28 28) u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3045 121)⟩,⟨⟨Z453,(R (R Z4684 u56 56) u120 120),Z453,Z453⟩,⟨Z1439,(R (R Z5832 u56 56) u120 120),Z1439,Z1439⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z7525 u28 28),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3417⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5051 u56 56) u78 78) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R Z6759 u75 75),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2463,Z3611⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R Z5375 u90 90),Z973,Z973⟩,⟨(R Z1867 u116 116),Z7024,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u62 Z2781 62)⟩,⟨⟨(R Z296 u72 72),(R Z4356 u91 91),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u7 Z1148 7),(R (R Z5651 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z7294,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z3188 62)⟩,⟨⟨Z514,(R Z4754 u84 84),Z514,Z514⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5860 u56 56) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2316 u46 46),Z7606,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3454⟩,⟨⟨Z758,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z758,Z758⟩,⟨Z1735,Z6812,Z1735,Z1735⟩,(R u121 Z2542 121),Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4080 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1047,(R Z5429 u91 91),Z1047,Z1047⟩,⟨Z1911,Z7073,Z1911,Z1911⟩,Z2865⟩,⟨⟨(R u71 Z327 71),Z4528,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,Z5711,Z1196,Z1196⟩,⟨Z2061,Z7337,Z2061,Z2061⟩,Z3318⟩,⟨⟨Z583,Z4887,Z583,Z583⟩,⟨Z1574,Z6245,Z1574,Z1574⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7706,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3517⟩,⟨⟨(R (R Z808 u72 72) u78 78),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z808 u72 72) u78 78),(R (R Z808 u72 72) u78 78)⟩,⟨Z1761,Z6864,Z1761,Z1761⟩,(R (R Z2610 u116 116) u122 122),Z3712⟩⟩,⟨⟨⟨Z141,(R Z4164 u84 84),Z141,Z141⟩,⟨Z1079,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1079,Z1079⟩,⟨(R Z1948 u46 46),Z7145,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z344 7),Z4588,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R (R Z5771 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7447 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3359⟩,⟨⟨Z641,(R (R (R Z4976 u56 56) u78 78) u120 120),Z641,Z641⟩,⟨Z1614,Z6716,Z1614,Z1614⟩,⟨Z2431,Z7776,Z2431,Z2431⟩,Z3566⟩,⟨⟨Z864,(R Z5181 u84 84),Z864,Z864⟩,⟨(R u107 Z1796 107),Z6896,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2659,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R (R Z5310 u56 56) u120 120),Z926,Z926⟩,⟨(R u44 Z1833 44),Z6965,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2740⟩,⟨⟨Z247,(R Z4291 u90 90),Z247,Z247⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5581 u56 56) u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R (R Z7217 u28 28) u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z461,(R (R Z4712 u56 56) u120 120),Z461,Z461⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5838,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2256 44),(R Z7568 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3425⟩,⟨⟨(R u7 Z719 7),(R Z5059 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6773,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u110 Z2484 110),Z3616⟩⟩,⟨⟨⟨Z35,Z4010,Z35,Z35⟩,⟨(R u52 Z980 52),(R Z5395 u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1871,(R Z7046 u75 75),Z1871,Z1871⟩,Z2825⟩,⟨⟨(R u7 Z304 7),(R Z4364 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R Z5660 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z7301,Z2030,Z2030⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z519 u43 43),(R Z4764 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R (R Z5867 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u110 Z2322 110),Z7622,(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3470⟩,⟨⟨Z772,(R Z5105 u84 84),Z772,Z772⟩,⟨Z1739,(R Z6829 u28 28),Z1739,Z1739⟩,(R u121 Z2550 121),Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4100 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R Z5447 u91 91),Z1054,Z1054⟩,⟨Z1921,Z7096,Z1921,Z1921⟩,(R Z2872 u120 120)⟩,⟨⟨(R u71 Z331 71),(R (R Z4543 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),Z5732,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2080 u72 72) u120 120),Z7364,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,Z3323⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R Z4907 u78 78) u84 84),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1582,Z6377,Z1582,Z1582⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7722,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3524⟩,⟨⟨(R u1 Z814 1),(R Z5152 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z6884 u75 75),Z1765,Z1765⟩,(R u52 Z2616 52),Z3727⟩⟩,⟨⟨⟨Z165,(R (R (R Z4179 u56 56) u84 84) u120 120),Z165,Z165⟩,⟨Z1086,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1086,Z1086⟩,⟨(R u110 Z1952 110),Z7153,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z396 1),Z4636,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5776 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2140 44),Z7462,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3376⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4999 u56 56) u78 78) u120 120),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1637,Z6725,Z1637,Z1637⟩,⟨Z2435,Z7800,Z2435,Z2435⟩,Z3572⟩,⟨⟨Z877,(R (R (R Z5190 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨(R u107 Z1808 107),(R Z6911 u75 75),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R Z2663 u116 116),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R (R (R Z5337 u56 56) u90 90) u120 120),Z942,Z942⟩,⟨(R u52 Z1837 52),Z6986,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2761⟩,⟨⟨Z267,(R Z4306 u90 90),Z267,Z267⟩,⟨(R u7 Z1132 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z7242 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z481,(R (R Z4724 u56 56) u120 120),Z481,Z481⟩,⟨Z1464,(R (R Z5844 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u44 Z2261 44),(R Z7588 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3441⟩,⟨⟨(R u7 Z725 7),(R Z5071 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z6786,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2507,Z3627⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4038 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 Z989 52),(R Z5406 u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1885,Z7056,Z1885,Z1885⟩,Z2843⟩,⟨⟨(R u7 Z312 7),(R (R Z4412 u56 56) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),(R (R Z5690 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2045,Z7311,Z2045,Z2045⟩,Z3255⟩,⟨⟨(R u44 Z550 44),Z4836,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1559,(R (R Z5872 u56 56) u120 120),Z1559,Z1559⟩,⟨(R u110 Z2328 110),Z7654,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3489⟩,⟨⟨Z780,(R Z5114 u84 84),Z780,Z780⟩,⟨Z1752,(R Z6842 u28 28),Z1752,Z1752⟩,(R u52 Z2564 52),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4114 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1064,(R Z5462 u91 91),Z1064,Z1064⟩,⟨Z1925,Z7112,Z1925,Z1925⟩,(R Z2876 u120 120)⟩,⟨⟨(R u7 Z336 7),Z4564,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5744 u56 56) u120 120),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2089 57),Z7399,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3333⟩,⟨⟨Z599,(R (R Z4917 u78 78) u84 84),Z599,Z599⟩,⟨Z1594,Z6469,Z1594,Z1594⟩,⟨Z2404,(R Z7742 u28 28),Z2404,Z2404⟩,Z3534⟩,⟨⟨(R u65 Z843 65),(R Z5156 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u43 43),Z6888,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u52 Z2623 52),Z3735⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4195 u91 91),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1095,(R (R Z5518 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u110 Z1959 110),Z7162,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z421 65),Z4652,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1353,(R (R Z5786 u56 56) u120 120),Z1353,Z1353⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7491 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3384⟩,⟨⟨Z657,(R Z5019 u78 78),Z657,Z657⟩,⟨(R (R Z1654 u94 94) u128 128),Z6741,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u107 Z2440 107),Z3589⟩,⟨⟨Z887,(R (R (R Z5219 u56 56) u91 91) u120 120),Z887,Z887⟩,⟨(R u52 Z1821 52),Z6921,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u52 Z2670 52),Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29461 ok29461)
