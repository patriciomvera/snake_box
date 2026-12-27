import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s39064 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 702645106632753159) (lf 828759098526138390) (lf 90117)) (node (lf 1400875) (lf 8412634117704157593628) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 954875276826345530) (lf 5167996997) (lf 5167996997)) (node (lf 8523735143) (lf 1130493676490096662) (lf 8523735143) (lf 8523735143))) (node (node (lf 647199) (lf 116556688949259) (lf 7305793449980110340134) (lf 647199)) (node (lf 12282388627) (lf 8043645201829859950636) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 9150593972437638709312) (lf 14295916741) (lf 14295916741)) (node (lf 2056411) (lf 1130511269750145062) (lf 2056411) (lf 2056411))) (node (node (lf 88520954929301) (lf 864774695634288664) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732696719620923899934) (lf 136347495383092) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1826911) (lf 1035940072937799756) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 1130534361507938372) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293657) (lf 7822194192156302082076) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571875973) (lf 100064014319670) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214782563847118798918) (lf 134700912082952) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293511) (lf 936853181466918920) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106663500726404) (lf 85769020735499) (lf 828753601236353050) (lf 106663500726404)) (node (lf 97318390292645) (lf 9150566931048665137180) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 1026940568519524410) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974947) (lf 1130491477735243802) (lf 974947) (lf 974947))) (node (node (lf 5570207763) (lf 8456585223) (lf 8560226095687728234544) (lf 5570207763)) (node (lf 101717107957911) (lf 918828889097732140) (lf 101717107957911) (lf 101717107957911)) (node (lf 14966907031) (lf 8043735289215570313288) (lf 14966907031) (lf 14966907031)) (node (lf 17249018081) (lf 1130511270018580522) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897410068490) (lf 864774698452910104) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 1026930672914726964) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821471) (lf 9150611997831264501844) (lf 17248821471) (lf 17248821471)) (node (lf 3326247) (lf 1130534363252768862) (lf 3326247) (lf 3326247))) (node (node (lf 2886000675) (lf 1026906483658752028) (lf 2886000675) (lf 2886000675)) (node (lf 15503794375) (lf 9150485880549023481910) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266394310) (lf 138001997414408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490133) (lf 7010429357724455305228) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 136347495333899) (lf 8781695102167609573408) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 819749693805723692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465225) (lf 136347495776314) (lf 5436465225) (lf 5436465225)) (node (lf 2056371) (lf 1130494776672829472) (lf 2056371) (lf 2056371))) (node (node (lf 46732801155093) (lf 702645113209454616) (lf 1071971072872398928) (lf 46732801155093)) (node (lf 106115288719513) (lf 8412724198492798189612) (lf 106115288719513) (lf 106115288719513)) (node (lf 14295834777) (lf 1026930673317609544) (lf 14295834777) (lf 14295834777)) (node (lf 3449251) (lf 1103492971191943216) (lf 3449251) (lf 3449251))) (node (node (lf 1946329101) (lf 8043735262827291246616) (lf 1946329101) (lf 1946329101)) (node (lf 1597507) (lf 1035944469373550644) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1035947768177016922) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 1044917583901540360) (lf 3473717) (lf 3473717))) (node (node (lf 6778429477) (lf 864776894657544220) (lf 6778429477) (lf 6778429477)) (node (lf 12101532530700077023240) (lf 8486484158687564480566) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047258185) (lf 1130494775330652172) (lf 7047258185) (lf 7047258185)) (node (lf 3359083) (lf 828759097855049740) (lf 3359083) (lf 3359083)))) (node (node (node (lf 80999653353768227677749252) (lf 954868679756480523) (lf 1044936279626416164) (lf 80999653353768227677749252)) (node (lf 401453) (lf 8264961094718503436332) (lf 401453) (lf 401453)) (node (lf 6107586627) (lf 9150503900445091135552) (lf 6107586627) (lf 6107586627)) (node (lf 2040055) (lf 134702523777060) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 981868287690702872) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 918834384642424884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 8265123241897275113548) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211535) (lf 138004682702958) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 1008889887871205400) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 125352782102580) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497681061) (lf 1035953265735155812) (lf 130307497681061) (lf 130307497681061)) (node (lf 3309887) (lf 936839987327189000) (lf 3309887) (lf 3309887))) (node (node (lf 127005875298467) (lf 8412580074508629049372) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 918839882200645690) (lf 58829979607107) (lf 58829979607107)) (node (lf 1117020816129425608) (lf 1130494775867523092) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375481) (lf 7453205263087864905748) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 900803493189844999) (lf 1044936278686892054) (lf 155659)) (node (lf 10994736881380184383498) (lf 918820094346887196) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5436448781) (lf 1035940071326974010) (lf 5436448781) (lf 5436448781)) (node (lf 69826438324303) (lf 1103478675795738646) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473613) (lf 1026943867054456839) (lf 8781695105466144456742) (lf 3288473613)) (node (lf 169328347856916) (lf 9150449846254446313516) (lf 169328347856916) (lf 169328347856916)) (node (lf 1098995421161226388) (lf 9150611986836148224064) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105589) (lf 1130514568285077542) (lf 2105589) (lf 2105589))) (node (node (lf 10805780631) (lf 981868287690752024) (lf 10805780631) (lf 10805780631)) (node (lf 1581121) (lf 954868679756480564) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 8265123246295321624660) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 1130525565549002822) (lf 3326235) (lf 3326235))) (node (node (lf 87046201075363972919820312) (lf 8486276978811053899804) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 125908377182341) (lf 8043645207327418089526) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777095) (lf 134701314785288) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162443) (lf 936857579513495560) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 819749693805658123) (lf 7674638256163890004000) (lf 2483101701)) (node (lf 130303739125901) (lf 1008892085552283676) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027648652) (lf 119855223881786) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1666396739890462770) (lf 1130500273828397082) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403094675) (lf 702645108243398680) (lf 936853188446388286) (lf 10403094675)) (node (lf 101717107859607) (lf 8265096202707324796972) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040021) (lf 9150539933640156676168) (lf 2040021) (lf 2040021)) (node (lf 3187075) (lf 1130525563669954602) (lf 3187075) (lf 3187075))) (node (node (lf 14631010459) (lf 7822320290746845429784) (lf 14631010459) (lf 14631010459)) (node (lf 106115557171361) (lf 109959619084340) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345490593) (lf 1035944470984310868) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195179) (lf 738667307118723080) (lf 3195179) (lf 3195179))) (node (node (lf 12013838499) (lf 85770363109404) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 8265060179407863906358) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 138002668584968) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 1008906378532012039) (lf 8560036937906308562980) (lf 319495)) (node (lf 1564849) (lf 918828887084269612) (lf 1564849) (lf 1564849)) (node (lf 6510223433) (lf 7822320312737077985344) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056518695862450) (lf 1130507970812559392) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86321931657363) (lf 7822194189957278826520) (lf 7674728344649111994430) (lf 86321931657363)) (node (lf 105565532897432) (lf 1008900882987483180) (lf 105565532897432) (lf 105565532897432)) (node (lf 16711950489) (lf 9150620998433449492552) (lf 16711950489) (lf 16711950489)) (node (lf 3383707) (lf 1130525564072607792) (lf 3383707) (lf 3383707))) (node (node (lf 103914654638235) (lf 954846691000483864) (lf 103914654638235) (lf 103914654638235)) (node (lf 5033746499) (lf 1008926169741606964) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 119855224012890) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 936836688792256520) (lf 3408183) (lf 3408183))) (node (node (lf 125905692565637) (lf 981870486714007580) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 1008906379203444790) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 1130507969470382092) (lf 7047258185) (lf 7047258185)) (node (lf 3539307) (lf 909828289194442764) (lf 3539307) (lf 3539307)))) (node (node (node (lf 112710479093893) (lf 105560230330379) (lf 8781695104366632828964) (lf 112710479093893)) (node (lf 532529) (lf 900814488306401324) (lf 532529) (lf 532529)) (node (lf 14698586323) (lf 8412670166292385923136) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 1103509463061299236) (lf 2023607) (lf 2023607))) (node (node (lf 10256632915856673923078) (lf 83569997676568) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105565801250972) (lf 1026920777309929524) (lf 105565801250972) (lf 105565801250972)) (node (lf 1126021967331803290) (lf 9150566957436944203852) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326223) (lf 1103496270666399806) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1035911484293300248) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 136347495776308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 125352782151780) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440961) (lf 101166881308680) (lf 3440961) (lf 3440961))) (node (node (lf 2617548809) (lf 864776898818342940) (lf 2617548809) (lf 2617548809)) (node (lf 99740291233317385788735498) (lf 1026926274868150330) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 138001058529300) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 828753600833699860) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 85765396856839) (lf 8560172038198548529174) (lf 548899)) (node (lf 26941055131685) (lf 8486457122796149047324) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 981901273039798330) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944145) (lf 1130512368188047382) (lf 7449944145) (lf 7449944145))) (node (node (lf 5435957257) (lf 123153758814219) (lf 882806693846089776) (lf 5435957257)) (node (lf 34638307680295) (lf 900814490588217388) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827015) (lf 1116998268758081600) (lf 1827015) (lf 1827015)) (node (lf 2007229) (lf 1130525563401519142) (lf 2007229) (lf 2007229))) (node (node (lf 12416458905) (lf 83569997725720) (lf 12416458905) (lf 12416458905)) (node (lf 1441187619047604256) (lf 1035933474257109044) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15034212570) (lf 9150566961834990714964) (lf 15034212570) (lf 15034212570)) (node (lf 3244321) (lf 1130517869235929162) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454621) (lf 819740897712701468) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670170696942895236) (lf 9150449851752004452406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608413863) (lf 134701985955848) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293515) (lf 5534689831825006821388) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630618117) (lf 1035922479140667403) (lf 1044936279357980704) (lf 4630618117)) (node (lf 103915728511117) (lf 9150611967044938924060) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 1117015860944044090) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 1130512368456482842) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 7379400274593406222360) (lf 936856486981271620) (lf 12013723795)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843353) (lf 981894677043822664) (lf 1843353) (lf 1843353)) (node (lf 3252619) (lf 134702523875376) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236565) (lf 900803495471939608) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 1026932871938015284) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345375905) (lf 8412724223781565628506) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375405) (lf 792714901499052040) (lf 3375405) (lf 3375405))) (node (node (lf 12013887651) (lf 7527091322972686172188) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 8043735279319965663286) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 134706147213320) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 7010456379322219577356) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4899151881) (lf 105557411708939) (lf 828759099465662500) (lf 4899151881)) (node (lf 1958059) (lf 1035922479140732972) (lf 1958059) (lf 1958059)) (node (lf 123709085556937) (lf 9150485886046581620800) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 1103509462792863776) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 774702705905336344) (lf 8560181070686570725444) (lf 117108257235077)) (node (lf 1116998273120780440) (lf 1035922479409578028) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6376087627) (lf 1117002667207360584) (lf 6376087627) (lf 6376087627)) (node (lf 3260681) (lf 1130534360165761072) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638221) (lf 8412697165899917639704) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235326147) (lf 119855223881780) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 9150612004428334268512) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391803) (lf 792723697592205320) (lf 3391803) (lf 3391803))) (node (node (lf 125355399856260) (lf 85769020981276) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399365) (lf 9150611981338590085174) (lf 14027399365) (lf 14027399365)) (node (lf 8121032777) (lf 1103512759985618956) (lf 8121032777) (lf 8121032777)) (node (lf 3408241) (lf 828744804740546580) (lf 3408241) (lf 3408241)))) (node (node (node (lf 112160656171140) (lf 1008918473160097799) (lf 855785095410728998) (lf 112160656171140)) (node (lf 12886352044) (lf 1008900880973905964) (lf 12886352044) (lf 12886352044)) (node (lf 1728707) (lf 954868682575216704) (lf 1728707) (lf 1728707)) (node (lf 25233924214) (lf 1130496976098770982) (lf 25233924214) (lf 25233924214))) (node (node (lf 100065759912082) (lf 7084369463003828371480) (lf 100065759912082) (lf 100065759912082)) (node (lf 69823350956091) (lf 105557411708980) (lf 69823350956091) (lf 69823350956091)) (node (lf 745549) (lf 1008918473831350348) (lf 745549) (lf 745549)) (node (lf 3162391) (lf 1130534361105285182) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 83571340296216) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 900819985864540214) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003056068993060733092) (lf 1117019159881777254) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178821) (lf 104465953177608) (lf 3178821) (lf 3178821))) (node (node (lf 7046750217) (lf 8265042150715703230492) (lf 7046750217) (lf 7046750217)) (node (lf 13691871426) (lf 954873077803057210) (lf 13691871426) (lf 13691871426)) (node (lf 1630361895557480490) (lf 1103503964429336596) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3219847) (lf 855785094202769428) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 864776894657298443) (lf 828750302701420570) (lf 1597573)) (node (lf 1351106279510458404) (lf 8265123215508996046876) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323589) (lf 116555346772026) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522337872) (lf 1130525562327777302) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1204243) (lf 1117019159478976523) (lf 7305793455477668479024) (lf 1204243)) (node (lf 11437512784544503578646) (lf 8043699245025388494892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630359) (lf 8265060189303468556360) (lf 1630359) (lf 1630359)) (node (lf 1720444884563640414) (lf 1103478677137915946) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 50031738740763) (lf 7527136356769936703512) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421857) (lf 918844280247222324) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332689952801) (lf 1008922871877861460) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 1103509466014089296) (lf 3211559) (lf 3211559))) (node (node (lf 123158188531864) (lf 918820090991247388) (lf 123158188531864) (lf 123158188531864)) (node (lf 12027628456416746422278) (lf 8043681236124437119030) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805726941383) (lf 138001460477960) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244369) (lf 6124985642184786214924) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 105557411659787) (lf 8560172043696106668064) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 1035913684658733084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 125352782102586) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1130531060154433562) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 8412417942723020161048) (lf 1071965575314260038) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 8486484153190006341676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101239497) (lf 1008916274808094792) (lf 15101239497) (lf 15101239497)) (node (lf 3318163) (lf 1103489672657010736) (lf 3318163) (lf 3318163))) (node (node (lf 1946378261) (lf 8486421091800106762264) (lf 1946378261) (lf 1946378261)) (node (lf 9445602264933595545760) (lf 112158642372660) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181475939) (lf 1008926171754922074) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 101165136265224) (lf 3522861) (lf 3522861))) (node (node (lf 3557072931) (lf 8412535038512355262492) (lf 3557072931) (lf 3557072931)) (node (lf 57729259970569) (lf 9150539923744552026166) (lf 57729259970569) (lf 57729259970569)) (node (lf 860263) (lf 1130488178260787212) (lf 860263) (lf 860263)) (node (lf 3539301) (lf 7674584201973245181964) (lf 3539301) (lf 3539301)))) (node (node (node (lf 352267) (lf 7114014731) (lf 8781442902787499622436) (lf 352267)) (node (lf 1071961176731369638) (lf 7084369473998944649260) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15034097868) (lf 8265060184905422045248) (lf 15034097868) (lf 15034097868)) (node (lf 8523800679) (lf 1130494776941264932) (lf 8523800679) (lf 8523800679))) (node (node (lf 954848893111279762) (lf 864774695634239512) (lf 8781695123058330501190) (lf 954848893111279762)) (node (lf 32439015923739) (lf 94566456573996) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107521051) (lf 8486457149184428113996) (lf 6107521051) (lf 6107521051)) (node (lf 3244301) (lf 138002669437008) (lf 3244301) (lf 3244301))) (node (node (lf 846763051944411276) (lf 8412724187497681911832) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 1117015860944044084) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132963) (lf 1035951068054077536) (lf 130307766132963) (lf 130307766132963)) (node (lf 3162431) (lf 792724797103849480) (lf 3162431) (lf 3162431))) (node (node (lf 3691307043) (lf 7527136358968959959068) (lf 3691307043) (lf 3691307043)) (node (lf 1044949476249747652) (lf 1116992771199942710) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835899593) (lf 1130491477332590612) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539313) (lf 6493974571253223391252) (lf 3539313) (lf 3539313)))) (node (node (node (lf 253969) (lf 1117004865827602443) (lf 936849888703545382) (lf 253969)) (node (lf 3557187619) (lf 94566456180780) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 981890280339488832) (lf 1744981) (lf 1744981)) (node (lf 141303956185273) (lf 138001058676774) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143619768329) (lf 8412535036313332006936) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705591) (lf 123151745237044) (lf 69823216705591) (lf 69823216705591)) (node (lf 794653) (lf 9150611993433217990732) (lf 794653) (lf 794653)) (node (lf 3293463) (lf 1130517868833275972) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777241) (lf 774704901707366428) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747322053) (lf 1008906378532044854) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616135) (lf 137998641561608) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 127555697704968) (lf 3162439) (lf 3162439))) (node (node (lf 7046832137) (lf 900805695837372444) (lf 7046832137) (lf 7046832137)) (node (lf 1679437) (lf 1035937872303685690) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1103512760522489876) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 8781695095570539806740) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 702645106632753163) (lf 8560081966206000955414) (lf 155653)) (node (lf 58827831877675) (lf 8486421093999130017820) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 981896874993221690) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 1103473178237517846) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593097067841011718) (lf 1035947767908483083) (lf 7674728331454972461094) (lf 9961593097067841011718)) (node (lf 100067571941522) (lf 8265006130714777223212) (lf 100067571941522) (lf 100067571941522)) (node (lf 14295916693) (lf 1008911878103760960) (lf 14295916693) (lf 14295916693)) (node (lf 2105595) (lf 1103490771497566246) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462613) (lf 900803493190123544) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732696719070832541726) (lf 8456192052) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 69825498701915) (lf 1117004865827848268) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 1130514570432561222) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293649) (lf 8043555121041219354652) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377247941) (lf 7379562420672666271798) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 137999446966280) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342663) (lf 891820483057057800) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 1116978477548142603) (lf 1044936278955327514) (lf 1089541)) (node (lf 97318390292621) (lf 981870489130188828) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 1035947767908483130) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 1130493676758532122) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 8456585227) (lf 8781695110963702595632) (lf 1812127763)) (node (lf 105015777091751) (lf 9150503889449974857772) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568218308758) (lf 8265096218100487585864) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249018049) (lf 1130512369530224682) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407060603027) (lf 9150449835259330035736) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744817) (lf 1035937872303685684) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321377) (lf 1026937271729553492) (lf 15101321377) (lf 15101321377)) (node (lf 3424553) (lf 1103512766159634536) (lf 3424553) (lf 3424553))) (node (node (lf 3422904355) (lf 1035913683047710748) (lf 3422904355) (lf 3422904355)) (node (lf 15503777987) (lf 900819989488533558) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394278) (lf 134703730999304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 7231790286609372577804) (lf 3391835) (lf 3391835)))) (node (node (node (lf 882795696851353733) (lf 8456142859) (lf 6494001601647080685604) (lf 882795696851353733)) (node (lf 8707709976289488437388) (lf 94561892728876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 8456585274) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 1130496975696117792) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 774702702281457688) (lf 1044957171689521246) (lf 46732801187861)) (node (lf 136902151184567) (lf 8486511174787770613804) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711852185) (lf 9150611991234194735176) (lf 16711852185) (lf 16711852185)) (node (lf 3482023) (lf 1130514568956166192) (lf 3482023) (lf 3482023))) (node (node (lf 10477894764999764770828) (lf 8265096191712208519192) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4765294659) (lf 116555346772020) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 9150621008329054142554) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 101165807435784) (lf 3506485) (lf 3506485))) (node (node (lf 29140078338053) (lf 900805692213379100) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101532530700077006856) (lf 981884781439172662) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 860261) (lf 1130496974353940492) (lf 860261) (lf 860261)) (node (lf 3391851) (lf 8560081960708442816524) (lf 3391851) (lf 3391851)))) (node (node (node (lf 81000833945388945089052676) (lf 981890277923356679) (lf 8781505953182282924068) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 8412535047308448284716) (lf 4362477613) (lf 4362477613)) (node (lf 6107586579) (lf 918839885556187200) (lf 6107586579) (lf 6107586579)) (node (lf 16712130743) (lf 138001058660388) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238650343447) (lf 1008889885857579032) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559213) (lf 954863182198259764) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 8412697194487219961932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 1130511271360757822) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 1026904285038542872) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 126450951569460) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 9150621013826612281444) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 1044926379994693640) (lf 3350935) (lf 3350935))) (node (node (lf 15503646887) (lf 8486367050803601473564) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 954868679756480570) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093896) (lf 1130496974890811412) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408249) (lf 7674566191972782178324) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 900803493189845003) (lf 1071957876451164182) (lf 286731)) (node (lf 10994736881380117200906) (lf 8043735265026314502172) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167947789) (lf 112157300195386) (lf 5167947789) (lf 5167947789)) (node (lf 69826438291535) (lf 1130500273559961622) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957261) (lf 1035951066443415563) (lf 8560081977201117233194) (lf 5435957261)) (node (lf 1387137825643986964) (lf 864785694911365164) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1827027) (lf 1026926276613275712) (lf 1827027) (lf 1827027)) (node (lf 2105581) (lf 1103496269055787046) (lf 2105581) (lf 2105581))) (node (node (lf 12416393367) (lf 1008889885857628184) (lf 12416393367) (lf 12416393367)) (node (lf 35738356162593) (lf 981890277923356724) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424664121374) (lf 8412697198885266473044) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 1103509465343000646) (lf 3522845) (lf 3522845))) (node (node (lf 87046201075363972919820304) (lf 774704904928591900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167502018) (lf 8265006136212335362102) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407277777063) (lf 137999849668616) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 1044943972181000200) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 954857684640038919) (lf 8781442900588476366880) (lf 4630585349)) (node (lf 103915728511141) (lf 9150593952646429409308) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 1026943867054456890) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 138001058578458) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 6715317487938654404632) (lf 1044939579503476798) (lf 12013707411)) (node (lf 105015642841255) (lf 8412670155297269645356) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745049) (lf 954873080621727816) (lf 1745049) (lf 1745049)) (node (lf 3195139) (lf 1103509463463952426) (lf 3195139) (lf 3195139))) (node (node (lf 119857237680274) (lf 8265042148516679974936) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115557105825) (lf 954875276826345524) (lf 106115557105825) (lf 106115557105825)) (node (lf 17248821457) (lf 1117009263874359380) (lf 17248821457) (lf 17248821457)) (node (lf 3244331) (lf 765688905285599240) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 819740897981153308) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 8412634131997808754742) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 138003608223752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342687) (lf 8191020978444014092300) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 1008906378532012043) (lf 8781397866791225835556) (lf 581639)) (node (lf 1958065) (lf 954857684640104492) (lf 1958065) (lf 1958065)) (node (lf 53331750363153) (lf 8412616123096857378880) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040053) (lf 1130512368859136032) (lf 2040053) (lf 2040053))) (node (node (lf 117108257235091) (lf 8264916047727113371672) (lf 7674737351848366751806) (lf 117108257235091)) (node (lf 136352328261814) (lf 1026915280154820652) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711753881) (lf 1035937873914544200) (lf 16711753881) (lf 16711753881)) (node (lf 3178761) (lf 1103509463866605616) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 9150539907251877609496) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 1026940568519524404) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 1117012562812010586) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424567) (lf 1044923081459761160) (lf 3424567) (lf 3424567))) (node (node (lf 94569074278532) (lf 1008892084880883740) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399367) (lf 9150593966940080570422) (lf 14027399367) (lf 14027399367)) (node (lf 8121032777) (lf 1130512367516958732) (lf 8121032777) (lf 8121032777)) (node (lf 3285391) (lf 936849886958714892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112711552835717) (lf 1116998268757737483) (lf 828755801064947750) (lf 112711552835717)) (node (lf 401425) (lf 918828887084318764) (lf 401425) (lf 401425)) (node (lf 14295916739) (lf 8486457142587358347328) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 1103512761596231716) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 1116976278525083672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 100062672109620) (lf 1564735) (lf 1564735)) (node (lf 1126020317460381850) (lf 981896877409255500) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178773) (lf 1130517868430622782) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 9150620972045170425880) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 8456585268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497435301) (lf 1117018060370149476) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473729) (lf 936845484885409800) (lf 3473729) (lf 3473729))) (node (node (lf 7046750245) (lf 7527172387765978988572) (lf 7046750245) (lf 7046750245)) (node (lf 120410282221763) (lf 105560230330426) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098570) (lf 1103486372243030036) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506553) (lf 828759098391920660) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85765396856843) (lf 7674737329858134196246) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 954848890023739420) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 1008922871206674490) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944113) (lf 1130514567211335702) (lf 7449944113) (lf 7449944113))) (node (node (lf 3288604689) (lf 1035953265466703883) (lf 891813893100847152) (lf 3288604689)) (node (lf 34638307581975) (lf 9150485875051465343020) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023647) (lf 105561572851776) (lf 2023647) (lf 2023647)) (node (lf 1941693) (lf 1103509463195516966) (lf 1941693) (lf 1941693))) (node (node (lf 828750302635278484) (lf 1116976278525132824) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 175926222913568) (lf 105560230330420) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 981901275455766612) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 1130525565817438282) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454617) (lf 85765799706652) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172895966150788) (lf 864791192469504054) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 138000520839176) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342667) (lf 5682263784414951669772) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 94565113888779) (lf 1071957877122252832) (lf 4630683653)) (node (lf 130304007577741) (lf 1026906485403975708) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 123153758814266) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 1130514567479771162) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 7822122132363240767512) (lf 1044942878038360132) (lf 14161207443)) (node (lf 135802505322647) (lf 954857687458938924) (lf 135802505322647) (lf 135802505322647)) (node (lf 2040009) (lf 9150566955237920948296) (lf 2040009) (lf 2040009)) (node (lf 3260675) (lf 138001058758704) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236557) (lf 9150485864056349065240) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 1035940071326974004) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564843680) (lf 8486511200076538052698) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391789) (lf 101165002031112) (lf 3391789) (lf 3391789))) (node (node (lf 15235113123) (lf 7822239228152575868956) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 8265096208204882935862) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274597) (lf 138004682096648) (lf 7047274597) (lf 7047274597)) (node (lf 3391845) (lf 7674539165976971395084) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760533807327459983364) (lf 112155286781959) (lf 7305703376888051138596) (lf 79791760533807327459983364)) (node (lf 1564839) (lf 94565113954348) (lf 1564839) (lf 1564839)) (node (lf 123159329734856) (lf 900825487046672448) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523817079) (lf 1130531060557086752) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670533) (lf 9150359763266782461976) (lf 8560226106682844512324) (lf 117108525670533)) (node (lf 136352328261784) (lf 9150620983040286703660) (lf 136352328261784) (lf 136352328261784)) (node (lf 6376087579) (lf 8043735291414593568844) (lf 6376087579) (lf 6376087579)) (node (lf 3326217) (lf 134702926594110) (lf 3326217) (lf 3326217))) (node (node (lf 103914386137229) (lf 981868288764755992) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 1026943867054456884) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339044) (lf 1026943868799320160) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3440955) (lf 101166075904008) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284114751620) (lf 1116978477548388380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1026920779055136822) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835916005) (lf 1130534357749841932) (lf 136904835916005) (lf 136904835916005)) (node (lf 3441009) (lf 8559964871516177481748) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112161729912964) (lf 1008918473160097803) (lf 882806693175001126) (lf 112161729912964)) (node (lf 1466419) (lf 1026915279751823404) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 8265123235300205346880) (lf 1728659) (lf 1728659)) (node (lf 25233924200) (lf 1103478676869480486) (lf 25233924200) (lf 25233924200))) (node (node (lf 1253401) (lf 7379517368183718068248) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 109955995090996) (lf 35738356211743) (lf 35738356211743)) (node (lf 745501) (lf 9150593979034708475980) (lf 745501) (lf 745501)) (node (lf 3211543) (lf 1103490773510832196) (lf 3211543) (lf 3211543))) (node (node (lf 35736342749209) (lf 1116976278928293912) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747289283) (lf 918834384642457654) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 136347898544234) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 107764488110088) (lf 3195205) (lf 3195205))) (node (node (lf 3288637449) (lf 8412616103305648078876) (lf 3288637449) (lf 3288637449)) (node (lf 14631403723) (lf 981894675969933370) (lf 14631403723) (lf 14631403723)) (node (lf 15906676941) (lf 1130525562193559572) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 936849887495585812) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335443) (lf 900805692213133319) (lf 7010483408616565243930) (lf 1335443)) (node (lf 1351106279510458380) (lf 8412697168098940895260) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 1117009263874179130) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522337840) (lf 1103509462121775126) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1543675923) (lf 126452293746699) (lf 7674728336952530599984) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 8265060173910305767468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023575) (lf 8412634141893413404744) (lf 2023575) (lf 2023575)) (node (lf 1720444884563640382) (lf 1130500274902138922) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85231410240267290920763402) (lf 7822284261949826400280) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 954873077803057204) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510223393) (lf 9150593983432754987092) (lf 6510223393) (lf 6510223393)) (node (lf 3227943) (lf 1103512764549021776) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453062808) (lf 954848888547082268) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98531217785703672605851654) (lf 8265042165009354391606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 134703328296968) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342673) (lf 6272559594774731063308) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 109955995041799) (lf 7674737335355692335136) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 1116978477548781596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 126450951569466) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1130534358689366042) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 8486204919017992585240) (lf 936859785516154954) (lf 1220629)) (node (lf 9076626847213796245654) (lf 981879283881033772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950549) (lf 9150593976835685220424) (lf 16711950549) (lf 16711950549)) (node (lf 3326211) (lf 1130511270421233712) (lf 3326211) (lf 3326211))) (node (node (lf 1946378253) (lf 918817893981454360) (lf 1946378253) (lf 1946378253)) (node (lf 9445602264933595480224) (lf 981901273039798324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778806339) (lf 1026940568922259546) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 882787994900283400) (lf 3375413) (lf 3375413))) (node (node (lf 55528894275619) (lf 819740901202378780) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874249) (lf 954863185017077814) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 1130491476795719692) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 8560027917512914272268) (lf 3359079) (lf 3359079)))) (node (node (node (lf 614411) (lf 136347495383051) (lf 882806693040783396) (lf 614411)) (node (lf 1450033) (lf 7379517379178834346028) (lf 1450033) (lf 1450033)) (node (lf 15034097864) (lf 8412634137495366893632) (lf 15034097864) (lf 15034097864)) (node (lf 8523800631) (lf 1130496975964553252) (lf 8523800631) (lf 8523800631))) (node (node (lf 954846693886673028) (lf 900803493190074392) (lf 8191291228506517274698) (lf 954846693886673028)) (node (lf 1414164371814629418) (lf 1116987274044571692) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909905995) (lf 954875278302806092) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 138003608961118) (lf 3260685) (lf 3260685))) (node (node (lf 846764701413179532) (lf 8486511163792654336024) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8338874188302428700867) (lf 123153758814260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474425541) (lf 1117015860944126048) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211583) (lf 101166210138120) (lf 3211583) (lf 3211583))) (node (node (lf 6912663591) (lf 7822284264148849655836) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 100064014712886) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 1103472078591655956) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359091) (lf 828750302298767380) (lf 3359091) (lf 3359091)))) (node (node (node (lf 647185) (lf 981901273039798279) (lf 999900283486847014) (lf 647185)) (node (lf 3557187603) (lf 7379562415175108132908) (lf 3557187603) (lf 3557187603)) (node (lf 5704933445) (lf 8412724209487914467392) (lf 5704933445) (lf 5704933445)) (node (lf 17249018041) (lf 1103486373450989606) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143619751945) (lf 819738702179123224) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705567) (lf 125351036928052) (lf 69823216705567) (lf 69823216705567)) (node (lf 696397) (lf 1026932873683042380) (lf 696397) (lf 696397)) (node (lf 3326231) (lf 1130525565414785092) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293661) (lf 7084324429206577840156) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 1026920777309962294) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616103) (lf 134700240912392) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 130854232637448) (lf 3211591) (lf 3211591))) (node (node (lf 1333122667527847972) (lf 7822338307344378200092) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535388921925) (lf 109958276907066) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960551) (lf 1130534358286712852) (lf 7449960551) (lf 7449960551)) (node (lf 3441023) (lf 828750302432985110) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 83566776221703) (lf 855785094336987158) (lf 548869)) (node (lf 10994520700901422022666) (lf 918820093004709916) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5436448837) (lf 1008918473160097850) (lf 5436448837) (lf 5436448837)) (node (lf 69826438324327) (lf 1130494776001740822) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1140957193) (lf 119853881704455) (lf 7674737338654227218470) (lf 1140957193)) (node (lf 29140480991253) (lf 8412580083304722071596) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 8486529200181396406336) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 1130512369261789222) (lf 2056429) (lf 2056429))) (node (node (lf 10268893333) (lf 918817891968040984) (lf 10268893333) (lf 10268893333)) (node (lf 12953575607) (lf 900825483422728244) (lf 12953575607) (lf 12953575607)) (node (lf 69825498701855) (lf 112158642618444) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277083) (lf 1103496271203270726) (lf 3277083) (lf 3277083))) (node (node (lf 87045020344130017658339344) (lf 8264916049926136627228) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 7527136373262611120182) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643271) (lf 134701180551176) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457353) (lf 936856480001851400) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 85770362912779) (lf 828753601639006240) (lf 872488965)) (node (lf 95119232770189) (lf 8412724189696705167388) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 119853881704506) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811059) (lf 1130494776270176282) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 136347898544139) (lf 882809992917844030) (lf 5570256915)) (node (lf 105015777091735) (lf 918828890439909420) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843413) (lf 8412670170690432434248) (lf 1843413) (lf 1843413)) (node (lf 17248821441) (lf 1130514568553513002) (lf 17248821441) (lf 17248821441))) (node (node (lf 10470252690) (lf 864774699795087384) (lf 10470252690) (lf 10470252690)) (node (lf 141300197744801) (lf 109958276907060) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490641) (lf 1035944469642133588) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457321) (lf 1130534363923857512) (lf 3457321) (lf 3457321))) (node (node (lf 11208532131) (lf 85769020932124) (lf 11208532131) (lf 11208532131)) (node (lf 126457260597442) (lf 7822338321638029361206) (lf 126457260597442) (lf 126457260597442)) (node (lf 8781695141208057757862) (lf 138002265882632) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211615) (lf 7305577262904345001996) (lf 3211615) (lf 3211615)))) (node (node (node (lf 73735) (lf 864791188308672519) (lf 828753601907441700) (lf 73735)) (node (lf 1450155) (lf 864785690750517292) (lf 1450155) (lf 1450155)) (node (lf 5436448841) (lf 136347898544186) (lf 5436448841) (lf 5436448841)) (node (lf 1859763) (lf 1130500274231050272) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 7084324427007554584600) (lf 1071984267011932264) (lf 83417800140907063963435012)) (node (lf 136901614297241) (lf 1008900881645305900) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711950537) (lf 1026930674659786824) (lf 16711950537) (lf 16711950537)) (node (lf 3514795) (lf 1103496269726875696) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 8412670144302153367576) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 1117009263874179124) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1035947769519194202) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 882793492458504200) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 918820090991296540) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 981884782781349942) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738633) (lf 1103478675124649996) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441003) (lf 855785093665898508) (lf 3441003) (lf 3441003)))) (node (node (node (lf 81000834017446539126980612) (lf 1026926274868150279) (lf 7305793448880598712356) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 819749697295401004) (lf 3288702993) (lf 3288702993)) (node (lf 12470404363979179180050) (lf 8043735284817523802176) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2023655) (lf 1130507971080994852) (lf 2023655) (lf 2023655))) (node (node (lf 84022336846697872777953286) (lf 1026904284635496472) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559197) (lf 981884780365135924) (lf 12953559197) (lf 12953559197)) (node (lf 1126021967331868874) (lf 8486484170782192386124) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260687) (lf 1130512370872401982) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 9150611964845915668504) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1117019159478976564) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 1035953267077333092) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375425) (lf 1071947978161569800) (lf 3375425) (lf 3375425))) (node (node (lf 126456052375714) (lf 864776897476165660) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291179273090748661770) (lf 981890277923356730) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080077512) (lf 1130500273425743892) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424633) (lf 8560009907512451268628) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 83569997447179) (lf 7305793441184017317910) (lf 286739)) (node (lf 11544125602) (lf 8265096193911231774748) (lf 11544125602) (lf 11544125602)) (node (lf 114912724082885) (lf 1117004865827602490) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538450182222) (lf 138001058545686) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2214731785) (lf 123152416636939) (lf 936849888971980842) (lf 2214731785)) (node (lf 169328347742228) (lf 8265042159511796252716) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728711) (lf 9150620994035402981440) (lf 1728711) (lf 1728711)) (node (lf 2105533) (lf 1130517866820010022) (lf 2105533) (lf 2105533))) (node (node (lf 101715631349909) (lf 1026904284635545624) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028272) (lf 1008911876090232884) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357382577569822) (lf 8486484175180238897236) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178785) (lf 1103512763877933126) (lf 3178785) (lf 3178785))) (node (node (lf 106113677893785) (lf 9150359765465805717532) (lf 106113677893785) (lf 106113677893785)) (node (lf 7822338331541218279556) (lf 8412580088802280210486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805324288199) (lf 134701583253512) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244363) (lf 1044949469739221000) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 1026915279751708679) (lf 855785095008075808) (lf 1409392645)) (node (lf 97318390243469) (lf 1008892086894460956) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1035951066443415610) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 1130507970409906202) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 702645108646051864) (lf 891820490707484740) (lf 14161191059)) (node (lf 105015642841239) (lf 8486457131592242069548) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843401) (lf 8265123239698251857992) (lf 1843401) (lf 1843401)) (node (lf 3219847) (lf 1130531061228175402) (lf 3219847) (lf 3219847))) (node (node (lf 14631002258) (lf 8412616101106624823320) (lf 14631002258) (lf 14631002258)) (node (lf 106115288670369) (lf 981896874993221684) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101206689) (lf 116556689129556) (lf 15101206689) (lf 15101206689)) (node (lf 3260715) (lf 792710503452475400) (lf 3260715) (lf 3260715))) (node (node (lf 12013854883) (lf 7084369465202851627036) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 918834386655871030) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 134705744510984) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 8559955859918876213260) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1677860873) (lf 100062672109575) (lf 7674611236765148987428) (lf 1677860873)) (node (lf 1400999) (lf 981879282806980652) (lf 1400999) (lf 1400999)) (node (lf 5436416017) (lf 8486403099391829803072) (lf 5436416017) (lf 5436416017)) (node (lf 2007269) (lf 1130514567882424352) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670547) (lf 8412490000317058220056) (lf 8560226103384309628990) (lf 117108525670547)) (node (lf 1116998273120780440) (lf 9150611975841031946284) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1117015867118911640) (lf 1117002666804592712) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3211529) (lf 1130531061630828592) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 954846692342661144) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 119853881704500) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 8486529217773582450784) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 747687700647411720) (lf 3522871) (lf 3522871))) (node (node (lf 125355869642914) (lf 1026906483658801180) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035271) (lf 1008906380545622070) (lf 128107132035271) (lf 128107132035271)) (node (lf 991337) (lf 1130517865075179532) (lf 991337) (lf 991337)) (node (lf 3309935) (lf 1044936278015803404) (lf 3309935) (lf 3309935)))) (node (node (node (lf 112711552966797) (lf 954873077803057159) (lf 828759099599880230) (lf 112711552966797)) (node (lf 4362477585) (lf 954857684640153644) (lf 4362477585) (lf 4362477585)) (node (lf 14295916691) (lf 954868681233039424) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161192) (lf 1130534359360454692) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12282175639) (lf 83571339853848) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244535) (lf 1116992771199516724) (lf 35738356244535) (lf 35738356244535)) (node (lf 794715) (lf 8412724216084984234060) (lf 794715) (lf 794715)) (node (lf 3195157) (lf 1130525565012131902) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 1035911485635477528) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 136347898544180) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229124) (lf 1117019159479009382) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522881) (lf 1044931877552914440) (lf 3522881) (lf 3522881))) (node (node (lf 3288653833) (lf 7822320292945868685340) (lf 3288653833) (lf 3288653833)) (node (lf 119860459299010) (lf 1116998268757737530) (lf 119860459299010) (lf 119860459299010)) (node (lf 1630363545429098538) (lf 1130507970007253012) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539321) (lf 8560081965106489327636) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 85765799510023) (lf 8560226081394077073430) (lf 1204357)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1026937269984591930) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449747505) (lf 1103496267982045206) (lf 7449747505) (lf 7449747505))) (node (node (lf 5436088337) (lf 1117018059967332363) (lf 936849889374634032) (lf 5436088337)) (node (lf 65425170161703) (lf 900814491930394668) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826967) (lf 1116998269160849472) (lf 1826967) (lf 1826967)) (node (lf 1153058959936815292) (lf 1130531060959739942) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1269787) (lf 83571339903000) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 1116998268757737524) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510338129) (lf 8412724220483030745172) (lf 6510338129) (lf 6510338129)) (node (lf 3326241) (lf 1130534361910591562) (lf 3326241) (lf 3326241))) (node (node (lf 105563922071704) (lf 864776894657495068) (lf 105563922071704) (lf 105563922071704)) (node (lf 8412670172896167501956) (lf 7527172402059630149686) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526567) (lf 16443179016) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 5903624713299868942348) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 1116987273641295883) (lf 7305793446681575456800) (lf 4630814725)) (node (lf 103915460010125) (lf 1035913683316555804) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 125351439925306) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 1130517866014703642) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 8043483061248158040088) (lf 936857586492899398) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 8265123224305089069100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1646745) (lf 981894678385999944) (lf 1646745) (lf 1646745)) (node (lf 3285391) (lf 1103486374122078256) (lf 3285391) (lf 3285391))) (node (node (lf 2214830107) (lf 900803496814116888) (lf 2214830107) (lf 2214830107)) (node (lf 7121298999747529801888) (lf 112157300195380) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859683) (lf 1008926170412744794) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 1044916484389896200) (lf 3440941) (lf 3440941))) (node (node (lf 8338730055520019054755) (lf 8043600157037493141532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 8412670160794827784246) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032807) (lf 1103463281961631756) (lf 8121032807) (lf 8121032807)) (node (lf 3424613) (lf 7010483400919983849484) (lf 3424613) (lf 3424613)))) (node (node (node (lf 106507) (lf 125351036928007) (lf 7674638258362913259556) (lf 106507)) (node (lf 1958055) (lf 1116987273641361452) (lf 1958055) (lf 1958055)) (node (lf 123159329734856) (lf 7822338327135587500096) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147495) (lf 1130534359092019232) (lf 8121147495) (lf 8121147495))) (node (node (lf 702645114753925252) (lf 774702707247513624) (lf 8781695121958818873412) (lf 702645114753925252)) (node (lf 34638576115755) (lf 1035922480751755308) (lf 34638576115755) (lf 34638576115755)) (node (lf 6107586635) (lf 8265096220299510841420) (lf 6107586635) (lf 6107586635)) (node (lf 3178765) (lf 138001461477438) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228692) (lf 9150566928849641881624) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161600707) (lf 1035951066443415604) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 1035951066711900256) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473723) (lf 1044925280483049480) (lf 3473723) (lf 3473723))) (node (node (lf 125355869642884) (lf 85770363158556) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638012101) (lf 9150620988537844842550) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659657) (lf 1130485979774369812) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457393) (lf 7010456383720266088468) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112161730035853) (lf 1035940071326973963) (lf 891813892429758502) (lf 112161730035853)) (node (lf 3691421747) (lf 94565114003500) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 8412697187890150195264) (lf 14698569923) (lf 14698569923)) (node (lf 141303956300009) (lf 1130500274633703462) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 18143619768341) (lf 7822239225953552613400) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 116553870164020) (lf 69823350956087) (lf 69823350956087)) (node (lf 794709) (lf 1008918475173527628) (lf 794709) (lf 794709)) (node (lf 3227927) (lf 1130512371275055172) (lf 3227927) (lf 3227927))) (node (node (lf 53328528793625) (lf 774704901304713244) (lf 53328528793625) (lf 53328528793625)) (node (lf 125907840311491) (lf 954863182198292534) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041038983332) (lf 134699569741832) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227973) (lf 108863999754248) (lf 3227973) (lf 3227973))) (node (node (lf 7046832165) (lf 900805694495195164) (lf 7046832165) (lf 7046832165)) (node (lf 119860459299010) (lf 1008916274136809530) (lf 119860459299010) (lf 119860459299010)) (node (lf 15906676909) (lf 1103509461987557396) (lf 15906676909) (lf 15906676909)) (node (lf 3359103) (lf 1044936278552674324) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597587) (lf 1035913683047514123) (lf 7305631313796454940698) (lf 1597587)) (node (lf 1351104630041640972) (lf 8486484144393913319452) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 116556688949306) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317522141232) (lf 1130531059885998102) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1812111379) (lf 136347495776263) (lf 7674737344151785357360) (lf 1812111379)) (node (lf 105015777091763) (lf 8412634126500250615852) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005383) (lf 9150503904843137646664) (lf 14967005383) (lf 14967005383)) (node (lf 1720444884563509310) (lf 138001058709546) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85232590831888008332066826) (lf 8265006119719660945432) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389089) (lf 981894675969933364) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457250336) (lf 1008922873220038740) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 1130534362313244752) (lf 3260711) (lf 3260711))) (node (node (lf 2885984291) (lf 981870486713958428) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 8412616117599299239990) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143297191) (lf 138001863180296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277139) (lf 6493920523659648335884) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074183301) (lf 125351036878855) (lf 8560226086891635212320) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 85770363551772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 1117019159478976570) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 1130493677161185312) (lf 2056419) (lf 2056419))) (node (node (lf 29139004497941) (lf 702645111867277336) (lf 1044946176573243466) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 9150566939844758159404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239449) (lf 1008916276150272072) (lf 15101239449) (lf 15101239449)) (node (lf 3350935) (lf 1103490772168654896) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 9150503878454858579992) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933327044768) (lf 1008922871206674484) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806307) (lf 9150612001129799385178) (lf 6778806307) (lf 6778806307)) (node (lf 3391797) (lf 891795194289242120) (lf 3391797) (lf 3391797))) (node (node (lf 3557138469) (lf 9150404801462079504412) (lf 3557138469) (lf 3557138469)) (node (lf 12101532530700077023300) (lf 8265123229802647207990) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8121032807) (lf 1130493675819008012) (lf 8121032807) (lf 8121032807)) (node (lf 3424615) (lf 828753600296828940) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155085) (lf 8456192011) (lf 891813892295540772) (lf 1155085)) (node (lf 4362477613) (lf 7527091331768779194412) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 8486421113790339317824) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 1103478676735262756) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 918817891967991832) (lf 8560226109981379395658) (lf 954848892909928580)) (node (lf 1414164371814629402) (lf 864791188308672564) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909905947) (lf 9150539935839179931724) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 134705745166440) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 1008889886529028120) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 125351439925300) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 123153758896224) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244351) (lf 882796790993436680) (lf 3244351) (lf 3244351))) (node (node (lf 10847144912192639614982) (lf 8043645193033766928412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 1116992771602710582) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355080093924) (lf 1130493676355878932) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391859) (lf 7010483405318030360596) (lf 3391859) (lf 3391859)))) (node (node (node (lf 253963) (lf 1035944469373550603) (lf 1044936279760633894) (lf 253963)) (node (lf 3959873587) (lf 7527136367765052981292) (lf 3959873587) (lf 3959873587)) (node (lf 5704818709) (lf 8486511185782886891584) (lf 5704818709) (lf 5704818709)) (node (lf 16712016057) (lf 1130507971215212582) (lf 16712016057) (lf 16712016057))) (node (node (lf 1261021641035644936) (lf 9150404799263056248856) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823216672799) (lf 126450682773556) (lf 69823216672799) (lf 69823216672799)) (node (lf 696349) (lf 1035940071595622476) (lf 696349) (lf 696349)) (node (lf 3490073) (lf 1103509465208782916) (lf 3490073) (lf 3490073))) (node (node (lf 35736342700049) (lf 7379472334386467536924) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377215173) (lf 100062672142390) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273252903) (lf 137998775795720) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 882809985133166600) (lf 3227975) (lf 3227975))) (node (node (lf 1333122667527847944) (lf 8043699236229295472668) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 5436448843) (lf 1117002666804314170) (lf 5436448843) (lf 5436448843)) (node (lf 8523735147) (lf 1130488178931875862) (lf 8523735147) (lf 8523735147)) (node (lf 3473791) (lf 8560009908611962896406) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 548871) (lf 83566776221707) (lf 936849887629803542) (lf 548871)) (node (lf 10994736873683535806474) (lf 9150503880653881835548) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535388872717) (lf 1026932871938015290) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 1130496975025029142) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731789) (lf 1117012562409111563) (lf 8560226090190170095654) (lf 2214731789)) (node (lf 169328347856932) (lf 864785693569187884) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295802005) (lf 1026926275271098432) (lf 14295802005) (lf 14295802005)) (node (lf 2056381) (lf 1103492970520854566) (lf 2056381) (lf 2056381))) (node (node (lf 101715631349911) (lf 954846689523875864) (lf 101715631349911) (lf 101715631349911)) (node (lf 12886466742) (lf 918839882200645684) (lf 12886466742) (lf 12886466742)) (node (lf 69825364451407) (lf 1117004866230616140) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 1130517868967493702) (lf 3293467) (lf 3293467))) (node (node (lf 87046200935750735069642768) (lf 8412490002516081475612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311429) (lf 7822284278442500816950) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608643239) (lf 137999715434504) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490121) (lf 1044942872669356040) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409359877) (lf 819749693805658119) (lf 828759099197227040) (lf 1409359877)) (node (lf 103915460059277) (lf 8486511165991677591580) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062962225558880396) (lf 1117012562409111610) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 1130496975293464602) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 6346382606463792283672) (lf 891817192172601406) (lf 10134659219)) (node (lf 135802505339063) (lf 8043735273822407524396) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745097) (lf 954873079279550536) (lf 1745097) (lf 1745097)) (node (lf 141303889002688) (lf 1130517867088445482) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 119857237680274) (lf 7527172385566955733016) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115557171377) (lf 1117002666804314164) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025113761) (lf 9150621005030519259220) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522857) (lf 666609712007053320) (lf 3522857) (lf 3522857))) (node (node (lf 11476967587) (lf 1116978477548339228) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8043699250522946633782) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 134704133701640) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277151) (lf 7453151215494289850380) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 7674593222366639472676) (lf 188423)) (node (lf 1450151) (lf 900814488306352172) (lf 1450151) (lf 1450151)) (node (lf 6510223437) (lf 7527172407557188288576) (lf 6510223437) (lf 6510223437)) (node (lf 1728691) (lf 138001058627616) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 7379472332187444281368) (lf 7305793463174249873470) (lf 83418980732527781374738436)) (node (lf 136902151184537) (lf 9150593961442522431532) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101141145) (lf 1035937872572366920) (lf 15101141145) (lf 15101141145)) (node (lf 3547567) (lf 1130517867491098672) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397517) (lf 8486457120597125791768) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 116556688949300) (lf 5570601027) (lf 5570601027)) (node (lf 15504007363) (lf 1117012562409242714) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 891800691847462920) (lf 3359031) (lf 3359031))) (node (node (lf 125905692565667) (lf 954848888547131420) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 8412724203990356328502) (lf 13490512069) (lf 13490512069)) (node (lf 8121032805) (lf 1130500272888872972) (lf 8121032805) (lf 8121032805)) (node (lf 3457387) (lf 882806691430170636) (lf 3457387) (lf 3457387)))) (node (node (node (lf 95118293049477) (lf 1035933474257109003) (lf 8560226089090658467876) (lf 95118293049477)) (node (lf 4362477585) (lf 819749698637578284) (lf 4362477585) (lf 4362477585)) (node (lf 1745107) (lf 8265096213702441074752) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 1103496268921569316) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256524826167014998022) (lf 1035911484024455192) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12684992669) (lf 1008906378532012084) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331868826) (lf 981896876067078220) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293455) (lf 1130514569895690302) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 1026904286380720152) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 126452293746740) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 1117018059967381604) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408193) (lf 792726996127137800) (lf 3408193) (lf 3408193))) (node (node (lf 3288653861) (lf 9150449837458353291292) (lf 3288653861) (lf 3288653861)) (node (lf 99740291233317385855918090) (lf 1008911876090232890) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801067) (lf 134702523645972) (lf 61030076801067) (lf 61030076801067)) (node (lf 3449251) (lf 8560027921910960783380) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 1116976278524854279) (lf 7674728322658879438870) (lf 548883)) (node (lf 1417261) (lf 8412670146501176623132) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 112158642372666) (lf 130306155323595) (lf 130306155323595)) (node (lf 1958118) (lf 1130507970141470742) (lf 1958118) (lf 1958118))) (node (node (lf 3288473609) (lf 1117015860944044043) (lf 1044936280029069354) (lf 3288473609)) (node (lf 1499191) (lf 8412616112101741101100) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 1035933475868033088) (lf 1728663) (lf 1728663)) (node (lf 2007277) (lf 1103503965637296166) (lf 2007277) (lf 2007277))) (node (node (lf 12416393365) (lf 1035911484024504344) (lf 12416393365) (lf 12416393365)) (node (lf 175926223028256) (lf 1026926274868150324) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321435) (lf 981901274113589332) (lf 15101321435) (lf 15101321435)) (node (lf 3211553) (lf 1130534361642156102) (lf 3211553) (lf 3211553))) (node (node (lf 123705863938201) (lf 774704906270769180) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412634141899923931268) (lf 864791191127326774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 138000118136840) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260747) (lf 1071984262045827080) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483134469) (lf 1026915279751708683) (lf 891813892027105312) (lf 2483134469)) (node (lf 130304007577765) (lf 1026906484061798428) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 123152416636986) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1130511268944838682) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 7084252369413516525592) (lf 909834889216999492) (lf 10403111059)) (node (lf 100617327796375) (lf 954857686116761644) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040033) (lf 8412697192288196706376) (lf 2040033) (lf 2040033)) (node (lf 3227907) (lf 1130534359763107882) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 8486403077401597247512) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 1008918473160097844) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821409) (lf 1117009264277127252) (lf 17248821409) (lf 17248821409)) (node (lf 3309867) (lf 720657306387382280) (lf 3309867) (lf 3309867))) (node (node (lf 15235080355) (lf 7379517370382741323804) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 918834387998048310) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274597) (lf 138004279394312) (lf 7047274597) (lf 7047274597)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899086345) (lf 100062672109579) (lf 8560054952304818077732) (lf 4899086345)) (node (lf 1564843) (lf 1008900880973856812) (lf 1564843) (lf 1564843)) (node (lf 101553310987325458780586000) (lf 900825485704495168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 1130517866417356832) (lf 2007253) (lf 2007253))) (node (node (lf 117108525703317) (lf 8486276976612030644248) (lf 7674737355146901635140) (lf 117108525703317)) (node (lf 136351858475160) (lf 1026915281496997932) (lf 136351858475160) (lf 136351858475160)) (node (lf 1794139) (lf 109959619362888) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 1103512762401538096) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638229) (lf 8265123213309972791320) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161584323) (lf 1117012562409111604) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1026943867457142880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 765702099425329160) (lf 3359035) (lf 3359035))) (node (node (lf 1026915284114751620) (lf 1035913683047759900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012103) (lf 1026920777712959542) (lf 15638012103) (lf 15638012103)) (node (lf 860233) (lf 1130525561656688652) (lf 860233) (lf 860233)) (node (lf 3375473) (lf 6493929535256949604372) (lf 3375473) (lf 3375473)))) (node (node (node (lf 94568470126724) (lf 1035937872303685643) (lf 8560081975002093977638) (lf 94568470126724)) (node (lf 12953460909) (lf 981879282807029804) (lf 12953460909) (lf 12953460909)) (node (lf 1794259) (lf 9150539929242110165056) (lf 1794259) (lf 1794259)) (node (lf 206716307161192) (lf 1103475378334548006) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12282159251) (lf 819738698957897752) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244511) (lf 100064014286900) (lf 35738356244511) (lf 35738356244511)) (node (lf 745557) (lf 8486511192379956658252) (lf 745557) (lf 745557)) (node (lf 3227925) (lf 1130531062570352702) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 1116976278525526040) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 864791188308705334) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074085041039229092) (lf 126452293779558) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 1071953475719790600) (lf 3547567) (lf 3547567))) (node (node (lf 7046832167) (lf 8043681221830785957916) (lf 7046832167) (lf 7046832167)) (node (lf 119860459299010) (lf 918844280247222330) (lf 119860459299010) (lf 119860459299010)) (node (lf 1630363545428901930) (lf 1130514567077117972) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3187075) (lf 8781442893991406600212) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 85765799510027) (lf 8781695096670051434518) (lf 1335429)) (node (lf 26941055082509) (lf 954848891365916700) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 1035944469373550650) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047094321) (lf 1130517865746268182) (lf 7047094321) (lf 7047094321))) (node (node (lf 5436219409) (lf 126450951569419) (lf 1044936280431722544) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 7822338316140471222316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023623) (lf 7822338331533634011208) (lf 2023623) (lf 2023623)) (node (lf 69826438225983) (lf 1130534359494672422) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738724379) (lf 7379562404179991855128) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421873) (lf 105561572507700) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338081) (lf 8486511196778003169364) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 1130525566220091472) (lf 3162407) (lf 3162407))) (node (node (lf 123156108116120) (lf 900805692213329948) (lf 123156108116120) (lf 123156108116120)) (node (lf 1630279) (lf 7822320307239519846454) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 16845832200) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211601) (lf 6051198665889813790732) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 3892740107) (lf 7674728328156437577760) (lf 10000375941)) (node (lf 130303739076749) (lf 9150620974244193681436) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1117018059967332410) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1130525562596212762) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 8264843990133075312664) (lf 1044943977549987910) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 8412697176895033917484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2039961) (lf 8412724213885960978504) (lf 2039961) (lf 2039961)) (node (lf 3293443) (lf 1130507971886301232) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 8265060162915189489688) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545776) (lf 1117004865827602484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 9150593986731289870426) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 792716001010696200) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 8264961085922410414108) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 954863183674900534) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274569) (lf 1130484879725854732) (lf 7047274569) (lf 7047274569)) (node (lf 3457381) (lf 7674566187574735667212) (lf 3457381) (lf 3457381)))) (node (node (node (lf 221195) (lf 126450682773515) (lf 8560081973902582349860) (lf 221195)) (node (lf 1958079) (lf 94566456131628) (lf 1958079) (lf 1958079)) (node (lf 14027423944) (lf 8043699256020504772672) (lf 14027423944) (lf 14027423944)) (node (lf 8121147447) (lf 1103473179177041956) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822122132367603810436) (lf 83566776451096) (lf 8560226107782356140102) (lf 7822122132367603810436)) (node (lf 34638576050203) (lf 1116987273641803820) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107586587) (lf 8412670172889455689804) (lf 6107586587) (lf 6107586587)) (node (lf 3195149) (lf 134704134553680) (lf 3195149) (lf 3195149))) (node (node (lf 846764701413228684) (lf 981868290106933272) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235342531) (lf 123152416636980) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727093284) (lf 9150621011627589025888) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522875) (lf 1071946878649925640) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 1035927978309894198) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 1130488178797658132) (lf 136904835915977) (lf 136904835915977)) (node (lf 3482023) (lf 7674539170375017906196) (lf 3482023) (lf 3482023)))) (node (node (node (lf 918828892453707908) (lf 1117004865827602439) (lf 909828290939273254) (lf 918828892453707908)) (node (lf 3959857203) (lf 1116987273641410604) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 981890278997311552) (lf 14698569875) (lf 14698569875)) (node (lf 17249018089) (lf 134702523793446) (lf 17249018089) (lf 17249018089))) (node (node (lf 13745439023113) (lf 8264961083723387158552) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956063) (lf 119852807700532) (lf 69823350956063) (lf 69823350956063)) (node (lf 794701) (lf 1026932872340865100) (lf 794701) (lf 794701)) (node (lf 3277079) (lf 1103496271069052996) (lf 3277079) (lf 3277079))) (node (node (lf 35736342732825) (lf 6715389547731715719196) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182403) (lf 981884780365168694) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 137998104625160) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 114361557975048) (lf 3342661) (lf 3342661))) (node (node (lf 7046733833) (lf 9150485866255372320796) (lf 7046733833) (lf 7046733833)) (node (lf 14631395522) (lf 1026930672914726970) (lf 14631395522) (lf 14631395522)) (node (lf 15906480301) (lf 1130531059751780372) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 8560226080294565445652) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597603) (lf 85769020735495) (lf 7674566195271317061658) (lf 1597603)) (node (lf 1351106279510409228) (lf 981870487788011548) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 1008926169741606970) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317119488048) (lf 1130534358420930582) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 3422724115) (lf 136347495776267) (lf 8781541988576371720240) (lf 3422724115)) (node (lf 101717107957927) (lf 8486421102795223040044) (lf 101717107957927) (lf 101717107957927)) (node (lf 14161600663) (lf 918844283602698312) (lf 14161600663) (lf 14161600663)) (node (lf 1720444884026638398) (lf 1130507971483648042) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 85232590957989897477251082) (lf 8412580072309605793816) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744825) (lf 1008916274136809524) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321425) (lf 1026937270387376212) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 1103509466953613406) (lf 3309863) (lf 3309863))) (node (node (lf 3422855203) (lf 1008892084880834588) (lf 3422855203) (lf 3422855203)) (node (lf 12027736546106338197510) (lf 900819988146356278) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805189808295) (lf 134703462531080) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 828743704692031500) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 126450682724363) (lf 8781587015776552484896) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 1116978477951549468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 126452293746746) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 1103473178908606496) (lf 2056403) (lf 2056403))) (node (node (lf 46731190542357) (lf 9150287705672744402968) (lf 1044949475108126800) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 981879285223211052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711852233) (lf 8486529204579442917448) (lf 16711852233) (lf 16711852233)) (node (lf 3416479) (lf 1130512369932877872) (lf 3416479) (lf 3416479))) (node (node (lf 2214830101) (lf 918817895323631640) (lf 2214830101) (lf 2214830101)) (node (lf 9445602263833815416992) (lf 1026937269984591924) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181492323) (lf 1026940570264436826) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 936831191234035720) (lf 3424565) (lf 3424565))) (node (node (lf 6778363941) (lf 819740902544556060) (lf 6778363941) (lf 6778363941)) (node (lf 12101532526851584983048) (lf 8412697182392592056374) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8121032805) (lf 1103473177566429196) (lf 8121032805) (lf 8121032805)) (node (lf 3457383) (lf 8560054939110678544396) (lf 3457383) (lf 3457383)))) (node (node (node (lf 42334217805837) (lf 954868679756480519) (lf 936849888569327652) (lf 42334217805837)) (node (lf 3288702993) (lf 7822239236948668891180) (lf 3288702993) (lf 3288702993)) (node (lf 5704933395) (lf 918839884214009920) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 1130500274499485732) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848893111279748) (lf 954846689523826712) (lf 8781695128555888640080) (lf 954848893111279748)) (node (lf 1414164371814563866) (lf 900819985864507444) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909840411) (lf 954875279644983372) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 134706147819630) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 9150593950447406153752) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 1117018059967332404) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497681093) (lf 1117015861346893920) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277119) (lf 891803990382395400) (lf 3277119) (lf 3277119))) (node (node (lf 15503515811) (lf 8265006121918684200988) (lf 15503515811) (lf 15503515811)) (node (lf 58829979639883) (lf 900825483422728250) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108541542600) (lf 1103473178103300116) (lf 128108541542600) (lf 128108541542600)) (node (lf 3252619) (lf 7305631310497920057364) (lf 3252619) (lf 3252619)))) (node (node (node (lf 647179) (lf 1117009263874179083) (lf 1071957877524906022) (lf 647179)) (node (lf 12282388643) (lf 7822284272944942678060) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 1008911876761583680) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445854497302812360888) (lf 1103489671985922086) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1261025489527668744) (lf 819738703521300504) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11732417495893935570974) (lf 7114014772) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 630813) (lf 9150621000632472748108) (lf 630813) (lf 630813)) (node (lf 3162395) (lf 1103512763743715396) (lf 3162395) (lf 3162395))) (node (node (lf 53328528744465) (lf 7527046286976412385308) (lf 53328528744465) (lf 53328528744465)) (node (lf 117111478853765) (lf 1116992771199549494) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808136231) (lf 137999044263944) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 891817184522125320) (lf 3260743) (lf 3260743))) (node (node (lf 1333122667527831560) (lf 8265060165114212745244) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 44535388921869) (lf 109959619084346) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960527) (lf 1130491477466808342) (lf 7449960527) (lf 7449960527)) (node (lf 3539327) (lf 828753600967917590) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p39064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc74183828f049e012434091a307b60fdc902801d0e9246a404186e30d621c6c0f68d8f103e48ae0d0857f03b9468e8d181ed1b4946ee3ef871aa3470c74183828f049e480c024805b245646548d185e9237648b60f68d7d1afe47ee05191b2a3771a0404791a71afe444412f8abaa347381c8dd91fb234548ae02d8049244a020c37086e30d5a1ac439486f52456381c8dd91a3028a48a2915c05b034217a40f68207042635da914ce071bc6363c913c0f701c9489604780891aed488e04791fb0bd23692910c1e703da361a90fc2170426396a901c2a522da0c1c184824f240207548d49203243b07b46c7521b8e221b3e3ef86cea407480c0ea921783da35fa901c1d50d0e1a0408580f1003a029c1fb815522d21aa43869219240607b46bc5203a42e480a90cc1ed1b05485e340813101f636942f484952216287a901c1ed1b0604c40c2516980921b7c0418437087607b440fc6811b4a44746d0418ba2be094c90892172432480c0ea82a522da38941838e410612093c0ae8e71031603c407981031b163784022813122d1062e0ea8e251c82057490886870d02007405383f71bc2055474481310bd2207c50f808309be1b7c74886a90a221c34289818aa407094c90c921722be1a04702920302be05b47208e91220a1854746521980b2093c7385217811e362a901c2531c0a480c023915f2422020c37186b10dea485c720831d060e0a3c8d95217a42e03e46c55217a406485602380e6a42703e40c252118d0210dc21d920f9d12447474251b3808e46ca901c0990146480a906c0970105482e143913305b948263fb874ea40f14b40cc5205811e02248d391cf1aed480e3a48e249b971a0488e83f31b96104478352018126023c6c151ff850e47f68a8866ea347016c8d191b2a3f7093c0478d8ea38b057c0b28e209db71a0471591c51db536f61088dbca38b47148c251f98e7a0a1a8fbce890afe3c0a8fac7f10dad47ce3408e251c6615fc88e8e30a3e343b43d851ef9e0e128478b5111a222360a8b9c5530c5245cc3d851ed8bf635228f5c03900dd47a63f88728a3cf064419f51e5a3ba2b428f1c08300c6478636f87ef0da928e62fe8a38a3bf30fc2fe8c3aa3bb17f456a51db886e10ec78146bd8f06020c35e86e8a3b31ac48ebc6e301054756041839b0dc6474e3ef877ca3a301240258e84a39b15fc8e651cf8d0245c28e6c349073d472e02c91c9849e3a6a8e3d1951c8947160c88510a38705740af8e2903aa382a8e0c681086e10ec8dfcec3223a3afa8ded11d1e1146ee04c80a30e92389a8dbd1b7010546d68da8082a3731f7c37a51b78dea1f7c37151b58dca445407251b381061b8c35886f501d546c630a8da8a35f185470b51ad8c2a38d28d5d1ab1c6e05b46fe51ab82ca05a470c51a980ae016471351a7812e023c6d451a59c52059470551a39c4e059470351a1829a45928cfc7ef0de146060239180a33b1f2c382519b9d6607cc6cb519986360a8c183519784a60aea8cac1472309464e0f68ed08e2f1fbc38b5191849246328c7c7f10e0146363438685049e08fa887c3f90d02447420a84111e1e3c0478e804b085a0d0c1d491891e421444289910ea3171fbc3bc5189885a012c0b480830dc61ac43be83988f1f1c0435ac7f10dc1001e08e87010e0a1ab435a86e10f1e020c00383e2a30f1c340c35169830a020c8b4870ca30b1a0409451838d0e1a0c1838249067d4606051917f810645f6371917b8d621bd4073517983da3a5a8bbc0a701e145d637b87cb0e391bb63f886eca2e71fdc3ed517188220fca35cc6b90e3d45be3fc87c38fe61f0a0eac68122d507360e6801703a945b6152831d060d45ae057812ca2d31fbc36f5167825e04c40998dfb1ba6459601b806ea2c71a0421c843522c33c3c88e8f14a2bf094c1248e971da207b46d947d58ffa186c361c6c30fa945762808532a2b743bc33650f38032007c0e5474d887e10823a4c68102591b2632990f28d8f1b1c3a646bf85ba1d3c3a886c90d7e1cec3f08749050e19bc0f58296a26744cc3a75159835a06bc32446c58d8a1faa8abd13d229b45343fa515581da0aea8a9c6530d3944be897874ea2a31f8c8a7c7f30e791b063f286c10ed20c328a6c6c922971f84338514981760a228a3c6530ce145168898020a2871b243b25141834e00e40e7513f89ea2aaa89ec65b0d3944ee0c0830ea2731b243b2830ea26f1fdc3a351358e7e0c3c3608768a2671fdc39d513184ea0a2237ec6c50df944be3fb87e0a25b1b043a58298a257449c32451298fce1cfa893c01b003a152a892c6990c321fd43fb87cea247005400e838c893b128424e80b8a24302ac06a511f86a60fba88ec35307ed446e08080a701a91d663f78758a2330b8c34a51178efe44563e586f68b1b0e942c2c5850b1a1922889c1a903561922888c4cf220a442a887c399089e1de4886c7ef0f2914c629886948a4b149434a510b9b4a137c6d55109832a065c883c6a50d29440e1a69102a20b149c2885103881a0fba880c2e70d2943fe1728694a1fb19bc2a990fb8fc61ece3f987b2a1f318fc31890f78bee1a52270c50709c210dc34c50f5815a02dc0aa50f38cde43c634d90ef8fc243b63fb87f4a1d7174433950e98cae19c2873c46b08da0082872c2630c3d438e13e82ed05b54386222844919e5) (ReplayFast.packedGroup 6 0x140c2888df283b32bfc48880f701823064254927881c70764071925f1c5a3b548b68ded0eca244416480f51db60cb472447658d023b546128c430eca30bc28185111dd91d9626484c7059631045fd85d10ec93b6e57f86870d061a1475b833b24e646547328243037a29d2071c2530492038c8c18e791d66079c73140e383b22df457f83071db6472c124825704a618f431a818b03b630ec2d185ad0eca038c48847658d02309462182c70eca31028e5c6871c56375c18e815513a202f406189110956306276dd16d1c5645b47238e2904a6485c7124e4786360c1a3b2c6bf0fc21fdc3fa91530a0612c461741d983b21d940db860b15d51d968e5876503b2391c1278b8f06361a1c342823b15d6299413b81bd2415391e0ec8aeb0eca07645c7827705ba1d3c3fb873b0fc248645ec84b711f63834929926b1db6391a90ccbdb0c5a18f434286530cde0a1c2d685c7036e15bc5e751cb9daa076457581d917b618b431e868504ee0b743a787f70e761f8414381b703822f3c2b785ad0d7e19f45ec46bf8ca619ba0ecc76504fa1afc0db81d924162c4a0ecc6bf03b23b548c1d1831c5609243a49195003600548c681ca83b31afc92a9277063a0c6c127825304ae062c0ec927b03aa1d2400d80150396083c8e591e5a43239128e5c18b0092457c35a920103da363c6be815f23c91ad68e591c31d3647046c98207011a1ad293dd2171c5149de35f8e2d24e63adc196926f8d0204b4094868700360054054926f039549ce34386810d061a1412d833b025a465400d8015039608fc6cc81ed049a39f2937c22d02b5062e0c58e748d7f495432d827d0d7e49cc16e874f0ea61d5c3fb87e70ede1cec3a587ff050e0a5c0e081e903b649dc34e926f24f30b3c6cb5277a27a18b431e868524f249dc3408d410a0612bc6aa52798d0234ec28184af1a9d49de2e9856ea4eb17e42d15273a4aa1afc5b49265227a49cc3fc52658d022d3428184af16ad1afe32d86bf24ca19bc3f192738fe61d449115271879a115a932c62d0c7a1a142d685c70ade2d7235fc27d0d7d495613e92651ae6195c35f8b6a81c707543438681063a0c6c094815b04ae017492a80e3243e01fc6c952559bfe495407d8d7ca4cb09f416e874f0fee1cec9328ed504a609245b58e791d66079c14352658c5a18f43428b6b050e06dc0e08d690cfa15ba3b2d26504fa1d92937cd730d02351c28184b11ab549b6340897112a6140c257895ca4d71a045e18bdb0a0612bc5e45269840e0394933d1b90e55499657582770ecb0b743a787f70eca498e134830ca27344e43a752618fce1f92373c6e70105497e71681d51c1d497624a8e36a4b712a416952598512495e3a2876f0fda19c292ad25503aa0a9407880a71bad49566fe916d1ba9383670681d51c551e7e3f9879ea4a703d4715916d1bd1494613b8288a47f09dc16e523b861248fc91d8c42a49f38ec714868118861a5c71b924da20a46b2925ca7515b20bc45435249a47e2faa920d24114e9491e71d86971c6d49167128e2d0c8218d46fe82bf052648fc5be5243863638aa920cad905f2299291fd23f05da0be4649523f97b60bc45c7523d85ba450e18691430e9d48ee17a8b7ca47303e46bf523784ee0a1a91acee7086e3bc2919c20d2463006c3a4522f84020cb48ca8dbd1b8e085472f412b8d0202a40a5812aa44709f417c82dca43f03e407b8dd9232a36da90ec7f70fea454a907c27705ba1d3c3fb87e10cdd481671385e91c6501f6129807d1cf207b46cb510ba21635fa03ec07d04ae062a901c439086a483a8e2c1f31cb145b60548748a2d345a48b68db7026236e28b6c13d0266375a8b4cdd91c4204dc6dd5111858e0b14183407d84ae01f2356c2a501e1182e13b920a80fb182c03e8049049e1a043568abb14ea07b40f792210232363c6d78d7f03421d24103801b002a007404c80a90e56073c1fb8d790fbe15a46d286af1b3a0d1401980128d5b182c356911122d21d2400d8015039648828b4d1c51bfa05746ff51118c161ab40ea921702ba4862356c60b22be093c8b6921d0bd207b43408d7d1b4a05941fb8d7f003a1d22305c25b22be0124127920300fe03cc8b4921f03da1ab40868d7d1b1e35e402c81a10136039437b87cb0e5a182c103920524451ab60f6915f03ae093c9008d8f0d5a4442916c0e50146026c6eb460b80921b9438e80830c16077290fc25b00fe45a48af828f060e0c7412781ed03b248046c791e5809201642fe86032347081c35ac0830d6a1ca28b4ca7903ce07bc8b48a67060e09f41638adb14ae195c8ff516985822a2e1348a8a9b7b487c6de8dc28d63147c288407fa2be062c0f6807f0d5b10dc21d881e80ff457c0c5807f03da024c0248253049e363c02c80830dc21ab439486b122d14446024915f00b2020c37086ad0e520684888516984c2068402c91118d0218f431a82070bd2369440f911d0afe16ac8f246b183420164107918d040e17a46d291cf23611aa63408ea5223a3a8a03fc18b22be48649018681063a093c1838195051e04bc03f86b1231a01b48ca83f30d5245a404791a71b1e35fc88885e904ce31da8b4d1a924591aa68d48e331c263694051808f236501fe340807b00fe10c421b843d0876207c8b486a90daa468c78891051e25468e34083f31b960fe401280628d63)) (q (ReplayFast.packedGroup 6 0x38928b4c68122d225bc6a38051199a129c2778d2aa2d31a0435f87e30fe61cf492888e9169a01442778b25094e2d0a6f6c2c71bae043c71547479afe37b49218ded058e038c32086350e8e37f415c82c105860cb471080f912e224444b788e9229709dc70ec2890e8a1dbc3f691468e8f38b46f682c71bae038c3208635014e460c123824b056e389471d832d03d238847118161007a036c24a84a50e8e38da6f6c0e3049237b40798e1d2296190431a82b71c4a07c471c867d05a5452e07182a91c5538761248247248937b61638dd701c6190431a8e2d101a043c08282b8858f0b1c71581111bd937ce151824903b137b66f68e290d0e02ec0aa8e2b01c60b1c1608df322d22f6471182471c4a07a46bf4df3934a279451e89d104ee0bc491e4ded8d0e02ec0aa8e2101c60b1c71582c11bda26944f289d10616182c71681e7054638926f6c13f1c412f6611691ea978706340aa42c79c560b1c6bf48a1a4c21da2163c8a1058e038c57f8b6b162623a417880f71c5a0a946fe48a19c5635fc45082c701c60b4c47d80f71bfa0aa433e8e2503e238e247dc97112222484451c2f10c15228616380e31c5635fc0f981e91c5238948cc82a91c5a37f407b880d92e224441788920858f35fc0718e2b058602ec163897112222034474896f11421fcc3f19146914309dc02280e3051e1cf43a8828705ba0b840dc81bd03d20bec1038e250e560aa43ef8dfd0dea48b2163c0f701f637f471082a9065a076671281ed1c51073e0e780bd0182284a0e7c949018622f20c4c3ad1c5d038e34380e303b2228c0e781710312375c0aa82c705f228f447d88a1017a2daa47dc687039e05c4451818902aa076407182c705f228f46eb8b6b018612ac69642c78d0e073c0b888a30312375c071923b24921a0c1758339058e042c6fe88fb1afd0b1e07181cf0312228c6eb81d9114203ec6bf41898d061a1c071923b24920bac0e7817106760ce445181d90d0238748bd812902b6017412381891bc20b1c450921f1af10b1e5ed82c715d649bc5ec8277051237743a281eb0ede1fb435f418997861d2404c8681025204bc07181d91146073c8bd8e1d109a48ec0b080f501ca1bc43f7870d0312144c2884bc381c6076445181cf22f638740b88bc31be623ec8a54bc38d022f0c5ed81712476492417586970a062f246f684b11bf603d4450517b9c3a05c48bd86830d0e48ec92482eb02e249bc19d517b83aa1a0c343923b24920bac19d8e0115d606f41378a649c3b075470e86830d0e48ec92482eb02e20cec1238e0524de38040f48d7c9c3b0be4341868724764924175817106760a4c12381710d0e1a04094815b1a922dac9378e59037a2b6403684f11a0938360c2917b0e2137a63a087658fae1c920e7c0e32476492417586870d061d940e7833b1c4207546ff8293048e39020e7c8a301c648ec92486870d0a073c6eb81d5232a37546db82931bd23784196824d1bca485c6f141cf83b2038c17c923b24921a0490581d50e924654094801b002a063445081cf065a365c07b8e0c839f1a1c34292191afa382c0f681f303f201447028e011c3a333c12681e50baa08fc0e752198d0e1a1407b82931aee364c6c5824d1b1e485e11f82132481482e0ec80e305f238ac0889217241634b290bc0e303b20be47158111114203045b5520b89520b3a8e5c6350c7e0424251476581c648ec924868117b62f0c8e58765031a064c0948bc90a06144471b47658d022f0c5ed88a301c648ec924920b1bae04a40c887651791482e07181d91142482c5ed923b249203dc706832d242e37f471481ed03f203c47128e39003612540f2858b248d485e3408bc317b6075409481911792140c2888e18a417038c5ed8681178648ec9248d7f025206445e485030a2236aa8e5c8a31c4237640ea8dff1b0623ee04d868701c648ec924868305d60ce40ec8bdb05f6213c42680f711f6039416386f715d62f643e582770ca619c439687e30fe61cf43a8828705c206e40de8206914745b4451514b9b5648ec92482eb17b61a5c6f68db29147038c91d924905d61a1c34188a322960cdc086833aa297038c175923b2492228c6bf91831bfa02ec71582c703b2472c5ed8aeb17b209dc14487450ede1fb435f81f12295472e07182932297091c71248a383b2038c91d924922ee37f44508d7f01f238ac710832d1c5207e471c867d059d228647d82f912e11d1e71086870d2e10f445188a112e2357428c817902fe38d451e80830932055c3718e31239e1f7c719877d1afe0d24028839883b3038c91d924905d607643a38dfd2296029c07891838d0e1a0c08181010671452e0ec87471bfa49743a38dd70d02309462180e32476492417586970a0638ec6178ded032624442528191183202fc4e84ded8d0e1a0c125833a8e8f45b40ec8747095212ac1678e0c8e8f07540ec8dd516fa310c32d80e32476492460c87470522383457f80c112220b1c62086710fc635f43f981e923f11d1e60c81d503b2375457f81d916fa310c32d80e32476492413a80c1053638344888747058e1fdc8a58c4083b31a0461281d909561e862778c188d8b1b143d041d996fa24440718293247649240ec8e2b1c4a37b41968edb84aa493a6f6d2391c4107668b681d9122237b46ec80f91af137b63408c25188604a40c88c2f0ecb) (q (ReplayFast.packedGroup 6 0x141c2318747101a0b0410486b50e56074431686850c7a15b432981d70e4a174433887e30fca1fcc3f3873d0ed21abc186868105e230945fd837d0f411c9635f81fb0eca1fa235ac1f903da3a5435f8e5305461f8c77787f306161cf435742098b5a04a616383bd01c6118416285070e8e2034231820f03aa011434386810c8218d4094874924de02a40ad822504120afc17586c904ae062c0f691e51d36068435a4209858a0ef407182c7050a118428386870d0204a43a480a902b6089404c8747101a0b0423186bf0fc61fcc39e86af0fd21f5c39280f3041e0754147804503ae0a8c0fd808f0e9e37fc7218e4900b205ac17880e524ce08223a7c6bf0fc21fdc3fa830b24be3a7c364915302be039402c843d236d1abe5f592371625141e0ea86870c8218d434291952322141a1dec2c5058e0ef48ca86ae877b0a1416381d51c020b1423080e3051e011434386410c6a1a143a384631c7a03cc329808d02be0ef415f81d7049a090411d812b04b63774013809b0ce203943f486f10fae1fbc39286cb03f6174402943bd8d0e1a14127824904750b162308285058e038c3a782c50ea21d1c40682c1077a48cc72d81d50c8218d415f8e652496091c72f81f904ba1afc5f58b130fc60b54419c7f323f11e8e3a480a902b51d4616381d5050a1d3c700923301c61a043208635025246540a28ddd01ee398c3a8818d077a0afc732924b1b7a091c72f43bd84920a8c72f81ed1cb10b163a782851cc60b1c0ea82850e9e38042318681025205146ee80f708c2038c3a882c5031a324462083bd16d11d4616392331cb623a4468922f11f51d3e163872b2462072a39fc25d06251cae3408015025911865b582c70e7e4654621828503aa038c2308ad90d0e190431a86850c160bac283c2bf049a091c11f44618e92005400d919503aa190431a820f2466072c6de8e5f049237b2142c2c7036e0a1439f91950d5e2dac0de8ad8850b141c0fb81f3058e038c35f87e50fce1da42308747050a20341608aff16261386178830c88c307dc28386bf0fca1f9c3b481f3036e0b1c0ea80e302e213848ca86af246611840de8313162648bc1968e9a88c30b1c0db91950d5e1a0407181d509c207dc28386bf0fc21fdc3fa87e30fe61e8c3a88653005201145298abb106629d40dc8277077a0b741708a8705f6081c1608461009a2342283c1f3036e0b1c0ea80e308c605c48ca84e10a0e06f43578ad914ea2b5c1de82c3150d1abe34386850d3b090c12282408a0f038c5b58b6915fe49941618b1306260bc43b3876d0fe61dbc3a887ff05ba188c34e44e18c8218d415c82492335118e16380e30e8e118c40682c516d1118e39f80e30e8e0b1c40682c50582324462083bd85e237ca142c1bd03ee07cc0db80e30e8e0b1c40682c10e7e075434386410c6a1a1435f83bd0fca09dc14287e717d629d43b4830d05d60afc1268e2b048204ac6f143bd83ee038c1638747101a1cfc35f87e50fce1da43f087f70fea1fa43eb87850fc61fcc3a8873d0ca607040de81b903e606dc16080f3008a0754147862d0d02190431e86350d0a0a2405d874f011a21a418682eb02c20bc492582bf184a216461a856f0ae60d741ea8bfb1c560ef404186e30fbe1bd41268e07013648a21dec5070d3210c421d83bc88c31cac39487df0fe21abc370808309c2118423180129c571a14343917a90d31a044348c7717d60b8416e820702c21ca43f8870f09e606123a7c2c703aa038c1478dff0626026c4348beb05c245a4934473f81c61d1c163880d058a0b046218c9316d635cc13b874f0e7e0a1c0f981f71bb30c4c3b686730ede1fb239fc74f01c60b1c3a3880d0582324c1628d730e8a1cfc3b787e70fda1da418981f90ce51d3e07182c70e8e203462182c119262dac1628d731be6075432086351bb20afc0eb82770d023524316863d0d0a0c2c3a782870e821f5c39281fb0b5a17442e38ccf1ad215b41be84ef1a591d3e07182c70e8e203462182c119262dac1628d731be6075432086351bb20afc13b86870d0a06dc0fb81bd249638ac3fb874f05c245ee1009143848e08ea715c7e10ce537ce13b860b05ba07cc8a14dd985d60a8c30581f303d2092473a480d83aa45b4089474781c61d1c40682c306120114163828f0d0204a43a4812f013202a418089711222254c474896f04ee37cc6fe8dd922d238ac072516982da05ac8a982dd1db71fe471cc7f30ea138ae01386f10fde1bac27780c69bfb0114046815f030a03948dc87109be71d1c40682c7060223a448881d50d0e1a0c6f98e0b067607cc175860a9be70b1c0ea80e30c8218d418d8ded848e0afa6eac7cb0e5920363a386870d060cfc3208635058e0754071824905711d768cb82b88e8f0b1c180880d12421d1c18681f311f623a23a3c91112e21d9c3b4876d0fe61f9c3b787510fca1ffc16e86230d3a49b4338896e86030754340874701f603e41808dd48e8f07543408dff01ee3764180c0a902590b1e07186870d061d1c7148ded058e38846bf81ed1c56389415182a91c5a0cec6fe80f910190b1e6bf80e30e8e38a47158df31c5a07b471282a91bfa05ac1638dd703e6388c01e81f91c7201146f6828f0cfa0b4c1848edb22d20c044b8875d00a21f7c66786f5094e03ac04c80da9db7038c3a38e291c5637cc71681ed1db6) (ReplayFast.packedGroup 6 0x44746fe816700ae011404186df0dc61fbc3ef86d50f2a1df47408ef500563be494282471d7e48ec6e5821300c948ee1db844e9df34784340918907ee0d3488e85110682015c0b3804501061b8c3ef877d1d02384692184951c213a060228e8107320eb428f8ef8a3c346248f0923b251a46246fe91e124760b5c21b842b07be4a0412a928aa5030bac32086352526092c8cd92811d2e128414982bf16f94a4e248929185d61a1c34086831e0e3afc8828e4b06764a3e1858beaa4771a042888433085a48ea8f0d18923c21364946c4911e054a2e2488f0ea5134a243074e17a3de385a944c1ed230707c48c152819e1e128470f524382ce015c92151e19bfa015c0b3804501061b8c3ef877d0dc21fc416b91890d021364288925f23c20e6292fc3b12477147c78851e18e02015c00791e0a327147c78e4e81808a48ea6fec1672312015c3408dfd223a3a0493b824d04a2091492f843b232549de34083f7069a14441f983db05d6045434386830d523a8421d842d075a3abc75391cf220a11446e181570496390c19d81331d360c2c4eb4e818d020fdc1a68341223a011493b824d04a2091404186e30fbe1df48c9925f008a0e641cf83ad0afe3a0293bc68107ee0d041ed80450d521af493b4dfda31249e46fe8491233537f60b3918900ae011404186e30fbe1df46fe824d1d4a4a04943c4911d454a06126834924ef0114340851107320ec493b523b87620e626fecdfd00ae059c8c4923b048a4a0494284d91e0612849218e12a50b1244742528182ce495402b804501061b8c3ef877d0d020d24939851107320ec493fc51f1d1949ce1a4804501061b8c3ef877d24e548ee02b8167008a020c37187df0efa3a94738923b1d46128493f523b808a47326fed18924f20bac34086410c6a3abc78a824d1d2e4a048cd842b07be128478e82bf1c3e441491d80a3052639545be81171bf94a06757824d1d2e059c02b804501061b8c3ef877d25023c3c25092431c3d4a06340834925020ec4941c6b11e394a0602283989c033abc1268e9703d2380293cc25524f2124492382511d45491e2199246a4f3092c0b38057008a020c37187df0efa49e492f816700ae12841288e7124ff490c70352798d021444022924706920e641d8825124ef147c753524381460a4c8d95189a312134c93c92811df63bb493b824924fd3bee921805702ce3bea921c0850122490a77dcf210d024474784843b008a020c36f87ef0daa3bec76486151e2e473c90f8dce9df71a0488e8efb1e423c2421d804501061b8c3ef877d048e3c84784843b008a3a442bf839ca503134c754824d1d22091493fc1ed1d913bee340911d1e120eb41d88efb22063c5a93ec5ab24f715fc61d527989a61364789527784a63a42939c57f073d487e109921f24d9062e0c58e78a4df17f430091df022e28d2778d15f1de1464e8c98e96a4db0094032524f811e493a8c4d18904960954764926783da3a428ecc42b008a0d241d8839aa313462412a824b09be05a402b868124ce44741f991cf081a0fdc1a08dc70c1e15dc92f8045087247649364dc7811e02146e3526d808a1df41cd83ad1d0207b475d526b9d3649a60f68e70a4cf09541259254a313095412584df0d02495488e83f706824624932ce8d03da3b1a8c4d18924bf3a1492ec1ed1d7d4956761925383da3a22927c2491d85492e0078398a493084403e518980ae02441d89188a48f094475252458a5a116a921cdcf239e3c5a920cdd3239e3c7291ece1f1de2028c16b8120a4733c3c725919b086204cc6e5522f9c1e384c1f091fa9be71a5c6f951679caa3bc48b382d7041e048400682048dd31ba4041522d8d5210dc75751618d024582914c6a909be3aa2286c6970a19487e1fc83f2a43303dc0735217808a03e4073520b8252480e9028e3aa3f717a41f451f9872e18d431f84a2a3cb04cc4e143e185ae003c008812107c2082a0c4c341069a06241cc51e189e6046a8edd1fb1c0d46f688e8f129bfb03e46fe519ba3b63c3c2198f14a3331b7c04151839d9a162475f517b85ae307a8b4c681086a10e47739163a23a3b92711d1bd1e250ef61de81e91c4544362f48c2490d31a0421b843b10d1203640680829cc73a741de8e628fbb1fcc3ee86289cbf1c7c3d486f901d523ee34088fb05da0bd46144e538d022e2463c82f917c938f616b82fe9c1b04bc7064e2b89223b92700ceaf077a39b26f9c5e91e2504ae01280271b8204ac6f04ded808a00ac1dc80529bbb1a049014dbd887a458a47dc681178a0bc45bb48699c9a4474725480d8dca1fd63e5875e8fcb390c1de8e3c8de33adc1498e0a8c0f057c8c28681025a026409781a100b2039437886f70fde1f2c38686e50e3a061c04181dd0a261a0430385110496458c790478fa3721c0a397c7a90e5d1e0e3c18e3a877b069c1de478385ae3aba383c16700ae1c1a3bac7df0ee91d460e8874f834e08fa3a3c2451ce11cf605386ac8e571d8c3c1470785fe046c3b087a90e0d1ad68f080828d5f00e411281a7039518b637080828a0f0b5c041878f0235118e041844f221a1b7a230ce9b05ae3ada1dec22104190b1636786d8850b0b5c102420980b20812094c0e3058e0a1423082c5077a141c3a38463101a0b0410486b50c5a49bc09481f11ce918b6071828508c20b1c16283bd2462)))) (q (q (ReplayFast.packedGroup 6 0x91474f85e923f60f9c00784ff023937ce7788ea11cf9110e7328ef080bf000c1f6805f0886092c6f984911c031a04288851f1e0d37ce34085110876464a221c681049636f4790843b086e46f492e405f82ce000c02b804500be092c04186e30fbe1df4221927f250a017c001816700ae011412580830dc61f7c3be844324fe1a0428885012486147c70b44438d024a0a02fc3ed0d02092c221816700ae011412580830dca1f2c3d383ed0d02459c1cb911d00be380416b8c251be630a2700d24102ce0f861f6850c80bf059c02b804501061b843f8878b0e521c041f68e0122c20b5c0d083e107c6047c10283f900be04bc10780751ba5459e1f686810c7a18d42d5925d22ce39962bf8e64a2cf1b843f887290e02059c1f680571c020b5c0d0811f024208148b3809d041e37ec09d91a11ba53b8e16b8e1187c2047c27f83e28007384473e800307da092c7788e2b1d431a0431e8635072e15fc2d58e659a8a17f46a04e638ef639063f8878a9c23384421684310856092c8b04e1180061244125805702ce011404186e30fbe1df43f28e111d091f9602283b11c811c6e9258120800710fc1f68057008a1a048c4850b00063bb473e8ee502d24474773824b1de2020c37087f10e021e2c7328ee28a171a04217842b1c45000e8c483ed0d02092c92e800308873a4474b869718520b5c3a340038d02447402b8167008a020c37087f10f160fb4001871b08860b5c614850b02ce015c1f686e10fe21c0424c923c88871b943e587a70dc21fc43c5816707da015c2218e008e370e9c02b8167008a020c37287cb0f4e1b8c3ef871b0dc21fc438083ed0d020d040078011074a04842bb82d703ba490c70082f900a207a428689571cc6042c70c40038d02447437087f10f161c0436f87ef0d96059c1f68057008a1f9475082d71852047c090812f0006014c079917b0a1747ec285517ba2f647dc7704ea18d021b843f8878b07da015c70092410d2e32d412286a907c60f1c1fd8ea08fcb1b843f887010dbe1fbc365816707da015c0228005001e014c090811d01e607a416b812f1cc638048fb87e4a4bb1a0431e86351e123c3c2d5869723da3512771d1fb1b753996340911d1dce0fb402b86850682003c1a2811d1dc607c40f4812f1dde39941e4856900822f64212838e8a171a5c7894443a4821a5c285844307c609143545241848a3aa28fbc32d03291f9621f86810d0614cc3f281791a7217f469a518980ae011421683b1049647dc7768169231147de12583b1085a015c02281672313020c37187df0efa39028bdc43f0d0614cc1f686811e423954700851922f539061cb8399073a0d041a4929123ee3c526ddc2451d3d0fb68c48dbb07da023404780911c9209248f243ed9c820fb434091890a22147c2488f06a42f028c90b4e8184ae3bc2720c3ed231236ec7408ef11c82092424892809d03095c720c3ed231236ec71543eda3121a042888dbb07da39041298e809c830fb492e8dbb2312015c022868124823bc421d927f0efa1f7c371808302ba04648f2927d220a07b4720527d8c6a0e5c31e85ab1d1a15fc8ef4e498d023922920c3ed23121a042888dbb04ae3a0628f8eea9c933bac8828e4887db49746dd83ed04aa49f477843ed876210b492e8681231214442898dbb00ae011494a8ef11d020464041924107d93a0631a83970c7a16ac740529584ae39f4949c1ed1d6d49761238dbb2312015c022824b1de210ec92e927f0efa1f7c371808302ba4a4c1248e48a5271a0488282491dd549fe21d83970d021444022927f06820d2494891f724be0e72948c68107ed49fe21d86810a2201141cf857f24fd49766dd824b1de249742bf82491cf9497602291890d0214442898dbb072e092c77883b124ba0fb421d86350c7a16ac02b929123bd0fb621d83970d021b7c37187ef0fbe1e543be844f07320e741fc834107da47da92ec3b11b760e5c1258ef1087618d431e85ab0d024624288851300ae01141a483990ef21df43f787df0f2a1b8c22783dd24ba4a4608c8082a503185475f527d84a649be30a8eb6a4bb477c3008c42a4831b8c3ef877d076201141a483989d03477c2bf86151ce937f66058c0f0c0a30226ddd1890d02190431a82eb1bfa02340478085012247948f082d71b76091c6e58e81220a39347258e410942092c15f8dff1caa48e614985e916f93a0617585010c8218d478891ef1c2e3a3415f829304962df42f48f1c9b7746246fe808d010a02446dd808f23ca478416b86810a22091c74091cf0a46393a6ddc6811b9a44146dd4e81872e1a0431e8635049616ac74091051c9a395472085e924f53a067888f1d0bd23a028f2c6811c8a441476351e18d023c0488282451c853c061228ea69deb09147574e81872e18f431a927d1d1937f68c486870d021a146fe820105ae47841ed911d1d023bd478082471d7e443c6e582552522017410991610c1208fc53c510f886209548b04f018d02462488e8e851e02092c92e4f018d0244741ed81150d0e18f431a91610b5610c46e58f0700ba441491c815724de275277ace81231247846fe82d7087610b477a82551df31a04288824b0a3e499277ac68123120fdc1a6851107e6015c08a86871e02443c9208f1d075a44142288e5502ae4792740c68123124784288851307ee0d341a083f307f2) (q (ReplayFast.packedGroup 6 0x1a0c16b8dcb220a0cec4348be5057e0c2c2508e4a9b97372c93384609b97004423081ed1bb9254e47d846103160044340843912a61ac47764953802210e421983e100060fb416b8ef904021a1c34086851e26473c11f8dcf042629ba47dc18b00220f841f686810c8218d4775825505ae3a3447d8f07223a3c4421a8e1723de0a4c15f8b7691f7004412a83e108723be478b446184aa000c75b83e11d8e00441f686870d02190431a868308c23afc3c184351d924414250833b057e21a647d8e5288c300441f0800308723be4764418b80220f8400183ed0d0e1a0432086350d06062c6de82d907ce110c21d8437245a093423091051c020cec434911d09420afc773830b1ca511863408e2288873abc126917887cf00446de83e10d023c7478b843b086e380488e8f1085b34704768418b8022094474f818b0d520f6c21a92791d51062e21c924724ee3aa2008c00305b200441f3825303150f9e12b801185b20f841f68057008a1a042858443049a020c37087f10e021ca43c5846112a638446e58ef11dca447477385e923f60f9c007801107f20474103812f041e084c03a8dc89b97142c02b868105ae3094090811f001a0274051812f040a083c10982111b9637cc91791630bd23c242508f029c23254c23083e10a16015c02282d901061b843f8878b0dbe1fbc36a83ed0d0238447758ef11d423b9c8e7921f1b9138464a9846107c2142c02b804505b2020c37187df0efa1b843f887290e020fb434082d7184a30a4090811f001e003404e812f040a083c10982111be618141cf4df39bf6374c736803d00dd254e23083e10a16015c0228443049a020c37287cb0f4e3a7c74e89531d5e0fb4943850d1e11254e221824d07c23a9c74f84611d5e142c02b80450006020c37287cb0f4e1b843f8878b07da1a1c34086831be623ec729833b220a254a6f9c24d00ae0a3c15491da92a7143477d446184aa110e16c924b08860f842858057008a118404186e50f961e9c1f689531d2e4a146f944438c6a118431e83970b560fb43408e11088639f2708c3ed07c211842858057008a020c37287cb0f4e1b8c3ef877d12a63a5c93f8df38a1a3a424a9c1ed05b111861f084610a17059c0ae8e4900bd118623082d907da015c02280830dc21fc4380872903da39f416b8121023e00340978205041e084c1088dc123d63962230d23d05b30f8400183ed0d023b1c230850b1da2094c73a871b1d7e1e0c1278e9b0bd230946a482d903e207a47668eb3079a32c4028895322222d346a382871573194c8fe471b84a639d476886870d0218f431a8685072e15fc2d58d411846472410085e904063b0c55c91cf047d142e23082eb0bf23a02230c00300ae011475b816708c2020c37287cb0f4e142c75f8eb71da2059c1f684910a1a3b22285c0031d6e059c02b804508c2020c37187df0efa1b843f8878b07c23b1c1f686810a16093474d91670d623bea285ced124fe49a2230c0031d6e059c1f68057008a020c37087f10e021ca43c5850b0f06094474d84611c21142e0018eb702ce0fb402b82511d36118438d8121023e0eb404c809d014604bc75d8de51c16041401f848701ad0f8600183ed0d02190431a83e1085a10c4215850b22c2443c12b87831cca44742508ee71d1237cc93c4e65885a39926f9c2bf1c261f9616b829316ed1e0e34091be87c337cc1f0915f0c2a1e0a0c5c1ed03151e0e3f280031be60f84129915f2502015c08a80451cea1e0c0418169234a128476447838dc21fc43c591c90d02447476183ed00ae17a48fd83e7068a07c42228ebb1d9a0f2465843e187c218546f98f0f049a015c02283e12326059c04186e10fe21ca438081150f053c3e6f983e123260f8430a8df30fca0f847878e970932490c70f47839d5e1e0c8c44f0f8c2a3c3a1f0c0031be61f9475b8ebf1da21244764816700ae011404186e50f961e9c1f04df384ae09543f28df302ce059402f8ee50942383a6f9c7e5000637cc9448e7c9be7015c02287e51be6020c37087f10e521c048bd82d7231145ee3f2923d1be539960f68e849be7000c12a92891ce91f9600183ed0d0218f431a8397242e1f94129915f0b5618547328e748fcb000c90b83ed0fca09346f991bd242e1f9412683ed000645ea3f2c003242e015c02287e50106059c9378ef08fcb1b8c3ef877d0fc949a61cb86350c7a16ac3408eb71cea3b4476486970afe351290bc2570006095490b81672529485e1d88057008a485c04186e10fe21c04394871b23120b5c925c1ed1cf91c6e02b80450006020c37187df0efa1b843f8870104020fb4230871aa42f485c91ec25124d1485e00191f784a23a6a8dec167232545ee6f98057008a020c37087f10e021ca48bd918905ae464e30a8ef0a3130fb402b8121001a09841024df38d0211846f98ed0a2f73a6c30a8eaea2cf3adc8b18ed08007091c00151638d020b5c34b8c289c5738ac776510d8bd24a32784c6811e123aa4790911d05ae44347894efb87da015c7908ea91df63c4c750c34923f537ce61285fd1851017e0b381691dd9000e12483ed0d02017c001824b246a37cc8b140038006017c1f68057008a3a847768e4902ba092c6f980831dca1b8c25087df1c1e1bd490b4ea180be0fb402b80450d0205a41258ef101061b843f887010f1637cc772911d1dce) (ReplayFast.packedGroup 6 0xa460018129049a0f8402286e30fbe1bd414885e908c10a4637187df0dea011437b412b81ce062c001868103b20754095816b02c200447058e1f1bfe44148d7412b83160c0409592530f0504ae073818b06020764148820102560b6421b8442825748cc107805b0d0204b40548099230a04bc30381d5008a020c36f86e30fde1f7c36a86f5052a07b409580611b8208948e24295808a382c6f287471ce90a4614a928b05210c06073818b000604a4180824d1b9607543038c2307bd1bc6185818487bf372c340812d015202640ea83972336000c094804507be016c04186e30fbe1bd41f086f10bd21bde90c8dfa8de30114230d2191bc50f864a98e1e87bf01147528e131bde016407b917e877b3b0c74d85e91da10c06073818b077a0754354818b01ce0ef434086410c6a075415f8607072e466c1ef85110a4612b428f84b1060236e41d8925f1e3a3a3402d927287bf039c0c5871b077b0e5c8cd80030d0238ec7148e331c4a0ef40b08011249a38821dec05b000638a4047927281cf09541de818b08c20754354818b077a11840ea86070d0204b40548251013201141f086f11ce238146f08e8900b203dc07386f70f961b941ef80828de3183c1de81ed0de10f7e3208635057e062c00181290d0e1a04341842b07be4994434910506751bc60c5918287c3062c1de83e11cea3a14307858903f23a521f0c18b077a11840ea86070d0204b404c81ed03163b0c3788e0b07c2016c8d9446180064a2471243bd84aa0ef40ea86a90316181c128846124a91aa6001868102d605840088dff0a461442303c08d011e471c6e34461869210cc02d8681025a02a404c81d5008a020c37086e30fe21f7c35586f524d6118470292191bc11186340812d0152026402281a10026009c0f68de4877b09540c581d9800607620c5c00302521a04125818b1c5a3bc4096801d077a17a422fc3f71dcd0ef66dd818b848e000c340818b077a44741f3c3f71c62007409643bd8316092c0018129077a09141f3928b221a07547528e0702d60a521f3c2450d0204b4054809903aa000c094804500220a4414a86a91d12384c6f781a1052603dc07286f70f961c742fd81dc852b1a0409680a9013207540018129008a016c21b85e91ce2378c70380f70526039437b87cb0dca020c04680851c8646546e1429180060044340812d015202640ea80451d5e3c846a080591b7a1bdc3e586e508c2020a0c5c24b00060114340818b07b60fcc1fb83f9003a0d041a687491c5e38ec71291f300560eb421d839f0ef21dec3c087ef0fe21ea43b886ab0e3e0da41b38245000604a429c80452352389c0d0922b002607c40f482950522117c8b9418b8d020f9c288824b000604a43208635077a075415f82450a3e12c4256852303160c043038db90762497c2f48ea69b7323cc49a82f91205181e18081d5000604a40228e1f1d5e3a5c72a82930c0d0f9e31a824b0c7a0e5c2d58003008a1a0400883e707b60fdc00e8341069a1d247178e3b1c6e47cc1d6843b0d2e0e6c44d877d0fbe1b8c04180850316473c6dc43e78c6a092c1cb863f07ce3732230c08d010a11826e6c2451b97000c9054dc980b246ca1dec003025238ec71283bd240935060228e1f1bf61d1c74b4c2382d6387c70989538bd2381a3a3c293244d1c6e0ea91f888c339548ca8dd287db3abc2bf8e7087cf0754251418b8006023404280911c9e37348ca8e34809f462c365401182d605bc70c81d51c6d000e34083ed0006023c04880110316371c76391cf249e095c8af82530e3639d475f824f1d3617a402781f107ce32c20c5c2490023000c048808f011a0fb40088461031647948b38ec88317091c23083ed0006023c04280910022062c3a38dc91de239f48e78ee70bd2242423080111de20fb4001808f010a02440c58dc9239e3b9c2f48681009e07c465883cd1ddd242673e8ef10d0218f431a85ab1dca15fc6a0474788c208041f68003011e0244008818b011a1a0416b8c250e8e0e5c88e890922c617a478491051c9924263a3846105ae004474b83ed0006023c048801103161a0402781f117e60f3479247478d020fb423082d7002218f431a85ab1846004434083ed184a30a43028e970006023472a86410c6a01340ed89091dc22ddc08382be88c30fb4001808f012200440c5808d08c2479475b8ed11d363b2412686971cea49a475f8003011e0fb4340804f03e20f9c65a44619b76091c0018747011a02448f080111dea0fb4047818b08c249749208697048a000c1f68681009e07c465a83cd1d591186340863d0c6a0e5c2bf85ab1a8a1a5c920418b8d0218f431a8ec71dd63c7478082d7184a30a42f486051e22308c88e82470b550046001808f0316092c8fb8eb705ae095473a80111d7e000c04783ed0d02013c0f88bf307cf0f3476640118496000c04791f71d6e0b5c1cb8003011e0234722809123ca00420c5c0030122023c1258ec680230fb4340804d23962422001c0030022062c1f3915f04a60b640f6921087cf095c0c543e19d8610d4764418b8022000c1f686870d021a0c0c584611b7a0b641f383e105ae309461486091e42441419d8e5511f70c2c5f243e1802211846de83e10d0248d47788eed223a10ec700446184aa00444a9846122d238aa230c95311f611840c5800307da1a1c34086410c6a))) (q (ReplayFast.packedGroup 6 0x18602a806087cb016c1f2439980960e621cfc04b073d0e76025839c823f015c08f41dd80920772075c04701d503a602380e887c7016c1f1406380aa018a105c05904150fa602d83e88f3b1f9c3de474b8fce1d2a391c7e70e451e6e3f387b48e671fcc39946ef8fbe1bba3c4c7ef23311dbe3f787888edb1dbc3b647578ede1d5a3a2c76f0e891ce63b787388e4f1dbc393470b8ede1c2a3c9c7af0f591e1e3d787868f171f5c3e347858fae1efa3c1c7d70f091df63eb87b68c531fdc31447798fee1f023bbc7f70f751d8e3b187aa8ee71d8c3cd47618ec61dda3afc7a90f9911963e584648eb71f2c3d347138f961c4a355c7f10d551aee3f887728c531f6c31444658f3a1192009c6bb00251ade35b80128d671acc00946ab8d56004a3a3c2d702ce0bfa358c15d0d611cf601e91208adf19342b744e78d02139a274c68109d113ae34084ea89cb1a04272456d8c9a15b22bac64d0ae915c632685708ae719342b944898c9e122233fc64b0cfd1cde1ed825e8e53000c40f471f82061cf238dc0031b551c160018da88e03000c6d046ff8006367237bc0031b151bd60018d868dcb000c6c146e3800635f2370c0031af11b7e0018d768daf000c6d746b58be61a52080c10122ed1ac602b809d0262046a354c7410c0f1f5c39b44d980e201bc0ca84d90bee0b8c11d44d980e201bc0cb81950bee08d488344618bee08ea1f3c6a505c643da181c80d06050ef66ea8704867b1ea43b04335867a1a3419a43018ec61e4a12fc24900bd020e3f786fe80bf097c02f8003060236946cc805b230a0514097919503aa000c3408d931afa48946bb8d79008e05ac01683bd00c21b5c3f886e107ce020c6d48435220a36aa1dec003041e084c9198d8e8603000c6cc825f00be07540018d93240235f46c1816b061645b46bc809b01ea000c0ea8d7d008e38348c240e5813603d4072425f848e097a14ac0031b2d097e02f81d50c8218d415f825e84cf070487e425f822a038c0018da5049636cc2f483bc80bf04a4148826704be017c12682550006364c3408db306020a5212fc0031b32000c6d2805f04ce1a0c343833b04bd0fb60d281d084bf09340018d9304aa097a133c24700bd062e04186e50f961e9c284405f80be04a60018d7e80bf0a4402f812904ce1a040c5910503b20f8616c845e8603441416cc00323610a560018d8f2216458c6d5418b8006369402f81290006062c6c581d908be012414a86af24410a5621b845f02ce015c001910b1b56489404186e50f961e9c286418b8252190431a818b057e0c020c5c12903160042133c0031b4a017c094800308be099c6c180031b1607640b380570126012421b80830dc61f7c3be8003248635f425091cd1b41099e341868700be0cec09480030d0236cc6c1910b1b560c2c34b8c7884bf000c6d98d8f1b0617a416b928e82530944094420588be000c9108d8a8253000c6d2805f05b20fb4008845f05ae1a04882805f02ce015c0018d8b052a442c6d5804903420f8421a8129020e1fc4370875b010608141338be4840b0b5c0b38057061238f414780f10132048438287cb0e5a097c102445f8006364a1f6c2d90d021ac41f644438dca020a1f6c6830d0e017c19d80030d02363c6c98d8322160b5c47d42d980be0b621f3c42b24190f8634386410c6a1a0c15b833710d10b660b380570006362c6d48d8f1b26012404b842b05ae068404186e10dca1fc43e587010e521d7c102820f042608446bb8d8700720b648d08d7900de0274097811a85b30b5c0b380031b060b641858e3d052612546be430180061a046c58d7d1b66442c6d5829306010ef61228d8e85b31a0c29980030d02442c6d58da91b06146460f4291800636620ecc0031b65017e122805e82331ad4032405f8c7a18d4148824b03b2059c0b2805f1dce39f474f8ef11c1e12842f485ab1dca24242bf811918750a4600182910496076416c8d990c8218d415f82d7077a3a247098f1500920684051829317022df43028e5f03b90ef616b86410c6a0afc1de43df93560bd44e043bd8006362c6be92391b650b6612581d90c8218d414882bf1d3e3a947388e071d5e0a4c16c839709221a04754922906031a5c5e242d98d0218f431a8ea30b560fb426c8bc0852b190431a82bf00061a046c58d7d1b32442c3f242918022092c0c581d9a4060b1a0c5c0030d0218f431a8d8b1b3236946d982d70bd2309488584a10b5649ec6d0418980063692094c78b0e521c0426f80031dc63662073c0031b0602546d440119b1e000e008825300061a0409581888007004412980030252039c008824f04ae0ef48af926b0bd2494a0c4c1d901cf0924008c0030d020044716812d003a117c00180110252039c73e824d1d3e17a412a8ef081cf062c94980118316000c34080e70522093412a818902c2004428886a903aa38a471d8e210a4e46b20c4c681223a000c1f386810256000c0228e29235238ec047843b01061b8c3ef877d03124a42148c18b01ce1a040ec812b825a00741fb40e7800604a4073812b049a372c0ea8c2301ce04ac1268dcb0d0204b405480990316181c0ea8301008a0a447818e131bde3a9407b8059052a020c6de84911e250a56022917c8523039c095824d1b961a0409680a90132062c30381d5008a016c1488083233610d421b84911e41) (q (ReplayFast.packedGroup 6 0x3f427fdcfdb01ee3fea3dec7bd03b946be3008698a35b0bd489e91a9861a1db43ff489b85ce226a8d2d14f0511466e04d8e3ca3333e3484381e920cd46560288f42a32707b40f49050a31315042d340058da21dfc1d88399000a014a8c3c42b07f60f8c1b387750f19460e20a917f869a0fba3dac1650f6945f623883590c9145ee0a58882a2f305ac075478f82ca028c09880f50f1d45ce1c4803d0ae545a60c0916790ae19ca274c11507b613a28b1c11505b945868b09163117203045075163817a030c4a2516191ca268405f8b3ea2af1f8c3d98550a25b1954336512188ce44663348648a2231a9488c510f8c4a0a2a886c363221714e42a8510781da19a425a90f788de139444984a2a0370d842e285509e1f15047874fdd8d1614ac2144fd58bfa21d629c88750bd53ed62fd853f0bd53ece17385f700da08fa7d8c3710702008203bc03b00ed3c8619b825b0c353c767ad9073075a41d278bc79b0fa53c562a083a10b4d3c4e32f8f118d4619fa787c5d50ad93c260df85569e0f111430c4f0383260cfa780d0ed0d353bee92b92509df31f8c8a792509deb030492c4eef85c63bb632685f50d293bae2a98ee78efa1d02772c275017a0a22771c7450fda43a2768c1bd04ea495c1434ecd85f21b22764c7e3229e48da761c5390aa53ade2e6866e9d67170c2a94eaf831a0b3a756c78b0ea93aa62a086489d3f14e42df85529d3b3a7474f46c78cae1b1a74ece9d1fba04dc7da4ea7a25a1fea74fce9f20351b1e14c86710d8e1fb2752c46f09d53a8e0c683389d4304f40988fb29d3f3f5409e8fb09d3b04c40998fa09d37042c0784e97807601ca74ac6890d0606ce0d881b30c913a4602c86e69d1b01cc173807087d310cc1a4839f1cc60fa26a0c34b1a813a266e783f69d0b016c21a87889d0307e483e4e7d8cb21a6a738d21d0fc139b62df85571ccb43ec3374e5f8a72155272cc61b1cab1b0c3f440138602004a729c31d051e04441644e4f804a0ffc0314e4d89be0f8a08dc09d01ee046a725c03d01b5018636a80609c9302442158e3c9c8702d40964e3d808e45fa3e5c0410ad2074208dc1650f961c0c08d4e378082008271ac5470cce1922717c5730be617d403b4e2d887615e41cd40e982be46dc0744e2b8c421a62714c4a5095a0e32705c23300e51da689487689b8f0be48ab489b80da056a44cc5cd0b862d7a44bc5370aa5222e3518694910702a409240d981be005406c487d8bfa1a6a40ec81d1c16220a437c78b1bfd207644d8899103a222c27a84a910f92076340889b113212ec43e881d098a21ba449c353074921d62a888678f361f121cac6250aa90e2e1c58019072920fe361861e906300ec20a834d0719207627e84fb103a21d44188dc70be6225c3e288930a721e6c2e083630aa120c644d88990d42192c02a80590d2a0b9c41f82e510621d5443386070435388e23484889c430bc416f4e1f80aa016410d4e1988d2385e1c184889c2719a42514e118cd20ae21a7c6430ade15b4020834f071938063bc87309137226c32986711c021f8a707c3830ae538063e1889b00b601647004e0d8a1e139a705c4ed09de222c252887c9c0f1d4c89492509c0b14042734e01912e37fe2fe85ee9bf7064419c4df38a8a00826f7c37b085137963f186709bc7193435a4de184d2187a6eec0d3091137562a285430041374e23484e4907f015c02c883e9b9f11bc2734dcd80b601642f7485791420c3a10dc263043520fe42b883f1b9709dc1704dc78be6225c4498dc380b601646dd4dc1a4c21f126ded2610ce136ee29c85f09b7300540e54db38d261082159c185056601826d7c03b00e136ae1f983f7069a10a26d4c03d03a136968fa877a9b43467c36a4d9d8c9a07426ccc02b075a0e6c02780529b2f11bc2724d93815e04926c7c5f7084d362e237850f09c9361e0548145024901960458031080e01926bfcd7f2342053401b82330462066c06f864f0a61166603681568b27164c2cc86489b07152c3244d7fa342053401b823301be193c1954d7d86ae0d54324450780b2141a6bcc7c7071935de6bb832b86660cac34a4d7782a214c4138806d08b11f9611987e49a830f241d24c798ad21792193c3270d2930ee01283b7080e014c162c2c500c5040e01e80a702060352611d19f230d2f06191869497030d0c1cc4953830e018c159d1f50e1d0ab615982ad0c911bbe37786d88107020c08e490984ee0b6a47dc40700c521a6143914f0ece0c3240fc67d0bc9203611b82350d290c7e18f82d28fef0c7c34a47f5803e0e3a3f9c789230d1fc628f845a8f1f48543c7811c8fdf0534086819483a7444c0e947e786860e6a3f2c41d00e508f60b280a3242908e611e869304711f7e8dd87988fb70d2c1e483908faf106c03947cd8e5e081a3e5d1b924291f1e1a8834f0c911f0601c8237083e01ca26cc10d09b11efe8cf92148f7b1c7488a80ea89b300dc0a684d88f7719a415f47b78cd20ada15ed1b901d50ad615a863b05791ed605180ea8e5b1cb43fa82fe800f016c003411980aa04623d7c657241d1eb61a9858c850b016414247ab812248ea286c43d0a1901fe12d807e81cb057c07247a980aa49b2001c00322151e9e01e81ca80a70114029411b80ae046a032c05500c9081e02c8206823b015c08e412180ae04821cdc04b0735) (ReplayFast.packedGroup 6 0x4d7c27684f314194d7e68484f914151b06360866ea6bb0bd4434535b9cca442a99ac25b266945be994916f26994d4627e9350a6b313bc27d8ce2a6af13bc27d8b2ca6ab0304986535389de13d469a535189de13d450c534f89de13ec675534d8c0a196434c4de584ea1f746f2534b837e43f29a4c4ef09f613d4670534789de4d1627a8d38a68702fc47653418c5618bc2d0533f89ea26da3bbc7770fc137ce2ba856f070e37ca99ec0bd12854cee773828c9d5319a4754533980ba087a99bc0c111610e56146828708fa0e528f0d1e121d14cd60b88312a6671a5c57753318b8a4432997c17b02ee238a996c1c5265709d414353298a7e18142f55327a64e4ca44fd84f714194ca627c84ff19a94c9e27d84f509fa27fa992c03900e14c8e50a84ff19b94c8662a84ff13b54c7e12d823aa50f0bd4943531d86b2152a98dc1c900414c661a983f0a3c309d48f053178a824c563328648a62705ec0bb8958a62319cc3f1914f24a20a2413a8b7ca61f045c4f9530da58a19c2949c02101aa4a4a94cd29913c14c2e0bd88bca61316fc2e08ccca60f0e146ee53058ea636f63298dbca6070b8c44553018152035297fc2ed254d4bf617a92a6a5f7482c2ba52f98176494297bc1151b954bd600e801901b54bce2768c66a5e311242e78618a5df09d414552ed81820a22975d1eb04b610fc93c52e98c961a8434a52e78cb60bd434d52e5817604540ac52e38cca16aa908c53f0caa4842970d13312112ae655c9250a5bf0d641a6856ca4fb195493e8fb4a5bb16d46f8d1af1be21fea96dc5cb0cd94b661bd8f0ea5af18042da86c8824f02bc09352d5836e15ca969d1e10ce54a1e89a91308f8b194c94387c4a45b174c91652d18f864b3e3e88618a35f19648d752cd8a723aca965c6011a494b26894828ca58f030c06088c0a58b16a43f152c388e61922433c53910ce4432960c2eb243d4afe30286c8a57b03bc23980b8a5771da418942678b8e099a95cc01903a14ade06089109117192c44552b59b9644cc91b486790ce17c2694c5fb1a5139c67388670a56717f42df915aa5630bc461b52af8bfa1b22956c04108514aae3a28288a42f485c87452a98f161ff434d52a790ae43a2952c3871bf307242b94df1a4c21afa6f5cdf11bd61a5c6fc52a38c0239f2950c38708514a7e06080c3116d4a7632990fca5371984324529982f2247a6e0cdc11bfd4a5e224861ea51f06044545281879a16ac2ee52558a8243da91cc1a703a139467288f1f0a323c628dbcedb0d35461e329865715dd455e2d791b69b8f196c6e3450782ce141a2d8c5b122ad254e0438952800b02440025121868a461a665c43f19953e161d98f849c77193c89048fb811623ea61dc08b187514360b7850c835b06b49404e3388564952718c02d2471389e2d788969c4b0bd489e40e5808e03923d4c0850f51207602b868100b638cc88e8e3100b2389c1268e2504a238ec31e8635103908a620b8229251e01ca94ac3f307e211a4949c34d09114a3e00c83f0a51b015c02c8dca903b15fc2d5881ca517096c19d5289838a0872943d2610cdd4a160c885329d67070475945b38b6606fc44b5283803600540e85281853e079293fc1a503c949f66e08670a4f719142d352798c3e395672a8672a4ef06840ee526f89de49ba939c3651cbd49be27e84fb13f9333e2e085b70b96358a665c3b1219d331e6638ccb0bf6333a663c6010bfa331a936c5cd0b723322935cb21194a030c4f952698b9e173466152678b5e17042df8cc8997f330c2da8cbea4cb3c5c30d525f88d2139a92ec6490f8e495e2a48020a2b7194c8ad8698a4ab0d141fd83e2a4a716241d2524f815e1ab2926d24d12ea07044c3524d837a06fc4d0524b8cca16823a5c6010d361fec3a5879d052e18942c15249832e44440ca51578caa14dc8ab866ea29b453434c4953805a254a7b1cf631eda079c7aa5247864e0b4a921c6c10ce5490627181269d2308243978e908567021c159523d82be48ee04d9214a1a305b490a50cfa19e0edc1dc90d6a19f433c1dd90d09de70ee4779452b8a561a5291cc13d010e018a4a9c13d12a51bbe01680870ddd48d62b687878c8612221dfc66d0f0e0efa7a4c4cd1e8f119c2444f459e8a3d241d48f469e7f0ea479f4f85875e3e12917ce550c3148b62a0856c8ec71fa433946fb8a121d8c37d522b83da3e72193c32f064d48a610190e28d8b1b1433952278c8e18ec25151518cde454414452259dce155a90fce710d7d48768fe9130a06f49240085035a06a0ec481b52198c460a2290bc7e3229e44c2174c30905d1484633686290fc13e161d58f84a41f474c1cf520d8a8215ba3c3c7870fd5482e2f285e30a8215ca902c4e30259480e29b85508b53453c14645a58b5218dc2d251fb875a42c2377c13d0ddd47e629c91f7a2ae19ca8f9c4671c2d47be329869881d30a4c07451eb8bee01b4214515385e2454a8f2c34907c546060b29180a3c320cc3f151db89560b4a8e6c1c1246d3be677c8672a39707142ab46ef80c61bbc06351c9a15a3dd28e3d13524a14716015805306d21aec36650ad87620edc85651c18d96462c1cc4da59b4a018a788c66305863c428dfc6610cfd21a613a8868a37b09a41894d99868636628dbc89723633b9c1434ffb8d760d9a79cc0f51e713f467fd80f901f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e42a64c12309d5531e27a84f719bd53160f981e71eb5530e7bc909703da41f2a60c66908e60a0432451558cd24552a5fcc1d246e2d1aa5ec06d084952ee1768914a97341b48c98f68a96f0a0c3e354b5807e036aa59cbe305f22e1aa58c2f505e22dfa055c0ab015a1922a52d4a520da07c47b4435b88e20d6a970d23705e24b82a57c27704ea2de2a56cec90d7d46b613491aca9570bc495154a988ee139aa53c5a90fa1383609184771c194fde33786bf27ed21a61768868a94b07bc0fc8f5a99d312946745367a69e4d9a892c5fd22495236a468ca69dd7071477552258f66442a807c6650b45403691282869e77403c79d83b12019406e58285392035528e59c84f116a15276100949ca94317f456d549f92aa13c449e549d87b617c2a4dc5c1164d526629c85eaa5174abc9c782eb2515525e27784fb19cd52562778b50906707144195493838a5246969862528e5523e17a830ca9070d94a4142c9859219fa967c7b3259d52362778cb0a91713bc54054898bfa519aa43c1bf28cd5216720879699d333a427784f119b933a668884fb19d1520e1b18c9ca9030d842e48f08a8ff14fc2f6547d89ee33e2a3dc3eb004151e62768b4c8e0f0274383547789ee2cda92bc6650c92151e2a39256a8eb0dcc244534b8a724d2a738c6531ce151ce3b18552a3630d7472fd1b11cbd4d2e2e3934aa8e311c42a39314a8df354427a8d20a497191492547638efa1d8a87dd0fb0ce551b60d08e909bcb195c6f2546b8cda43ee87d8ec29e0313bc69847cf9e021f3aa34cab509de2aa2a33c5c304d249969328ec2a68f4d1c68e546580d2056aa0cc5fd2831518e27a8d1ea5db09d49765461838a515aa2fc4f5168d517608a8154a8b73b9c75954598bfa170c34c91f11d85515e0e08a569c5738ac2f6545584d2170c30d536389ea4d8a954d2a928a714e42f6544b8382512aa27d44f1d8551462fe85fb16cd513e39c87b8a89b13d42768d0aa8974cac7738ec2a8930714a23d1b11d8550e6a1c830ca88b44eca21c7690511510627a8b428cbb14fc32e85fb03b6160aa1fc363163150f60aa8157287700dc06d50f1a1e219c2a1cc6c30ed550de2e6826924f129ee1348a7a8e9b0f6c3a6543584c2186a94bc261252d50ce2388648a863111ca17c5cd285b098493c538f8bfa4f4296cd2d9271d50ae1ed835d08414fee9fd84f509da2ceaa14d407284f00ec0ac54259f6215b2a11c5fd25cd508627684f51a25507e131861aa83b0e042b8541b9a3a13ec67a54198bf63562a0bc68b067d505627a84f71655503e59e84fb165d5036a07940ca82717f432d8698a81f13d4a07541188de1922a07c4f719b9503668d84fb19e5502e12a924aa81315042b853fba7f62cf2a03c07302b11eee07687baa69317f430c4ea9802e007c1c64cd5a692335427b84ed19a5328e3268ea8992f325c27b8ca2a80b13bc27a8bbca54317cc03492a0a807196c34d53f98be60064034838727bd4fbe9fc93eea80309849e8536184c24d829ffc26104311d2e32d874a8d8b1b1423f53fd84ea195c14b53fb89de2d229fcc4f509de34da9fbc65516cd4fbe9f78d1aa7eb097418653f389ea13bc63953f18c4e49629f7c4ed1a2120fe336883f0fd14f8e223844916314e7e9f1939ea7db14fc2fd85eca6734ce421453eb888e18629f4c5cb16494f9e2e58b1ea7cb17f48ad53e389ee13b45964e4980b639229f0c19902a92e9e27b84ed174d4f7e1fb8426a78f4f1c55a53dd86b600829edc4f71a0d4f662fe91eea7af17f42e5915aa29311743139148a183183c86053d5a3521a6a9e9c1bd050d13462fe87e30fc21f0c8768dff09a247ba9e8ce590d7d4f3e30085b50c314b662dd86bf0fc243b4268934ca45f17cc96c4d09a45e1afa66acd0909e233528a4d14909114f365de84f1175147fe0db91fea797444c0e553c987ae116a9e3c4f115354f162fe85eb0c421a6a9e1c1bd26554f069e084f509f2284a9e0cd1909fa28a29ded3bd277f13d42768d0ea77b4d4c68c53bb838a16fc419c65310654eb69d684f909ee28129dcc5bf0b9633029dbc6530cae2f6a419c6bf21fa1f8c3128832a76b0d747a353b3a58a19ca69acd3509ee13b46734d359a6a13c467853b185d61b029d7c4f909da287a9d6ccf109fe28a29d5c4f709da338a9d4c0bd02ee4a1a9d3d3a709e213b467953a79a6e13dc67453a58a064d329d1c6670a9219229d0d3a11a6e13cc51553a189da13e4510539f965e4e762788b48a727190c31c9392a7374e6c4cf84f316914e6e27684f9133933ae9cd84ed09ee33aa5dfcbc709da2efa9cdccf509e234e29ccd39918b213c4639539989da13dc62b539799da13c4698539593ba13b44ef539383c216aa9c8c03f071d4e3e2dd87c58f8a4ca29c6cc81271713e44f35389830222fa775ceeb05194e1e5ac938589f2269a9c1c27525a54dfe9bf9381940e13dc515537f89fe13e4679537d85ea43a497e87e10a2e43b489e5377a6ee13dc27c8a00a6f74de462c84ff13bd4de627b84f913b14dde67684ff14494dd69ba8cf509fe28b29bac4f709f228229b9cd5309ee33ea9b8d371165e13fc4cf537189ee13e44cc536f966213fc4d0536d88d24dae020803d09114da668684f119b14d9e68984f119bd4d965d884ed17654d8e55384ed15514d860de8218a6bf) (q (ReplayFast.packedGroup 6 0x11d4aebc12509d557567598994aba7319c27c89da9ccb171473255d1942a13d451555cf8b8e55faae6c4f909ea283aae5d5c909e613bc4e355c99392571e27e8c10ab8b571460f84f91391571627984ed1395570e214842506ba0f6c7ea5395a72a13e42798c72ab831a0461255bf89ee13fc4e54df98bea0e246fc55bd80e20902addc545038e383a713c5c11c4d56e6178953d29c556de1b2910aab6b36b478c83b11e1556ce0978da4ab6302446cc55af8122023c76255ad848e168aad5c1c1146556a65a981bf149d569e0e081bd158156963128286ab47193432585e4809f013caa255a18822115a3b8d18b0ee1567e20a8392ab3b106c6d74da5811655141ff8da4ab3705ac91d552b812254aa42bc65710ad56662df8ca4ab2f23ac0e28964ab2b285406089a6ab2725ac0608b64ab230e84326864b2add563e33382beab1b09dc170c20305c1403e80792e307421792ac5c1c12959562683e9009052642aa98fc2ed21c60c34100931ea89f513c10c553384b654caac3c64f220156160df8ec2ab0702ec77c5581910613aa3fac0170fe955fe0e09490a4eb075c93a54d18bea15ba837c4450c3d4126130844524f13d8ea6880208cf73d8c33d81ed03d2415a33dd04903e641ba18fc67b063d2bf65288afd04062d8a84fc42d0862427aabec045011e110a6d4c1a51b5155ee32795798d021a528f7c50323dd55de01c80729ccb3994998557585f209f416d55738be615d2ab7c5cd2add55c60de81bf16bd55be2e185b91ac555b60148052aad736e406a556980360352ab3c4f1130555968898da8aac7028c08e556185ca055a0c2c15f01f20612aafc5870c9155768c28128aab70d24219839aaab30094029555787b613927e7c0152aad3cde13e82dc9e633f3c79b8f30aaaf00741c754b7803e0074a5b402f826600bc03146dd8ec21b72aaaca27117606044f155538a82174c2b752a38812087a8d4d2a304d246a2a97d52f190624940bc89e8aa5f54bc516817712c154be0c0817b118148461ac84eb0ae21e961a683f08537011c024829a86b3190c275835907e11426284811d231e1e928f8c6010b6a3b32790c5fd259e3b0a2c0c601112e16043d982eb0fa23c82713c44506c2186478b85509b9b30ac17c8bc68e5b21f4175952e8b034a8c8f88e2687c717f4329853f0d7e1b248ad93d128021f8c3f4816f04d209ac3e187850d8637347da85ed0b02160c9e7843500960d240ed86e903460c0490884db07fa0f8a0d1c2d503461cb410455338a721df43c595330aa5554690482dca5a34b442f54def80da37baaa7c04129d53a9e32d8ea7227955362fb8270aa9745640f255498b223502aa3c16d2475551621983490731490604e815d02390c96057924086330c9418c869487df1044038801907dd3f3e07d80f91f9d54f6a9e8766aa870df42fa8f0eaa831b44029553f85da48fa8b1c27d22c5060e3f6876d0fd61e4c0c1851d012e0c4aa9ece39247d486e0619130830b02340c2921b00a554ee08a9222a1a70eb48694f4b81ee03d47a555398c8a18dc15d553784ee18a2a9ad14f04ee45243145533a8a606dc100823aaa630704a39552f84b60cdaa96c5f50f0e15caa00c5cd280100162168004a47b03d491e535f80da363a942c6a525094d469a8935ea54b17dc9524e0f8be6383a3f7c31d0fdd54462fa951081d3012407451b5808e46d2a95c3b70056014a8c0c05723014aee95d9250aa53030c9285527807e0e3242bc8570cdd549613b9523817a4962a21d44329c554861378242aa3f0bc49ea551d81de0aeaa68d4cd29a1546e31c863b017154662a183770ad93f467e88c5709f63192a8bc5750ade150c1c64f3781f603d479b42b98c8a18dc15c459b8b361922a8ac2e50322056a477c2f111dd325e64b84f509f63262a89c6670b4d11b6234846d025954462a281c70add543e0ad81570152392aa86c12301920562a19c28102593256a70802097bb2f7464a53b18cd250ca3ddd3b10f7508661018218aa17143c6e75357a6ae2cec2788b2a9fa313bc2788c549e733f447a18f391e6501f622f807d0dbd542613b94feaa0f0e0c214509d837a4272a82c37708d61222a81d503183e13c4602550389da13dc601550184222422961c6652585531e17893f4a837531ca0d54f58d0253d2a7fc2f105b940de22f805f206e1bd2a7eca7f09ea2a0aa7dc4f718a953e65818b6716d6295c29f82030be153de15b87bb05a553d6a669118a953048ca54511988de4462a79c7a30d2953c610182da80fb093c03e8213002123ee01888faa9df069c10654ed815e03c26dcc01b1b711e8e3d18156a9d70d3401054e987ea150c1a68572a9ab535452a5037849e40daa73c5e9040d5396948805ea26b44d414344dd9c721f7426e82dc8e0f0b5c3834bdd988a0bb45ee54e385e20c3a84ed3f50ed248da84dcf6b21360eb484e54e188ee048ca6fc3f109d552c633394cd0c912e46a588b90a9bb0bc45b854db804e014aa5cc1810e7d464ea5c8f5323264112a6cc1bd03f5535e0de9236a84331bc1788c1aa68f50849a354d59602080c5b454d3875e0eec7ba448b8916124c88954d18cd24b0aa66c27f29991f5e01d87d6a99f0a8432454c58936123c32454b9a98a52e2a66c281004143c632990f0a29b194c8a654cb85a60a525c8cbed05f2) (ReplayFast.packedGroup 6 0x484cb098f92873f03e4b0742bd9f360584b0840eb821603c4247849b299d02ce1a595fc8013058c7424001803a00047d280091f2602cc21c84331f563e9c27183f681670e7c7cc80011f4a02cc7c880eb0d2e3ebc2bf800b093903ae1cf8f9900023e940598f91013201e4b0f8f9d057a092c12280eb1f5e3e6c37c857f2c551a5e1cf8f9901663e4404c825704a23e847cd816b052637221cfcf270d2e15dc0598f91008e091c7ce961f049a3e6c02c82531f4205ac8eb91d300123e4c05b80b500023e946db8db5073a19941d9839e8d2f091c7ce961f01663e441298fa102d609347cd80590d2d0e7e32485871f5900261cf80091f390e7e1cf8e5384963eba004c0090b0b58247cc439f80123e640598f910b0a3e74b0f8e53073d16160008fa500123e642bf80b31f220914b0b8f9a873f00048ba8fa4801345e40049181003616141cf518180023e9421d82551f5d00261298008a2f3587c090c2471f3900262bb8fa100123eb42c58120a2eb10ec1cfc0b31f22015c0b28099236504860008fa51f5e10ec0598f9102ca015c0238099003a091c7ce961f049a18b43748f9b231e1cac16b8121099e0fdc7d38349073d002608a8001016616b412a951b2496168432180b8800302cc7c8800900023e64729c293093b3e84793824924550006000859d0b22091cb1642bd81660af47c84001803a0e940009614857b09247d0824705263e62000d61b2c5202cc7c8816d085e3c9c00e83a5074e02cc7c88099057a485471e91150002550215ec009051e02cc7c880f91f3e3e5415e8f990526394c7d042bd80360792004cf27057a3e740048fa9003a127423983a501663e442488fab22ea03e49228f94a2eb587c0598f911b6e36d40f68f990b3e167405a8faf1f2610f48c042bd803a12741d282bd049646d2004d61b2c52007424e83a50aee11cc0598f91013236dc6da816d085e46cc02b80091f263e6405a859e893b3c9c8ba8f99048e3e741e7849ca2eb589c7934c3f879e3eb215ec0b31f22011c04c801d048e09241228f991f423e6c0b58059057a475cb148fa907960e942bb917922ea49da34bc099003646cc2c2c28f03c912760fc8fac816702cc7d7810784aa3e641259632816758e40578f9300ae02cc0588db71b6a557c7ce82471f3258dc0838f271f3e07c47d6849d0b0a3e9224ecf99009210ec3169629011a3ea47ca832d240d041eb1b955f1f3a091c7cc8049015e3e4c1248fa1048a3e6c16b963900ae58c4316849d1f4a15fc7cf8f27011a01347ca8107121d1276aaf8f9d048e3e640249639015e3e4c02b96372c6218b4b148fa904923e841228f9b05ae02c400e83a5093a0f347d58fad0d2e15ec61f5637815e3e4caaf8f9d04923e841228f9b05ae091c7cc81a12c72026400e91e9231e082c09085e92c6d557eb048f991e4e006c05880b31b6e36d40fc8fad1f3e0aa40f2858f2abd58e60578f9302d212547d55637899e0fdc7d3563589ce0fdab19d6091f3958c605880af087a10ec7d5849d1f49167e2cb859f0c91166e2ca859aa72709fc9c993a2ac5f3e840b78fab1f4205ac7c881671f2602bc0b08f95020e0cb40cc850f0259481e0849206ac5b3e747d686131f5d58ae35c9276ac5302447935627879e07c47d6562587522e02b11c4391f4a10f421a8faf1f4e0d4c9295621881a115ab0fc08f1e4d58767d2961b89223eaab0cc3d724891ef6215834507c900366be83a4801705ac02382930012475c8d991bb001a0772004c00900161ef2b0bc24704923e647d081a105261ed60ee91750f6946d67d78431087610f421b8fa91f4a3eac7d383a1223a143c22d470d86161e2438686e7067a0a3c15487471f223e4c07c91b524260264b0942b182be05847c882b11f4158561e58fa8ac2704bc092561180b2475a71bc7c71c6d583e7cf82a91f21583630a8fa8ac17184c7d6560983da3c9ab03c4e3223948160579204ac0b07cc7cb5603a3a60e72b00ce07247d57fe11687d6abfb0f2492955fba7ea1da49e952b1a5623222246c497091a1922a5dc8ef29762492477c8ef11fd2f765c88bdcabf343a45e955f797160be45f35213811a484aafac4b505a557ce963894c914f229caf98981018225d2af9c0bd017e292a453c8c9114e030c4614e2d868638b26d1cd9b2986368a1f6c64d07d9567e0208392a98700ec326864f069a567a7a9c2d31c2107ae0f5906120fa07a47bc41eba98607c40f58f52a98741140fb8f5aa94b22ec50880c113454d0ea5294c291df23bc47852c7a58e4d0c4d455f195ce29840e28bc6abcf07ac0f88f569eb30bc417a8b789e9b02d4092467b8cf63d64af38f4d0cf63d64af38f50a9bb0bd4a6e55ef977630741768c709eb319ec0fa81f703d63d627a6c1ef1e9957b60c09442abd70ec41d48f86a62b13f427f8cd8a25f119c98a50e3a1d244bc87151018bee4402af4c1352269510e13b9442a19f16b41d990ceabcf07c40fc81f7208557963268f2d8bea4442795d1d32a893ca679595e51e52084479655e5842608547a8527b8c7649ea7b3c133030d3d3e24383909e573cac7a782171ecd37ce2f98df2a58b171c0e092c50d7d578e2fe9400abc3007c00e8282abbf17cc2b6478787061e1c70752aba2164d6c3dc862325555776aee89cb09ea271aaeec4f92bb713f460955d9803a))) (q (ReplayFast.packedGroup 6 0x2d0aa0ec43f16d614cc0b884af095a2da4592865325b61fb43b684fd134a064458993eda9c62bfa9eec9a50d0246141638aff022e2d329e4c50f16994d8e2e98f10a2af07148ab533b8aa63b9c91552f58bfa18046b650339ae217ec6b9500ba066402c07c8f7a92d317f43008968884f17cc1f58375084d4b3e29f86050b0549fe0b18161243d499e63880c313d11f3e2fe92cf22150ca63e78618829f053c194819a9f47121c7d151a380b2468a7a7c03f1e9d494eaf08d7c8cbb16e432e524b807e121c89180daa45709dc1455219890e52d2909c1c126763aca4bec4f912f946ee8128fff01f23d6a8dad06b05ae41c28c0c50124bd45e627c8980a2eb13dc54b51678a264d8a8aac27d0fb9145e90f851722cd1b7601883670dba018a887c1c50f66453cad28552a1130bc48a38e710fda145c844508f85e2422c73850898eda538a753cea70ff21ffc8a78e390eda4224928508b8a02145c6e781152b714226a71878f29fd3b267649146a09f1814a3f4e2d809638b2825c1152b1940368ac8282a00f17042df8cd08fab1f5434f4ff3983a3f0e27a8c329f7f306c27a8c309f77034c24393dc9f5f0b048aa4fad82be061a7d5c0bd0182276a7d4c27720193e9e32692a529e93e961bd95729f4700fc97a83909f43006c00f8ea91be60e427cfcb191f3b0d9458d4b41a94a2d0405f80c311cd2d064a380bd16813e6e2fe94529d470b04751407b8ef61b341cc807b00a53e6617682f918a5393621a8e4c9f2f055c01b81549f2b00f401c81589f27080c9f64ead8bda3ab416d4071806e01c2667c5ab0b4e17e42d6915a835b333c0d64f91803e0832716ce2d08761af27b2cdd50ae13c9e3d9914f221e154a74dce9b211241a40f48f8e9d37579c7b281f720950e161c284889d0b15042ea941c9cc705dc05e92ba9ca70b9c0aa4dc98ca637226fdd45b050d37266da8d389b6f42ac84782d7204536d63298b510ca6173431186730fc6453c9e98abf094a344c90c80bb0182030c4ab8a23031e226c9b34d4180a23de265fd4390c3530fe253935092030d341fb48ef89f633923f3c01d003203523e6c7cb141602f459d47cb817e03044ce478d839e23a20efc1df1f863eec1088fbe8ebf1a2c34983368eb711442144759a00e3fcc07b8f768e8f1a941728dfa8e3b0b9409246f984ae457a34bc5b516c5183613b81c52b1a080c94481370515161613a95228a1b17ec2db8618877b17d42b94207aaea488c10383bd023912761ae83db26bd126e1019574891f0bd49fa43e583e60f0a1e9c5c50aad0f36ae884fd09f2346a1cfc02121ce51d21cdc64f0d290d5e2fb94bc8617191431b82b6857b10bc0b78788850b03cc06c8f388457024c8eb421791de52ec17a82f91201082e172833a83bf077c845821520ad077e10b8213209d06b69338cbe824300eca754107879e494a000c1070b0a041c12a8faf2c1a041c793800103f20f5c7d6400184aa3ebc083960b020e36dc6da80011f4a16441d28357024249fc9d881ad1f3d0486b028f26800300040838f2703e63e5c0d287ca80033c9c0008107024249fcb0241219e4e09347cd82531f4204847ca8f9f0cfa14b40888f48800309547d7824d1f3601641298fa1020e161c0ef820b1f4e0f4c7d183430001082e7d78f9b00b20d24000c5770876587c7938045000236dc6da81f31f2e3e7c3e58fa3075a0e6c8e980eb23ae05ac7c841079f3a0e7c0838fa91f3a082c2188e5284173e7424d830b1f36041c7d496291e4e0114105805923ae46ec93b828f1f3e00041248fa105263a6c7c8420b9f3e1be47ce41079f3a123c7d682bd048e3e6410582451f3606841e6845b020e3ebc938849b04e25534124820f1f4208ac38c871d23d21d6ca7382851f4e3e4c7d7911d2c0e133c2868faa845709c47938db703d249dc7cb828f04563e7c97482ca8417123c7d682bd020e3ebc1228f9b24e20fe424d81a1049212747d0840f08323e9c7d184370bd20d141f2878d0f2246ec397875f24ee082c17c860c857b126c2478fad1f4a1a5c0838faf057a0f5c22b874707f210ec79382451f36127420784191f4e3e8c2f483ad07ca398c1cd474786920d0c7d383d31f450f9e22b83e708b50af61cf848f1f5a1a5c7d28f270e8e3e9c1e98fa3075a3e942478fad0d2e1d1c7d383d31f460d0c0838faf0876126c79380450736474c12487591f423e54122808d05790f4e1e996208eb3123c34b8fad1e4e36dc6da81e904e23e5c117822b0a624f223a3cfa50d2e041c7d7843b09363c9c1a48747011a3e543ac839b0ef647a41388245041e3e6c0d094e68eb30e9c922474780b6041c7d78fa508763c9c022824904e23e7c122820f2c5e3e6c373870d8bd206843e646f9849258ba34bcfa51f5210b479383b12c52126c02282451f363e7c124962f2c06584224ecdb71b6a0c9c7cf449b848e3e642bb848f1f5a092c7d7857f1f4a35047d1849b0bbe224c24e8fa924e217cc213449d9e4e0edc663449b987e123e79381f1073f091c7cc430b848a3e72158c42d07521f9a090c12100b20e7c158808d051e011400081f903e63e7c7d68f9705521c340d28f9106161274029849b1f460104247449d8002008c0158fa3091f53acaa48fa708663e92185c30b091d126e1d383ad2c465872247c0010d961b443ac87130e8e) (q (ReplayFast.packedGroup 6 0x1a4c22d842491470b8c173947a85931984171868d044e12dc164467d8cfa1a867f28f4b1ff919f633e90290c2640fa33ec6170c2240aa113c2e305ce12cc330846f0d221a1c25491ef096e12bc33e80d903361a842e990f70c1e3ce4451822709c63d34324855b08b636ca113c50108de0b9c752822707b61f52451c2e7228a3e9c12cc6450eb9089e17182e703361a4434383072a96085c74e822704620962350c2e305ce1a823eac8bb117a45bc46046a1895e12dc0cd84a901b219f48f784b3228a198423786910d0e3ce435085011b9e128c2c6cf4d0b191a862d6947b0d42258448582f10faa2572350d58b28f6553435084f91145562e46f84f511c544ae7a6912b0249557e27c89a88fab09a42fe87d49147273451782690bfa0bc43ea46a191461a84aaf89cb2afb09dcab2c1c1288d557e0e084f50952511c13b89c68d43274451481c104ee0bc489a84b70d41228eaaf84f9185e070413b82f12bd2228aaafc4f9038213f4254944704ee304aaa6d54d146613e46a9554daa9a28f44ea95ab2ab309dca23554d89fa13e42548d1caa9313e44f449a396aa13e44d15541942645bc508553b93a245bc4e7551baa36548650b84f91a39546e27e84f5145953fe17895dca99f26a4a5dc4f916b5529627e8af4a8f7574c27e84f513bd51e60bb94429f4b1a44343868d0d260dec7d2880d0851517617891a8a7d327e44eb89f727921a5c4e1411981120462967c9e913ca4fa44f1510786b215ca15cc46f09ca0b9c6e78d931c260d4c34386930572328c90681c929990ae623784e505ce373c6c98e1306a619a41718693074a441c96782d305714c169829508a8b71a44343859f057d51065af8b5313422c3c5b0817b0d2d50e651284fd1a29499e32d82f91ce219c428087e31b9e38e4a9d4e058cae19c477d87e30fc2499c71c90ed05f2488c702913ca7db4fb44e380c111594fb606180bd120d3a9e9f6832e9c4b0bb413e8ea71c494fb64e880c3183140b62cf82ba9f8b11e42378489094a47bc20a819b1f8903d67f8902d01ea40127e2c307042e3fc481690051f8a026c37753e98c0a45329e4c8b113ae06044f853a3836e228a98dc13129c54c2e1788e70a59f128c1e783c70ad94a0657c8b0d22a62d6a920c1252a1547be24a8d931b9d479669184fd1465381608a8e04a3930be489e518d819603440104b3582ba2cd232cc659259d45ce0c08696875f0ebcaf5512f8c9e44ba8a2c3eb2bb145062e3958aa25b0164abe402f810e00ba740c1ed1d01446621991e48f7b0fec3de4f67885a5892789c225228101f68c6807c9d470214aac4df1826249026f7c14d00e12f0612494e496d74a042f24b6985c654823d1c6870f452d5e3409118969b09fc9d1435586960d5424446fb8df648ea5a1c03d22892cd60438f66962700ec1a68415071d0c5e18b8bc095ff472485a4aeb81a603342a34a538be611441bd84208d431a840bc818113c91a8698589208d2f538c4509146865f1a5c35093c9065e2dac5b48b57162606042e686730fda1db49f649a5a632374a474c25b087e187a34bc69711d1122e2a685dc865f1a845ab8b3527922da49f4832f0d0251e2197c32f27922da46f889a5166a1a845ab8b6b09161afc3f18e3915fe294c5a68d9708de52a427383eb022a488c57584f51686193c9838b63a99a495a529c6a109da2d5a197caff1d460cbc78993c916d22d8c59a8df1134a1a2c5b5860f0c024314a0085dd0bc6294c1eb8dee865f19a49e48b690d422d5c5b1912d0fc243b459a8df1134a0b94789868b0d120cc41978b6b09161804a0091ef14a62d34036889b1f66365c23794a9048606cc1f5931b2ac93c4e9e48b6916c637c44d28b3505ca2dac30786012802294c2fb86950c9a17747914ea3a7922da45b18aeb23e22daa59acb350d4213dc5ab4df18d4213e45ab4b5d8c0e087a245c5010915175e2eb8f12964b0b9475146978d422d5c27a84ab1685122e5b586a116ae2c945ae864d27922da434b85ad1be22d8c2a084f709ea13b427c8b3516862d344d285f323e6119c6f3868122e60334248848b28f63eea34bd3c916d22daca1c8b630d2e37c2a1cc665283b12448c4c541231209542d053c98d422d5c2549440964b170c2a693c91686129c25588e909522c9402886a116ae11242f2845b1f194f760f081b4a7931a8427a8b569cb339643374deb81765172350c4a5168613bc9e486a09bcf150470746a19bce1a9458982690d422dac5b486531d6e1fb43b684e115fd379ea1c8b5d283a2daca2d84af16d21afc3f486c30c3e096c3c194bb162612c4474942f14a60b8c6f58b350bee4f743278de7032252926f5c4fb168612e4592836100a20f0a6f3c9a5095e2da425888e916d6516ca0e86bf0fd21b0c30c85f929762c4c3278b4301b202fc6f38deb297b0c141675439a83a2daca2d84af16d21afc3f486c30c3e52ec589864d297a17d49ee8b35287213fc4d2543996d612bc5b4941d297a17d4a5d8b1305c61934a2d86bf0fd21b0c30c85f90c3e096c25881910d2a50e419f86e50e36058c03f53dd85c6096c34a93dd032201b48c69438a97b12bc5b4941d285e294aa2dc4af28b552ee2578b69283a50daa52c06d28ff543c121545b8b9a2da29f4d3e90d2e16fc9178b5ca873096c130833b05c6294aa0ed41d094a) (ReplayFast.packedGroup 6 0x30cc6418d59179a52bc17684a7197a16ec8a8813f10ad0a1617182e72a920b8c17384cf044e02e43288669023e08c414284f9096e2752142d55f2a9213e44ea89bf04ee3bec30292a70f1e1b1a118c7ad04622d645158c8117964ea432c4231a70a4e2c26784f9050a422c4e9411f844e0b8c173811f2a3608c427c83cd09ea271c84789da846313e4118451d96aa2be48f88ae6823f0b9c08f95db1395047e05c8669044e0b9c332951b023e13f451583e9944e47c44db411f817219a411382e70cca546c68d8d1723e22eca07ac4f518e102e617380b92a3602e423780f509ce1404752822705c60b9c3d684ab0922129c08f94bb2a5e066c1ed84f91866320c4b08cbd04ee02f4a9192510c421d043a18745229e1e2c37e87ed0ece35742f880ff0ce60c3c16b83b32039047ea9783db08de28b44d489d513d227e427b8a09147a047c05d848923e60d7451985c523f1047e92892bb1df61d043a186210f161e4c2f586150a3902e607a822705c60b9c08f80b927190a164e989a71c4a26f205cc2850d0e1a4417382270cfe11bc27385011d4a133c8f784ab26fe451405c8b591456257c05e947881730bc41ed84f9134e22fc51d82771c4a51148b789bd017628dc1c28b4d2526533405c4285844e0b9c1e6411f85c60b9c08f947b050a047c17182e707d216c627c89c087d30a1408f846f01ea3a9417182e707d202ec24491ef069a13e49bc838508de139c280869124ce26b4a6694f5259e02e42a343e9850a047c17182e7229613e44ca4285823e194c17182e713be2f9c58682772a4624740c1c4ab28f5047e23780f509ce140417182e7023e060c94087fb0966498459e84a727ce1afa0c1c11f05ce422427c8992823f11bc07a84e70a02089c17182e7099e0a1427c84f5211e271c40a881713a2451c8a68e710306182417b8443095646740cd88ad023e06041699018850b11bc07a84e70a024c2c23780f509ce14041738c2f2bba129c9eb8bf481eb0b9c08a80f50a02220c14283e90ca6089c17182e70b6213e427e84ff0faa19845f38c6704ee12aca91891c8fab0b8c9408dbd0ff51986329846f0faa577460284a7091247cc5fa835d0cc217149ad8c2e8b6316c44cf89cb13be1f568a98edb2a1116c6329846f09ee16c44ec947b0956129c24491f327d20d744f085c526b627922d8c4f50b62264c4cd9173095622a22d8c4f70ca611bc84795dd138a12ac253848923e64fa41ae89cd0b8a4d6c4e843e9850a1a44343846f05ce03d47a686490a6a138c44182e326ea0fa451684f5142e129c24491f313f20d7451985c523ed0fa69ba846f099e13e427e8b5b1a3a12ac253848923e612440cd952f12c232f41ae8d53017a16c42e292ab1fbe0fa47f0428585ce089c14287ad947e13e46af428585ce045411382e3079a12ac33f938d270e0bc491f95b90ea644a4928813f271228aa07ac2e7044e03d425382850799163651f84fd1a5d0a161738d9301ea12d425382e303360454113858d2a5e0b4c06c82852be63f6a2c6d5dd28f6422498284b3167903d623784e505ce364c25186910d0e163407a478d980a13e44e2467f986213e44e9459f89ee257a07ac2e71b2643dc07a846f09461a44343867f0b3e328ca2d8249024a4a0c33d467f85ce3d32118c9a7046226a233ec6910d0e40b22c6c3530b1919866158c7b260a354a32cc4ab12bd181627c86050cae19c43f18e390cb22754a9f89e88cb313e4911937d138118164d589bf260a26b22c9c2ed1e6d08c627c89932112265207ac46f09ca0b9c6c984a306a6089c17186910d0e220c7a681250c92005498c82310c0a43dc3d685410b26167c07a944115f503d6183846f09ca198407a82cb218a430cac4933281eb0c1c07a84ab07220b2c32c46618b7e526a32cd0ab214a16fc5938363168903d61fc8307059a066c26680f51f8908c6348868708de0b9c7a68649024a364c25182310c0b0f3c302423185c60b9c118819b044e0b3423784e507f2220c6c984cd1e723f12302c3a107963e94893423185c60b9c1188115044e12aca3d83cd2bba4c14a90423188f211bc1738115044e0b8caee847909fa08c41e684f5260a28b225bc2f105da26fa118c9e71c0a26b2113c4af05ce089c2549326844f0b9c1718693095212dc25782272bba08c425984fd28f613d45168a29253e08d492887410e761e2c87692092a12045475283db278912ce27e84f5133d08c611882c9933613e459e423184620b2427c933c859351ec13b8a17141a22cc11a8181226a06dcaa981c1141d08c6a3d8231142e2834af688b2846313e44a194791a39089e17384a9096e0b8c259866123de12bc87b8501044e3a941ed8230846b53fca3d42318462546c1648235017a51eca3c95dc846b54ec11a954085930cbc8b789a2846b09dc060828928f613d439d82f1144e28a4a0c90ed1cf908c63ea823109fa2532118c23109fa251a118d16f09fa2522113c227095e1984173868d23de0b8c25990f70a0219fc25b84a908de1a44343912b059222ec11a82312ae6106c307867d0c0a246c27e88ae8c0b183c0cd80d90cf6075c1518605117a54bc13489691fdd1816af98b410f1a18149a687fb0ffe1e743b695dd0cb20bc427081f520c519f617182e703360364451867d04d23cc245ecfe51e5e07e47ec48bb89c6)))) (q (q (ReplayFast.packedGroup 6 0x2fc42778bf29d4b32a4a418cc28607058472c883f086202541814e9d828a06522c0c5af0b0139f61d690829ce30d0c1b34e6384ea02ec8a84e258a024b0270ec5bf2925384e35282e523cd38160608efa9bd3079c6c44dbd859e0cd20c2c029030936ce29c95309ab30eb481d4d1d8bf6507a63ec5b518f9346e2fa95869997143c87b487587fa21d263ec65518f932b63d9914f2b4a3aca63ec5fb1cb11e3e13a878e987f0b9c03685f7048501e603c8052972317ec30c4739807e509a306c7b10f72482439c87450c190ebe1d78f8d21a6435a1d7cccb075e3e2a5a0c5f3070648d205bc0b7280d2cf62dc90a295f717fc22086189287250c30c4af7ab4e56a2099caf7026e04cc7f14af7800204c47db4a2da7724c246b34a2b8b8649a2506c25300bd281e218843d086e436a4f7c4fb193927761d489c68ee3101c01883a906860ac43b883688f7b17a43de49cfa1ce12224e3c343138127169d88f629383012c21d91d493571a04324847588ee11d24d1c18f1ca511d623a8020932717dc3ad49698df2017a4b0c66f0fc61f0c72c82110bd9253601c81d09293043c24380d88c27184c7b686151f19184e30886131ed50a1628f845282fb0a140be89d4928f41347dc821320a9250e1fd85ea928343a487792e690e321c40c5491d837e515a45ec4ff09f627b245dd32309fa13ec50348b7a5ea40ca45acde903fd22ce3a4801d252122b603685f727bd228e3f39294914306dc91b47d58382170c7d445c5822a0c3a0b9c2e7017302e40b985c5274205cc05c82e70fa9220e0bb91bc85bf080416f481385da44e42c947d589524d423c7c65722a119f68fe92508b8b1f542e2867d24a21d143f690eb01720b9c409878f09f2129c27689ee902b111c30f481382e602e41739351094e27c42798cac9023188c8d247dba9ba2ffa3eac2e7017205cc9cd45c582e602e4173939b02e602e417182e7272a05cc05c82e7187e17123e6c5d524191f2e17886508f2715041de478f817205cc3c745c582e6171425580b90f1f0b9c9a8430faa7a0c3a2e2c67d01720b9c2e2878f0f2645cc2768a228f5b13dc501479385ce1e3c2e280b909da22d23c7c4f90b8b05cc05c82e70b8a253c27988b68b8b05cc173929f017602e405e8a0d1432119c24485c5144a0e0c363c4f113fd171617381730cfa02f44f882770b8a07049694697938602f4481467d81720b9c0b995c4859b0b344d4466189fa26e232cc26909c1194618788a10d7d182612682470471181696395f3142e02f45a345bb89fa22a22d8c94b09fa22fa2c6c4ef144114762788a08896f12dc28bc4fd09de288a25bcd1309e6285a1f4c3e911510f7ea88942485bb277427e8c64823f047c27e84f318c905ce2588172857301042b487da850b0f7c0bec4b713d20be44d6417381720b9c25784a502e605f4142823105ba0ae445a84ef11650b7651084ef14290ae6ae586530ce21f8c8a79251260a4c2c26987cc850b05f40b984af094a02e417382850572238427788de857305dc15c82dd09de2bda16ec17709e61a5c5a742b9968a1a5c57a4285850a05dc05e94432b950a16142813501864fb4982811712810a1627e894b2296241a0bec4a5017205f427e84f31a2505f625280b905ce05f4118c99d09de266a0bec4af05ce129405c8a170a2613bc51088b5139237243e58efa82e7129425780b905ce0b8c0b9811f094a05f2113c2eb2c0105ce17182e70462047e4ee84ef13b502e617382e3044e02e4252811f02e60a144f489e71382265445782771f563872142c4a502fa08c627e891b16122f8c63780bd229505f627e8c7082e712c405c411f817212c4252950b022a144c17384cf023e05f40b9823107d257cc98293ec846302fc05e8285168d05ce28b817327da03049828a1682fb047c05c84b1095a0b9ca858d93022a144c26782310a2e0ae40b9c9a91326204c40882f126161a5c878843d02e605f40c542b985ce02e4a8581150962047c6c98227094a12b4118850f0d22147450b89d513f209dc77d92510cae1d0439d8745137e1df490487ed147a0b74339933105d616b415c8a328a3b451c70e93050fc6189c1398275138e270c3cf847f13560d8c3348b5724aa273228bc8c111524c144564231894a542c08a823107d213f44a69305120d0fa627e88de846312941188285059b13f45a3428582ee1a5ca52423182ee1294287846f09fa08c48a38697250e38743f68b7504e61db43348e13061e43dc175945a8463362c1ed8c1d1df6398c92886210e821d14696878b0fda17ac3098672823f0b9c11380b9094a12c4256950b1b26143c171846f0b1a047c3348e1321ee0b4c1184135826a565405f80bd168908c66c98f4d0cf9047e06c8307059a2e447f8811f026b252c45f80c311d5047e7f88d93200a03dc7b840b985c60b9c11380b90cca19a408f8231050a04d41f484f9211226ac4e782f50a2e16ec25389c287d304d414282e305ce089c05c8669023e08c42d8926709f226b209ac28505c60b9c11380b90cd2047c118866507d204d463e8be723e22e2a1f4c28505c60b9c11380b90cd2047c11886650a3904d609a83e9139504d6a578f59026a2de49d484ab121504d6302925128861cec09a95508c0b04fc09c95b8850b0b8c1738227017219a408f82310cca19441428b5b145a) (q (ReplayFast.packedGroup 6 0x45402e9560a60b00eca8a52cf88361e8c94352c788de495a960c4fd267d438e10190e29deb195c13a8ef4a5572c3427b8b06a54f16b424380cd1ec947c6326856323e14a7e1738eeca2cf459ca34529386ea577a8a1c24d228512ce01c803d02b50b2625982c8a52303340698f64a46b0ddc91a508b8706577a64ac5ad0be62d04ab980cd211517be3268b570a8a3252274c2032b1a13a42f752878d4a43fa940c47509c9336666c8cef09f6345a934c5012aad499e3408eeca4ab50241e89254815b02b4a5a5255a41a1a2ca0e853287bf17d41ef47f78cd6133218ac3150fed48d62a0838921dd47368e6908b8b5a5464326856d0c8618f431b908a80fb01f402f51ff819a12228fecaf905e22c328fbc0ef057d1eb63d68a2709fe33ba3d6c4f90f5947c62408648a3cf4c9411f51d5a99a38ea8d2c645234947362d685750ade471e1c48dd4a34b18dc3ae5181a28e1fb43b687e31c720bc4764950109c145ce27d8a0299b313d427b8cd8a2df4be461c514d836608ea8a5c4ff19ad44f623384a2a27313ec68a513588d25602893d1d32c214486327868108d2192203ec25f00f943ee27b8b5aa1df193c87394b0a1b7191c15784a2a1a705cc12050bb8476253411f50af89de13d460f508f89fe13c450545978c86165c251508b96861222831c13f24a1374e1ed8dd28ed348dc3b484e0a0770784a8950078c9e1a042348b4d09120dfc1bc836f19293eae98380cd00413e9e27b84f519ad3e6627c8b1e9f172e6c27a8b969ed711c492b4f6384b6270a64cc27523fd2f7e033838e978712ac1674b998bfa4faa4e1c2eb1705215e27e8b968f5f0b9c2cc465193ee0a5e27c82968273270c09c8cc3174233445938bfd0ca232cc103873b2399081e17c90ed241244f428082071e6d19462768297894a32ea103c11524bd04e65158297138619443d7885704fa2f0c17c921f0a022e643f18e391e6e045492f914f04fa081c279813905122c725e1c65713f22ca48a884f9017a32f425e893490af19445d18adf135e2ae47e580bd097a23ca3d7ccc5173a2c8417c87af243e04548c090068ca32dc4579865704ea454464c84bd0d2d0a5e51589c3025e194442b8bdf17863d8c103c2f904fa195c5cc921f0fc61f842808e3921da44dcaba922305320a5c08a8169014606841034f63ab9e2ca25e1cbc3174532be27b8b9a97bf0b946628b9d16420be43d78ab9243e045405d850102aa497c0c88caf09da32da42bcfa717ed1f6e5fa84f717dd19464e1812f0fb63eac5cc87e30fc238e4876913717be194432b827d1e6e0b6c14c8297022a059405181a110ae487c2808207a4be487c79b865710fa134c58e93bb040d215e32b8b2918a64544a49885701762a540b88e528ca32e643f18e3917462b7c32893bb157248fc0b88a5b017604547294bdf97321f8489b87db16e22bcc5ef865729223c0e9fe81e70d812e0e3528191041528b60db903a9387270c5fe8ba119a20be432d8ca9145a32cc845875720c528b62778ca89387270c5168b8319562e5c4f6959916360be43d78edb82722ae25c1ca2d1f16171c5c14bf1818645425c1ca2d1db529a63528f02945b270c0978a2d195632945cb959916360be435f87af29224eec55c8ecd243e1f8c0b484d3037602742fe8e39040d28b64e18a2d17e22e0c2df8a6905f2194c35f921f0fc6140471c9223022a139c22e91550a7245041974b83945a16fc5c14bf1945a270c5348bc3a2822b7a516c9c314d22e7417c8bc321e217f45164bc3973a2c8417c8ab90f5e3eac05d80c1022a0b945e1892c94d333145d18f991652195c13e9151292602ec06084f509f62a5449a8cbd1ec6327a4e1cbf717e22dc45798bff1ed6196c13a883309fa454453484f509f6270c05d80c117ea2fbc44d818f1205422e3ff887d1999418e911811509ea542c65d4edb9db6418c32986bf0fc243b48458b9705f221f4653508ba1060be435f87e121da194c43e84fd13e9420e27e89aea0c732ac27e89f89db72fc427e89c2996317f47974ca18ff221f25c1cb831db6328417c90631955328632b866d0fc638e479b8cb1195632846e3c4d31b8d32c632b866d0fc243b483184ef10fa32c2831c4ef1969401e9878cae9f33401c6624b998cde1afc32b8ba297072e5c2778b988ca32e8c5d0865117051f6e3ed8b830fb63e645ef47db8fb60bb4a6e8ba29147228c1f85055847e444c4a6504d836608322aac5390ea61d543cd86070f16155494484030be140fe3d8877928a540ee1ae8e6c9f9726bc27c8b9a9933270c27c8bf493e326bc2798b9893d727ac27f84f9193127ae4f884f713d53f2613b94489f8f3f2c7e483ff07f63f1a7e4d0af080e3f227e5cfcb2176100c8585033825a0562816c12d2ac123a647491eaa0574cac89881b7205302ec80c501da96e0e3a80cc89b266a30fa802c2891ffb2c7c27b8b189fe343ec1974f3185ce3cc27d5cbf71986312c5ce8fab16413fbea7693e09ed73dac5fe4fe5963213c458e4fe3a66e3f8606180bf11b53f7e0bb83129fb3448430c4fc582ee02f48e34fb9836e3b0a7dbc30d0402096c7d94fab85da195c13b91510f5e1b0442b80bb022a098c0b88e53151d3e9eae78af29f4b17dc9814f8b89fa27ca7b5c5bf17ed3d8e0c7889a9e6317dc03682409e5f1b0ca99861a9db7) (ReplayFast.packedGroup 6 0x1db418682ed180d11962ff87f28623173432b866d0fc61ecc76180bf0f86573c0bc8941123a4a64104cb4709f62ce20bcc4a5009902fe02680bf094a164a05fc5cd0cae19b43f187b322160d7476181b70a721f0c8a7946b293a070458384fb2036129c584404d841201349f695cf115213e4471404d8cd6173416882090336195c33687e3229e1ecc23280d9017e013445c91611fb5013632b866d0fda1db43f486c30fc61f0c3d9866b2216370cae790db206217942ee83cf074e15dc7a1902f04d2013430d831105e6271a05fc0d903364c54a5d85392baa4b340bc8b09017e3f6a232c66b0b9a0b44104819b08ca503c45c93e8a81f19ac168819b2b9e436c9f4d0311a2b129c2f244658cae19b43f1914f0f664c5429c95d509f252ea133cc01088e304a104c66b05a21734133846504125372232c5cd0cae19b43f6876d0fc61f0c68a934b2b9e11944614d1592b250dc28d91bc88cb573c94c88e309ee2372104c2670b9a195c33687e30f66129c68a82091d86119427a8af69a2b173432b866d0fda1db413483130302503c9f48d14a81f19b43f187c32b9e4a64a0742678b9a195c33687e30f6619ac16894d304ce537686785e51a81534e48f92cd11b1099e25385cd0cae19b43f187b3229e51ac3e182670b27164c63454bb98f64b345864267a532099aa5cc4fd161106ee9e181baa32b066c4ca8b0d11b22c140bc9194a8eb1e1c70784d781a603346ea42098b9a195c33687ed0eda1f8c71c820909ae29cca5c8c2a8d6747aca7583568143195c33687e30f663b0c88587c30fc244dc71c914f265a1acc05042678a72195c13392aaa03714e4133901b160d51aea358a8527862c3aa35cec3287707040df8a4491d323a461f538b81823be29c2c4f52be14bfe51e8ee512e14bf666d84f71a3147f625285cd0cae19b43f18e39297605c497f92fd27091476279851ca2d3112454d50e3a7162b226f2c0a7287525ee53f8c6b1f262f8a462c44917211cbe27a8c588d6f47f45ad46b3a1d21f8432b827528b5164e2e686570cda1f8c8a7891f25da2c3a26bd0e305da45a456044658b9a195c33687e1226e1f8c3e18e39229e1ecc8858ec308ca292c9148af488cb4cb4050434798d229fc9968b0884132334914890c837744c446280bd12f5028601a8dc30a72195c13a91310376379414d834701421adc359872f08ca135426b8dbb0b260822997c3ad1ef14c565878ee513c14c4e66d84f11a1d3f8e5718bb52926297a7f0cfe11fc6265a94cd46b0a724d6c947c1b706ba527286dd32f251d37cea4e8ae09233478490b8585036e02ec3c3891893fb4c544fe48b991724c4c94c8c7a8b2f18dc2cb44858c76436a0a7cfbb1be502b624280ac821b04340a75293803a53827ddc543252511ae23594749f43120c7dd450982d214222c2c6570b0916f600b8fa087c716f41f1549d9e6252749af52eba5d62b82a5dc155022a53b42c98f3912214bae9758c3ea95f0bb453a48b993c222e40c08a24a51f4a3c4cf54a5888a4392a4dc995128226a2988c5cd26220cba47cc8f9017a26e2a41cb6115d2250458753ab803201ac01f93dea72f4eac9cb513587e244d2a3cc6bf19621fa2a34c6490f8e1214a93545b8a724d6c23d8628a58f1a04963430386060c326aecd5d09ea34b2a2bcd2309ea354a480c90100bd2ec65d884fd09de26d25d8cbb109e626caa29cbb509ea2f1a89fd13f15814efe17892aea6a7459c9df9353040642ba9dfd3bf0406501660884ed18254d96a029364a883513468a53bfa77e3462396c5fd0fa21fe4396861aa873274427e8c18a84f297c27e8976a84b509450f84f11409509627984ff19cd50760c895150152558205bc6850c9202ac05b5415819e394aa05cbb715c6297cac68b74a7db256427c88b8a7d7258c48f942312cd4fa627a8b531dea25629f3c2f910f925164a284fd117125062fe8940a7af34b460e8c7124522aca9e2c32f1622508c5b3530f8d161a3411d40db8152036a671c22d00e503f698784ff19c5038607080fca75302ec7114d1789e6334a508ca1109ea13f45134a119a2e13e4508531589da27fa8b9d3a9262a45ca9dcd3b9133613ec4cc53b989fa13fc59553b1a762284c27d8a04a76313f427f8cdaa6b32eac27f89b8a66f347c27e8a2ea3ff17f46b24f1587421504a058f1499af4d6466b84f11a15301e60a84fb180d452e63d84f518d1283e99b8a0ea273190c8ff8dd49f4f3e9c89c8cec941f452c50753a9a62a28429c6c9b123c24dc29c5d22918654e2655284f715914e1661984f7181d4df6a0a940ea6f32ebc27d8bbaa67f57bc27d8baf18c60bb4607533d99f62ece27d8d22974b2e945d484fb17654c865e484f5176d2e9627b84f5174903d607a8c82936326c427c84ff175128269908a1709f62822990c4fd09fe337a4ecd32109fa13ec4ec52c1a5822ecc27c89b2a66f13f427d8a00a66b0be44bb49b1936213dc4db5333a6662e9427f89b2a66713f427d89b09e2b199478a5325ab9a50e264ac383192934ce27884f71a65479e8f3823aa19f19ac09c4dd3a7b237fc2808dd2a09727e427f8c9e9f1317dc1cd4efb9df619c405d87e302aa38e48254f858a82422a7c1d0cf1f0a3e0c1da8f88a647534c7bb83b321694c3e50d84f11401338e2798ce2a61730ac27b8c06a613))) (q (ReplayFast.packedGroup 6 0x5d449085cd0cae19b43f091370fc6453c48882ed03fa0cba0bac1bb009a05d42e686570cda1f8489b87e3229e0cbc0fe82f525fd06ee0dd81750b9a195c33687e1226e1f8c8a7804d065e0bce2e681fd278652ba0ddc04d065e05d42e686570cda1fb43b687e3229e013497681bb04d2523c69641bb8cd6173432b866d02ea1f8c8a787ed0eda06ec16884a5117106ee0ba85cd0cae19b43f1914f0fda1db4815866b05a201349768179226202ec17391fc82f302fc68f41758b9a195c33687e3229e01340ba8a8727860cba0bac04d0b9a195c33687e90f061f8c8a78175065e4bb4898932b18da02ec0db952d0f0e0d741be8c5f0622313a0bac5cd0cae19b43f1914f190e03fe19780bf83824caa026c5cd009a02fc4788269271e23fa06dc0bd01fe0a3205fc0bf009a173406d86730fda1db43f1880102ea05e4414882714be09a48de938f01824e2c408830282f3173433987ed0eda1f8c8a784a502f105d633987ed0eda1fa43b2817482f305e439f94d703022de20bcc2f314c105d612e873f037a07fc07d93b281b72b7452c85cd0ce61f8c8a794d716dd02fe2e680db017e013433987ed0eda05e43f586fd02ea09a49c789be82f3220c4c8417582ee3f7c05e93b301ff07cc07f40db817e01342e68add135a02f477c8b6e817f05d405f804d0b9a05e433987ed0eda0b9c0dd880300da50dc8de843f02e24a8444d80db02ad200e1f48bae83770fe41f4937882f305d42e680bf009a06ec1349437271e10fc0bc8bae90032bbc1f4c269271d06ee0ba85cd017e0134134943718fa4e3c2228bd72a862e8a0bac5cd017e01341f484a502ea2ba40dd8bb487d319cc3f187b307d22b9c574853928e6442c27b81b706ba4baa1f4c6730fda1db46d98bc705e706048de41bba7162dea0bac6730fc61f0c3d985391b6651cc8858ae3036e0d7427d8df2817f01342e680bf171a19cc3f090ed0fd21b0c3c187e3229e211c4228add02ea2e4c32992af0bfa4e3c9ec816f0c3209ac21786e7067a0bfc92892371c0a02ec0db83e9170d05d602685cd017e2e3433987e3171605d427a8b8682eb2e2c56e914f09ee13b45c28b8907062dbc97c8e22817f36cc56e404d82ea02fc02681bb1282173432b866d0fda1db43f091370fd21b0c3f1914f05e609a4189813f226223b2232d131027e46f2179c8a9100620048de81fd04d250dc28d809505e6119430d43c1836e02ec3c341bb915e13fc0dd84fd123506ee48c88d882eb02fc2e686570cda1fb43b687e3229e05d44a081bb078209a47ef8fef29350f0633582d104e212941e04925a786263a1e0c6570cda1fb43b687e3229e066c1348fdf204e436c0c093c3130906ee0ba80bf0b9a06ec4a086570cda1fb43b687e3229e09a47ef949b25da285a0ddc5cd009a02fc0ba84a50376195c33687e90f0a19ac32e8a1118a613320ddc6570cda1fb43b687e90f0a1f8c8a781bb04d250dc7ef91bd21b606049e4932b226211140db80bb0f0e27fa0ddd54304d219747ef9555237905d605f85cd02ea195c33687e3229e06ec58b4175817e01342e68175094a195c33687e3229e0f0477294b88783276c976899482eb51ec0cd86570cda1f8489b87e90d861e143c187e3229e19ac168865d124a550c8ca82751dca0a6c40c89df13ae2bec02884491e86187c1e183c102ea08ac1a1920e924b278c7728b10842f150489740bf809a173432b866d0fc6453c05f82171282249446a93c311d924fe1e783d51ed2424cad89090924b250432b866d0fda1db43f487850fc6453c32e943712da249449a8445127e40ac4764925aa863f6c4764217817e17344928217255d07f632b8f03265502fe2e686570cda1f8c71c914f017e2bc44a081fd1fde250452b922916053fbe97683bfa7862aca0fecaf1128202fc02685cd0cae19b43f486c30f0a09a432e94370c3617e47ed843f0b9a195c33682690fc243b43f48765278a15043328c531652014422281fd1672075c8f585ab06ba0e5c1df4fdb84d2195c33687ed0eda1f8c8a7902b267e1b0258bca452bc62c5a578c5cd1fb62c5c95782f915e13f6e05f85cd0cae19b43f1914f25da31c4a5992ae9e2b30fc1228f3098a7175478a40bf894a02fc33582d1009a173432b866d0fda1db43f1914f04d20c3418982ed0302314c57c93c314e1314e134831303020c3417688b915f125162228ffc91734cac89881b701760b9c2fa8fef1e7205c445c8312817f129405f43e98f0e12e433582d105ce17d4a96835d07d24e3c45cc25b2326164e126823a87d3314c631831180a211141e14179870647aa05fc66b009a173432b866d0fd21b0c3c287e3229e197405f8b0d16224aac9178b0525e217f458b40bf85a24f0c898932b017606dc3c393990d024a4c711837d08a61a9c0788d1b0eb22a0c2238a7c809b02fc0268179128a173432b866d0fda1db43f1914f0b26458413491311fbe2682026c0bf0b9a195c33687e30f663b0c0bc804d03820fa2026c5cd017e013432b866d0fc61ecc76181c10fda1db41348fdf293501360bc85cd0cae19b43f187b31d8601340e08b09266212b486740bf8b9a195c33687e121da0c4405f93ea8bff0f5c2f240bf82f20c4405f85cd0cae19b43f6876d0fc6453c13485ff29064bb49e1902b155517fe0bc8311017e173432b866d0fda) (q (ReplayFast.packedGroup 6 0x249c223892a93bf3dfc1d48f80926f1124222893693af111c5cd49b793ae3d6a2becf3b136e15f24edc5c112c915f679f8f3c8af70ed409c45798af215ec2be90b88af341d42bc907e93af41d41d89078872300fc1c84215a08a3ef410a906a939f273c4eb40d7803a006406b49d79ec23d741d48f5e939f273c1db83b12101273e73e90848003009c0128000875f3e0c1d749b7876e0eb480946138c263e3a4dac3b121bd0ee638286ff07521c021dac3b9136a0eec1da8f72936b3de41db90b293274c8c4c943298bfa0ca24a0caff128247ec7bb49ad8706114a4cac5f30735264e7bc90bf076242da4c8c44508922ea22c6c4fd0b1925b62fd8a38928342b41d48f72877342fc7bb83b92161248619f88ff84920ce2474cdd523a922e61c480d31c4522be1c1913890c31ddc337484d909a1e1a42fcd3319ca13b4677484f89ee13c427f8a18909b0e0c2f9950527be00e44e795bb00dd212e8478d1713f521264c084ff152d200640084ff2acd20064bf84f3153108c611884fd09e62cea3c2c7b30f86442ca159498860711a4181834d09d51b1e27986c68d834514a6644659c6a2d8a1e0d32924d24d320e1c123004106ee62c836518cd0286a84931b24a1020e0508083037501360508083009a0f049db8bdb0a2604bc426884f171e03cc2e686bf0fd21fb4361876d08ca2994a0f826321ca1cfc30181c288cb020c02683c108ca063c44d80bb262111961e08083014201345d684fb097a2eda1e0c0a101060134255932085df14d496a41fd977613f44df41c3812a0bbc3604083809a12c404140cf84d24f42063ca5f09ea2982041c0c703fa02842e686730fc6453c0678083038613d41e041c395c648dc5ba4083814207f406380cf25821734026846526ca133c09786730fc638e48a780f3010613d457381bd14c1020e52f8b8715c62dd4a0581c304ee494410182db013a020a232d365258203cc173806d084e11940e481c72a1a0082232d2c1025e19cc3f6876d0fd21b0c61f88e904b60dec93c8f8b088211342248b8b10962124189830d05df05843f940cf8b9a028433987e3229e01341c180cf019606dc1778ae7136e4ecc27980bb1c462ef2177c4f909da26444da80d1a7524eca065c7871c1e032c0688dd4819f0e0c06787871c4606dc17784ed07832b9c91b8b7885df2b9491b8b76818f0f04050804d0b9a12aca298fe30a724e14a394083818e0bbc04143c183fa028402685cd095619cc3f187c30f664b04a29853928e64a3c88542f384c208620fec0a1009a12ac5d24179974e4f3207fd4972625028605080ff065e195c2e6866f0fc6453c3f0913705e64f0c5434175a5fa13ec23240ff8f0a05d405086570b9a0cbc13a80ff02f20f048a88ea70cae19bc3f091370fc6453c17681fc878302843c2832f02ea03fc0bc82750cae173440089e482f309d432b85cd22a20f048f040ff81420cbc13a81750cae01342e6866f22a21f8c8a784ab01fe030c0bc40ff945e195c2e6866f0fc6453c07f480197e231b23c2c1750142013425593b082eb028432b85cd02ea19bc3f187ed229e1db43c2902b065d1e1602684b101421e1402684ab08ca336a3c2c04d0956028427b84fb1a31119627a8cf082eb028432b804d0b9a11940c78175014201342558c6d09f6317a232c0a1009a12ac0c1cc6d09ea31fa0bac175113505f63c383832b7607244e740a1814212c402640a1809a12ac050817d0cae173433787e121da1f8c71c8183284613d487141838cae173433787e121da1f8c71c942327ad0286050804d11fe12ac2fb81730cae05f42e6866f0fda1db43f090ed0fc638e40c1942309fa26a440089d48307195c33787ed0eda1f8487687e3229e22e4a118465168d02860be88ff009a02842558183096205cc3408eed0cd61a9a0c1c6570b9a19bc3f6876d0fc6453c81587e121da060ca118b468307508ca4a40a1830605f42e6804d096202820c1c8ff02fa01342e686570cde1fb43b687e3229e40ac0c184ab09621e12400c8af2705028625582c901424c923c2cb3f09ea2d4a0c1c66f0fc61f0c3d9891a82fb0134258804d095605f42e686570cde1f8c8a7818309ea2c349e18a828307195c33787e3229e29fc9e18b0882fb23fc2e6804d030612ac490947b0a26195c33787e30fd21f848a7878521da200442f84fd13d205f443e485f8cae19bc3f090ed0fd21b0c4ed886110be31c462485fd282621f457d8e590c320bf4279809703152006917880092430134258866b009a23fc0c184ab0b9a24849f981730d021a9c77649218cae19bc3f1914f16124cac188c1b71e29060e02683110962060a188c04d09620c4248cc35d13250c4602684ab11fe195c2e6866f0fc61f0c188929912310c46634831118cd246e29c935b251e3b0a48cc4f518f523fe02684b1009a12ac47f8941283523fe02684ab11e323c427a84fb18b123c6a7d8c669173508c50b48af836e4c7a454d441289a3c02441c66b0bc5211e52584f5149d211627b8c0090532bd427a8af890073e644cb48019006200490d865d18d5209e2fe8f06900719744f148018cba2c42375c5f3241655ca1a3c2f9255d020e04186ea8623195c33687e30f86453c94c84f5068d0c0e23494de82eb398c197404d809a05d40ddcb8f16fa173433987ed0eda19645ed4175809a) (ReplayFast.packedGroup 6 0x134a748eb70fc244dc528928719a9294602f82eb27fa0a549108e4708bd28a62fa8dd500ce2da23bbcc0b181e30143bb85fd25e230243e68bee84cf0f742e683e5144e0b9c9338a290bea013419986570cde1f8c71c921d0176394c08a82672446506a133c66f0fc243b43f486c302ea506c9ec85fd0c32099c28a84fb18090cce1738333047609341998331232528a61f286810bea1934888804c944f0f7432b8ed1136224ee75284fb127526c61f2804d03221a94172866b124212c4167493b89ea2a6a425caaf09ea2b121eec65707ca1734026832f1362212c1ee866f0fd21b0c49d8b2f16721ddc2fe8b3325e2550c58c493b8b9a195c1f289b1009a212c33787e90d860f741978777144e550c49d8f72944f173433787e90d86251430c84f711ef17f45ad484b936223dc19785cd10962924597942d0eee4f8c5998a0386fa3daa425c9b111ee0cbc3bb884b06fa3dac7b9943114a1212e2e684f7109523de1f2804d05ca0cbc2e6866b0d4a064425584b9059e1d1c1758457250a140490f88f714ae412449c49b187ca195c02689b107ba4df249dcb9916cd0f762fa832f05ca173432686a503224a1c79d94e91276017c33782eb0fc2062487683dd10fa2ce24d8d37d07ca173402681910d4a0cbc17288f709f6266e9458b4692774a2c5a84939a5162ca247bca492bc62ce2425cf5d163d0f961f2933307ca020c2e688f70cae09d433787e3229e24e4352893b133613fc42593d30d023bbc54b499b87ca24ec04189390d4a173432b866f0fc6453c326899b05c617d4abc884a927724e42e686570cde1f8c8a788f704ea020c90d864d09f649bc9e986811e5a25fa49cc3e5264d23de9dc83e587ca0df47b584a50b9a19343358d33077a190c31e86372a9613047b0825b136219cc3f486c30fc6453c9b888f712761ddc40a89390b0a280a49dc815127523de47b8585144e1ddc5144f738eee2d527b5c5d528113d862608f43859e464a1f2c5cd0ce61fa43c18d330bea020c171866b25f60e24ade824d06ba129422983e513d60f0e22483c324f207cc0f6904687cb0f942e686730fc243b43f187c31a6617d404182e30cd64bec1c495bd040212946788f431ba64dd21f2c4a5136212944f5866b1a663d7c2fa92fb0b9a19cc3f187e90f06453c1ae8657265611141f2883e96bb2d743a04d338b9a12946998f5f894a4dc2699c6730fc6453c7af8d33130a13fc54d4f5fa78626c27aeca4f20922cba7acc5f504853d2e594844516713d163f391349e871b1c6704cbd8a2a186249dc32f140a2eb4772893a936732f42228cf49337266c4c093c313653d060de93829e7f10fc8ae4f3d9a662a6a6fec619283e45a2696c26918f934766d78b6898e3233c1f188d09543347455244098ce61fb43b6840914d62a849df8a7c8813578c62f94c71815086e33987ed0eda1f8c3998dfd0436102453f93bf155d1026a6395e318d9086e6968c711566337c101821b081250da6feca6d1832578c60e4d1d98c6340468e8d0497af2f845358dfd283d25ee33987e121da1fa436187e30f862f5c4bd45718bc615c279dc6a52af11bee0b686fa8f1b56fc3c64f29a2e628241f193b092bb47c4711495b9baa26aa0dac649036a439a47bc95d12b61ddc47b4e1984d23862781d03f1d853c061ba86ea86db0db422d4d83a226360a009c34900264462753cf95280d3a968ba8aa885c309f41704e7d89ee13d454b4e638eee30ba671c03919c538661308a889be7170c61b4db3817621326accbb709f62eb23bbd0e90eee1972426ce19109934ce27c84f712fd34a651d84f91ab5345e69584fd147533be4c684f9158d339651884f91aa1320e85b932f2165316651b84ff19fd314e1f8958098934a547e795d686bf0d7c7524937a56235aa3fac7f50f8e152a493c937124d304e8b293de97e349bc42548efa6d213bc4774b918cd2143ca858d93095a43da3a6cb910e9a49f25edc601283d25ee4bd8c6c97af2dbca0f8a6d155a52ac5594bbd8c322ea621f8784954f2ea427e84f3154d1cbe3978c54975f2ed427d8baa975326042778982974f13d46154b9b97ce13d45f14b9389f6304a176c2ed1eb257da5c7c0a30a112e367a29035076e35625c4c8bf09f2257a4f4cccd193a0f7465940d7890e035a350c96f0bfa25ca1c8c6a113d23cd206bc0d707212e16039903296fb11c494d4b1796de13d4a0c8b171ab92dbe5b785fd259516be2d78f2e85db30cc64182ed17992dbe6948d2c942b17f4697435f96de0d7c690458d8b1a34442798a1496ef57bca5982f105ea2dd21afc35f06c633e25b7c36106c63372223d0e1088d276e2e589da96c713cc27c8ce09677111462d4b178c023552588c5fb23fd2bfe8bb851109452bd62cb8a3895e30cccab04ae99ef240c407c900895cb4eb49bf938f26e929662f28a58936b43644da8f8e95bb176c4c94a878c1e2a1a4ebc9d717292a1e66390c48af717942bd4a8383221b940ea8b8308be01fe12b807e83ab05740af812903aa1b8a52cca2b0dad269624889a48d431a8407d80f91fa5277e52c89df075a0edc8654a59a1923df41d890c694734b0c7b58020928f3ca44a383b7076242640f99064928f3ca484d81f3128d285e2108893075d27fe81c8f8701f240424fdccc72015111e64e8447197527a67a58f40924f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54069903280ef01dc1f980eb1d2e01cc0698f4681d703ac156916b286619a43ae42ad85ca1934578956102b20c8412f80d3019a43fc1238dd504960ad43c6849925c615c2075c2e5065a55840ad80cd025901de45c85ef06ee4bec70585ef08d20ddc94988b91baa26941ad85710cce4bec34595050d020914172864d01d601dc6c384e306720ab42514077aac2373c190824700ed17be45c81dfa99a17ba075d2931172375423486810c9a0cb419395610f1a15c4333820d296203ac4d281df09c60d6a089c2c1031a044a3afd18304bd0816021825b0b9a0aac02180ed08ae08142a092850922091c26cc24b25c50816021825b0b9a0814155c175271e506a102c0430cd603b42f1845705ca1a940c8928514a2143c2ba8e0b002a04b47cb41b593360cba076c04304b617343358ae5094a010c12d85cd27624e3c50440af894a3ca2021c04d015e150402182e501da17d411d8243077a019c0d88377049a53341028e3a8363199c1c6834b049a09442d540ed809a19ac07681b125f60c143af41b1809a02bc23682aa81db010c02680af055603b433584530cce15042e6864d0ce61f8c8a7846d25f61a1434581b1041a06d4233912f29821224139829f054202ec06988e903be0e8c2808ccf05124e2459484d9128d06d617286670a82193419d829d054606d2236c38906ee199c2a0864d299a44848bf9037246a06c410640ed85ca199c2a0864d1c2606445c1829d0546093c0768685036b06d4651846d1f2d0aae057804305ca013433582ab25f61a2c3c1885f11de0cfa42fc0430cd6013405782ab25f626cc3c1c68505ca15043268e1303222e0c1e1829d194643d4a1e8b5702590aae0578043009a199c2a0864d0cd61e0c42f82ab11df063426642ab85ca0cd419f86831d2e0b94333815b28d2549c155834b04ae16aa42fc0430c9a0134057866713ae1e0e89182e51c2606445c183c3287a0a74a5a874902b600ec6bc4043815e150402185f505c6090c6d783bc8eef4eb4957937480871734021866b13d619cc9d6937515ca1fa42fe82610d863c1c79e45659e8a388a021c4a5008503b6352864d0d2a3ceca74903680ef125415a4043a64e02bc326804d0a82159407686850d261d7c0d883c3041a036403b80750086464c15589c48acb4c9c02686a501da1a4c2b283050675159602680af0a821934076868503620834160807701b2199c03a80432982148c07581de841b09fc9ee41df9472008432383a3094506c6333824f049a0834128904d03624e4c24f958e80ef03642e68ea900ee159410681df114e3f9c7f681f31e6903b605785410ae6448c9208bf0815f013433580ed0f060b9405785f50476090c0338a2706ee533412685e329a218dc514824f23ed0a9e69a8ceb257e217a057c2a70f0619ac02680ed05ca178c477868b25f615bc3bb83891baa0334057942891df19ac3c180ed05ca178c0268a510f1a23ba153c7830cd6013407682a705ca178c47783890f1a29442b783311baa4a4c69a939f19d6540c2c786531df51e3634283770712157c8ea42a785ca1a947098b83053a0a9c151824f0bc629443c688ef8ae2190c94884888f1b1a1432683890abe06d23c1c66b0f0617d447747838f0612ac07647838b9a1e0c33987e90d8627ac9b893ad26ea1e3413b85fd2bc6194c638952325e22612528c64d0ade18f434a4783894a03b21f2d4e900bd03b6335804d0f0629441f285e30fee0b94076818d282e1dda528c3e5009a275e33589b3858213324c8c5e325f600eca8b48ef9a3a4bea3c1c3e5264d1dde8d2856e87cb01341f28e1317060a9c1528ccb17060bac9b392d711dd15d60c8941d205912060778cca87cb19ac1f284810aea15c431b864d0d0a17d4321904d0bc601d42e681df100115d633583e50ae218dc1ac8d93199512061f288830ae90f96026864d22463ca41728e1303222e0c1e1943d053a0a9ca5a8749260a35e21e1c2c114d1044e076811284cf064435282e5124101361f283c3009a1e0c3358267136605e42e682670cd60f941e1804d05ca1e0c4d985f50902289c1be83030eee19cc08a87e31c72372c100823b04b649e44c889d6936717d432684ab222226c616782948f07099c4d881790b9a099c1f283c31362120445c804d05ca1ddc33987e3229e38e492880bb280e04543c184f7175a563452e478397925634530477796e613dc5bc448195c213dc57343c384ce0f0c5d243dd94ca4a2c53343c384ce0f9402682e50d4a06442e6937925163562199d28b292e3062133c3c3152e0f7432b85cd0cda1fa436187830bea099c27b87771a6a0d1c675426787ca0f741338a97078617343c185f529d2195c33687e1226e2944513837d136617d40268d1b0666289c1be82e50c9a19ac11d824d0cf63d0c2ad85e3090250543328e430c91289e1de84d72a591e0e7a0858f944e4f1a1e1c26707ca22e49498dd508d21a0454b804d05ca0f7432b85cd0c9a19ac33687e90fc21e0c3618a6b0bea346c1de94d106ba0df41bb84530bc6008454c84f70eee081c64f83c30b1e456254cc6570cca3a5411d89b384b626cc67a8c05068e33c24d9d2791cb226cc22285fd197129ae7a08a9914d613dc5384a999e82195c33687e1040e4e2254bc4a504cd289e27b84ed1531099e1ee865707ca193451385f504ce) (ReplayFast.packedGroup 6 0x283a205c65717750d961b28b3921f60d9459c84fb094a2d1a1b2c0430cd622641b286bf0fc61fa43d987c30d86102c197910b1d8600d49be84790b1e2cbc95985fd0a064bc47ec94988b1f1afc3f187b322161f0c29c87e90d861212205c20906ca102c9b886bf0fd21b0c3f187b305c61a949dc832f0a72442c1ae858f133213cc9458b2d032615922c7c7c3090b17f44a143658b9a08240218b3106ca1214205c2e308131a940c883e9a5160cba1b2c04326dd0a9e9458cf684174a2c68f4209854e573c1058b3921f6082c15384a504121734a4986dc84170a9c1b2820b0b9a1afc3f187b303823c9c2ab80bb2769082e1b284790416173435f87e90eca1f8c3d98653054e0a3c02183e9081206fc78485b321fa14ec29e82610e4a07fc41f81dd076e00ac7fd87188813173435f87e30f66194c0df85b3290243f429a84a70b9a19ac59185e50cce0984a0092750e490fa652484a509ee293a1b2c20b054e0d942e6883308110d969be83e90b9a0a3c35f87e30f6606fc2d98f090a261fa43b2873308160984a0093ff285a1c940ff86030f561f7c93b42a780860a9c9b98043054e33ec5d984b919f62b3c2e6904919890a9e2e680430d7e1f8c8a782a70b1e17bc02184a506c9163e15383650b1e12e42e68b3120922c821b2c5cd0d7e1f8c8a78364854f0a9c5558a9d094a1d722f7d4d72615163e598848589ee2d4a1b2cc0729ae2cc427d8b3e85571804783420b8b9a010c155820b06ca4e242f7848529261fa459c86c30b1d17bea498b5a86cb010c15585ef04160d944198777165e129c9f1942c8eef082c35f87e30f6620cca4084f7094e2c7a1b2c0430556082c1b295cf14910d9602182ab041613dc57b9491149d082e1b286bf0fc6453c3bb820b15391dde35f87e3229e13dc57b8b5326562f1a3aec4f715811cbe21e8b8e8dbb2a9427d8ab28bdf010c15581b08b1f098440a44a39dce472a155c4a505550d965b08bd31e822b3a155c2ab0086163c48e85ef09463c2426b836529262ce22f7ca67154a2acc32b83651cd9163e5b08bd3159e15c677193c289af524c5a344a38efa1fa4242c66f2926461a155c4a500860aaa236c40501221b72155c6bf0fc61ecc155846d10663c242568484881706fc399840b04c2087a242c485287e2caa242d4811f3911b635f87e3229e082c27d8baf27862cfa155c2ab0813573c1f4ca4b09f62922155caab054f13ec54e4259ab9e4ee210dd5cf26e1082e59893c317550816172820b1d5e0cda0d8cfa72b9e4df207fc1c1065d01361729578808719ac0268043015e03fc0d885411bf20ef41bb94cd042e476c14a41b1815e150407f83bd0bea1f3402681730cce1a7401d81b1071a08ec1a5824b03c616aa0efc2e724cd03fe07f85cd043602bc07f8a030b9a19cc3f1914f008601340ef866b05a609c4102421b8ce61f8c8a784a5054d08162a084670cce44842368273094a269424484530176250480241df895603fe05780ff0baa010c33581df0b9a09c41699061212e19ac16985d503e63de207fc0430cd602bc2e681df0a820134326827105a603fc10d940904b22d5c28782052325086e2e6804301fe086c0ef87f684371e946c542058b2212120efc0af040a013402181df0cce1734155821b283613ec20442ab8baa063c92a4259855609a44784205840a02ba07fd3671fa20fa407f4205809a010c2e684b10a82193433987e3229e33549be8c9716ae09cc47893d3286e39f42228a9a83bf12c499340eda9d64a02057c0af01da08140ef837d144d077e057820505ce17d40768043009a19ac0ef83bd2286191431b84b505a6096415b80ef049e37540338240840b03b42538043040a128c0ba8cd904c231f20efc0ed040a02bc02681df19a9128e0ba8cd91a5a53f217bc0ef0eb90a9ea81939f29ae163a076c205015e010c33586a709ae010c10285cd01da540c153939905e233aa076c5cd015e0814026804309464a4c45c8dd508d21a0433987e121da1fa436187e30f86453c71d807704e609fc71180bb134a3e8414483db255653e417b80ec89af17d417385e314a1128e33582050086173405786a709460b9c9338cd4894725ec33987e9162e13ec64b86c31bfa1cba1e0c32f1df2310a17bc2f70782209c62693bf17f10bde1978ab917d62feca528a74840b129425680af0086173433582050bea4bec2fa82f705ce448c25894b5132240ca17bc2e70bea362c93384b10a5e4bec925883102b508164bd84fb09de08147e89367292e4efc601420589f619cc3f090ed0fd21b0c3f187c308de2a845eb8205078252ac62f40af9e52129c05780430b9a128c33586730fc243b43f486c313d64dec9d6937515ca1ddc3d688c5235e2bec13682f725b221cc43844a3815e173433987e90d8627ac9ba882727590ce65b189fc84b30b4c12c4205953e3024599918118b903b65248bdb166502de31e8572815b19a48f78cca8087013402180ed05ca08142a08f6b0baa3a143e6866729a202b4127820d06e21934a6680b71f6102b6345868506e2199c2a082e50c9a2c94a5894cd015a02dc9638b84840b010c2538204855b190c26b8488840b010c256820483bf0e041b881de840b05d4a0d83e319b103b602184a7264e12b4021407787120ddc4744043808609bc33580ed040a010c03b804c81d7)) (q (ReplayFast.packedGroup 6 0x1d8e5ac84f5168918360e2860c8ebb10fc99c4339909e0ce233ed3db1abd16a64ba84fd1495123646484f511950f0627a917886cb2b2427a8ab2836b4fcc0da4329a8be2d6a170c5fd065d0ade10183652b190ace127824d056d0a4e2fe8bbc84cf453c71c894280d301a4956421b801a020a0dad2f318c9038e2d583cf0b4500362df800c814b17f443e832917521fe2006c5c70cd615344a381b50c9e00342fb80e309720292071c6730fc60a4c10d835d0f66442c2e38947036a193c00685f700da0b949db826702b20454071832b187e06dc73642678176099a149c9470b8e003433987e30f66226c05d821b06ba442c133c32f038216a210dc5c7036a251c00691eb0203129c22d400d8b8e00340c881b502020d7433987e30f66442c3f08479065e443c42f8ac509da1f7a080c1b51e8e00342e3814d128e06440da84a70202116c2144101836a171c4a3800d032219cc3f180bb08ce129c080814d028a034c066864f0d0a099c3328aeb0436495c3fb95e10526124422d8e8908450a4e2a690cf25c644f42fc845b0a0215f44ef89cf22b60a4c3c642678b8e00340c889470cd606340da84a70a9a433c23385db04ce224c22d867c84cf0b3c641426588324b3a052ca59250d0036335800d036a171c25e82cf04cd0036006867306ba1f8c3d9910b01fe155a006c5c7036a00344a38f4715d6033405d84a70a9a433c17288330c9e0fe409786730fc61fa471c87c30d86086c159878d0eba0f0443986570f1e14e426792c714ae2c0c139844915f6080c8aa82e124f236ec16d80a502ce099400342b38fc6194c3e682b28437094c71c82eb04ae4b8c248821b0f1a21cc3c7925f22c62c0a10dc6530d9217f4159400d801a0d743b1821a801b06d4253854d219e193c33585db001a116c36b83af091a57841d2400d8c6e191431e845b001a0eba419c0d328c91f362e3894705ca17f4419421ba406442c10d87cd15a121ce3c6875d0f1e13b45a847f7a01a192233ec423029a1222159c32f221e19f453a41b58b8e0b944a382b3031a06d433987e304de01b42a68fb3187e08040db92831c96056408a87b31c723b0c19785a91b964adc60c44d792b22d0a159c5c7128e06d4159824f04923eca159c5c7128e06d403685f705ca19ac2a684d7113601b41078309025e0aca26bd50f0d390ace15985e507bb0f541eb91ea856703cc087903121563f340b082b3004a3de20dac3dd036a171c0c6887309ae1f343fb8347018d21ce19793b7292623445578e0514e90f760da83dd10e60bac95784d78eba13d426b4873836a171c1ee894705ca14e43399473106617f448e48338fc61ecc885835d0fd21b0c3e194990c32186c1ed843f04b61084345833a89af135c55943dd865e20cc42f41b58b8e251c0da826f1f66093c5c141b58b8e064435282e5036a19cc3f1914f1c72443c4b0923712860f7417c9460836b171c0c886a505ca19ac2a69187065e06d44908e6510e60b3a4b0ca750fee29e24a3c0fd036e52444a34959803e4ae24a3c0fd036e3fc24a1d2511bd648fa3aec75d16b523be406950e8e3f1c7c92781548f1b1e345774833865e20cc42548c5839a03f2439c4c7219d171e2e3808290e3129411845c78b7e171c43988710cae23ba438c87310e2171c42488c50a724d6c1ae866f0fc6453c8a487dd04ea23be5e684f9137d231643985c7299d21ce2528871ab9e171c166485fa9262b623c6d49314cd171e35f88490f1a0b8c3f485c70bee32c2424d5cf065d1e363c686bf0fc243b43f1865309fa13cc3e687df0a724d6c1ae87f727ce509ca9a8a408fef1afc3f187b3259a290a3efca75157629941038aae8f9b1afc3f187b310660cbc29c8ec30f5b194c2fe89608f1b1afc3f187b30a9a4934761832f2926262a231c09708c51e0e32b8c990411171e2df878d0b8d18363068ec28b8f171c3c18ae10cae08240db90fd0a720cba3c1c4ff0f051e9621f8f208f0716fc3c1878d841206dca484783935216fc10481b70d7e1f8c3d9855706c252449dc899709724dc212cc7e30fda453c71c876d0141082612c804304124dda038c0710d390966ae78f5f04b11dde5a98959144a3b945e3475da9262b22392c84909f613f44bf47198c962df2106c54904191b1e27686c68bdf4614895458f819a3e822aac3ab1c59140e06992a686cb07142aa421ba216480c6b742098412129412c42098086129450740fd8b9a0d9402180fd0412573c9b9420986ca573c25280fd00864cf207ec36500861afc3f187b301fa082410d850309ee1c62281c6bf0fc61ecc8a092cd185d086e35f87e121da1fa4361821b09ee33dc153c5fd197a4f6210dc6bf0fc243b43f486c30fc6453c3298ced1a9e30ac43e882707c649447d384f11b9a32dc6a680bb200e34c2104c0fd0d7e1f8c71c914f0f660d9410482e3008619ac3528191054e140c10d81c10e321ecc761855706c212e45fd450383221a941719251017654540aa8115247e0bac5c182332b0e12e452c42a78d7e1f8c3d98365054e140c27d87188a0745040e08ec318310a9e07e81910d4a08241718043054e13ec105421ba51630d207ec0fd0436010c9bb40fd86ca010c2c785030bde573c07e4719a282070436ecec3181517be23484b91e8a31242b245b38a7212149ad458f86ca010c25e8503ab9e) (q (ReplayFast.packedGroup 6 0x4a94095814f077a19d41bd92570bc504ae00f87de81931f74798401f80da0b9c2fa818f2542109400f81591e2a071c095401f803e063c8f583750192182a0c7c1c309aa007c0c7806d05ce2a6c06481590246126c45644d5803e070c78a806d05ce15a45e3950d1159070e00f818f0385007e26a8529003e007400c852d0d6514a626a806d05ce17d432685290a624644a72452980da17d421284d505ce17d43268dab2af214a4a548bc70d39070e0e18fba8c172f1c78a44d583320f7626a860b0ad247ac4b5819103870f7422d412b8256109c0e1496b8c161f7e03682e71136166405487dd978e109c096460b85ce01b454f44d580da17d45b48fbb05ce2a6c26a889b0152166226ac4d50b8b09bc7d944d59f7619341738221049e0934a7286b506624d0a24dc37b08b5038661e80e11ae108460db876d205105ee0bd80bb24a21cec8a792090ece3edc484417b80da0b9c44d815902e21712070cb6501c23234178896b04b6084491b92e10c16453c10081150ece13546ab849b19fe05ec7d987dc842325ac0708c8d02f608443eec26315a508460708c8d05e208444848e390ece13546ab896b036e096c61f87dd19fd08460db896b04020844569817b1e621f7a4b5c0e1191a0bc418687690ece38e44848201036e05ec3ef8f3115a6080c6b647df99fe1f7c3eec4fb19e113560708c8d05e244ec4b584ab18b1126e278849a82f7038464682f116ca28dc7e2896b0fba4944a21873b02f6482426a8d568fbb12ac4bd474385e201b43a18767229e38e492892e5247d1d0ea7184e102e2096c2cc8c3f022a4e8a26ad23f022a045c24dd50b1a85038661e849b09aa17d432682e301c233ac51b40e19ae21d0c69380e117aa0be424d84d50bea193497a860f1de24a1c3ef8d57168233da3a1c49b09aa17d432682e309de350c79d874289ab358c6b6853901c22f5413e8d71116e196c17c869b0ff238e43e187dd293211741ed84d51a8613ac08a923f16c91f3613093c3037a2d7224dcad301c22f546b68c3d1ae222dc32d849a89d306f49e9826110bd038607082c109d2355c3e684c118b313d469347cd9aae33242f184490b9e116c85f44e9896203865b284e91a4e03843a1c4f51aad03863e68c3d24a21d0c37e8c591a861f344b586690a1e12b466490f700a2038262cccbd09d31f342528c5915a6355c61e8b6524a21cec90490ed0e821e2c6b884ed1a8635b445b820309d214047154c59894a355c3e68c3d18b22d9492887410efa13b43ef8d431682358c9668d6c8f9b33d46ab87cd19ef13b46a147cd99ea1f7c05d95931a4e388c1ae8cf51aae0e0c1bc8d63035a33246b687cd1ae133d6ac98cf1894a349a62ccc59187a35b46788ad317fe2d92678ca3716ca22dc6b682e30bee33c43078edf19d533c661e82c112d602f492887410efa4b346b1864d19d713e42798d571e76350a667c5dd199755bc8624cbd89de349a4fec08d0fe5251e32685730d0a192207fc0ff221a251a477d283096623bc4fe81d091df23bc0e64cb1802e55a2284c4df0a11327e25981ca99333264ab881c114a93266ab88acc992f19ac780804298e3173430f4c65836e1baa62ece0f211606dc2d694ac989b09d417a9444989306dc07e4c4384ba2f5a604c1c116f9301e2e1943497ff09845eb461d8c3a0ff42f5449b89360be48db479b83824ffc39a91290f364f4c3128eb297f309a49ae4bf18b9a4a725f7c5cd271d2f5e0de86a984321aa4a6b4a8584d209845424bc9965248dc5ff4bc78392071c01040018002014a5dec97305f2244a5dcd05f1eee07a483c4bb38096016c21991d68917101c1d4c3a90db21dd48e9834305620da42bb848a975f50ec58781bd15092eb62e994d09757010401d869c9753093485d4b8fa9223fc25c2cbb909ea2f2a5bec2690ed12dce78b95848b5f17ec2d74b638b9e41ba5a0c06d084e11a40be95bb1f552cce3528de2964b234c10189128a4b2c94a428e32846f00e47469577046e1492595c0ab1c952c9621583fb0f552c8e4068ea6963306640ad4af1808a012c7ba40af815e2bbe1c1957295cb1e1c0574ae1ab2e234a21cd075087241ea562c04915892b26175805e958b06848d14aa185ce51fa099c133203e04cc7508fd6953f17d434e49c5a99a00844e2918514cd2a76899922a9537544401081c9029d2a662fa81c900d62da217bc669299a0bdc0104a978bea07241c492fa94d717d42a281c70ae529a63408fa4909f19a442749ef93de32a2533c28125791d3633687e90d861d32532ca650a8a422a532cfbb231a2d02530c0cb008528a62348a2894bb1afc3f187c31c724f942fe850109d129461c186ea94531a04327936d2795289e8e382ac9407156c15649fda46250f24ebc5f329e5266e519899b16c126fe1ba8387299926ce3008d689337030c6914999aade177482b499184e228ac2f2905692f7349c0618a3692c334ac27a8d5a928f07040df8a468f4b33549fd9347277a17dc03681c10f4a570a24ec7cf093a4b42468c245187d0f061e08aa909fa2612465c1bf0382211a464c1c1037e2932439c1bf0382230a42fc7410e76181c904821f261248fa427c2812a391f9e3f3846a906745f41fa433f8d161a4c19f473981a61ce424447f79abe13d469747df9aae13dc67f47cd88921f3a3c6c3631655) (ReplayFast.packedGroup 6 0x43c42fe884a817f2ac427a8ac6814b0294a7e88471276088405f81b7119644fc2f99553044651741b240bf84422df41b240a583b206d40918f15003e4a0c4ac80a5004217dc17384b300d2116c2658198814b0764091801f1e2a4a0c4ac81b7014a192c00b81a7035606a47d9825b017e2c5ca7a94532642170c93240bf8c964b1a052c1d902463c5414781d903b60bb400f82e7036e256494182f5014a00847ca84b3022a05c479b87532252204c8a580bf161902960ec828f03b606dc17a82ed0bee007c0d38fb304b60c448a580f518fe170c32d80a4862321a4194832f29122d4a17ac82917362fe461941db89ea0a3c0ec8b7703b60ca407a817b1839076e32d84f505ea0a3c5bb85f703b6170c0528c6c83b713d417a828f03b50bd60ec801f05ce452ca2b8c150e862cfa0edc2690b86076427a8b7724c61d9c3b587b30d86076c30f85390a2a46b46ae42e9970e13d45c54241977613d45e641db8622154a0ddd44b26f9048ea0d81bb1f4e17d40918ba505d248b466c85b903b609043a542e982462e940dd8fa707821a040ec941b06b20bd47d882e906a21c6217ac2f503b10d66a0d8123174a07641ac82f5a952140417a4359824606ec7d383c103b23ec41ac82e985d20e321acc63b0d02192ca5b412383763e9c0ec8663077a048c322828105d20dd41ac937c86eb1a040ec929f0bea19dc2b643598782008434081d9253e506c076834b0a020d640db8569246e1cec87691af231233621acc5f50cee15ba174c2e700ce072454f41238c96198c1e082e706b2048c1ba82e912b50f0653595110bb23aa21bac1c70392256a1acc66305ce192c1ba81c71f2a0d644d543758c96198c2fa868106ea441c6bc85d92a2211d4908437585ce0ba60338a9e8377506c1ba937d07822e6c0e085c3246e1f543a081bb0d860ba21e0cc0907790dd6a0d937d03820dd4a2c8174877b0ef45c98c04877b13d44224375838218843118dfa85eb46b447842e989ea13dc28a8de118a9090617c82f5173506d60da916703b233549a3823505e2007c45482e700da17dc9de85fd05d2080412081b728cd0ba629c92a90c463ab2164c24b04a709447d94235a15e5012111cac309ea2ab2110ca6d09ea29c20ecc1d90592546a0ecc22103b24c942e383cd26a21a0499393c1044651ec7d283c1180e170c5b94223aa36088496092e704460f040b993272a36088496092e704460f042fb81d9264a4f043fe85c31e5d088e3ff876d2a36088424792c083b3088c99385f3046a0f34aee93510d02222c0ec8fa504a60f02164c5fd278108d6a8d8221258208d417c95dc846b0884960951b0cb608d443e93c0846b088496087fb24c243a2111c221044651ec11092c10592546c17a93270be62fe48d481b72aa62842111c0830799088611083cd05d208841e6823504464c9211ac221079a173499393510c9a1504a8d823504c20f0495286c116ad0ba6a8d8a1107c64f0216cc38729e908d69c793c08447573c164422184423c4411a951b28f60b649924221846a4c94325822126a21a0499382230cf20b0c34a947b0bee4f041e094870bfa546a111c2e9046a4c94a8d837504460b221bac3c104c208d499281bf04e2073482842e9846a4c949a88681264e3e94a3d951b05b34f042fe946703820b2211ad3510d02088499385f32a36222ca3d8291142208d48d442918be6198c3258681245a15044df941084f74f4c146827b04ba1db439393f50e7e0a440ff42d7837a09743e887d30fb21ccc8a787230eda087c9e9828d03fe4fd439f827b052303ec0b086ef09ea254a110c22128f60b8c0ec83c12bba094e5ff93c08447577413b83c127760f3478885ad28924f02110c22102e60f02110c20f05d1076617282c883ab2c2427a8b0c83873f8449489ed017a2c6a0c7ce9b0233092c33d401380b6004a073d4cd0f6d032631e801f0bea03247dd94d10ada039c5ec841b08be1c1430b86d681cf1a041fb807c81931a0400f83f90bea083c064824d01ce08842b48225049e09446c7842907b6447421f872923a21bfcaae845f0dbe076421d80310a160462073c0c90d0e190431e86350c7e17d44a3837501ce2f0412140e78d02460c20d822300be1c1422f86150df1032631e92a50d0e1a0400f85f501920904717875f08c1032634386810c7a18d400f85f50ad2032411f8d8f049644740ec8701048e557400882490dee16ac148857f05ae477a064c5690d02007c1fc820f0192039c8e7910500be1bfcaae801103121c6c12b8253068a39348af86f70e1a1e42073c01f17b217d42b4820f0842039c0ea8681223a47441ed955d0022117c3828729234e1bdc0ec842d0342095c14882d702ce3a42073c01f03850326095801f0bea083c064818f0d0215a4210911d07b6070c0ea91d12aba0044148870501ce1ca437b82d7085a51b20eac25503b1070e5ec83e0831f1a042b48421223a2f648c2881d04ae457c129818f1d7e3b1c72291c31d7639d42bf809513b9063e16c915e8257075437240c997b2473c02f955d0022117c372818904ae057404981d904a617a421b8ac50ded007e32682e700da007c4eb801f11360b9c2cc80a900da03240958683003e226c1738599015201b432688d1178e0dd4213935f1c8645f2095c683003e226c17385990152193431c863b0c6e)))) (q (q (ReplayFast.packedGroup 6 0x60a0edc01301eb01a46ae80f50652310c7f941d5802607520bac25d037a1f8c3f68733229e09ec10f40bf80d2004c4788175077a310c9be4013817e01a400985cd0cd60b7c1de87e3229e535c9be40bf817e004c2e6806904a61afc3f1914f04220766af1832e817f09040ed922f0a82076405f864d00d2083c15990f329ea116c95042b3817e076c2a0922f0be6193412080130ae6325c16c42418026173405f806905820acc06381bb14ba0902159c06900263d0415942c18582004c2e681ab1aba3b3499042c1802601a4160832f0ae24c82160c069002617f4194857104810ace034832910520be413e832f04f3080c0d84253a8ae573c194421180d2573ca6b812283b72c5c009806901c7173472a94348027004c3b1801326fa076417280bf0d02222c2f980e3002601a419781db09ea02945a941db814a2cfa0ddcae709ea2b8a071c829002702fc34081d905ca004c32680e31f7e1a8c35a83bc81c7004c0718961036b2ffc03440e383b202fc340864d05ca01a435186b517fe05d2009c01301c506c62fe82db1d5a1d5c310821081c7038c0348bff0245038ea318d4e8027076417280bf0d02004c44580691f7e25842e18fc8813f305c27a8c2c8027170c03481c500263efcaac8960802701a40e2801302ea55641de40138d16004c04f80e300d20714a258261289e031a071c069038a06ac99081b109ea355432f93c304c21d047d4877d0eca1b0c1b1855303f650d465c853503ae17e407141b1835601a40e281d9025e34649e182610f9a1d047d4877d0eca1b0c2a981ff0c3e14ec224846c813f01a40e282c3221e1f4404f87410efa3b0c2ab81b11a4a34642eb9297194d06c627a83631aaa175c65c409f83b20b9491b82870c46027c39681ab983213d4617409f9f8652fa009c3f900d2083c34581c5017e133c2bb88970f621ee43bc8745039a06ac0d881bb03b606d47888287051a0f3c1ea809f04f2417482d8af11f6a00cc00941dba78601a20dac0691f26031a0d8c069038a0b0c91b932d018d06ae03481ab05864cb499041ab83b201a40e282e50b023572063cb7509ea2de205fc0bf27f601a40de934703564fbc06385cd27dd06ae034820f03560764172888b29de4d4c00841aba7f601a40de81d905ca083c0d593ef11164d4c72d8f91049e53920d5d3fb00d206f42e69347018f52b411a40bf99aa01a42f993bd115208d4052c261037e170ca274069836201a49f780a503b206ac05f83dd062222a2034c1d9014a06ac05f85f707ba06c4063862b0c5e09bc7d98c3f04a609340d381d100d206d45b58b172ade3c8a0dac62f201d031e0ec80c7014a1a040d580bf00da17dc172957903b606d43228637056617120dac1d9014a02fc0d585f700da031c34082e52af2076c16483dd036206d41f5866929ea3c5413780691f6609348078b6b162e332a0edc2c1064e0cc455041b5818e02fc0d580a503b206d431c864708ee076c110c26f187d076e0d580bf03b24d7c34080a51c6e069c2e241b5a6be0d5c340826f0cd23ecc61f81b300820db40da40c7818e02940ec81ab017e0f740d893ef001a22a2063c0a503b206ac05f83dd0362031ca2b800d0fed031e0d880a5018e00345c2865b12c23efc17c81db022a488c3ab82118ffe21f20edc1b1170a07640d580bf00da02941728159017609bc7d98c3f040206dc7df8763153a55d2063c0a503b206ac05f83dd036251bca2985cd0ca619b43f18e39018e048e5d38c14818f1a042fb82e505f2487c28095752446080408a8fb30b32139c318832a817f06c405f822103b6031c1b282f90245076e11081b1017e02942e682110582123442386731df21fa43f080c10d8643b455481db1565084642380a503b206c41b280bf0b9a1afc3f18e39229e08841728211031a250c175833504b64e3c425421183620d9405f85cd0d7e1f8487687e90d86194c110848d1c0a2aa40edc2a7109506ee35185df237d06c60d881ab014a1a8c32581d905ca459c34086b5227e088442585c3108e09dc4659446836307640d580a514d20f7445485c30f4906ae052893b03622e9466a868103b20b940d586a31dda3e9c0ba85c3037506c666a868103b20b940d586a31dda3e9c0ba8f11077a16b4abe937c835750342e682df0fc6453c1de937d189248da052c211077a02940d581db04220b7c0d887e285bf19cca06422382b2080497b41b1a29e50349be9237036e010c0d84211814a0b7c10884f503561d8c7df82770446076c0e094471a550b7e10880a50356088c0ed82df03b6088c27a82f52b9e2c2217ac1d9187e096c17a4211814a06ac11181db0422356c7df957d0ec5084605281ab04222f9c633822303b62c3463f91f908fa3be2188d5cf27f5084605281ab04460844ae788288423029410881aa85bf06dc5c7421183b2076c16f821116b50b7e17386bf0f960bc43f187ed02e238e43b6859905be0c32111c1d9003e076c8a5946f044630ac1888b5285bf096c08a82df1f650c460ec821184ee19cc77c92d304221fb2111c4f503b2007ca37914b03b6088c33987ed0eda406460a80bb1df22cfa111c1d9003e13d40ed8223167d0bd693c82ed8a363762111c1b703b2007ca378c1504ee4b4a0edc1d90b9a503400f85c328dd06d623a94c9004106ae05280bf044253f41b282f10247) (q (ReplayFast.packedGroup 6 0x1c4438786cf23ea3a8c6f680631e3a41f41fc92708247003c0978513000e041424a907b1eb630ec83c852d204a058c0c387110d9e060c75140e79d46021416240df9b4208f2063c4391701003e00780128133249c83c40619cee39e42ad8497015500be36d808d008a015c1fc90450b7a00bc0598fbd20fe106c4188a070885003e253806120f20264255806120f2121c83981bb08f2001c4958f5b005654ac36586cd233e1aec738836720ea003c2488935093241ec28292151ffd0266243840520e5018603084a708a501861fc8479000e39e42438f5b20e600ac2558061013241d478e8e710ec21b4c75180531f7a023c6bf906c81330f2c22d4061a0e63d6c030902480eb0d2421991c11d450186046845b0056001c1d383cb00a641d436686bb1ce1001e030907902464094079852d032e048c812806120f214b422d806120f20f4483983cb20ea0d0c1eb907d074e048c81280071f7a3d6c04280551d0241b4124807520e24084125814520fe3fa42aa80f702de031a03ad075000e3ef47ad808500aa0924838824b02ce41fc2bc89c0800f3d6c03090790132104483b841d07f2048c8128075028e40840a68fe9013a04bc73b8e7901ee3ffc9038151092a0cac83d906d086a137c047800681330264030907908a6018483c83d701be338c0f540df80c241e41eb93428133048c81280610a5a41e203ac06120f2048c81280f30a5a065a030c0f301be048c8128061032901be25280d880c3039c28980df013241d42168061087e3d6c4db809102d201d403783f90076113c83982510f3105a673c8e7701e6048c812806101be039c352880d249208cc8c940e782464094079819701bf026483a842d0096018421f8123204a03cc097814d028e3fa4810809d1eb626dc04880f71ffe037c0cc815101ce41cc1a1839900ae1af20a8c169092a41ea073cf5b012239dc73c80e706320cac838850720d64d0c8c985691e25037e0308123204a054473b8e790a5e1a5406f907301cf00ec3e0841f1c16464a06fc061024640940a390211eb6148c83d852f0a26037c83b84df0a49037e73c8123204a018473b81510d2a3d6c048814d1fd2051c810809d025e026483a842d0096105c1148b2320d6464c283824920e1029e83a9545230641da04cc061024640940798e771cf202647f48def029a46842fb924881333d6c07b824080c3070c0308fff008e3ef40458123204a03cc7ad80f71fd209248388099032a066474e812f0a46408483d80a3014d026607981ab20e6070c0308fff1eb603dc7f48249090e00fc04c874701bd02660e18123204a01847ff80f31eb603dc7f4824920e2011c7de808b032e04bc0a290210146026483d80a7885e029a04cc08b092241d421680a680c312647de8061038609740459075009603cc8bb8fe929da408409b80f10132092483880a78a0e0a42030cfbd035641cc0e180a7056604bc7f4802d0116015421f8f5b008a126424a9075136e41ec21c8da520ee0d34122824920e2039c0b780410f12085403042b39fd2213c1478123204a03cc0ca8309064241c40929021026e1c1c148c24520d509ee7ad8025007e10fc1a6834b20ee41d44db95b32235029e0d5907301e6029a109c499136d070e8c981c3035641cc7ad906d042641dc1a68e8100820f542b481cd071e48e47d94213838604bc7de81ab20e63d6c836808b1c9e1b6430a934323a641fc1ea85690166177c83a857723b1070e07981ab20e63d6c836843f0c2a185c83f907d016626dc1ea81c31ffe03dc7f480d70ad2464a0e1c3d5024640940798197014e3fa425281c2814f029c90c41ab83763ef40d5824920e209747ad804501160154109812f11f61b543b7824504961e2415e906b20fe05ac0b3907b0f7a3ffc810920520ed084e0798123204a0924838825d1eb60114203808b00aa084c3cb87951c8209141258789057a41ac83f816b02ce41ec3de8fff20420c9483b42138f56144c0cb41ab9eb63ef483681ab0eea3d6c8368fbd04f606ae20386d90f52185410981ab20fd09ee8368f5b080e00c48e98e81232609ec7f482911ece41d473b8e790c2a41fc083834108e2125c1b4854d09ad0a4600e861520fe041c7b3907484f703dc7ff8f67093241d212ec43104a7092c83f41239eb605c48dd849904ba05c409180fb1fd246ec0799021087241d483d8163011a029c02b825284bb05c4091843920f6058c07d8fe923760234079917b1f7a41d402a80a704a7011490c818320e6475c128d1d31701090624c8ffe846b10ac83b4211a0da185483f41d5827a308c91e41bb876e3d6a0dac61520d906ae128906a8307126405392191e39048e24a91ba81eb124483d40c7a0f602fe24a8ffe813f37dc6fa869480d314e403695c3087e1272009c241105201a404f827527a6027c0098241173606ac39d90ed28463fca04fc09f0376027c03480c7017e310c99040bf813e004c174409f813e4ef411a81b527f5027e00980f5013e16b405f806900260fe40918b9b035609742fe861b05ae20a2091c18300d20754108409f80d2083c009827104823fcc0d58069002602fc5cd825d17de17f47df948702460a443078b3d013d09060c181d500d23574108c2f103b7427419741d580d20974034820303b617f417881b10c464f520c1c06903062ffc0ea41838026) (ReplayFast.packedGroup 6 0x483b800f1fd2001c7ad802700a600c4aa240539eb641d40029025136e011e1d9961920f900c63bf872b222a1b4c03c923a801302447ad4005800a01147ad4005800a002483c8519012a000483b843502c6016c0078fe9000e1fcc09781312042002483c8095000241dc002843502c6016c0078fe9000e364c8cd8ffe8013002401890751e3a014a018c00120ee001421a816300b612640178fff222a011c018844280a700140b1800120ee00c47958bb2801300140048fff001e3fa404d800120ee10d40b1805b000e00c471e400980a6408400484cf22d5002624c9075000241dc0048f5b011a01141d38061000a10d40b1805b000e27f431685131c8244641fc845280a73d6c046800f1fd201140009077000a10d40b1805b09be37c48ce844280133d6c0009077000a003c7f48007008a009c046805300121b2a030c00f1fd204bc09e959d1f7900b60ce94e6800b41ec2488005136e41ec01687f0800b001483d4031811a3d6a002c49120ea000483b800f000a3fa2016c49120ea000483b800f1fd20e9c002c4952a8a02047ff40018002018c07a400180c23ef40009025001e3fa409e802d000a41cc019800700620fe47ad8f1d01cd018e000902502c601847de800f1fd204f40168087000e0f2c24c802f1ffe1bcc0ea91f50a26024c22a406180c610440304081a22e48f2031c0610002409401883cb2b4100060008fbd00c21044296845880c341e40029073000e018c365806080c70014839918b233e3d9c05390748003017402a800520e6003c7f480071eb6021400083530922126483d8fff005e026c0b691151c7a1b4421e8ded20fe041c83e40019eb60014839800f1fd2001c83a8f1d00021b2c8c5919f1702020421c923b017d001600280631f79013e0278052805b41e4045800f1fd200b40038f5b013241dc1ff8e4f01ce1b644db91b9014f1244017907a8133018c83c9073000e30ec7ad402f801e3fa40038499005d001620a9319082a00ec1a680071c52001441884ab2b420262002d075007610546d78e97069a003c7f48007074e0f441ea84a71eb641e41c980270122544402981210d96462c00280a71ffe1254a544063800e015403183a7078e0f441ea90751eb62bc483c907d01223a8c21686cb23160e742bc80051ffe125408e907a80c7003c7f48007018e018c248849920f63ffc0b6923b222a1b447518f5a818f04147ad9075018e022c003800f1fd200b402986cb000a3ffc24a907b0096015406f811d84ae047206fd075000e003c7f4802d0116014c365804b00aa41fc06f811d857a41c206fc249036900160038005222a003c7f4959b20e2095c1248210818f10fc4db4063892241ec03183a7018e447c26780df020b588483c40df801e3fa4003842f09323ffc37d844b0a3201bc8128fbd028e36ba063c40d082a41e47de808b085e01bc1098ffe80df01540078fe9000e026c0b68e3c80c73d6c248800f1fd2009c003902100de0fe4206841520f2084c7de808b1ffe04dc06f806280df373c88f40319eb600c483a800f1fd2023403786cb0da2462c3898105025e04f47de83ef2b3a138c8398f1d018d041622c80070a26147c0c3816320f501be046800f1fd2009c0038053074e115a018c00f1fd2001c810809d026205747ad8027011a00c4388870f0d9e463c029811d00de3c72018cf5b011a003c7f48027204205740988007030e144c22a83a700a61b3c0184093801e3fa41fc84111c623ef2018c00f1fd21c0c358803120da091412491b48063003c7f4809d02ba1c0c08e84cf006241fc049911d20e9024e0ae8057009610ec1154031800e092c12b906d006241c2037c4cf220500c604986f0805f551c7ff40258c2e1844129906c801f003c01284b100dd00960078513000e04bc0128fbd029a052c812902102ba00bc839803120f202540c387110d9e0186a958f5a806300bc83980251f7a0534812814b204205740a9800f025e144c0038e771cf23d6c015808d030e1c443678053074e115c20e852a805f00947de814d204a052c810815d02a600dc097800f005e106c0828f5b0a26001c73b8e79011a061c3898031208a07cc83687e50a5500c63eb841b1cee39e4aff8225046e41b48358439225900be0128fbd029a40940a5902102ba015c097800f0a26001c83c8095005e41d4025842d0fe500be7ad80251f7a0534812814b204205740078513000e04bc83c8095030e1c543b987110d9e054c73c802f2ada41143e092e90062338c9a183c918f100c61fc8415046a113a017c34b004a3ef40a69025029640840ae800f0a26001c0979079012a061c3898037074e05441dd907d090e14847a79527057201840178020804b003c0189073004a408405484b1243104161e28456804b048c8128f5b004a0214018907300ba003c0978513000e045459a81570e221c3c34686cf237247d47518063074e0fe40a8800f000e147c925907b020a3ffc05190d082a314cc24889b682473d6c012803120e600fc097800f000e051481081231ffe14b483c827b0426039c1fc8e288247001c0b281230a4e41ec11e86f3231e558c26784df220641da091c0a302ca001c3df90791eb6009404286d51c9e018c83b83f9069a38a2018c031010a3d6a018c00f02463ffc018835d025e144c0038f5b187641e429690251f5a))) (q (ReplayFast.packedGroup 6 0x17345ad86bf0fda1db409386591619049e2a08127133e13fc2798b2f1692004c54c8681228a56ec87741278b9a2d6c35f87e90d861504326801f165e0cbc4138b1f0baa0f7c36b94c082472d545ad83e3065d04765ac85cd16b61afc3f187b300262cbc5ac84a7163e0d8462483d281132cbc47b85391c4e011c58f4033838a14e413b8203246e4ad472f87410e7600cc303878b24124a2410c85ed0be224240448137080610dc0b391e2821f22d491b41078026129c009811d095230c408381b714a2010a083c10715f212a46188bf50ba2043c61686550cda1f8c8a78123051a02ec08e89cb109a13fc6024123823a007c60284a918622fd42e8810f185a195433687e90d860aac619410795f212a46188bf5020e043c6168a7104c2174432a866d0fc6453c53893d304e61fa43b281fb03fe075c028890b02463ebc5f341239216174432a866d0fc6453c9e982730f75043e2548c3117ea174433987e3229e2be42548c3117ea174433987e30e6612a4618811d0a82031c0db81070cce043c143827322425712087c4a9186204742a080c7036e041c3338bf50ba20a1c1399121183e13c460285f30706007c53882610eba49e2083c4a918622fd42e8811d16f2195c33687e3229e043c6168541020e031a087c4a9021d04861348b62823b01d46188af92b9e30aa087cc311cc62de2084c4c30025041e0db932b15f1041630085b527a103d6a28861a81cf11a42758413060503966d68f0b075a3bf206fc2d3232d031e7078042818b194c33687e121da1fa436182a6817f131400940b38952001a031c0e511d6031c07288eb00c6239406283f9070617cc05992fb017e039c07a88e109da037a07ac46909ce388c9b6930081cf039447588ed0ca63adc3f090ed0a024f6419740e589520312063c0c7018b237c06284fb11b9031600383f911be23b447580630ca6239405988db25b61fa4361832f0bfa03142dd40758952004a031c5bf0cd60cbc031853911da01d45f882e3036e51e42fb80fc80c723b447588d9065e17f4031407591d6194c03a88c281bf129447140c7818e129c46d40c7a1d61fa436188dd0b960cbc41388ec818b007c46185cb283e186446c844905ca238c20488ec817f007c46181d911d902ce46e85f3016648bc1bd88e70caa1d3419740b38b9616d42df88db11ce48bc47240a7807a55aa04ec2f911f9026655382311e822ec204ac38306f21782049ca7715b60bc4544408b8cd253da043c64d262d013e439804e8103326483040698bfa17dc034407ba1160e0c15640798bfa342201bc0370152052c06a4075a6960cba037ca291c1d018e02588d680c30b9c03682231e61014e32a88610b05012e17890f0806b09c40e6806f006a0984030403580de00d40258053039a09c403c80f300ea41444cc905705960a3ca3992790c4214f47368e5900c63d4203cc04b00a600d403781cd04e20b4c828807584d25244522406f975e09a4025805324f22ebc138806f05da2bda037c4ad09621794169909680c715dc21880911b3254ac82986cb0b221c5c0ee9042809f23340de88e4806b2a14025805304e219cc3f6876d00c62ebc18980350bba425c16982cb021e042c079828f00dd00d6542804b00a619cc3f6876d00c62ebc18982710aee013c16990970bca0f541e783d7074e424484990951ed200d43b88343056210b47e0877b127e1aec07d80f906d63fac80084791bc9013e542805304e2013c84b84b50bc9013e0798a850096014c33987ed0eda018c5d7831304e20b2c147804f0bca043c085806f9fda400c7b680e5011a46e43889279027e146c7d6404f874e03cc33987ed0eda0c4c92181610fd21b0c3b287e30e6649e430d851b086201bc70f804f0092536441e404f812a013a037c095105a20bc027c04f0dd1018e54281cd04e2018682895f51321014e2e6804a809f1fcc3b984ff089d012e70c81cd193209c44c8905105a6131c13881cd1c32326482882d3132213040094047894e004a018c67b04aa00be01780311f1e07cc834403183f207d47ab402fa1463dbc0fb9058804f1a4c34588ff067d00960b98f58801f129c2568012801312fc003c4af0025001612595ac800300141d38f5b0012000483b800707960f3c1e3907920fa41cc04883fb068a170c8e24005804a41ec00790731eb600240029025000e00bc88a86d12a56491483c402589220022007c00f1fd23d6c004800120ee001c01290790922126483d8fff013605b4724402588ae39e473b800900623ef40009077004a02cc83f8437000a40940078fe90832009c7ff84a1093e41ec272845b0a2614c402390210292049a023c09d026e1422013c00900623ef40009077004a02cc83f8437004e1fc483d40279eb6021403740259eb600240009077004a41e40138fff00623ef4042849120f610d403740318836115a013c49900110096012907c80130024002902520ea3d6c023800f1fd2009c0048031025e000483b90750692012c002902500b6001c73b8e7900ea551403d8fbd0e561bb40a386d32042536c04e808f0d56031483681b91aee411401c87e4801326dc83c8009000241dc83a95450e561b4c0078fe9000e536c7ad4031a0ea000483b800f1fd2001c01890791eb626dc0138091009d00c600290250a5a001481280310212065a018cfff20ea) (q (ReplayFast.packedGroup 6 0x2a1a076c2330c8203b40a695870956065a0a6c229029a12a4320817301da3e242538453046a08bc07e85e51456076211ac17301da08a41828336845312a40a6827f0502008414f832d12b2129c2f2867a829b17d4320817301da346c32784ab221103b625294cd0956065c320868b0c9e08cc18c832b095209fc114817308ce129c0a6848908d654140768ba9056903b6345828104fe05cc157849501da40cc85d8453044a03f42238bb8829b08a4327868b0c8208cc195827f094e0c64140864502e605346c3823f049a0ad422d86b3093212546e783f30b1d08ce255819884530cc4255925a83b3111c85f415181fa111c229919881bf153c089404f895612a406f401b8452299c28880ef0cd20a0415f864f001e11cc00d89ad03c617ba00dc28101de19a415f8247001e08a4533824d230a0a0471d853509520d74334801b145205441c1802f046628ac02780510c25013e0c780630d42013ca5681d88467044c40187d50d2e484a0a8c0fd26fd006e00a817300360e0c0a8855f2b79006e00d8fcf0bee42ea06fc0ef050219a406f8f528457276c01842299292006c00e801505ed059e1c08371299a19341d085d50a82059c51c42238916019210ac1a51299084e06c8e4b1b724a0c06491008423128c99641fb89e625420fad2831c95077620c845283b323040ca88d512ce18344b841d7a94e50d20eac3f12bad070e68784f3142506ee9288106837311a47118b1309d506d61308a7a833748dc083410d9d3e0cba015cf8f099a11e486a845b21be0fe401590d90932405c2488f471e4a00c407c9041218a043421183531d1205140cb410d821a46840a68f890662066a015c3431ece1dec35d8f8f00560d9a0d5c4af031d06560c78195095e041a0cac18f0a2601d20c7c18f120a13dc08384a509f6241a0c7c18f121a245448989110b9a03140838195245e294c48783db0f8906564888913122a03142e68195120e201c402803100f24f94957844d088205bc277818a832b244c48a84a5020e0314488418f9226573c031416584d22052018c9310062231c130806317ae240a018c1ab00621a8c171818f032a059416193630c1e3b84776416582ca06562fe893482cb05940ca893482cb23cc0c7806303561fe43fd914f0f3a197449781bb02c9065647981951205063e0318113259a07043dc8745031d00c648b8031022606d449a4031806216b448b82690356174c49785fb0c361f443ec914f0eda018c8de81b905ce240c83188b0837300c40d585d3125e245c2d682690bf6186c3e887c31f6a0f6c65f82eb00be19dc7764031922e09a40dc892f0b7217ec30d87d1229e018c01881bb836e063e91b89028063063c12380308373245c0d58269126a06d40898165036e018c3b48902836b17f4a3381c100c506ae0d5812f126617344058809126a1afc2fe8bef0fd21f843f686c922b6096c36190ed0eda0bac0b782a70c3224ac04b842f17061fcc8de8916835724cc4058809116224d4044c5cd0d7e17f45f787e909f21b248ad84ff0d86022430c419d84d22fba0cac2f92805061e9288062830706dc05d8787008505a65778de7094e178a0b3c549207505962a08bac82bb0594ab141579506384a0a9c3a7142d0546340895c827f1bac0db80d0818b1734062412798a2098c5494123a46e54dc0db8535018d047635f87e90d86180436492dd020a4f3c27c808881872e8c08981230b5a030c5ca811d1742010c35f87e3229e054a061c113027e049c09f89af0b5a2e842f186bf0a821f8c8a780c3036e031c42b40c3935e0a340618b97070603444f84123824605445328b97027e420a0a8cb9509f612ac5cb41239746048c5d082cf0ca6173475b87e3229e05440218153836e48dc5b8415191e6054400f807b14b62e5c0de935482a323cc4d780bd1fea0a3406c81b71f0a02ba091c151024504fe00f8a5b027e2dc20a8cb71024e007c52d813f97fe2e7a093c9af1f9613f425d8b9682472e5408ec4af195d044e0938113000e330a089ccc50ca6048c5ce85cd024e329408e8c4b16422fdc55c8e05017649ac089892c824f129465b8cc50952330c32985cd0cde1f8487687e90d860a9c6604123824e32dc14790cf0245049e2898013051e433c2548cc2823b2fdc660811d198a17f40258123895e330a08eccb7164233145fb827705e213e44f984f7193605ec5478279198102260b7842f08c50026197808916b22d6c2fe800916a614e408e8b2f1c4e04fa08ec005029202245ac8b5b00122d4c2e18a6900d24e6a044c00916a6052400282e30cd6173408e85f728f22d6a004c009000a02249b18b59024e0522044c1490bea00240028b550bf6048c5ac82c30c1e3b84981400980122d6457385cd16b617f476681068013004c00286a30292055c5a985f505c6002459780c9073500260a4815716a617d400282e30d4655ec9ce4005800a2d4c197815301110016586832f16b609a45f78b59001205445aa832f161a09a45ad8bef16b2174c32f854102a62cbc58f894508a6173c00290a082a7054c0a88b550b9e170c58f922f16a5055e03a821b16b1054e5ad832f0bfa2c340a986b7197d054e1348b0c82a316e42bb807516b24fdc3f090ed16b62c34a558106829304f403a8b58827f002458f413d865e2d6caf18a4e826317343394127820e) (ReplayFast.packedGroup 6 0x46ac3718729052a1c6c0948435014601f412f87ef08be48048d9403b88ce006c9b5802b071e1a0488e839709560a3c25285111f46126437187290dc21c6c04d805b02da10d403e825f0836117c8d391b2803712ac2538467005e122401d803f00d600bc252802b0952002c233864f009e006c07e8a591c76166c515844700ee114c15490be80ef165c1428ff71f1a405486f80f70d41006e035804f03c200fc01d8173001600bc252802b0952119c32785f7070a11ac01080ef00fe01dc1518b1300da017c2cd801b15e901fe2fb800b02e6193c14a8e111f120c5c127930e809f01ac01f803b005612a4005802f094a19a4233864f009e0e1403f8295109e497203fc5f70cd2296418a91f724b901de1218a59064d013e5158150807700fc01584a9001600bc252846700761a142fb8e3b0912077429a835d05a628ac7fa90bf1ef2111c49380f70ce640243f184990f66264c2a88112807712a401784a51e9205cc035800b095219a4233864f00ee090c01d807f0d06013c92e407fa9961a5203bc1730056193c06f8b1300ee097c34a407780d600ec01f800b095219a4233864f0d0638ec92e80ef00ee01fc24882470b4901fe00586831c76165c03f40778b2a01da06fc24521a501fe33485a5093203a4a9c407197be1222035c02b09521784017802b0952002c334817308ce193c03585f708d601c471d8f890a9606cc0d7823b00ee0c9c191830a80ef0b4c0f54071805612a40d686d680d700bc01584a9001619a4233864f035a1b5c71d87f5091100be01584a9001619a4233864f00d61a142fb8e3b00e201dc8ac807f0bb6152c00c87c7094a114c2fb860904aa0ebc7058cc7005d01fe03b8071001601ac3428e3b0bee00ac25484670c9e38d42c39391094a28ac22983af022601fc07e8447164e0704833407f80d617dc015800b0d0a129422984a900ee28ac71d858715d60b4c10481d880ef01c403b803f0232169203bc02b00d612a42fb80710bb601dc07e82d308ae264c0a640778c1e22dc74d40718cd2002c03586850bee38ec252864f1afa269403880770a920e9203bc021019a0ce2038c0d3067101ae00580711c7601ac0b9864f0d2a01dca9c8669001605cc075407782e6450a038c02b09522962035c48700d603bc0b9807123de4eac06a406b807e12940778173005612a400584670c9e034c24c849500d601dc03f84652b0e1a74077807f26be00dc06f81ad1906408c85e90c3022627a426f95cf1639037e22983af0c1e1a9c6638327005d01fe14a86ad00bd01de24c802b001619a4327807700da45c441983b90dea1bfc06f86d680ef05cc34e406b81a603bc015800b0cd2119c327868122424b1c272925f263a45ec0d990d2807f00ac25485e4805700fc25384ab005617d403580ef00ee01fa035c1730bea002c01f84ab005601ac3348eed01d7450c074c31f057d01fe25492fa8057002c01f8e3b0ac6119c03f802b091101fe2b182ac805701ac25384a905a6002c01f8e3b0ac612942ae8467010e17d433481730c9e040c9238315057e183c12683e723ce054c663926d005501ae253800b007e38ec2a2854309522a5c17b403f852a129425584a900d6017c064803f00fa097c6f7845f025601fa035c06b094e032434085f509520fd42f192de80d7129425580c90d0212a42bb83f3052a0a3c02f82a505461b8c37b803f22da04a412787b50342004201fc29500be062439b845f054a1b8c02d8681051e1b8404d82d3063a04ac90091b3086a144438d400b895203a401f86450bea15cc253856d0bc615dc6fc84ab0b5a06dc03584a501d60a04139864108ce122405d88e90746002c076844701f20a2c3a086c32692340c27b8d5a81f351dc00440ed8ce61f8c8a7828b00120cbc9f180788017114c139867d0ce61f8c3f4914f0d862f241458941171a0024197806305420a7c14e817f15f615f44e7800b13bd03a625484a700d600fc25282810c8219a4233864f0956122426b80e901da03f409940ed81d201ac07c8467007e1224140864f0c8219a426b84ab025e129407580ed05420b4c9138309050a17945158447075e40f48338f8d030a4052074c06b01f203ac255827f0502119c01f848901a6008432786410cd2135c05d84a509320e8c2f081ad01d2114c22388b70c1e437a074c0fd05a62ba40318ef9032901ae01f828104fe01ac07440f9895600fc2528565067101ae03584ab1e8e008406a835326bd03a6255803f01d60a0413f864500d63d1c01080d506b61ebc1f59432807f03ac140827f0c8200fca75802100ee0dcc1a5836f094a078c254895901fa114c2f280ed088e28ac150829f053a3e3486e90cd21ae40f480a9087011a016c21980f901d1078e254803f04fe0a04010864100ee12941b7834b09560dcc099c2d301db114c2f2899303c6053201fc0eb050205cc252806b007e01041bf803b175612a40ee815b041204942238133270103ae076806b01d600ec11440eb81da01ac07584a90c8a37e425385db035a12ac252846726d618240a8819880d705cc23385f700d60e1401e869c81d7129c07684a90c8a37e40b98229007608bc07589a50bca078e0f1927a845f03b41148041094a12a4140812504120c0c9d3422981da129400c84670912034c6298338832f17941da40ed894a03b20a6c1ad0bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x46a41349263181206dc070876b12ca13ec3c986c312960df45b1803080b713ec4a540578016004a02ac05502621f8c02b805b0fc6015c197405b8fc638e4946885880b313dc08340579c72015c421928d10b9015e02a805b00b237048a3405580fa01544128055016a13e402b84bb1121015e02a84fd1101015603e805b00b2015427c88210146015a02ac05501d1015e03e809b00ae016440b8e211031015602d80591bfe1f243ab807d00ae01fc7108055102d01fe04d80de80ab016c02c8dff0f921d5c38580b500ae01547108107099220dc0d5817700fd03a605a84af111901fe05e814280fb01f439887790166016c02c80ed114901f6059807d106a026c70f886a80fb02cc42d80eb0eaa1e2c03e8879003e01fa03ec0b300fa129427d887e80fb02cc42d809b016621ac42080ef106a223c02b8059251a03a495a8e39017606dc3b3901900f903be059810081bf214494688388137037c25781031046026c27e887e8137040c411811b106a227c08c889501de015c02d805500b2210442d958d0eaa181c3c5809b043a0bbc2f8411b8232225432680ef0206208c06f82e31e7613cc4434119913e370c3e4875701d6216a077c89f0206208c06f86a50d0a1a4c42084fd09fe21fc43c8f89132a20d407788948207227c4208103112a370c3e48757251a216a081c10301be1a940ef801f110e13c443c4103906a040644f884100aa01640de81010e620872080c0572412563442d40ef80aa01646e18e01251103b66ff889e81d74a3442040e99c0e4a3206fc075016b016c02c88a51082227c42d928d014721bc3aa409d8006004a04dc05500b24a2444a84ff070621e203fc8951b86227a03ec4f710f101de03b820f0b9a24745c74077a776083c09e91470fc243b43f486c30b9a01c6153832e80cf19ac01a403f83760022012cc9d09e232ca00ec4f71279000e0b984ab003a000c25293e1007e00740b9800302b201b425384ab08ce12240aa84a5095204bc005864f004a019c2fa854108a60a54195912f063201dc0588071088e1d648548bbd11f901c602182250ad217347bc8ff51b6e408c08d900880cf00740b98003094e00fc332815900da12ac2338489094a002c0388fcf03720d540788511227900962548024807f12ac254800b059e00fc00e81730006129c0aa84a90016193c03385f50bc60a54a88832b0135019e0018467094e00740b9815900da01c41aa84a50952114c56e814c807f119c0018489003a05cc0ac806d06061294254800b01064e9a01dd1250bfa18849684003890e129c25580030952002c327803f060e00ec1f385f500cd00fe24384a5094e12ac254800b007e00ec2fb85f508a6019e09c82cf032d00ee001801d090e12940b984a708ce1ce406684a90016193c03384530076151c897807705060c9c535857a8077129c2528487003a019c22981730956119c39c80cd0952002c2f1803b1baa04e416783b48077002c24384a9094e01f409c84a7094a000c243806708a612ac23380cd0952002c327807d0bc60ebc24b9253168603f401d407d80060334254846702e6007439c84a70016193c535856d00420a0ca3885e280ef002c0b984670c9e1994897828303524532033c45b23d500fe24384a5094e12ac00e8467000602ec254800b0c9e0b440418bdd214a3dc401f83b7075a42a48538455092e1244929963526bd00fe0188c5119a232ec5d08c4d164d000e00e84ab094e002c23384a5090e1a0431a8aff0dfe04a4340812f072e1264248911d0e521b8c001935f02ba11543848705060238ca00ec4a9003a052c06680d3094e002c233864f004a00fc3328547052a44bc14181a903663c5486985f5027240740358196807f01ac012801d028a12ac00594ed094e00fc033406b894a040201fc4a7007e178c01283b480cf183c4fd8030807f121c00e40258956002c167401d88ce1224012837708d6006400e84a70016193c01f86650e92407201fc067094e1294012846b02e612ac233848906ee01ac254800b29da176c0d6803f028e09bc03f8242807f114c1c88927007d019e2338489004a0ddc4ac4025894e01ac2338489095212ac00594ed00ee01f4033838f004a071c5e385690ac602d41678295225e026e0f29342804b17d40b980250476051c1278dbc80cf12ac00594ed00d601dc03e8467091212a40b9806726d62eac03fc2390d16093c102407d88ce122425484a50956129c00581730c9e01f41c785e514564dac123815080fb0b3c14a84530bea0cac18b815b1e7208b40c78927008642a404e897280ef01ac25484a70c9e17dc00f889b00ee2964195407788ce4c1c036801f0bee05cc3a88c3e80d7002c0b9806b0016020c25484ab05a212941838bdd1daa01f403b8199113501f625484a50d4e346a03bc4ab08ce1294253817300e22c62035c4a9010612ac16884a529da11ac58c81471e72167c49e404fa0aa08ea01fc5e5059e42fa01dc8b70c1e0b3c667401b8e9e090a005c4a70c9e119c334800b0056006c01d84a9007e06b42f086d6807f25646c1403b8076193c334801b08ce444c015936b03a100ee00d803b095200ac01f86810c7a19a414a804f05462402027c5e50b4d00fe31e866908ce122414a8da9103e169a01dc681051e119c1cb83a3223a539401d84a5091214448b68499103a) (q (ReplayFast.packedGroup 6 0x5dc01240eb82ee1a940ef929f1706338c07541e384ee044c515956483bb196c17c826719410766a45800681030734040418b83161f8a0eac22d01f906ee94180fc835b2bdc0cc41a1817a07ea0cdcb7b1dca273203ec46900f906660cd80088187030c56f4007800e065e63781310fc6453c029814b00862c240db81a0829706b4634411f82de052a029c199035a31a400f81970c9a014c635854101925304952811f035f1b0496341ad9612001cae78c6e8333001c6378a7f17c604c43f1914f29ae2c22029c19900a506ae04b842f0205052e0a582fe80a7001c6378655000e31bc029853f18d9014e2e680531cb204c43f1914f1612079c0d0d23717c506662fd8c6c832f001c0418c6e832b00246ad8ac70d52041a0c5d14f2b962a9ca6b8230830f262c27e8aae830b14ac4a0417fa29e494405d8e3905ca2ccca8a8191082a2b244a14177819257920b3ca571492209c523415d94ae0bcc5814153833a0cba0a8c1c9254a010a0a6c1671e1d052e19e8102828f044c03b8a94828b0644172928702aa48c464f41438d4a17340db8143295a04f4252819105ca0cca0a1c02f04c213c46828bd7181d04f6af19424827717cca834139a6da23a208ecbff13a5015602a811c81130154044413780aa27f2099c0550fe504ae02a89c68253015415e411b80aa062a08cc0550885045e02a91d68207015437341019a062a8c1018c0c81db098454540eb8bea03241f240e99f3e0d843c640bf817e342a06fc5cd1d6e1f8c3f4914f0d8648dc0838be502ca300a065c66f0fc6453c06f828d1b66032a06fc66f0fc6453c91b95c88197173433787e3229e48dc4e484ff180502fe27e8a1a815f573c69d409b89fa344204ac26104d22a02017c02f017e352a017cb51012a17340174095812a06f455f402f805e32d404d8db50cde1f8c8a784b91a260a3406084c712ad026e0178cb51a7213d42538d12812b173404a8d3f0136344c0769367013700bc2538cb4812b070404d93831a26002c5e2402f8166352c2e8802f1a7e55fc5a8402f8166352c2e886730fc6453c0178095036e4cac5a84095805e02cc6a585d10ce61f8c8a7804316a24f0c55f801f144613f47728d130196255a017c0b31a960e9c5e280df01d6010c2f980e9144613f468980c7015e2b9406580950a8600bc60940e98166352c075804301be35142e886730fd21b0c00f8abf23da50d206fc0df16a2255c0598d4b0ba219cc3f1914f020206dc07441018a8202cc6a585d10ce61f8c1d38043018e1bac689835d01821b1440893f081bf02cc6a585d10ce61f8c8a780eb16a2010c5308d1309fa288c00f80df157d03b600f84fd144503ae0db80b31a96174433987e3229e2d44074d2371851037ea6b8c28817f12a425793451a25028e02193f9115e031a04dc09b1a96573c5a8409b96a2026c23c80be813732d41b185c1013606dc0e28abf0a2e4d3c2fb85c105ce3cc461f820109ea34e49748d490e6e219a04dcfa9185101fe24c90b480fb43cc6dc81d480b728ec2fe8a3e803b00cc4af801d0066016c03e8b8880b7016c2e1896480fb016c4b286a112e625bc0348ae1164a3c0a02dc96f00c6028c00f80e911a500ce019893d00fe00c64b78033127a026c03e89230d4a037c07581df12e6016c23480ed09d6139c90884b907b614042d68031088a00ea076c06311a625bc08a8195164a56343aa860726c1037e06f80bb12ca01f44918033127a25bc03180ed022a065415b88d304de089c5c140edaa1603ae019949e81bf00cc49e80df0006016a06fc07d12460b940c88155022a25bc4b28033127a018c46982b7031d00ce02a809b00fa248c4b78063101e03ac11088d301be259401980ec81bf01f4491809b01d60b94352864d1bc617ccabc863d12aa383c06f40ed80c601f4491809b01d60884469896f15c20a340ca8b250e821cec13b8607241208647b182da81d7063c45f809b12de018c07588d3164a16c44b980ed0e821cec303878b2412413cac680e10276379c944896481db03b40c340eb81da026c03e892300c60b8c2fb80eb01b204043408f3b2bca040a080c07d124622fc04d806312aa045c08095e52222040e4b281c11bb504068c28dd681d717dc03e892305c622fc3528f892af646144aa81170251026e03e89230202040c05d809b01de03ac0c740ef80da5452075c06304ee01f449186a502020b8c04d90f9020602ec4b780eb12ca06dc09a91b10911026e0db806301361ee43a280ee8207063c03181b712de03ac4b28539267612b4115409b81d625944b781b7127a49cc04d410181d60732019c033032903ae0db810102321d0439d86072412063c326807d12461a9408d82e301d617d4081411b80c609dc4b7807d1246234c59282192b1a53c410e825b05d604dc5c188be823306dc0778062820306dc03192c900fa248c08082e30bea04640648b328233193403e89230d4a040eabc949e8203063c469873512de06dc17940efa46e0652076c4a5026903ae00f80bb02fa04d2074cbff0329037e277894a80fb01f44b940b58176018203ec07d031d00de7ee8521006e497a051c8bf171213f404dc4a5129501fe27f88be80fb0bc403182772bf6234c03e893d02f622fc5be91a924c630240db80e10ece25948a78de72a52252a03ec06305e209dcafd88d316fa) (ReplayFast.packedGroup 6 0x183c791402981fe193432580290bba55bc1268dad1d96046407f864d0d221a3c0d2813e805300a4047801b01ca023c08980910052006c32681cd005a162c08c402d8c9a073401641138052023c00d85910b3a3c6430a8f22812300a4047801b012203966d6858b1b6218546d340918052023c00d80911e0a3c2c2c586151e190246014808f003602442c595b5004a0f6407281188123083c014857700361934317862b0c9616842f283a70122044c08b8eff05621dec8fa806503e6374410a8e6a822f1854014411381fe56bc3258f1b1dee10ec6cc812b01e63b5c16782a305523ba40b58e1481230394016c02d03e6399a016c61503e639aa014c08f003603fc348868f1d963b142c88ebd0226164c07f801b0aee023c6c88ecb0b223af42c58ecf1d8a05b46e281131cba427c326864b006a326407e8eb107f200a40488eb929863b048ec824d0ef63a648f4802c8123011404880ff0c960ac46cc91d301e60b3c15182a91d6a38240b58116805303fc6c8802900363b1475e83b1004a15dc1ea8eb906860ac43bd86bb037e0da20b6c0ff1d963b140898e5d0762009432686910c961a3c02e8243006a326407e83d50851044e07f864d0c9603941f68215039a3ae40118dc5041e088a047c0ff011e364400d8ec5077600942d686111d9e16741ec80ff01ca07dc72e408f83f2023a072c04107d9023e00d86171b4d006e00d864d0c9628ac1e5808f04aa0f2c00d85ad0c9a18bc315864b0b4255ba047c01b0b5a1934317862b0c96044a00dc01b1b5a0f5cad1401b81fe006c07283d7011d039600d95a301c9006e00d864d0c9617fc7344129942a34aa08cc1f31cd1039607f808f83e63b2a00dc01b011d027e07f81f103de3642047c09f011e16b4326864b025255ba047c09f2b22023a04fc0ff01ca0464765809f01fe1934348868f034a093409fd0bb039904a6317862b268209542d3411987ae023a072c08f07ae36b2047c0252b460394ad180ff0c9a04fc6d68ecb12b20e9424884991e3e386c047859d013f07b4749408f82da03fc765808f008a18bc31586910d121a3c79185a3087a04a408c809f222a03dc91d413f8c9a192c515401b808203fc32686910c9e1a3c0e689591b3a0e4c20d801a81cb039409f8ef31b3d04fe1d583b31b3504a601e83ec8227169cab74103988a17f462040ff848e18bc08180ff0932136207fc24701fe044c081862b0c660aec18d958e81ff03fc09f864d039a044c32584b1096a116c01285e5145604a4ada8e69065a12447288af681ff04fc12380fe827f09bc08941338962004a094cedd1dae0eec6ca41138492044c32582cb1da6020c5ee41138c5618cc3258249048e53da081c64d0c961774325864d2ade040c325860f116e3c8a081c2450c9e17343078f2316de096c3268eab0206044c1978d611ade4eec329883f15a210fc27d84fd19fa28d47988a2d23d5044e3268b110c9e2dbc2e681310fc61eccadb8129022617342f381310fc61ecc2a981b722160d743e1949d23ba387457e412997de3402089c4fd12d9040e2fd864d136614dc09887e30f663acc19740ff8c9619340e682cf1b2a39840f4800081d31ae4081408d811a03ec09940c384c6547a03bc5c32af900960128075095e0092038d3e30011009601280710b9a01dc08981310fc61ecc3e180c3021a2ca419786532216129458d80e909fa265c48d80fe818700940f28077818600940388077025204c43f1914f179206dc0de8043003e2a52094c0c3004a01c403b85cd0d7e1f8c8a78129008606dca5682870c4a04fc35282e503224a2c5fd413f8b9a1afc3f486c30fc61f0c5fd85fd269206742f583fd188d04a6061802500e201dc32683f90be6007c094813f0b9a1a941728191009a4a2ca46413f8b9a1afc0da8bef152205d46274129894a01c2061c02500e2030c09489f509fa129465341298b9a1afc3f486c30a264e3c2fe90f122b64d242178097027e206c0948795089e129445e413f811213f4252886c8187009403880770b9a412c4fc84fd09e632ac0178383027d01de41d832f00ee265c0448b2880ef0cbc2e680770d4a0b940c8893880ef01dc523832f160a098c5f78b2880ef19342fa82e7003e0cbc7f28b291e760674582407180ee044c03880c31006007c7fe40c380e2004c00180250b9a01dc0898013028e01c40058fca80e301dc0898013004a04c43f1914f00e2030c4f581e3109a02ec0de828c8187004c2e681830706030c15684ed1c1e22840834183808622843ed40c387060ab470781b7246e03445f94071804a01c409887e30e66004c03b81130c9a0024523832f10063ff42768383163a2bcc15688b90406383c0db94f5043a0174213407180ee044c00980250b9a030c32b866f0fd21f8436190ed028e00240388b28828f4e0c0c1878e80ef00940f381310fc243b43f486c30a9a01dc2e68a91028e0a9c54641e780ae086a0f2d5cf0225049e3e58171024d078e4be8a8c824f0bc44a14025964e079401281e313ee000c4f74025804a049c54981bd004a31445fe876919a107965fe8cd103c627dc0128c5105e205ec84e8a9283c713f414b8ca8804b00944fb81e3004a19420f1c4fd195100965fe802519762c9c0f28ccd03c6007c27b8c9c83cb2a4c5ff8ccc804b2c9c5fe86a5199a2ffc54981e303be))) (q (ReplayFast.packedGroup 6 0x339c13491bd02ca498c14693d103fe0584301808c80eb00bc04780610046006c00f8043036e016404181310fc243b43f486c30fc6453c14785cd0ca64e3c9ec887d2692024491b807502de218c17f833d03550246011805902a62c2a030c059004600bc0308c75033a34ea030c023005e194c03081310fd21b0c3f187c30b9a024404a85b316590256030832e8123008c017865300c2023c09887e30f861ecc2e6801b12360cba030c023015e0164011802f00c206745f24061804600bc32980590036023c17381310fd21b0c3f187c31c72453c2e6923724a2049c0db80bb18ea31dc03085b318ad023e048802f004604c43f1914f011e48dc61285cd271e016404a4091811e016404a8023005e2fbc0de8aba811f008c02c8b0b065e29341318bef005d01d6134802302621fb43b683130036007c02181b70fd21d942e681ff00ea054c01740758046010c0db81310fc6453c02c8287051a48dc31180fb1806037c0c784fb097a3042033c1310fc61ecc2e68ec300d2312202cc02300b200bc03381310fc61ecc2e6854d11923b0c047810c80cf008c02c85cd005e006c033832f00d201d2033c02300b204c43f187b3005e4b348a08c2480b3019c0488023005e173435f87e3229e016400d82e5012e1a940c8928b1576535c1974097804600bc2e6801b012e52b40db80a30025025e197802f0bfa008c01785cd0d7e1fa43618059286a2932048c06700b2008c0178c252bc629ba02cc023005e006c00f8043036e173403a94ad00b101d6011802f0b9a1afc3f090ed0fd21b0c329801b065e2cb45cc938f10fa3d8c0044059804600bc2e685f50036016400082e50d4a0644943928b2b81016600d801f00b2300a033c023005e006c17280670d4a06442e6928b1a75019e6108b4b004600bc0338ab7037a3b22033c023005e1734011801b0d7e2ae4a5687e3017606dc71c8061272d015635f87e31c722ae46f5958c8093129c012403389720092014c65b05f24724911869b0e5e0a62011c02319d24e9a011cc270036008c69e801f157a351c5ff8b4e8047170c017801b0052309c55e8023169d00a60348d46804709dca248d468037006c25880288037008c00d8029016600ca00dc01b005e01240ce8a1e809301d400d802f09fa0674687401b80ea006c16e402d8a9a019a011c029005a009425c8023012e00b40248029004a015450d8a53245e0f6c50e927d143d01561fc8097009200b4017802509fa024443d922f0b9a01546864097805a009404b84a70461025e0168025094e012401793bb012e260c09887e90d861f8c2e68a0b24de17dc1498a1e812f012401780bd25890126016802500521314510802d004a129c04d402d80ea08c4024858d005a00a42898dc92a4a571a048c4fd1a1500b602483a70052144c4ce8a211b9219c43f1879f00ea00b4505930d24b206dc011862708fe0d741b186eb143501d62528028809312bc014403f8b9a560c3c3402980364e5401f84f9005200fc27c89c9211200ba01fc0090036041c6398a19005e0bc412c8fc50262253c0848d36805301d4510401b816600a4098802f0fc61f84329914f0092006c01f809114322ad49dd84ff1a62338400983832292048c0834091894a006c0598029031604c2047cabb277634ea01fc04910e2002200dc03f003605dc047899d09fe2cb2047c0b3005200fc0bb8209036e00bc32985cd0195006e00d803f016600a401785cd1696308450d80bf157212f40d0401b800200fc059802902621fa436187e30f6600bc2e6801b0bee0a4c888832f143e30948c28edb058d00fe02480b3005204c43f1914f0012286427f8ce1007e02ec009817d1a6201960e08cac809302cc01485cd005e144c0238025089201e49d7402d817a030450540298b1a12949d04023a4de334c27f8a0a803708247dc9424802f16dc2e580e08003008c01685770052006c07f864d0d22192c347808f039a08fc03280011b4e36246ca8d8d0092027c6d685e5074e005c04880970742367a04bcda7012e10b415891d302160444b088d7b02be3602048cdad07aa366a00bc5770c960b3c14792770e421cac30a8db10b120242000c68f01fe1a4432681cd2176005c11f8959250615dc325864f008a56bc0fc81ed1d163a4c0008e6f0bca037407981f505a6377c07d80f71c7e380c1ea83cf063a125473f8e831cf63a3c21682b102de449a06ec3a71d2615dc06e8e7f2a561b2c8c582b107423a0a06ec64d0c9e0ae4a61959f1d063a1c03691d901ba1cac0728dde80cb008c07f864d005200b400d864b1d8a364474c8e731d6256bc04f8ecb0bca01941ea8eb881cb1b4ca6d40658aee03fc32583a11d7a10b41588d990f0203cc35c82cf051e49da011c029003603fc326864b01ca07340d386af041e3674011804102263b146c88e731b8a3ae404f8065080e0edc76583a9004a0f3c75e411381ca069c6ce8041004619340e6820f0d5e00a400d864b022607e40f68e8b1b7e39fc7498065080e17941d483cf1d05044e00d80e50d5e069c6ce8041004619340e6820f005a00a43258da71b1235d46cd809f0c2a01942038dad1b620ea42c48d9e81cb00a404740919b3e556c1588da2811f023c0488d8503da395a048c1f31bd1023e07f8d911cba07a4739402d8036192c326956f0bba3c6407f8ecb0c2a) (q (ReplayFast.packedGroup 6 0x17f418693d50ece1dac31087c30d861872091c5352241046667c84fb094a348202bc4fd1a4101562e681310fd21f8436190ed00aa0a9c67d405582621f8487687e90d861f8c3e18e390cd217342898057023213b4153801309f2006c5198acf08d21a047c980df260e01546b28b61041a3be4ac680bb022a299c1cf411982621f8487687e90d8617341538c3880af144c02b40af8bee02ba05ad23724a206dc05a41178f861ecc29c8485221500060008144822700040d741118002084a027c001009d042e00088ee821300044e240ff8002275a026c001009903de0008f3a81e70004a6240ef800251c2072c001250d037e000904c81bb0004a5840d180025302065c00116ad02fe00094f48157000405540bd80022d32057c0012221029e00081b281470004889409f80021a5204dc0010c910256167892080f3000429581850ad2264a031c0250ada320c2a1854107490186258805f80b2017c014866b004a020c2e882cf052a01e403080630136133404a85f30ad6115c1da40958ba206dc04a409b8cd600a402f8059004a1744167807900c2018c14a8083036e159c2668095800213f494393831155018e0008295004a01440608f791e6615742f1866516550186000805f0cd60b3c14a80250ba2020c02c81b70052018c030867300a2159c3f48765099a07fc04a928704c203644538f3280f3017c33582cf052a00942e88059036e00a403c87e90eca026c031806100a2159c0ff809504c2292a04dc66b00b200942e880790fd21d9402f82cf052a020c0db8029013601440ff8f7904b6159c2668e1301b23ccc05e809504c2260204dc5d1270623d204ac001036e00947bc81ff099a15a42f18173030a14ac2c48f770c2a3dea03ac4ab014d0166252807500b2017c0db938c80eb12ac02c805f005219ac01283830fce1734426873d09060b3c14a80870bc60e9464140718002072c2f181a924ad016600184ab00b217340418075065e19cc3f486c302ce01c47a5942e80e319cc3f486c3271e4d24957825b138601c203ac0290b9a051c02c80250052017c2e681b70cd64ecc05d84a508a63d1c0bc8569134a0b3c4c94059800200a42f9805f036e19ac012808300b212f44d8928680b30e0c156801f192a01640a48107270631745e64059870613b400d80d1065e1124a17805880bf00a4021807500be02360638a0315dd017e01480750026000404182e5008617cc94381911e7618fc31a863d0c82006c4a387a304ca13bc8c1928500be25a4248825716de28342d540798d7e102c33740758052010c03a8de711062bba03ac029008601e403a808d010613f400981fd02ee578c4bb408d805201d403c80130086173433987e3229e020c0bb84fd011a24944d4408dabc60d1c4bc40758052010c03c808300ea2eecaf1801302ee297a03ac0290b9a010c03c86570cde1f8c8a78083011a2d1c03a83be811b010c2e695e3068e004c0bb8a6c80f3020c02185cd065e4edc33787e3229e01e45db93c300ea2aba03cc5cd276e19bc3f1914f0106010c27e89bb2786061c03ac177002501665208a57068e290a02ac00126d6074a014c08300ea01e4046809b001a00a45e989671dea348a014c00d013e1f8c8a7805905ca00a44668013032217344b18055121900a6006809f0fc6453c02c8029003613bc009800d05ca1a940c885cd041500a6006809f0fc6453c02c812f0fc244dc8768e39099e004c2898095176a09d40148c14812b194c060809480b3458402c91310cc1026e252800d01362efc006809b0036027c3f184ed1c72354c0838dc72445026e0068075013e1f8c8a7809b24a2485c5bd409b801a027c04d87e2813f451cafc409b80ea01e400680bb011a12948a78e3901360b942e686730fd21f84361809f159e30e46b4958d022a06e40ac409fa1da1734006809f020e0a9c61a409f8b9a00341038a6314ba2f3a04dc09f01361f848a3409b8cd6026c47c8207013d026e0cd818e812b1734006921722a24c345318bcf0c4a1eb2046c4ab026501e6046800d00f201d40128095013e451c04d87e3229e1dda04fcbd3146616144b3409b801a451c3f486c309f2172c2249349145d025e276801a811b01e40468095895601e4009408d8cd6000c266407980f21734046809103221a9417180950176056c0ea8b8305d6487c28084570a65025603c85cd011a1afc3f1914f012201d40068ab916f6312497740918002064435282e30bee03bc880806d0f5e3cec9d5923103a21a72046c0790b9a01d4006802517a6195c33787e3229e023467d916f01dd02360068bd30cae173433787e303220b8c222883f04b62e0c1758267187101e603a800d0b9a01e45e98a3304ea195c8a880bd133612f44b34079800201d403c82e3011a17dc79d808f89e6006a046c00d0b9a08240db938326b101e62e6800d137228bc13a86bf0fc61f848768783000238e432982e30bee3cec4e6801b1d9a472417c95750bce137203ac00d16c200942e8866b0bca018403a818d011a00242248079065d023617286a507d101d600689a100ea13f459f40758cd617942558061804a174433582cf1a82018a02ccb3f22622ed2017c0170049008e2db8024803702cc02c8023003604bc2e681310fc61fa43f6914f0eca1b0c3b6808f00c2007c02181b7005e01d463b832f110a) (ReplayFast.packedGroup 6 0x23e01c8055011e0246af193b0811f173435f87e90d86262c4bf8827095a009201cc0050d02173435f87e121da1f8c8a785f30072020c072808d0ca621f4af1933512f102364c5832f29ae274201cc4ad000a19ac01c8c970dd60e1c03c855b017d01e600285f30ade483431b8481029d00e6258803880cf27941f189e2808b011409b4039800a17cc340866b007203941698db9036e00142f986810b9a1afc3f486c30fc6453c23786691b16028c0e5954f2542018c21f855d019609cc1439349065d00e623780050be636e40db86810b9a1afc3f1914f0cd2362c051954f039600e4214843f015a328c1398287285e25d202ac005009e129c02c8669145200fc025404f894e00ac02c4029aad61222002c04f00aa001401489871466578c517404f809e001427c8079009e00a400284a500cd01e62528d5280cf353caf18ac0809f00a40278055005200148f284fd145e578c4c3404f800a2aac69195e31a3d00a60148055009e00148f2402980aa00140149337009f002c04e4029809e173435f87e121da1fa43618653000a12b40128029051e019c42a93d917de21f40ce8afb04d6047a033c055009e12b401285cd0d7e1fa436180050cd6067441380671402278452c80ae80cf2fbc12d800500aa013c256802502e600a427e84f300361a0403380f7015e06ec1e18a0f024a039c2b240678d022fbc12d819d0b9a1afc3f486c326921f8487687e30f86001406e8b3b00a652b42fb8dd3073606dc100930e809f03142e68055000a22240468a2505c6013c01483a70111013e35f87e121da2fbc00283e31a9a096c3f187c30cce13cc27f801b19da004c34085f71ba611a4100804e80ab01e404780670b9a001402a832f016a30d202ac07900ce023c04880eb0b9a1afc3f486c3000a038c05a8055020d038e35f87e90d86001400480559732015205ac6bf0fc638e48a794ad016a312203cc067011e03ac2e686bf0fc243b43f486c30fc6453c03c81ad054e038a075c5cd0d7e1f8c8a782e5032200c435280792516038e002832f29ae2b2a048c08f00ce1734335802901d600c446284c708a20b3c9428e250e8d023e0338005012200c40478d52812300146b480911871023e0028d6916c2144c09887e31872453c71c8091016a4dca03cc005186a578c53940678cd600d403381310fc638e48a78005011e01e406ec005065e0674587407980ce04c43f18e39229e02d403c408f96c202d461c406782621fa436180050b9a019c67d8c8b024205940128d5309724cf2033c06702621fb43b6826909c201e2033c653010604c43f090ed0fd21b0c3f1914f051e00142e68c8710ca316c5878bef07c62e649a4887d27b2209c6428c7b02de06ac01284c7067a247c17f8e0500ce494463480bb200d02360028d4f033a31ea03cc005186a06745f44067800a006c09887e121da1f8c71c84f10216316c67d812b1661012e3358169041100fe0468042801b48dc0db800c806f007c02181c70bea0b9c0e484750d0219ac2a0814d01ba12c401283a305a601e2006c03f0085001601b804b02621f8c3d980050b9a019c04780e30aa211ec006855309f61f8487687e90d861f0c1078c0f0ca618a40cf8c0b10a6048c5f040e389f6001429c8c0a811f012c27d800501fa00142e681310fc61ecc03381b70db9019e025800500ce023c27d80e30b9a04c43f186530fc243b43e1945b10fa0b547cd40e382621fb43b6865918bd023e002804b011e13ec682408f800a173409887e30f66012c8a7910b2b6e11f49288b3880cf001409887e3229e1ecc0068067036e48dc086406781720822025c1310fc61ecc2e68005001a023c66f8c0119b63b0c2fe81b7009608240338006817300c4009408fab9e04c43f187e90d8617345a38117065d00de006800b04350016ae78004805b28f44e8865913c90016002802d02621f8c3d9810d036e1f0c197800d0a721734885835d293a17dca3c89a9006e03dc047403782620cbc00685cd0fc61ecc885835d021a06dc3e18539293a533a002c02d02621f8c3d9810d036e1f0c197800d0a721734885835d293a17dc01b800528f2557a01bc02d043604c43f187b3021a06dc3e1832f001a14e42e6910b06ba52743f485f70f661b0c2a682930b5e26a45b384fd09e6199c5a3801b023200dcabd402d8b9a04c43f187b3065e442c1ae810d036e1f0c0068539293a02e2006c02d001a04c43f090ed0fc61f0c3d985cd051e0c2407188490a723b0c48e86530bfa4acc7cd887d293214040b781a307b618a422e84db09ca006a071c0e30b9a04c43f1910f0f6604342e681310fc6443c170891c82671b0ca1a412baa12454c08a850109a6497c00d41238ca64e3c959934910fa3e6c136816f085e3a4208cc4691c4611ac1c2835d299a048c2a8410b99ae573c9ab40eb80260276253802881232d845ff8ace806300c4af284b10d4a077c2ba80eb052a0c6c0ab4031895a000c257809109620b940c886a5021603f41c58031145617941af89ff21661c7c0954057813a3394252809d00ae28c204ec11916be02746448d6b186e24dc0bd8acd013a32245af80d785e2427204ec13f0266027201bc4a7097a035c01b4133986e04cc6b5413f959a2d7c6b38bff186d04ce6b382e503222d7c0ee8bd1060a04ae1378b82823351f408c8d50824f)))) (q (q (ReplayFast.packedGroup 6 0x6201fc005007e345c01f80b9006500fe0198003000a34a40028a3b00661a0405784ff1a0500ce019803f094a00140198d16807f00146944033800a0cbc56b803300ae31046b9803f05f20bec00281c5246e1d0436186070eca09dc8ab8d73113a170c130879b180e043ca6c821f0c0649dc04280e8807f00141978ad70066015c0e28c4104ee170c13087d500ca4f4c08787d110be187c0c883b70092004a019c005008200fc0c88c41065e09dc56b803305d613a2019c005008200fc0c886a505ca3104197827715ae2e0c12d81bd27a61d0430386c3043e017407f8d0309f62d8c0198d2a808300146ad803f002613b427b84a708ce006c68193071c2e1a0403d88af019a01c4707403f800a345c01f8005097a34a201fc005147600e427f8d03094e21341c18cb10f4e1baa01cc0051a2d00b62798a3a803313b46ad400f800a528456b400d800a0b845b64005801a00b4002800f0a82031c0db80390056199c09887e3229e28a404b8198801f00b402a801b000a00b400c803f036e003409887e3229e003a00cc039005a0014015802d00320014025802d0d0200e40028db921e604e200cc01902621f8c8a7802d001a001402581b709f2066200cc01b02621f84876800d0082006409887e3229e13b40cc81bd0011010601c802d0056001201cc059005900de6cb801a805b003400940199316263c4c293a51311003e2768198801b00b43358039001a020c35282e50322131c04a400d800a003c2f9803906f61d6c02e802d245e006400685cd02621f8c3f487330d8600dc020825b01da0c145c14041808a06f410f4039801e0014016800d003217cc01c92a127f210fc34080e501da04c43f486c318e100e6002802d094a003400c806102621f8c8a78041192e00e400d84ef15662d1ca6b8c1c8073383401c404182621fb43b6800f000a00b4252800d003217cc33590f31b72072c6ea94cd034a02fc00d8041011613bc1758ab327ea014a020c6a5000212c4088403794ae0cbc13080f4805b12940068019005a1f8c098402d8e66453c01684fd1566098404882cc805b453c4c782cd29ae275200cc019001e00140bb8083009e003400f8b91096d0066007800502ee020c064804f001a007c2a0815101a2044c25b400f801a00140078681003200b4af28041006e00ac5044041800a003c340802d2bca04c43f486c3008606dc0068041095a0094090844519261434647404595b231f456a402d801a001402181b7005a013402280ed02621f8c39987e90d864a8c638404d800a003409887e3229e010c0db8a57246e29e2022c005001a010c09887e30e6606dc022815d065d011600c81310fc6453c0078005008606dc00693d3051a09cc35284b1094a032c3028561009900b602181b70081003e006801b001e00b404180310a39010609887e3229e2ce491b8c0e805b0014007800d00564d9a007c01b001a003c2788aa4803312b4030400f800a003402181310036173427894a302ea050c631400d801a0114007801b094a13bc003819d0385003e2588045001e0824002866b095a1bac1c38c97009600b4006827101060b4c06c80792326156c2f181e10211003e002800f0aba003404180450a1e373c7a680ca801f017c00c8041001e003400285cd0cd600942588d8b05a60ed4031840f07e1017e0068083005a00148798db9007353346ea80ca801b00e40c9802d008a173435f87e90d861f8c8a78733000a01f400682612bc606f430f92a3043e0a3421f805d039e050409d8a04801b0014022802d00fa173435f87e3229e017c4c584fd0019017e0028045005a01f401c819302e2173435f87eb0dfa1f8487687e3229e2fbc1f193d90a02023c046805f00ce0e9c25c882b01122602047c98901b6233a046c541094a1c9455385f30d02373c07b80d10e3901f619795e3094a16a201cc6a5008a00b4002807d011a006c01c84fd0b9a1afc3f1914f0e66023c197800d04c202460de828d0282087a006caaf001a29d2047c6bf0fc243b43f486c3011d02362e686bf0fc243b43f486c30fc6453c279808d011f4f6479f934880fb0014021808f00fa04f4400408f81221c92033c5cd005a011423c84fd011e0262016c005005a05dc2fa82e301ee0114a128005008a17d401681770b9a1afc17180f700362fbc12d91e704021342016c005008a020c016847909de027400d8067228a15040a880be805b011401680a1094a50e2016c045005a02860ce84a5000d00b62e686bf0fda1db43f18e39229e0014197802d001a02840034067815a13f40338269033a041451a40ad8b9a014c5b780ce813b4ec40ce89d8808b001404e80ad095a0094018812f0b9a144c0228043036e1afc3f486c3033a209c58394ad17c1011602181b70b9a0cbca568beb0d7e1fb43b687e90eca194c1349437237a4c349e881ff086249fc07d8044815b12b404e85cd0d7e1f8487687e90d86194c01280ad016a06745f7887d104e3d8c53e40b5800a010c0db85cd065e52b453a40ad804a173435f87e90d861f8c8a782612bc62d8c19794d71815027609785cd0d7e1f8c8a78005094a007c01c801b013a578c19794d70f410276256812f000a007c01c84a50b9a1afc3f1866b013a1a941728191251629d419794ad02fe319204ec01b013a06740ec409d89de2aba02cc4a700b1) (q (ReplayFast.packedGroup 6 0x3340108011007a00ac85f8ed900e1008e0088075004312a42558011094e002c23385f500061cf41678295010e03842f18023090e018a008c025095212ac00e84a70006002c252802128ea03f405d850301f20104008874109ee1b0c04190e501a1008606980cd000612a42538dd5094a51d422980fd090e00ec0158043004215cc34582e508ce00fc33280a71242468402340438952002caf080ef007f03a4860402b8952002c5e140298016119c33282170156013a012c4a90009002e25484ab007e119c00e8049001612941c1837706fa00ac07e8705004a150405e90ee804b03f407085e3004601447c6400b804a1294024803f08ce002c2f9848901aa02a445186c70035002e01f8467001601240128029094e4bea01dc685016d0096252800b08ce01243348025036e072c051804309da020c1308110804b129400584a7007e00642338489019a19a497d86eb0a061a1422980fd0062037c7b285590bc6026c106802100d20e8c1ed80250542489c28084f70076017a034c0cd00420e8c2c74049807e119c1c48ddd0009011e012908d26323f1c0804025a1623ddc01290b4807f12a401f40418196032402a80bf018a060413192ba807f129c255801d001604340e68a2b0bca01447aa4037801a0102018c0cb01922ffc02a4027859e020200ac2690189004601f82888003000400884c9000900462528001095e03aa000c0bb002200c4352819105ca0554a8a85330fae12b425795a10002039420e8073002a00da000c0310d0a296400092fa802302ec0c882e502aa011c257803105ca06443528011004e12c4a5e4011a46622cc4b48011031217a400c4047895e064435282e5067602ec0aa82470e8e12c424a82cf0926011c15f8281009100de0248036804f009c04f4067804628ac2a080e080570df44d6400d801a00aa012c3ad004901761d9802480a30144012404b88920092024c4cf0259006e275801a808f143c00d404588ee006a021c681003500ce23c8042805b00140168025008e001400c804b008a015c252808f09f600cc064402d8032012c02280570b8200b403480c8808b0114064804900b713ec0474049894a002402284f70191011600f8004805700ac02580190132023c022809d014a13ec02b80c90be6010e002801309de0b94021402b894a052404b802b0031011606182f10c4609e2015c10b0292012c0068099008a025427b80c9094e00ac01284490c321f443e18f9b209e17b402b80e10a6a199c037404584fa0be40d8404381ee006a019c89900d100b62e0844500960d843e780188057129c00bc5cf0049001601680190056016c02b80ed002e48bc01285cf000a03ec3408043006602bc02e84fd009209a465f82f1008901760cb826901ce32fa019c05b00ae03b400b922f004a173c002803309fa021413094350fa21ccc8a78091011d00ce056810f0065016e00c805b037e017405684fd010901762a680ed005603ec34080af00ce17dc00c80430b8617f402e945508a21e143e84067809213f40a5405d808600642fe85c301da00ac07d8681015e14e4012805d07b617ac7ea87c306c61f44a2a819680bb00ac6c580fa80b7153407d8681008603b401585c30bfa3b0ca3387b30fa250d402d84fd009202bc056405b810a02bc0a5404380ba13f4021400580b613f4002401780ce00b4074802b01f600643078d8b01c214fc2f18025002e0f6c44992d1087e26d2033c067098e00aa033c02b095a00b401280170bc603a430780d901d63fe2016c4a50057004c06e84a7004a01e401585ad1f0a005a015c0790026037425380e308d2385c05d8383021200ac632828c805701e407180dd0026006403385fd094e11a426780251c2e02ec0848089005a00ac07f81330e8102262fe82750cb644c43a0873b0d8643b489b8afb26921a6c34c829b0892113417e811a80f3015c00981050212129c01285c92afa0062033c05f09f2010a016c02d00cd01962e08024805b13e401640598422019a027c0a3050500fe13b8275009d00e603284fb00b9006601c8019000600e405084f9094a022201cc0390116006603c8019011a00fc02c82f10032076c046408b81160cbc01f8019011a0164178817b09f6031a002c0050251015e0028056820700140814111800a0652087c00502390206002808082030014080405b800a016a00ec005003903e600280f88127001404940e1800a0382086c0051931042e00294d4821300149c34107800a37ca082c0050cfd03fe0028cee81fb001422340fb800a163207ac0051c3103b600288ba81d7001409a40e9800a22da073c0052841038e00293a081bb00149bf40db800a2fb2068c0051901033e0028cdc8197001455140c9800a2cda063c0051a0503160028c60817f001467940b5800a21da056c005131902860028a3a813b001458a4099800a2c0204ac00515d9023e0028b44811b0014648408b800a34aa044c0051ab502160028ab081070014563407d800a2a2203cc00515ad019e0028bca80cb00146834061800a311202fc0051abd01760028d2e80b300146204055800a3032029c00514ed013e0028b7e809b001460d404b800a2db2024c00513cd011600289d28087001451f4041800a295201fc0051ae500ce00289a6805b00144de4019800a00fc00d802d000a00fc00d80330062) (ReplayFast.packedGroup 4 0x1f4049800f197e004c2568016801b00645ff800c804f036c04c802700a6040c0148035245e005c1fc82d7283d00a606d809900c20fe4070802905ae2f6a014c5b901c1009e00f80570132013406d802700521f44081945480531ecc8a78394804f007c02b81c1013100960628e390ece005427040238a72008c30c92d10fa210049124023880a21d2010c5f50c8601141ef834e80230fc400d400b80b60322004c4fb0189000e2548011094e28ac254800900060012004c4a9094e00840058011004e00a4004805708ce008c1ae84890176009477540298096020a004c04b0011009e25e85e5004d008e0258022804b14e400c402180d612ac254800b059e008485f402380120164041402189523454008c4ab0952002c16784a9003a00842538011094a47cc07e8453217e1d647bb805d00fd008625584a900160b3c25480110956007423384890ab6129c25291f301fa114c0058ed90eb203cc05880f0802312a425584a7001600842f983830022008c1678062804700840088383094e577c2548066802312ac00880230e7a12a4253800b08ce0b3c14a80870bc5008e01084a90956004401e84a70016119c00180cd00f60b3c14a8070804312a400884a7004603342438021239a289c3428029005d008625484a7094a03f422984670046))) (q (ReplayFast.packedGroup 3 0xe400c80070012005c0058057002200540648055019613bc17882e7002613d400d830f2886045405d80c11346007200dc2f1016a14e42fe817104ce1d9c3fc84e10d3e09b40b1811b095a10bc21a806525a1005627d80118016015c2fe8017019e004c01184ad00c9002e00380170016033c0738269024d002e2fe80070012005c27d80c900aa032c01284ef2a120bc408a800b0b5a005465f400b8bea008400892df003500260058007800e005c004400b802e002c06b801f809a13ec02a400b8016005e0138019002e00b417385f7003e01b413b8057002600a40db869c8053511c72f891900c9005e01380f5001a) (q (ReplayFast.packedGroup 1 0x24007800d02050026003800917fe01dc042805709f600cc2f980308013001c0268053003e00cc0de85f3020e075a000c0070002004a003c005002e) (ReplayFast.packedGroup 0 0x598003000a000401b4005805a000600280010172001a000c0010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39064 : (runProg 6 (evenMask 217) (s39064,get4 s39064 0) p39064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h68 h84 h87 h90 h93 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39064 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3973,(R Z7238 u28 28),(R u1 Z4 1)⟩,⟨Z1023,Z5006,Z1023,Z1023⟩,⟨(R u46 Z1929 46),(R Z5532 u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u56 Z2830 56),Z6180,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4587 u127 127),Z7605,(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),Z5239,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2164 108),Z5636,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6420,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z573,(R Z4813 u93 93),Z573,Z573⟩,⟨(R Z1578 u23 23),(R (R Z5338 u90 90) u93 93),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2401,(R Z5746 u127 127),Z2401,Z2401⟩,⟨Z3443,Z6628,Z3443,Z3443⟩⟩,⟨⟨Z777,Z4927,Z777,Z777⟩,⟨Z1754,(R (R Z5430 u93 93) u127 127),Z1754,Z1754⟩,⟨Z2634,(R Z5970 u68 68),Z2634,Z2634⟩,⟨Z3649,(R Z6851 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4107 u117 117),(R Z7322 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1103,Z5034,Z1103,Z1103⟩,⟨(R Z1971 u110 110),(R Z5560 u93 93),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2939 57),Z6236,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4717 u117 117) u127 127),Z7725,(R u1 Z396 1)⟩,⟨Z1370,(R Z5264 u117 117),Z1370,Z1370⟩,⟨(R u107 Z2233 107),Z5664,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3302 126),Z6464,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z625,(R Z4834 u117 117),Z625,Z625⟩,⟨Z1640,(R Z5357 u90 90),Z1640,Z1640⟩,⟨(R u108 Z2486 108),Z5777,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3506,Z6708,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z823 1),(R Z4946 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1799 107),Z5452,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2660,(R Z6004 u68 68),Z2660,Z2660⟩,⟨Z3713,Z6892,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4307 u90 90),Z7488,(R u65 Z71 65)⟩,⟨Z1127,(R Z5193 u90 90),Z1127,Z1127⟩,⟨(R u56 Z2036 56),(R (R Z5582 u93 93) u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2960 121),Z6300,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z456,(R Z4750 u127 127),(R Z7762 u28 28),Z456⟩,⟨Z1426,Z5292,Z1426,Z1426⟩,⟨(R u108 Z2283 108),(R Z5694 u117 117),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3333,Z6510,Z3333,Z3333⟩⟩,⟨⟨(R u46 Z670 46),Z4860,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1659,(R Z5377 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z5828 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,(R Z6762 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u20 Z879 20),(R Z4966 u93 93),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1843 u44 44),Z5483,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2678 56),Z6052,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3801,(R Z6982 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z268,Z4431,(R Z7529 u28 28),Z268⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5215,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2100 57),Z5606,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6362 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z493,(R Z4791 u90 90),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5316 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z5725,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3384,(R Z6568 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4888 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R (R Z5407 u90 90) u127 127),Z1724,Z1724⟩,⟨Z2593,(R Z5853 u117 117),Z2593,Z2593⟩,⟨Z3611,(R Z6813 u68 68),Z3611,Z3611⟩⟩,⟨⟨Z958,Z4985,Z958,Z958⟩,⟨Z1888,(R Z5510 u93 93),Z1888,Z1888⟩,⟨(R Z2716 u84 84),Z6120,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3858,Z7076,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4001,(R Z7255 u28 28),(R u1 Z12 1)⟩,⟨(R Z1047 u23 23),(R Z5011 u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u46 Z1939 46),(R Z5537 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2839,Z6190,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z337 7),Z4649,Z7632,(R u7 Z337 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5245,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2187 u110 110),Z5641,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3200 126),Z6428,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4818 u93 93),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1606,(R Z5342 u90 90),Z1606,Z1606⟩,⟨(R Z2423 u43 43),Z5761,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,Z6644,Z3449,Z3449⟩⟩,⟨⟨Z781,Z4932,Z781,Z781⟩,⟨Z1758,Z5435,Z1758,Z1758⟩,⟨Z2645,(R Z5978 u68 68),Z2645,Z2645⟩,⟨Z3661,(R Z6864 u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4195,Z7439,(R u1 Z38 1)⟩,⟨Z1112,(R Z5038 u117 117),Z1112,Z1112⟩,⟨(R Z1976 u110 110),(R (R Z5565 u93 93) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6252,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4735 u90 90),(R Z7736 u28 28),(R u65 Z418 65)⟩,⟨Z1375,Z5270,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5670,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3318,Z6484,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z4839,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1644,(R (R Z5362 u90 90) u127 127),Z1644,Z1644⟩,⟨Z2490,(R Z5782 u127 127),Z2490,Z2490⟩,⟨Z3519,(R Z6717 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4951 u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5457,Z1819,Z1819⟩,⟨Z2664,(R Z6012 u68 68),Z2664,Z2664⟩,⟨Z3756,Z6896,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4341,Z7499,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5197 u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u56 Z2047 56),Z5588,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2964 121),Z6316,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z467,Z4774,Z7771,Z467⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5297 u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 Z2287 108),Z5700,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3341,Z6524,Z3341,Z3341⟩⟩,⟨⟨Z681,(R Z4864 u117 117),Z681,Z681⟩,⟨(R u1 Z1672 1),(R Z5390 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R Z6788 u68 68),Z3574,Z3574⟩⟩,⟨⟨Z909,(R Z4971 u93 93),Z909,Z909⟩,⟨Z1847,(R Z5490 u117 117),Z1847,Z1847⟩,⟨(R u20 Z2682 20),Z6068,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3809,(R Z6995 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z291,(R Z4455 u117 117),Z7566,Z291⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5223 u93 93),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 Z2115 121),Z5611,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6394,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4795 u90 90) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5321 u90 90),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2345 u110 110),Z5730,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3390,Z6582,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4894 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R (R Z5413 u90 90) u117 117),Z1735,Z1735⟩,⟨Z2602,(R (R Z5859 u117 117) u127 127),Z2602,Z2602⟩,⟨Z3616,(R (R Z6829 u28 28) u68 68),Z3616,Z3616⟩⟩,⟨⟨(R u20 Z973 20),(R Z4990 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1897,(R Z5515 u93 93),Z1897,Z1897⟩,⟨Z2735,(R Z6132 u28 28),Z2735,Z2735⟩,⟨Z3862,(R Z7097 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4057 u90 90),Z7270,(R u1 Z17 1)⟩,⟨Z1077,Z5016,Z1077,Z1077⟩,⟨Z1954,(R Z5543 u93 93),Z1954,Z1954⟩,⟨(R u56 Z2884 56),Z6208,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4671 u127 127),(R Z7689 u28 28),(R u7 Z341 7)⟩,⟨Z1352,(R Z5254 u117 117),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5648 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3206 126),Z6440,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4822 u93 93) u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5347 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z5766,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3471,Z6656,Z3471,Z3471⟩⟩,⟨⟨Z800,(R Z4937 u90 90),Z800,Z800⟩,⟨Z1762,Z5441,Z1762,Z1762⟩,⟨Z2649,(R Z5986 u68 68),Z2649,Z2649⟩,⟨Z3668,Z6884,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4235,(R Z7451 u28 28),(R u1 Z42 1)⟩,⟨Z1116,Z5045,Z1116,Z1116⟩,⟨(R u7 Z1987 7),(R Z5570 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6268,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4739,(R Z7743 u28 28),(R u65 Z427 65)⟩,⟨Z1384,Z5275,Z1384,Z1384⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5683 u117 117),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3322,(R Z6494 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z653,(R Z4845 u117 117),Z653,Z653⟩,⟨Z1651,(R Z5367 u90 90),Z1651,Z1651⟩,⟨Z2500,Z5817,Z2500,Z2500⟩,⟨Z3527,(R Z6737 u68 68),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z854 65),Z4955,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z5465,Z1825,Z1825⟩,⟨Z2668,(R Z6026 u68 68),Z2668,Z2668⟩,⟨Z3775,Z6923,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4371 u93 93),(R Z7512 u28 28),(R u20 Z161 20)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5203 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2067,Z5596,Z2067,Z2067⟩,⟨Z3018,Z6342,Z3018,Z3018⟩⟩,⟨⟨Z481,(R Z4780 u117 117),Z7801,Z481⟩,⟨(R Z1445 u84 84),(R Z5303 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u46 Z2297 46),(R Z5707 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3355,Z6532,Z3355,Z3355⟩⟩,⟨⟨Z692,Z4877,Z692,Z692⟩,⟨(R u65 Z1695 65),(R (R Z5396 u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5841,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3591,(R Z6795 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4975 u93 93) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z1855 108),Z5497,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u20 Z2686 20),Z6098,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3827,(R Z7043 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4525,(R Z7588 u28 28),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5228 u93 93),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5616 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6404,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4800,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1557,(R (R Z5327 u90 90) u93 93),Z1557,Z1557⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5734 u117 117),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3422,Z6600,Z3422,Z3422⟩⟩,⟨⟨Z758,(R (R Z4900 u117 117) u127 127),Z758,Z758⟩,⟨Z1741,(R Z5419 u93 93),Z1741,Z1741⟩,⟨Z2610,(R Z5868 u127 127),Z2610,Z2610⟩,⟨Z3632,(R (R Z6839 u28 28) u68 68),Z3632,Z3632⟩⟩,⟨⟨(R u20 Z980 20),Z4995,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5522 u93 93),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6158,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3868,(R Z7128 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,(R Z7297 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5029,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1962,(R (R Z5547 u93 93) u117 117),Z1962,Z1962⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6224,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z387,Z4703,Z7705,Z387⟩,⟨(R Z1364 u28 28),Z5260,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5656,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6450,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z615,Z4827,Z615,Z615⟩,⟨Z1635,(R Z5352 u90 90),Z1635,Z1635⟩,⟨Z2463,(R Z5770 u117 117),Z2463,Z2463⟩,⟨Z3500,Z6682,Z3500,Z3500⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R Z4941 u90 90),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R Z1787 u43 43),Z5446,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2656,(R Z5996 u68 68),Z2656,Z2656⟩,⟨Z3691,Z6888,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4263 u90 90),Z7466,(R u65 Z67 65)⟩,⟨Z1123,(R Z5050 u127 127),Z1123,Z1123⟩,⟨(R u7 Z1995 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6288,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,Z4745,(R Z7753 u28 28),Z436⟩,⟨Z1390,Z5287,Z1390,Z1390⟩,⟨(R u108 Z2279 108),(R Z5689 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3326,Z6502,Z3326,Z3326⟩⟩,⟨⟨(R u46 Z659 46),Z4854,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1655,(R (R Z5372 u90 90) u127 127),Z1655,Z1655⟩,⟨(R u57 Z2512 57),(R Z5822 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R (R Z6754 u28 28) u68 68),Z3534,Z3534⟩⟩,⟨⟨(R u20 Z866 20),Z4960,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1834,Z5471,Z1834,Z1834⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6040,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3783,Z6954,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4407 u93 93) u117 117),Z7521,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 Z1177 87),Z5209,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5601,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3029 57),Z6352,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4786 u90 90),Z7832,(R Z489 u90 90)⟩,⟨Z1464,(R (R Z5309 u117 117) u127 127),Z1464,Z1464⟩,⟨(R u46 Z2304 46),Z5712,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3375,(R Z6552 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z703 u110 110),Z4883,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1704 65),(R Z5401 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2587,(R Z5846 u127 127),Z2587,Z2587⟩,⟨Z3606,(R Z6807 u68 68),Z3606,Z3606⟩⟩,⟨⟨(R u20 Z919 20),Z4980,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1867 u68 68),(R Z5504 u117 117),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2706,Z6112,Z2706,Z2706⟩,⟨Z3832,Z7071,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4547,(R Z7592 u28 28),(R u7 Z304 7)⟩,⟨(R u57 Z1244 57),(R (R Z5234 u93 93) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,(R Z5631 u127 127),Z2136,Z2136⟩,⟨Z3115,(R Z6412 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z551,Z4807,Z551,Z551⟩,⟨Z1566,(R (R Z5333 u90 90) u93 93),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5741,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3428,Z6612,Z3428,Z3428⟩⟩,⟨⟨Z771,(R Z4923 u93 93),Z771,Z771⟩,⟨Z1749,(R Z5424 u93 93),Z1749,Z1749⟩,⟨Z2619,(R Z5960 u68 68),Z2619,Z2619⟩,⟨Z3642,(R (R Z6846 u28 28) u68 68),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z989 20),(R Z5001 u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1924,(R Z5527 u93 93),Z1924,Z1924⟩,⟨Z2825,Z6166,Z2825,Z2825⟩,⟨Z3882,Z7172,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3975,Z7246,(R u1 Z5 1)⟩,⟨Z1032,Z5007,Z1032,Z1032⟩,⟨Z1931,(R Z5534 u93 93),Z1931,Z1931⟩,⟨(R u56 Z2833 56),Z6182,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4631,Z7607,(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5240,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 Z2166 108),(R Z5637 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3195 126),Z6422,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z575,(R Z4814 u93 93),Z575,Z575⟩,⟨(R Z1579 u23 23),(R (R (R Z5339 u90 90) u93 93) u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2404,(R Z5748 u117 117),Z2404,Z2404⟩,⟨Z3445,Z6632,Z3445,Z3445⟩⟩,⟨⟨Z778,Z4929,Z778,Z778⟩,⟨Z1755,Z5431,Z1755,Z1755⟩,⟨Z2635,(R Z5972 u68 68),Z2635,Z2635⟩,⟨Z3651,(R Z6856 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z4115,(R Z7360 u28 28),Z35⟩,⟨Z1105,(R Z5035 u127 127),Z1105,Z1105⟩,⟨(R Z1972 u110 110),(R Z5561 u93 93),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2941 57),Z6240,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4719 u117 117) u127 127),Z7732,(R u1 Z398 1)⟩,⟨Z1372,Z5266,Z1372,Z1372⟩,⟨(R u107 Z2241 107),Z5665,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3303 126),Z6468,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z632,Z4836,Z632,Z632⟩,⟨Z1641,(R Z5358 u90 90),Z1641,Z1641⟩,⟨(R u108 Z2487 108),(R Z5778 u127 127),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3510,Z6710,Z3510,Z3510⟩⟩,⟨⟨(R u1 Z828 1),(R Z4947 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1805 107),(R Z5453 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2661,(R Z6006 u68 68),Z2661,Z2661⟩,⟨Z3735,Z6893,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4311 u90 90) u127 127),Z7490,(R Z87 u68 68)⟩,⟨Z1128,(R (R Z5194 u90 90) u93 93),Z1128,Z1128⟩,⟨Z2041,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z6304,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R Z4768 u90 90),(R Z7766 u28 28),Z459⟩,⟨Z1427,Z5293,Z1427,Z1427⟩,⟨(R u108 Z2284 108),Z5696,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3335,Z6512,Z3335,Z3335⟩⟩,⟨⟨(R Z673 u30 30),Z4861,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1663 1),(R (R Z5378 u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z5830,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,(R (R Z6783 u28 28) u68 68),Z3569,Z3569⟩⟩,⟨⟨Z881,(R Z4967 u93 93),Z881,Z881⟩,⟨(R Z1844 u44 44),(R Z5484 u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6056,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3803,Z6990,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z269,Z4437,Z7538,Z269⟩,⟨(R u56 Z1197 56),Z5216,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2102 57),(R Z5607 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3048 121),(R Z6364 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z499,(R Z4792 u90 90),Z499,Z499⟩,⟨(R u126 Z1541 126),(R Z5317 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z5726,Z2336,Z2336⟩,⟨Z3385,Z6572,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4890 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R (R Z5408 u90 90) u117 117),Z1726,Z1726⟩,⟨Z2596,Z5855,Z2596,Z2596⟩,⟨Z3613,(R Z6816 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R u87 Z961 87),Z4986,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1893,(R Z5511 u93 93),Z1893,Z1893⟩,⟨(R (R Z2717 u84 84) u120 120),Z6124,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3859,Z7077,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4003,(R Z7256 u28 28),(R u1 Z13 1)⟩,⟨(R Z1049 u23 23),Z5013,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u46 Z1942 46),(R (R Z5538 u93 93) u117 117),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2842,Z6192,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z338 7),Z4655,Z7641,(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5246 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5642 u127 127),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3201 126),Z6430,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4819 u93 93),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1614,(R Z5344 u90 90),Z1614,Z1614⟩,⟨Z2425,Z5762,Z2425,Z2425⟩,⟨Z3458,Z6646,Z3458,Z3458⟩⟩,⟨⟨Z782,(R Z4933 u117 117),Z782,Z782⟩,⟨Z1759,Z5436,Z1759,Z1759⟩,⟨Z2646,(R Z5980 u68 68),Z2646,Z2646⟩,⟨Z3663,(R Z6867 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4213,Z7443,(R u1 Z39 1)⟩,⟨Z1113,Z5040,Z1113,Z1113⟩,⟨(R u7 Z1981 7),(R Z5566 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z6256 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4736,(R Z7739 u28 28),(R u65 Z421 65)⟩,⟨Z1378,Z5271,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5671 u127 127),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3319,Z6486,Z3319,Z3319⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4842,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1646,(R Z5363 u90 90),Z1646,Z1646⟩,⟨(R u108 Z2497 108),(R Z5784 u117 117),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3521,(R Z6719 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z847 65),(R Z4952 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z5458,Z1821,Z1821⟩,⟨Z2665,(R Z6020 u68 68),Z2665,Z2665⟩,⟨Z3757,Z6898,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4343,Z7500,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5198 u90 90),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2048,Z5592,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6324,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z470,Z4777,Z7777,Z470⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5299 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2288 108),(R Z5701 u127 127),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3351,Z6526,Z3351,Z3351⟩⟩,⟨⟨Z683,Z4866,Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z5391 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),(R Z5837 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3575,(R Z6791 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4972 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z1849 108),Z5492,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 Z2683 56),Z6076,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3823,(R Z6996 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z292,Z4463,(R Z7568 u28 28),Z292⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5224 u93 93),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u121 Z2117 121),Z5612,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6398,Z3071,Z3071⟩⟩,⟨⟨(R Z519 u43 43),(R Z4797 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R (R Z5323 u90 90) u117 117),Z1553,Z1553⟩,⟨(R Z2346 u110 110),(R Z5731 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3412,Z6584,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),Z4896,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1736,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1736,Z1736⟩,⟨Z2605,(R Z5862 u127 127),Z2605,Z2605⟩,⟨Z3617,(R Z6834 u68 68),Z3617,Z3617⟩⟩,⟨⟨(R u20 Z974 20),Z4991,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1902,(R (R Z5517 u93 93) u117 117),Z1902,Z1902⟩,⟨(R (R Z2740 u54 54) u61 61),Z6134,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3863,(R Z7118 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4059 u90 90),Z7273,(R u1 Z18 1)⟩,⟨Z1079,(R Z5017 u117 117),Z1079,Z1079⟩,⟨Z1956,(R Z5544 u93 93),Z1956,Z1956⟩,⟨(R u56 Z2885 56),Z6212,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4675,(R Z7690 u28 28),(R u7 Z342 7)⟩,⟨Z1358,Z5256,Z1358,Z1358⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z5649 u117 117) u127 127),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3208 126),Z6442,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z593 u68 68),(R Z4824 u93 93),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5348 u90 90) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z5767 u127 127),Z2454,Z2454⟩,⟨Z3472,Z6664,Z3472,Z3472⟩⟩,⟨⟨Z803,(R (R Z4938 u90 90) u93 93),Z803,Z803⟩,⟨Z1763,(R Z5442 u127 127),Z1763,Z1763⟩,⟨Z2651,(R Z5988 u68 68),Z2651,Z2651⟩,⟨Z3670,Z6885,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4239 u117 117),(R Z7452 u28 28),(R u1 Z44 1)⟩,⟨Z1118,(R Z5046 u127 127),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6272,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4741,(R Z7746 u28 28),(R u65 Z428 65)⟩,⟨Z1386,(R Z5276 u127 127),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5685,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3323,(R Z6496 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z654,Z4847,Z654,Z654⟩,⟨Z1652,(R Z5368 u90 90),Z1652,Z1652⟩,⟨(R Z2504 u110 110),Z5818,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3528,(R (R Z6738 u28 28) u68 68),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z856 65),Z4956,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z5466,Z1828,Z1828⟩,⟨(R u20 Z2670 20),(R Z6028 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3776,Z6927,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z163,(R Z4377 u93 93),Z7515,Z163⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5204 u90 90) u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5597 u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z3019 57),Z6344,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z484,Z4782,Z7810,Z484⟩,⟨(R (R Z1446 u84 84) u90 90),Z5305,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u46 Z2299 46),Z5709,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3359,(R Z6534 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z695,(R Z4879 u117 117),Z695,Z695⟩,⟨(R u65 Z1698 65),(R Z5397 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5842 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3593,(R (R Z6796 u28 28) u68 68),Z3593,Z3593⟩⟩,⟨⟨(R Z915 u90 90),(R Z4977 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1856,(R Z5498 u127 127),Z1856,Z1856⟩,⟨Z2694,Z6100,Z2694,Z2694⟩,⟨Z3828,Z7051,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4527,(R Z7589 u28 28),(R (R Z296 u69 69) u72 72)⟩,⟨Z1235,(R Z5229 u93 93),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5625,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6406,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z546,Z4801,Z546,Z546⟩,⟨Z1559,(R (R Z5328 u90 90) u93 93),Z1559,Z1559⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5736,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3424,Z6602,Z3424,Z3424⟩⟩,⟨⟨Z764,(R Z4903 u127 127),Z764,Z764⟩,⟨Z1743,(R Z5420 u93 93),Z1743,Z1743⟩,⟨Z2611,(R (R Z5871 u117 117) u127 127),Z2611,Z2611⟩,⟨Z3633,(R (R Z6840 u28 28) u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z982 20),Z4996,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5524 u93 93),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z2815 126),Z6160,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,(R Z7132 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,Z7298,(R u65 Z31 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5030,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,(R Z5549 u93 93),Z1963,Z1963⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6226,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4707 u127 127),Z7707,(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),Z5261,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5657,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6452,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z620,Z4828,Z620,Z620⟩,⟨Z1637,(R Z5353 u90 90),Z1637,Z1637⟩,⟨(R u46 Z2469 46),Z5772,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3501,Z6686,Z3501,Z3501⟩⟩,⟨⟨(R Z810 u72 72),(R Z4942 u90 90),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1788,Z5447,Z1788,Z1788⟩,⟨Z2657,(R Z5998 u68 68),Z2657,Z2657⟩,⟨Z3696,Z6889,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4265 u90 90),Z7469,(R u65 Z68 65)⟩,⟨Z1124,(R Z5052 u117 117),Z1124,Z1124⟩,⟨(R u7 Z1996 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6292,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,Z4746,(R Z7754 u28 28),Z440⟩,⟨Z1391,(R Z5288 u117 117),Z1391,Z1391⟩,⟨(R u108 Z2280 108),Z5691,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3327,Z6504,Z3327,Z3327⟩⟩,⟨⟨(R u46 Z661 46),(R Z4855 u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1656,(R Z5374 u90 90),Z1656,Z1656⟩,⟨(R u57 Z2515 57),(R Z5824 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,(R Z6756 u68 68),Z3563,Z3563⟩⟩,⟨⟨Z873,(R Z4962 u117 117),Z873,Z873⟩,⟨Z1837,(R Z5472 u127 127),Z1837,Z1837⟩,⟨Z2674,Z6044,Z2674,Z2674⟩,⟨Z3784,Z6957,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4415 u93 93),(R Z7523 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z5210,Z1182,Z1182⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5602,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3031 57),Z6356,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4787 u90 90),Z7834,(R Z490 u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5312 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2306,(R Z5713 u117 117),Z2306,Z2306⟩,⟨Z3376,(R Z6560 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z704 u110 110),Z4884,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1706,(R (R Z5402 u90 90) u127 127),Z1706,Z1706⟩,⟨Z2589,(R Z5848 u117 117),Z2589,Z2589⟩,⟨Z3608,(R (R Z6808 u28 28) u68 68),Z3608,Z3608⟩⟩,⟨⟨(R u20 Z926 20),Z4981,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,(R (R Z5505 u117 117) u127 127),Z1871,Z1871⟩,⟨(R Z2713 u120 120),Z6114,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3833,(R Z7072 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4557,(R Z7594 u28 28),(R u7 Z306 7)⟩,⟨(R u57 Z1245 57),Z5235,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2141 46),Z5632,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u108 Z3116 108),Z6414,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z557,(R Z4809 u117 117),Z557,Z557⟩,⟨Z1569,(R (R Z5334 u90 90) u93 93),Z1569,Z1569⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5742 u127 127),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3430,Z6620,Z3430,Z3430⟩⟩,⟨⟨Z774,Z4924,Z774,Z774⟩,⟨Z1750,(R Z5425 u93 93),Z1750,Z1750⟩,⟨Z2620,(R Z5962 u68 68),Z2620,Z2620⟩,⟨Z3644,(R (R Z6847 u28 28) u68 68),Z3644,Z3644⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5002,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1925,(R (R Z5528 u93 93) u117 117),Z1925,Z1925⟩,⟨(R u56 Z2826 56),Z6168,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3883,(R Z7192 u28 28),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3993 u93 93),(R Z7248 u28 28),(R u1 Z7 1)⟩,⟨(R Z1044 u23 23),(R Z5008 u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u46 Z1935 46),(R Z5535 u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2836,Z6184,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z335 7),(R Z4633 u117 117),Z7613,(R u7 Z335 7)⟩,⟨Z1296,Z5241,Z1296,Z1296⟩,⟨Z2171,Z5638,Z2171,Z2171⟩,⟨(R u126 Z3197 126),Z6424,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4815 u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u87 Z1584 87),(R Z5340 u90 90),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2411,(R (R Z5749 u117 117) u127 127),Z2411,Z2411⟩,⟨Z3446,Z6634,Z3446,Z3446⟩⟩,⟨⟨Z779,Z4930,Z779,Z779⟩,⟨Z1756,Z5432,Z1756,Z1756⟩,⟨Z2642,(R Z5974 u68 68),Z2642,Z2642⟩,⟨Z3656,(R Z6858 u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4119 u127 127),(R Z7413 u28 28),(R u1 Z36 1)⟩,⟨Z1108,Z5036,Z1108,Z1108⟩,⟨(R Z1974 u110 110),(R (R Z5562 u93 93) u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2946 57),Z6244,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4731 u127 127),(R Z7733 u28 28),(R u1 Z405 1)⟩,⟨Z1373,(R Z5267 u127 127),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5666,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3306 126),Z6472,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z4837 u127 127),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1642,(R (R Z5359 u90 90) u117 117),Z1642,Z1642⟩,⟨Z2488,(R Z5779 u117 117),Z2488,Z2488⟩,⟨Z3512,Z6712,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4948 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5454,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2662,(R Z6008 u68 68),Z2662,Z2662⟩,⟨Z3752,Z6894,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4317,(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5195 u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u56 Z2042 56),(R (R Z5586 u93 93) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2962 121),Z6308,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z461,Z4771,(R Z7768 u28 28),Z461⟩,⟨Z1430,(R Z5294 u117 117),Z1430,Z1430⟩,⟨(R u108 Z2285 108),(R Z5697 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3337,Z6514,Z3337,Z3337⟩⟩,⟨⟨Z679,Z4862,Z679,Z679⟩,⟨(R u1 Z1666 1),(R Z5380 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R Z5831 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z6785 u68 68),Z3570,Z3570⟩⟩,⟨⟨Z882,(R Z4968 u93 93),Z882,Z882⟩,⟨Z1845,(R Z5487 u127 127),Z1845,Z1845⟩,⟨Z2680,Z6058,Z2680,Z2680⟩,⟨Z3805,(R Z6992 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z270,Z4445,Z7539,Z270⟩,⟨(R u56 Z1198 56),(R Z5218 u117 117),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2105 u43 43),Z5609,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6368,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z514,(R Z4793 u90 90),Z514,Z514⟩,⟨(R u126 Z1542 126),(R Z5319 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2342 u110 110),Z5727,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3386,Z6576,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4892,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5410 u90 90),Z1729,Z1729⟩,⟨Z2598,(R Z5856 u127 127),Z2598,Z2598⟩,⟨Z3614,(R Z6817 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4987 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1894,(R Z5513 u93 93),Z1894,Z1894⟩,⟨(R (R Z2718 u84 84) u120 120),Z6128,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3860,Z7080,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4035 u117 117),Z7265,(R u1 Z15 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5014,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1951,(R Z5540 u93 93),Z1951,Z1951⟩,⟨(R Z2851 u23 23),(R Z6196 u28 28),(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4659 u117 117),(R Z7647 u28 28),(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5251,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5645,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3203 126),Z6432,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z584,(R Z4820 u93 93),Z584,Z584⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5345 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),Z5763,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3469,Z6650,Z3469,Z3469⟩⟩,⟨⟨Z796,Z4935,Z796,Z796⟩,⟨Z1760,Z5437,Z1760,Z1760⟩,⟨Z2647,(R Z5982 u68 68),Z2647,Z2647⟩,⟨Z3665,(R Z6876 u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4229,(R Z7444 u28 28),(R u1 Z40 1)⟩,⟨Z1114,(R Z5041 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R Z5567 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),Z6260,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4737 u93 93),(R Z7741 u28 28),(R u65 Z422 65)⟩,⟨Z1379,Z5272,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5680,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3320,Z6488,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z4843,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1649,(R Z5365 u90 90),Z1649,Z1649⟩,⟨(R u108 Z2498 108),(R (R Z5785 u117 117) u127 127),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3522,(R Z6720 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z851 65),Z4953,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z5460 u117 117),Z1822,Z1822⟩,⟨Z2666,(R Z6022 u68 68),Z2666,Z2666⟩,⟨Z3762,Z6899,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4353 u117 117),Z7507,(R u20 Z158 20)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5200 u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u56 Z2049 56),Z5593,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6328,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z473,Z4778,Z7789,Z473⟩,⟨(R Z1443 u90 90),Z5301,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 Z2294 108),(R Z5703 u117 117),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3352,Z6528,Z3352,Z3352⟩⟩,⟨⟨Z689,(R Z4867 u127 127),Z689,Z689⟩,⟨(R u65 Z1692 65),(R (R Z5393 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z5838,Z2560,Z2560⟩,⟨Z3579,(R Z6793 u68 68),Z3579,Z3579⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4973 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1850,(R Z5493 u127 127),Z1850,Z1850⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6084,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3824,(R Z6999 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z293,Z4473,(R Z7578 u28 28),Z293⟩,⟨(R u56 Z1202 56),(R Z5225 u93 93),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2119 121),(R Z5613 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6400,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4798 u90 90) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1554,(R Z5325 u90 90),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5732,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3413,Z6592,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4897 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,(R (R Z5417 u90 90) u127 127),Z1739,Z1739⟩,⟨Z2607,(R Z5864 u117 117),Z2607,Z2607⟩,⟨Z3619,(R Z6837 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R u20 Z976 20),Z4992,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1918 u103 103) u117 117),(R Z5519 u93 93),(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6136,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3864,Z7126,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4065 u93 93),Z7285,(R u65 Z21 65)⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨Z1957,(R Z5545 u93 93),Z1957,Z1957⟩,⟨(R u56 Z2888 56),Z6214,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z343 7),Z4687,(R Z7692 u28 28),(R u7 Z343 7)⟩,⟨Z1359,(R Z5257 u127 127),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5652 u127 127),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6444,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z599,(R (R Z4825 u93 93) u127 127),Z599,Z599⟩,⟨Z1633,(R Z5350 u90 90),Z1633,Z1633⟩,⟨(R u46 Z2456 46),Z5768,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3475,Z6672,Z3475,Z3475⟩⟩,⟨⟨(R (R Z805 u72 72) u79 79),(R Z4939 u90 90),(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨Z1764,Z5443,Z1764,Z1764⟩,⟨Z2652,(R (R Z5990 u28 28) u68 68),Z2652,Z2652⟩,⟨Z3689,Z6886,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4247,Z7461,(R u1 Z45 1)⟩,⟨Z1119,(R Z5047 u117 117),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6276,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4743,(R Z7749 u28 28),(R u65 Z430 65)⟩,⟨Z1388,Z5285,Z1388,Z1388⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5686 u127 127),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3324,Z6498,Z3324,Z3324⟩⟩,⟨⟨(R u46 Z656 46),(R Z4848 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1653,(R (R Z5369 u90 90) u117 117),Z1653,Z1653⟩,⟨Z2507,(R Z5819 u117 117),Z2507,Z2507⟩,⟨Z3530,(R Z6746 u68 68),Z3530,Z3530⟩⟩,⟨⟨Z859,Z4958,Z859,Z859⟩,⟨Z1830,Z5467,Z1830,Z1830⟩,⟨(R u56 Z2671 56),Z6030,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3778,Z6937,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4397 u93 93),Z7517,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5206 u90 90),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5598,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z3020 57),Z6348,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4783 u127 127),Z7817,(R Z487 u90 90)⟩,⟨Z1458,(R Z5306 u127 127),Z1458,Z1458⟩,⟨(R u46 Z2300 46),Z5710,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3372,(R Z6536 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z701 u110 110),Z4881,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1700 65),(R Z5398 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5843 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3594,(R Z6804 u68 68),Z3594,Z3594⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4978 u93 93) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z1858 108),Z5501,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2695,Z6104,Z2695,Z2695⟩,⟨Z3829,Z7059,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4535,(R Z7590 u28 28),(R (R Z297 u69 69) u72 72)⟩,⟨(R u57 Z1239 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5626,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3102,Z6408,Z3102,Z3102⟩⟩,⟨⟨Z547,Z4803,Z547,Z547⟩,⟨Z1560,(R (R Z5330 u90 90) u93 93),Z1560,Z1560⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5737 u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3425,Z6604,Z3425,Z3425⟩⟩,⟨⟨Z765,(R Z4921 u90 90),Z765,Z765⟩,⟨Z1744,(R Z5421 u93 93),Z1744,Z1744⟩,⟨Z2612,(R Z5954 u68 68),Z2612,Z2612⟩,⟨Z3635,(R (R Z6841 u28 28) u68 68),Z3635,Z3635⟩⟩,⟨⟨(R u20 Z983 20),(R Z4998 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5525 u93 93),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 Z2816 126),Z6162,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3880,(R Z7135 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,Z7300,(R u65 Z32 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5031,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1966,(R (R Z5550 u93 93) u127 127),Z1966,Z1966⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6228,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4713 u117 117),Z7713,(R u1 Z392 1)⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨(R u107 Z2226 107),Z5661,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6456 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z621,Z4831,Z621,Z621⟩,⟨Z1638,(R Z5355 u90 90),Z1638,Z1638⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5773 u127 127),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3503,Z6688,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z817 1),(R Z4944 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),Z5448,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2658,(R Z6000 u68 68),Z2658,Z2658⟩,⟨Z3703,Z6890,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4289 u90 90),Z7481,(R u65 Z69 65)⟩,⟨Z1125,(R (R Z5053 u117 117) u127 127),Z1125,Z1125⟩,⟨(R u7 Z1997 7),(R Z5579 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6296,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z452,(R Z4747 u117 117),(R Z7757 u28 28),Z452⟩,⟨Z1392,Z5290,Z1392,Z1392⟩,⟨(R u108 Z2281 108),(R Z5692 u127 127),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3328,Z6506,Z3328,Z3328⟩⟩,⟨⟨Z663,Z4857,Z663,Z663⟩,⟨Z1657,(R Z5375 u90 90),Z1657,Z1657⟩,⟨(R u57 Z2516 57),Z5826,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3564,(R Z6757 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u20 Z875 20),Z4964,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1839 u44 44),Z5481,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u20 Z2675 20),Z6048,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3787,(R Z6961 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4419 u93 93) u127 127),(R Z7524 u28 28),Z247⟩,⟨(R u20 Z1193 20),Z5211,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2083,Z5603,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6358,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4788 u90 90),Z7835,(R Z491 u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5314 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2308,Z5715,Z2308,Z2308⟩,⟨Z3380,(R Z6562 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),(R Z4885 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R (R Z5404 u90 90) u117 117),Z1712,Z1712⟩,⟨Z2590,(R (R Z5849 u117 117) u127 127),Z2590,Z2590⟩,⟨Z3609,(R Z6810 u68 68),Z3609,Z3609⟩⟩,⟨⟨(R Z943 u23 23),Z4983,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1879,(R Z5508 u127 127),Z1879,Z1879⟩,⟨(R (R Z2714 u84 84) u120 120),Z6116,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3835,Z7073,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4571,(R Z7595 u28 28),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),Z5236,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2154 46),Z5633,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u108 Z3117 108),Z6416,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4811,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1572,(R (R Z5335 u90 90) u93 93),Z1572,Z1572⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5743 u117 117),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3437,Z6622,Z3437,Z3437⟩⟩,⟨⟨Z775,Z4925,Z775,Z775⟩,⟨Z1752,(R (R Z5427 u93 93) u117 117),Z1752,Z1752⟩,⟨Z2623,(R Z5964 u68 68),Z2623,Z2623⟩,⟨Z3645,(R Z6848 u68 68),Z3645,Z3645⟩⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z5004,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u46 Z1926 46),(R Z5530 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u56 Z2827 56),Z6172,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3884,Z7200,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3995 u93 93),(R Z7252 u28 28),(R u1 Z11 1)⟩,⟨(R Z1046 u23 23),Z5010,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1937,(R Z5536 u93 93),Z1937,Z1937⟩,⟨Z2837,Z6188,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z336 7),Z4643,Z7625,(R u7 Z336 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5243 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2177 108),(R Z5639 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3199 126),Z6426,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z578,(R Z4816 u93 93),Z578,Z578⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5341 u90 90),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2415,(R Z5752 u127 127),Z2415,Z2415⟩,⟨Z3447,Z6636,Z3447,Z3447⟩⟩,⟨⟨Z780,Z4931,Z780,Z780⟩,⟨Z1757,Z5433,Z1757,Z1757⟩,⟨Z2643,(R Z5976 u68 68),Z2643,Z2643⟩,⟨Z3658,(R Z6861 u68 68),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4193,(R Z7434 u28 28),(R u1 Z37 1)⟩,⟨Z1110,Z5037,Z1110,Z1110⟩,⟨(R Z1975 u110 110),(R Z5564 u93 93),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2947 57),Z6248,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4734,(R Z7734 u28 28),(R u65 Z415 65)⟩,⟨Z1374,Z5269,Z1374,Z1374⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5668 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6476,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4838,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1643,(R Z5361 u90 90),Z1643,Z1643⟩,⟨Z2489,Z5781,Z2489,Z2489⟩,⟨Z3515,(R Z6713 u68 68),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z843 65),(R Z4950 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5456,Z1818,Z1818⟩,⟨Z2663,(R Z6010 u68 68),Z2663,Z2663⟩,⟨Z3754,Z6895,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,Z7496,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5196 u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u56 Z2044 56),Z5587,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2963 121),(R Z6312 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z462,Z4772,Z7769,Z462⟩,⟨Z1439,Z5296,Z1439,Z1439⟩,⟨(R u108 Z2286 108),(R Z5698 u117 117),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3339,Z6516,Z3339,Z3339⟩⟩,⟨⟨Z680,Z4863,Z680,Z680⟩,⟨(R u1 Z1668 1),(R (R Z5381 u90 90) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2547 121),(R Z5833 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R Z6786 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z897,(R Z4969 u93 93),Z897,Z897⟩,⟨(R u108 Z1846 108),Z5488,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u20 Z2681 20),Z6060,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3806,(R Z6993 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z290,Z4451,Z7559,Z290⟩,⟨(R u20 Z1199 20),(R Z5221 u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5610,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3059 121),Z6382,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4794 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1546 126),(R Z5320 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2344 u110 110),(R Z5728 u117 117),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3388,Z6580,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R Z4893 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R (R Z5411 u90 90) u127 127),Z1734,Z1734⟩,⟨Z2599,(R Z5858 u117 117),Z2599,Z2599⟩,⟨Z3615,(R Z6818 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R u20 Z971 20),Z4989,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1895,(R Z5514 u93 93),Z1895,Z1895⟩,⟨Z2732,(R Z6130 u28 28),Z2732,Z2732⟩,⟨Z3861,Z7093,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4041,Z7267,(R u1 Z16 1)⟩,⟨Z1076,Z5015,Z1076,Z1076⟩,⟨Z1953,(R (R Z5541 u93 93) u127 127),Z1953,Z1953⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6200,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4667,(R Z7650 u28 28),(R u7 Z340 7)⟩,⟨Z1341,Z5252,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5646 u127 127),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3204 126),Z6438,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4821 u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5346 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z5764 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3470,Z6652,Z3470,Z3470⟩⟩,⟨⟨Z797,(R Z4936 u127 127),Z797,Z797⟩,⟨Z1761,(R Z5439 u117 117),Z1761,Z1761⟩,⟨Z2648,(R Z5984 u68 68),Z2648,Z2648⟩,⟨Z3666,(R Z6883 u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R Z7446 u28 28),(R u1 Z41 1)⟩,⟨Z1115,(R Z5043 u117 117),Z1115,Z1115⟩,⟨(R u7 Z1986 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6264,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4738,(R Z7742 u28 28),(R u65 Z424 65)⟩,⟨Z1381,(R Z5273 u117 117),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5681,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3321,Z6492,Z3321,Z3321⟩⟩,⟨⟨Z652,Z4844,Z652,Z652⟩,⟨Z1650,(R Z5366 u90 90),Z1650,Z1650⟩,⟨(R u108 Z2499 108),(R Z5788 u127 127),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3524,(R Z6733 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z853 65),Z4954,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,(R Z5463 u127 127),Z1824,Z1824⟩,⟨(R u56 Z2667 56),(R Z6024 u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3763,Z6900,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4355 u117 117),Z7510,(R u20 Z160 20)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5201 u90 90),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2052,(R Z5594 u117 117),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6332,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z479,Z4779,Z7798,Z479⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5302 u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2295,(R (R Z5704 u117 117) u127 127),Z2295,Z2295⟩,⟨Z3353,Z6530,Z3353,Z3353⟩⟩,⟨⟨Z690,Z4876,Z690,Z690⟩,⟨(R u65 Z1694 65),(R Z5395 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z5839 u117 117),Z2576,Z2576⟩,⟨Z3589,(R Z6794 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R Z913 u84 84),(R Z4974 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1852 108),(R Z5495 u117 117),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6092,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3826,Z7042,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4495,Z7586,(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 Z1210 87),(R Z5227 u93 93),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5615,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6402,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4799 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1556,(R (R Z5326 u90 90) u127 127),Z1556,Z1556⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5733,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3415,Z6596,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R Z4899 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R Z5418 u93 93),Z1740,Z1740⟩,⟨Z2608,(R (R Z5865 u117 117) u127 127),Z2608,Z2608⟩,⟨Z3620,(R Z6838 u68 68),Z3620,Z3620⟩⟩,⟨⟨(R u20 Z977 20),Z4994,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5521 u93 93),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6148,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3866,Z7127,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4067 u93 93),Z7292,(R u65 Z22 65)⟩,⟨Z1088,(R Z5020 u127 127),Z1088,Z1088⟩,⟨Z1960,(R Z5546 u93 93),Z1960,Z1960⟩,⟨(R u56 Z2897 56),Z6216,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4695 u117 117),(R Z7695 u28 28),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5258,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5653,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3231,Z6448,Z3231,Z3231⟩⟩,⟨⟨Z609,Z4826,Z609,Z609⟩,⟨Z1634,(R (R Z5351 u90 90) u127 127),Z1634,Z1634⟩,⟨(R u46 Z2458 46),Z5769,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3498,Z6680,Z3498,Z3498⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z4940 u90 90),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1765,Z5444,Z1765,Z1765⟩,⟨Z2655,(R (R Z5992 u28 28) u68 68),Z2655,Z2655⟩,⟨Z3690,Z6887,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4259 u90 90) u93 93),Z7463,(R u65 Z66 65)⟩,⟨Z1121,Z5049,Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R Z5575 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6284,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4744,(R Z7752 u28 28),(R u65 Z431 65)⟩,⟨Z1389,Z5286,Z1389,Z1389⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5687,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3325,Z6500,Z3325,Z3325⟩⟩,⟨⟨Z657,Z4852,Z657,Z657⟩,⟨Z1654,(R Z5371 u90 90),Z1654,Z1654⟩,⟨(R u57 Z2509 57),Z5821,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R Z6753 u68 68),Z3531,Z3531⟩⟩,⟨⟨Z864,Z4959,Z864,Z864⟩,⟨Z1831,(R Z5469 u117 117),Z1831,Z1831⟩,⟨(R u56 Z2672 56),Z6032,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3780,Z6941,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4403 u93 93),Z7520,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5207 u90 90) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5600,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3022 57),Z6350,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z488,(R (R Z4785 u90 90) u93 93),Z7825,Z488⟩,⟨Z1461,(R Z5308 u117 117),Z1461,Z1461⟩,⟨(R u46 Z2302 46),Z5711,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3373,(R Z6550 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z702 u110 110),(R Z4882 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1701 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5845,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3596,(R Z6805 u68 68),Z3596,Z3596⟩⟩,⟨⟨Z917,Z4979,Z917,Z917⟩,⟨(R u108 Z1861 108),(R Z5502 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2700,Z6108,Z2700,Z2700⟩,⟨Z3830,Z7063,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4545,(R Z7591 u28 28),(R Z298 u69 69)⟩,⟨(R u57 Z1242 57),(R Z5233 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z5628 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3114 108),(R Z6410 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z548,Z4806,Z548,Z548⟩,⟨Z1563,(R (R Z5332 u90 90) u93 93),Z1563,Z1563⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5739 u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3427,Z6610,Z3427,Z3427⟩⟩,⟨⟨Z770,Z4922,Z770,Z770⟩,⟨Z1746,(R Z5423 u93 93),Z1746,Z1746⟩,⟨Z2613,(R Z5956 u68 68),Z2613,Z2613⟩,⟨Z3641,(R (R Z6843 u28 28) u68 68),Z3641,Z3641⟩⟩,⟨⟨(R u20 Z986 20),Z5000,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5526 u93 93),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z2818 126),Z6164,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,Z7165,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4105 u117 117),Z7302,(R u65 Z33 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5032 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,(R Z5559 u93 93),Z1969,Z1969⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6232,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4715 u117 117),Z7717,(R u1 Z395 1)⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨(R u107 Z2230 107),(R Z5662 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6460,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z623,Z4832,Z623,Z623⟩,⟨Z1639,(R Z5356 u90 90),Z1639,Z1639⟩,⟨(R u108 Z2485 108),(R Z5775 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3505,Z6702,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z819 1),(R Z4945 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1791 u43 43),(R Z5450 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2659,(R Z6002 u68 68),Z2659,Z2659⟩,⟨Z3708,(R Z6891 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4295 u90 90),Z7482,(R u65 Z70 65)⟩,⟨Z1126,(R Z5056 u127 127),Z1126,Z1126⟩,⟨Z2030,(R (R Z5580 u93 93) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2959 121),Z6298,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z453,Z4749,(R Z7761 u28 28),Z453⟩,⟨Z1393,(R Z5291 u127 127),Z1393,Z1393⟩,⟨(R u108 Z2282 108),Z5693,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3331,Z6508,Z3331,Z3331⟩⟩,⟨⟨(R u46 Z665 46),(R Z4858 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1658,(R Z5376 u90 90),Z1658,Z1658⟩,⟨(R u57 Z2518 57),(R Z5827 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z6759 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u20 Z877 20),(R Z4965 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1842 u44 44),Z5482,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u56 Z2677 56),Z6050,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3789,Z6980,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z267,Z4429,(R Z7526 u28 28),Z267⟩,⟨(R u20 Z1194 20),Z5212,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2093 57),(R Z5604 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),Z6360,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4789 u90 90),Z7848,(R Z492 u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5315 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2310,(R Z5716 u127 127),Z2310,Z2310⟩,⟨Z3382,(R Z6566 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z4887,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R Z5406 u90 90),Z1723,Z1723⟩,⟨Z2592,(R Z5852 u127 127),Z2592,Z2592⟩,⟨Z3610,(R Z6811 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u87 Z956 87),Z4984,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1885,(R Z5509 u93 93),Z1885,Z1885⟩,⟨(R (R Z2715 u84 84) u120 120),Z6118,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3854,Z7075,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4583,(R Z7596 u28 28),(R u7 Z310 7)⟩,⟨(R u121 Z1276 121),Z5237,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5634 u117 117),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3119,Z6418,Z3119,Z3119⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4812 u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1574 u23 23),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5745,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3441,Z6626,Z3441,Z3441⟩⟩,⟨⟨Z776,Z4926,Z776,Z776⟩,⟨Z1753,(R Z5429 u93 93),Z1753,Z1753⟩,⟨Z2632,(R Z5968 u68 68),Z2632,Z2632⟩,⟨Z3647,(R Z6849 u68 68),Z3647,Z3647⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5005,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1928,(R (R Z5531 u93 93) u127 127),Z1928,Z1928⟩,⟨(R u56 Z2828 56),Z6176,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3886,(R Z7217 u28 28),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39064 ok39064)
