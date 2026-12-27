import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28540 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131950455947316) (lf 90117) (lf 90117)) (node (lf 55528357404707) (lf 9150566939844758159404) (lf 55528357404707) (lf 55528357404707)) (node (lf 123709085573325) (lf 9372026973210245202010) (lf 123709085573325) (lf 123709085573325)) (lf 7986798679)) (node (node (lf 352267) (lf 1053962166686400523) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 1080983764853276724) (lf 12819243183) (lf 12819243183)) (node (lf 12765570287405265141786) (lf 1044949471886704648) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244301)) (node (node (lf 1812111379) (lf 954848888546983964) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 9371954898024021098554) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181459523) (lf 936831191234412566) (lf 7181459523) (lf 7181459523)) (lf 3457353)) (node (node (lf 1286173) (lf 15033172008) (lf 1286173) (lf 1286173)) (node (lf 58829979607107) (lf 131957099724906) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 122058139484202) (lf 69826438324327) (lf 69826438324327)) (lf 3473779))) (node (node (node (lf 1204359) (lf 13691314252) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 1053944574500094004) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839151171) (lf 9372063010803357253738) (lf 5839151171) (lf 5839151171)) (lf 25233924214)) (node (node (lf 112711552835717) (lf 1080949679992307736) (lf 112711552835717) (lf 112711552835717)) (node (lf 131953275027628) (lf 1144042956669141044) (lf 131953275027628) (lf 131953275027628)) (node (lf 69825498701855) (lf 1071933684510441484) (lf 69825498701855) (lf 69825498701855)) (lf 3277079)) (node (node (lf 46732801155093) (lf 7896044218846057807900) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732412989545260630046) (lf 117661435084876) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 195719848296484) (lf 999900282681540634) (lf 195719848296484) (lf 195719848296484)) (lf 3391829)) (node (node (lf 1302559) (lf 1053968763756265512) (lf 1302559) (lf 1302559)) (node (lf 8634058124478226456714) (lf 1008923970718318664) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485231) (lf 936845484885590064) (lf 140203773485231) (lf 140203773485231)) (lf 3473791))) (node (node (node (lf 4630618117) (lf 15435874315) (lf 4630618117) (lf 4630618117)) (node (lf 1333088032240467976) (lf 117653516124212) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1531270608053633044) (lf 693629114103578632) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17114783935)) (node (node (lf 1695883) (lf 12214255640) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 139650191573046) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245099679) (lf 828753600833699860) (lf 122610245099679) (lf 122610245099679)) (lf 3244331)) (node (node (lf 84023517438318590189256710) (lf 1053928081825792028) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 136353669906516) (lf 5033746499) (lf 5033746499)) (node (lf 1071984270166999206) (lf 87965628399648) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375457)) (node (node (lf 12819095707) (lf 8043600165833586163756) (lf 12819095707) (lf 12819095707)) (node (lf 13758972044) (lf 1144050653250650184) (lf 13758972044) (lf 13758972044)) (node (lf 132507192074449) (lf 130854232637510) (lf 132507192074449) (lf 132507192074449)) (lf 123154362794008))) (node (node (node (lf 1368199) (lf 139647037456456) (lf 1368199) (lf 1368199)) (node (lf 11812577444) (lf 1008922871206674484) (lf 11812577444) (lf 11812577444)) (node (lf 16711868629) (lf 101164197134344) (lf 16711868629) (lf 16711868629)) (lf 3227907)) (node (node (lf 3288604689) (lf 131948912115736) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 123157785346106) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321377) (lf 1071938082557181972) (lf 15101321377) (lf 15101321377)) (lf 3309887)) (node (node (lf 1261025489527668744) (lf 112155286732840) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 98530627489893313900199942) (lf 139652607492186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 855785095410728998) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3391851)) (node (node (lf 1008894837821505680) (lf 136350985551916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966972619) (lf 9372026969911710318676) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 127557308121156) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 112155286634503)))) (node (node (node (node (lf 155659) (lf 12214255627) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 9371972904725949218860) (lf 55528894308389) (lf 55528894308389)) (node (lf 132505178579089) (lf 8855473106447699329120) (lf 132505178579089) (lf 132505178579089)) (lf 16712130791)) (node (node (lf 1663115) (lf 1053965465221333003) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 1035951066443415604) (lf 16040583343) (lf 16040583343)) (node (lf 122060489244874) (lf 666609715362562060) (lf 122060489244874) (lf 122060489244874)) (lf 3162383)) (node (node (lf 12013707411) (lf 1144000075715117084) (lf 12013707411) (lf 12013707411)) (node (lf 12550815898) (lf 13690830920) (lf 12550815898) (lf 12550815898)) (node (lf 15369789603) (lf 127553415725078) (lf 15369789603) (lf 15369789603)) (lf 3293515)) (node (node (lf 18143888187405) (lf 16643981352) (lf 18143888187405) (lf 18143888187405)) (node (lf 113813212455107) (lf 139654083887216) (lf 113813212455107) (lf 113813212455107)) (node (lf 110621361578709332299202606) (lf 999910174259494954) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3424633))) (node (node (node (lf 1335435) (lf 14228217940) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 14227767348) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 666607516205088776) (lf 14295916739) (lf 14295916739)) (lf 16712130793)) (node (node (lf 7527046280383705464964) (lf 327704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131953275011216) (lf 102266795671606) (lf 131953275011216) (lf 131953275011216)) (node (lf 69825364451359) (lf 909828289194442764) (lf 69825364451359) (lf 69825364451359)) (lf 3162395)) (node (node (lf 117108525670547) (lf 116558702215196) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911309471) (lf 126457528238156) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369781412) (lf 828752502127362080) (lf 15369781412) (lf 15369781412)) (lf 3539285)) (node (node (lf 6375612447) (lf 1144042956669141032) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 1144034160575987784) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762366017710) (lf 936853188446388286) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 100064618266635))) (node (node (node (lf 10000343173) (lf 16107044875) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 128649974579252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295908500) (lf 1044923083607244808) (lf 14295908500) (lf 14295908500)) (lf 140204310388927)) (node (node (lf 1433759) (lf 14227767320) (lf 1433759) (lf 1433759)) (node (lf 65424633159703) (lf 9150593966940080570422) (lf 65424633159703) (lf 65424633159703)) (node (lf 8265145767599913156766) (lf 101165002424340) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375413)) (node (node (lf 118209782210711) (lf 8486457122796149047324) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161633475) (lf 125358687682646) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404901) (lf 127554086813728) (lf 132506789404901) (lf 132506789404901)) (lf 3490145)) (node (node (lf 14966841503) (lf 102266124582956) (lf 14966841503) (lf 14966841503)) (node (lf 5436465223) (lf 9150548943038434689100) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 127557308973136) (lf 132507191877809) (lf 132507191877809)) (lf 139647037456408))) (node (node (node (lf 40134926082057) (lf 1053954470104891403) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 1080980466318344244) (lf 1433647) (lf 1433647)) (node (lf 15034138836) (lf 1071957875511640072) (lf 15034138836) (lf 15034138836)) (lf 3482023)) (node (node (lf 10805715085) (lf 1026937269984591896) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 131953878499386) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843409) (lf 6125039690877872898070) (lf 1843409) (lf 1843409)) (lf 3178821)) (node (node (lf 85232590831888008332066826) (lf 126450682724392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535120453701) (lf 131956428636256) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139978) (lf 936849888703545382) (lf 130857656139978) (lf 130857656139978)) (lf 3285391)) (node (node (lf 123156108116112) (lf 1116987273641525292) (lf 123156108116112) (lf 123156108116112)) (node (lf 1712209) (lf 9150566962934502342742) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 999910174259494982) (lf 1859795) (lf 1859795)) (lf 139646432772103)))) (node (node (node (node (lf 548883) (lf 102263910105146) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 9372026947921477763116) (lf 125905692565637) (lf 125905692565637)) (node (lf 8855446076609906966672) (lf 9150666047623862812768) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 17114783959)) (node (node (lf 81000834017446539126980612) (lf 1080989262411497483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 1144037459110920244) (lf 62125695672361) (lf 62125695672361)) (node (lf 999919527894007962) (lf 693631313126834188) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293455)) (node (node (lf 14161207443) (lf 1035913683047710748) (lf 14161207443) (lf 14161207443)) (node (lf 434221) (lf 15033172040) (lf 434221) (lf 434221)) (node (lf 15772442819) (lf 828750302701420570) (lf 15772442819) (lf 15772442819)) (lf 3457357)) (node (node (lf 88521223397517) (lf 1117004865827602472) (lf 88521223397517) (lf 88521223397517)) (node (lf 129206375243971) (lf 1008918473160097864) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090799) (lf 101166881488944) (lf 132507192090799) (lf 132507192090799)) (lf 3539321))) (node (node (node (lf 1597603) (lf 14630469639) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 15301640244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134419) (lf 1044916486537379848) (lf 14430134419) (lf 14430134419)) (lf 16712016057)) (node (node (lf 81605370723245044590002182) (lf 11543085080) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 117659958689846) (lf 12550856883) (lf 12550856883)) (node (lf 105785658228184424395685918) (lf 936825693676290060) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211553)) (node (node (lf 116558702747794) (lf 125354795368476) (lf 116558702747794) (lf 116558702747794)) (node (lf 140200551833775) (lf 139651667968076) (lf 140200551833775) (lf 140200551833775)) (node (lf 13208400242012121219142) (lf 87965628186656) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391835)) (node (node (lf 4228112407) (lf 963864884029063212) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104516) (lf 1117018059967332424) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9372022478413690945710) (lf 111063023042628) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 85770966892568))) (node (node (node (lf 11074183301) (lf 112155286896651) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 954875276826345524) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104422856248672278) (lf 747672309632122888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2089201)) (node (node (lf 1187857) (lf 15435874328) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 9371999931821271629878) (lf 105015777091763) (lf 105015777091763)) (node (lf 9371950412022486253726) (lf 1071957876316946452) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522869)) (node (node (lf 963870386419851398) (lf 8855446047466539712540) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 46734412161093) (lf 136353804124246) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117024664621465828) (lf 101166076182564) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424613)) (node (node (lf 53328528744465) (lf 116559775957036) (lf 53328528744465) (lf 53328528744465)) (node (lf 6375989323) (lf 9371972922318135263308) (lf 6375989323) (lf 6375989323)) (node (lf 16174948529) (lf 130857454469230) (lf 16174948529) (lf 16174948529)) (lf 10469212171))) (node (node (node (lf 79174032212100) (lf 981901273039798283) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 1008923970718318644) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 1071931485487398920) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 11879456905) (lf 1026938369496236056) (lf 11879456905) (lf 11879456905)) (node (lf 16644513974) (lf 9371864826031473524794) (lf 16644513974) (lf 16644513974)) (node (lf 1859683) (lf 828753600967917590) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 102814874558611) (lf 12482723880) (lf 102814874558611) (lf 102814874558611)) (node (lf 1477224663142154308) (lf 128658162139236) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1957999) (lf 91264163282982) (lf 1957999) (lf 1957999)) (lf 3408241)) (node (node (lf 11208532131) (lf 9150503889449974857772) (lf 11208532131) (lf 11208532131)) (node (lf 62127843418185) (lf 8634103164865969160278) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 127557308121158) (lf 2023543) (lf 2023543)) (lf 11543863340)))) (node (node (node (node (lf 1204357) (lf 1105992) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 1053942375476805684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 9150639029324633423974) (lf 5839167571) (lf 5839167571)) (lf 16577650871)) (node (node (lf 112710479126669) (lf 10469212184) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124826914795094032) (lf 1117019159478976564) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332690001999) (lf 855760899175432204) (lf 53332690001999) (lf 53332690001999)) (lf 3227925)) (node (node (lf 29138736029715) (lf 100066027552796) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564735) (lf 16107044936) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 999883785980166170) (lf 55531981545509) (lf 55531981545509)) (lf 3244369)) (node (node (lf 87971467575444) (lf 1053959967663112232) (lf 87971467575444) (lf 87971467575444)) (node (lf 129207314800843) (lf 1008922871206674504) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485287) (lf 1071957878195994672) (lf 140203773485287) (lf 140203773485287)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 15033171979) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 16643981364) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 7674521149379438624776) (lf 1744981) (lf 1744981)) (lf 1720444884563640382)) (node (node (lf 1433745) (lf 125351036878872) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 126456051843126) (lf 12550824083) (lf 12550824083)) (node (lf 123710025195679) (lf 675621312663830548) (lf 123710025195679) (lf 123710025195679)) (lf 3309863)) (node (node (lf 30238650343447) (lf 136349911810076) (lf 30238650343447) (lf 30238650343447)) (node (lf 1144019320927797406) (lf 125358553464916) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 135805726957799) (lf 101165807747104) (lf 135805726957799) (lf 135805726957799)) (lf 3162463)) (node (node (lf 10805829783) (lf 1053936877918650412) (lf 10805829783) (lf 10805829783)) (node (lf 114912724082829) (lf 1080992560946430024) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317723713584) (lf 130854232637508) (lf 202317723713584) (lf 202317723713584)) (lf 196619))) (node (node (node (lf 319495) (lf 123151745351687) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1080976068271767604) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038103) (lf 828759097586614280) (lf 14967038103) (lf 14967038103)) (lf 1974497)) (node (node (lf 5435957261) (lf 17046683672) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 112162668904506) (lf 105015642841255) (lf 105015642841255)) (node (lf 193520556818464) (lf 909808493555925012) (lf 193520556818464) (lf 193520556818464)) (lf 3178813)) (node (node (lf 18143619768329) (lf 981879282806915112) (lf 18143619768329) (lf 18143619768329)) (node (lf 97926090784102505085681668) (lf 126458467762266) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355549880548) (lf 936838887815823396) (lf 136355549880548) (lf 136355549880548)) (lf 3408231)) (node (node (lf 10625756950164884619280) (lf 125355869110316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7449862223) (lf 9150548947436481200212) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 15569829956) (lf 974899) (lf 974899)) (lf 327687))) (node (node (node (lf 9664798854) (lf 1053959967663112203) (lf 9664798854) (lf 9664798854)) (node (lf 4228243495) (lf 1144031961552699444) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275530) (lf 127552476200968) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293449)) (node (node (lf 14027202705) (lf 774704900767809564) (lf 14027202705) (lf 14027202705)) (node (lf 2031801) (lf 8634040099078023069754) (lf 2031801) (lf 2031801)) (node (lf 6778806307) (lf 999900282413105174) (lf 6778806307) (lf 6778806307)) (lf 3293511)) (node (node (lf 120409073868947) (lf 13690830888) (lf 120409073868947) (lf 120409073868947)) (node (lf 58829040083011) (lf 128658296356966) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856929839) (lf 127554489466918) (lf 62129856929839) (lf 62129856929839)) (lf 3506545)) (node (node (lf 15235080355) (lf 8265123224305089069100) (lf 15235080355) (lf 15235080355)) (node (lf 62128917192721) (lf 8412724223781565628506) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 1044957173300052048) (lf 8121147447) (lf 8121147447)) (lf 425991))))) (node (node (node (node (node (lf 155653) (lf 139646432870411) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 9371927868729675431980) (lf 29140078370853) (lf 29140078370853)) (node (lf 132505178595533) (lf 9372063002007264231514) (lf 132505178595533) (lf 132505178595533)) (lf 7986798647)) (node (node (lf 614411) (lf 1080983764853276683) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 1117012562409111604) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066907) (lf 1044957168468213768) (lf 122610245066907) (lf 122610245066907)) (lf 3260685)) (node (node (lf 1812127763) (lf 1008892084880736284) (lf 1812127763) (lf 1812127763)) (node (lf 12752216242) (lf 9371972912422530613306) (lf 12752216242) (lf 12752216242)) (node (lf 15504023779) (lf 127553415708694) (lf 15504023779) (lf 15504023779)) (lf 3162443)) (node (node (lf 18143888236565) (lf 15301640232) (lf 18143888236565) (lf 18143888236565)) (node (lf 99739700883462732043010058) (lf 136355146301546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 15570763818) (lf 69826438291535) (lf 69826438291535)) (lf 3252619))) (node (node (node (lf 1335431) (lf 13690830859) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1144016568389681204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107586579) (lf 9372063014101892137072) (lf 6107586579) (lf 6107586579)) (lf 25233924214)) (node (node (lf 112711552966797) (lf 1144000075715018776) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080961229026328720) (lf 1117024657037197364) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909938767) (lf 828759097855049740) (lf 52232909938767) (lf 52232909938767)) (lf 3293463)) (node (node (lf 46732801187861) (lf 8633913981795782049820) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732696719070832476190) (lf 119860458373196) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 128108474425509) (lf 84667093516314) (lf 128108474425509) (lf 128108474425509)) (lf 3424597)) (node (node (lf 2214846491) (lf 1080990361923141672) (lf 2214846491) (lf 2214846491)) (node (lf 8634058123378647646346) (lf 1144031961552699464) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773452495) (lf 127555160555568) (lf 140203773452495) (lf 140203773452495)) (lf 3506559))) (node (node (node (lf 2483200005) (lf 15704342535) (lf 2483200005) (lf 2483200005)) (node (lf 1333091880732491784) (lf 119852807815220) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1531270608053633044) (lf 828750301493461000) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17114718431)) (node (node (lf 1302663) (lf 12482723864) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 9150503894947532996662) (lf 1499191) (lf 1499191)) (node (lf 140202699579599) (lf 747678906701889556) (lf 140202699579599) (lf 140202699579599)) (lf 3309867)) (node (node (lf 84023517546408279848181766) (lf 8265060165114212745244) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5570617411) (lf 139652204838996) (lf 5570617411) (lf 5570617411)) (node (lf 1108013067185963174) (lf 936836688792551456) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3408225)) (node (node (lf 14966579355) (lf 8264961094718503436332) (lf 14966579355) (lf 14966579355)) (node (lf 13960323212) (lf 8412670172889455689804) (lf 13960323212) (lf 13960323212)) (node (lf 132507192074417) (lf 936859785516154954) (lf 132507192074417) (lf 132507192074417)) (lf 126452897726488))) (node (node (node (lf 1122313) (lf 139646433034251) (lf 1122313) (lf 1122313)) (node (lf 11812577420) (lf 1026937269984591924) (lf 11812577420) (lf 11812577420)) (node (lf 16711950551) (lf 936849886690279432) (lf 16711950551) (lf 16711950551)) (lf 3318163)) (node (node (lf 5436088337) (lf 139646433034264) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 125356808634426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321425) (lf 8191291198819703324692) (lf 15101321425) (lf 15101321425)) (lf 3350935)) (node (node (lf 1269787) (lf 116553870114856) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 125359358771296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545428901930) (lf 101166210383910) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3441003)) (node (node (lf 123156108132508) (lf 139649520484396) (lf 123156108132508) (lf 123156108132508)) (node (lf 16040714443) (lf 9372062998708729348180) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 127558247759940) (lf 2023651) (lf 2023651)) (lf 117656804573224)))) (node (node (node (node (lf 286731) (lf 100064618414134) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 8855473077860397006892) (lf 55528894341157) (lf 55528894341157)) (node (lf 1080987069898670284) (lf 9150621011627589025888) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16712130775)) (node (node (lf 1155085) (lf 1080987064931844192) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 1053965465221333044) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122060489244826) (lf 1044916486805815308) (lf 122060489244826) (lf 122060489244826)) (lf 3211535)) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (node (lf 483381) (lf 14227767368) (lf 483381) (lf 483381)) (node (lf 15772475619) (lf 8191291199919214952470) (lf 15772475619) (lf 15772475619)) (lf 3375437)) (node (node (lf 2214830101) (lf 17046683688) (lf 2214830101) (lf 2214830101)) (node (lf 120410416455883) (lf 139654620758136) (lf 120410416455883) (lf 120410416455883)) (node (lf 110621361574202983892762670) (lf 127558247759914) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3449251))) (node (node (node (lf 1597579) (lf 14362402902) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 14362001460) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916691) (lf 666607516339306504) (lf 14295916691) (lf 14295916691)) (lf 2040041)) (node (node (lf 253969) (lf 116553870016536) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 12214403126) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 936849886958714892) (lf 69825364418639) (lf 69825364418639)) (lf 3195163)) (node (node (lf 117108525670533) (lf 117658213859356) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200551866551) (lf 128656551526476) (lf 140200551866551) (lf 140200551866551)) (node (lf 15571132580) (lf 828753601639006240) (lf 15571132580) (lf 15571132580)) (lf 3359063)) (node (node (lf 2080595991) (lf 1144046255204073512) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 1035951066443415624) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855513644349823500462) (lf 999903583229689918) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 117656804573195))) (node (node (node (lf 11074084997) (lf 16107266160) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 131948912115764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761367) (lf 828752500516749320) (lf 1761367) (lf 1761367)) (lf 140203773386943)) (node (node (lf 1695903) (lf 14630469656) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 9371972910223507357750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9371954918371161194654) (lf 101165002440724) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3391797)) (node (node (lf 819742003734659206) (lf 8855392004271011168284) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235375299) (lf 126458199326806) (lf 15235375299) (lf 15235375299)) (node (lf 136904835916005) (lf 828753601907441700) (lf 136904835916005) (lf 136904835916005)) (lf 3514795)) (node (node (lf 1318945) (lf 8412553061706957799468) (lf 1318945) (lf 1318945)) (node (lf 6376005711) (lf 8855419052257054507084) (lf 6376005711) (lf 6376005711)) (node (lf 16175145169) (lf 1071971072872398928) (lf 16175145169) (lf 16175145169)) (lf 85764591550471))) (node (node (node (lf 79790579942186610048679940) (lf 1080976069815566412) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 1117009263874179124) (lf 3288719403) (lf 3288719403)) (node (lf 16644751572) (lf 74771488866312) (lf 16644751572) (lf 16644751572)) (lf 3514795)) (node (node (lf 11879456909) (lf 1035944469373550616) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 136351925076026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206689) (lf 828750302432985110) (lf 15101206689) (lf 15101206689)) (lf 3195205)) (node (node (lf 85232590957989897477251082) (lf 128649974415400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 40136939708425) (lf 136354475212896) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973834978) (lf 999900283486847014) (lf 15973834978) (lf 15973834978)) (lf 3309935)) (node (node (lf 2617548835) (lf 1144008871808401452) (lf 2617548835) (lf 2617548835)) (node (lf 53331750412361) (lf 8412724221582542372950) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 127556905418822) (lf 1859763) (lf 1859763)) (lf 11543085063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918836587893719098) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 12214255668) (lf 94569074278532) (lf 94569074278532)) (node (lf 1080987069898670224) (lf 9372026976508780085344) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17114783927)) (node (node (lf 81000834017453136196747268) (lf 1080992560946429963) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62125695639569) (lf 1144039658134208564) (lf 62125695639569) (lf 62125695639569)) (node (lf 1826911) (lf 828750301761896460) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 12013756563) (lf 1053928081825628188) (lf 12013756563) (lf 12013756563)) (node (lf 434205) (lf 15301640264) (lf 434205) (lf 434205)) (node (lf 15772442787) (lf 720660607472500762) (lf 15772442787) (lf 15772442787)) (lf 3490125)) (node (node (lf 86322065875085) (lf 1144026463994478632) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314784459) (lf 1053954470104891464) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735783) (lf 936849889374634032) (lf 140203907735783) (lf 140203907735783)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 14630469643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 15435874356) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698569923) (lf 828744803935240200) (lf 14698569923) (lf 14698569923)) (lf 2089087)) (node (node (lf 1187979) (lf 1026915279751708696) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (node (lf 123710025195735) (lf 127552744636428) (lf 123710025195735) (lf 123710025195735)) (lf 3244321)) (node (node (lf 116558232961156) (lf 126454307012636) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019321196298414) (lf 117661971955796) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 13208400242012121219110) (lf 828759099197227040) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440987)) (node (node (lf 6375596055) (lf 981879282806980652) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920104460) (lf 1053968763756265544) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1974385) (lf 114361557975108) (lf 1974385) (lf 1974385)) (lf 9060122648))) (node (node (node (lf 1105927) (lf 112159514787912) (lf 1105927) (lf 1105927)) (node (lf 3020251173) (lf 981896874993221684) (lf 3020251173) (lf 3020251173)) (node (lf 14967038163) (lf 1044926382142177288) (lf 14967038163) (lf 14967038163)) (lf 2089185)) (node (node (lf 1140957193) (lf 15704342552) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 9150666024534118629430) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 81368558632980) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 7896026205551422750854) (lf 9371972895929856196636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55530505183301) (lf 139652339056726) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957033582820) (lf 936849888569327652) (lf 131957033582820) (lf 131957033582820)) (lf 3457381)) (node (node (lf 10625473221738958618640) (lf 117659287601196) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7449731147) (lf 9150666036628746534988) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367650955440) (lf 104458302816318) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1080949681536499740))) (node (node (node (lf 79174032212100) (lf 1080980466318344203) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 1026938369496236084) (lf 3154468903) (lf 3154468903)) (node (lf 52232909905995) (lf 909801896486158344) (lf 52232909905995) (lf 52232909905995)) (lf 3211529)) (node (node (lf 14026940553) (lf 1026943867054456856) (lf 14026940553) (lf 14026940553)) (node (lf 16644513974) (lf 8634031091878768312378) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 101165136642070) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 120407060603027) (lf 963872580610506792) (lf 120407060603027) (lf 120407060603027)) (node (lf 1477224663142154248) (lf 131956697071716) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 62129856929895) (lf 936839987327434790) (lf 62129856929895) (lf 62129856929895)) (lf 3441009)) (node (node (lf 12013838499) (lf 9371864818334892130348) (lf 12013838499) (lf 12013838499)) (node (lf 62128917192781) (lf 9371972927815693402198) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 127558247759942) (lf 8523817079) (lf 8523817079)) (lf 94567060275244)))) (node (node (node (node (lf 1335429) (lf 589835) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 1144014369366392884) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107603027) (lf 9150666050922397696102) (lf 6107603027) (lf 6107603027)) (lf 9372063017957162926262)) (node (node (lf 112711552868493) (lf 1008892084880637976) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849709) (lf 1144040757645852724) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701911) (lf 76970511908876) (lf 69825498701911) (lf 69825498701911)) (lf 3162391)) (node (node (lf 29139004497941) (lf 8264961085922410414108) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216705591) (lf 16643981384) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848542276) (lf 828759098794573850) (lf 195719848542276) (lf 195719848542276)) (lf 3260753)) (node (node (lf 87971467575436) (lf 1026943867054456872) (lf 87971467575436) (lf 87971467575436)) (node (lf 129207314768067) (lf 1080980466318344264) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 96761721421872) (lf 131407411994831) (lf 131407411994831)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 15301640199) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 17046683700) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734814781461) (lf 1044917586049024008) (lf 46734814781461) (lf 46734814781461)) (lf 1720444884563509310)) (node (node (lf 1695889) (lf 126450682724376) (lf 1695889) (lf 1695889)) (node (lf 837769598262853778) (lf 128655075131446) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123710025162911) (lf 828747003763834900) (lf 123710025162911) (lf 123710025162911)) (lf 3457321)) (node (node (lf 47830836387863) (lf 139648446742556) (lf 47830836387863) (lf 47830836387863)) (node (lf 1597507) (lf 126458065109076) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 936849888300892192) (lf 131407277777063) (lf 131407277777063)) (lf 3277151)) (node (node (lf 12819112095) (lf 1144008871808237612) (lf 12819112095) (lf 12819112095)) (node (lf 13960323274) (lf 1144042956669141064) (lf 13960323274) (lf 13960323274)) (node (lf 1657386792661942320) (lf 114361557975110) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 116557292929048))) (node (node (node (lf 581639) (lf 123151745351691) (lf 581639) (lf 581639)) (node (lf 3288702989) (lf 1117004865827602484) (lf 3288702989) (lf 3288702989)) (node (lf 16577650839) (lf 792708305905909768) (lf 16577650839) (lf 16577650839)) (lf 139654621692128)) (node (node (lf 2214731785) (lf 112155286896664) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 116560715481146) (lf 105015642841239) (lf 105015642841239)) (node (lf 193520556703776) (lf 936830091722801172) (lf 193520556703776) (lf 193520556703776)) (lf 3309885)) (node (node (lf 18143619751945) (lf 1008900880973791272) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681079912863791333380) (lf 128657491050586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 1044957170347261988) (lf 1925227) (lf 1925227)) (lf 3424615)) (node (node (lf 123705863954589) (lf 126455380754476) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027448523) (lf 8634103163766457532500) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 936859778536783940) (lf 811091) (lf 811091)) (lf 1105960))) (node (node (node (lf 1138699) (lf 1144031961552699403) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 1008926169741606964) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275482) (lf 1071931485487415304) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326217)) (node (node (lf 7674638256168252833928) (lf 85765396955164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 8855401027962940342330) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 127555698081814) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 6862900449933387776138) (lf 14227767336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 58829979623499) (lf 131956831289446) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 1044957170481479718) (lf 69826572574823) (lf 69826572574823)) (lf 3359091)) (node (node (lf 1017911383462019235) (lf 8486484153190006341676) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 101553310987325458780586000) (lf 8855446081551400173658) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 8781650092559614853200) (lf 8523800679) (lf 8523800679)) (lf 1105972))))) (node (node (node (node (node (lf 286725) (lf 12214255623) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 8412724198492798189612) (lf 55528357437477) (lf 55528357437477)) (node (lf 132506252353741) (lf 9371972933313251541088) (lf 132506252353741) (lf 132506252353741)) (lf 7986667575)) (node (node (lf 1155211) (lf 1144034160575987723) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 1144034160575987764) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 1071984263790706696) (lf 122610245001371) (lf 122610245001371)) (lf 3293453)) (node (node (lf 10134659219) (lf 1035913683047612444) (lf 10134659219) (lf 10134659219)) (node (lf 104466155454618) (lf 9150666026733141884986) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772459235) (lf 936831191234428950) (lf 15772459235) (lf 15772459235)) (lf 3195211)) (node (node (lf 18143888236557) (lf 15704342568) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291179273090748661770) (lf 139653681234026) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291503) (lf 111055641034794) (lf 69826438291503) (lf 69826438291503)) (lf 3375481))) (node (node (node (lf 1597575) (lf 14227767303) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 589876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430150867) (lf 630578719320277000) (lf 14430150867) (lf 14430150867)) (lf 3080313)) (node (node (lf 6346382602072256233604) (lf 94560953106456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080961229026328720) (lf 1144046255204073524) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 69825364451415) (lf 792710504929165324) (lf 69825364451415) (lf 69825364451415)) (lf 3326231)) (node (node (lf 83417800140907063963435012) (lf 10469572636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 96114251522628260181950494) (lf 123158993305676) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15571132642) (lf 127553684144154) (lf 15571132642) (lf 15571132642)) (lf 3473749)) (node (node (lf 2214846487) (lf 1144040757645852712) (lf 2214846487) (lf 2214846487)) (node (lf 8634058124478159274122) (lf 1008926169741606984) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773452463) (lf 104465953226814) (lf 140203773452463) (lf 140203773452463)) (lf 9059893259))) (node (node (node (lf 4630683653) (lf 15704342539) (lf 4630683653) (lf 4630683653)) (node (lf 58826892337187) (lf 123151745351732) (lf 58826892337187) (lf 58826892337187)) (node (lf 186922681532436) (lf 7010483398720960593928) (lf 186922681532436) (lf 186922681532436)) (lf 17114718399)) (node (node (lf 1433735) (lf 589848) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 9150548930943806783542) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202699579551) (lf 828759098391920660) (lf 140202699579551) (lf 140202699579551)) (lf 3178801)) (node (node (lf 84023517546408279781031942) (lf 8855355975473992138780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6644359235) (lf 119861129461846) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365787996326) (lf 127554086797344) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3440993)) (node (node (lf 12819095703) (lf 8633895976193365557292) (lf 12819095703) (lf 12819095703)) (node (lf 1695823) (lf 9150539935839179931724) (lf 1695823) (lf 1695823)) (node (lf 16175194321) (lf 999910180299456586) (lf 16175194321) (lf 16175194321)) (lf 131950455947288))) (node (node (node (lf 40134925950981) (lf 981896874993221643) (lf 40134925950981) (lf 40134925950981)) (node (lf 11611177100) (lf 1035944469373550644) (lf 11611177100) (lf 11611177100)) (node (lf 16711950549) (lf 999900281473581064) (lf 16711950549) (lf 16711950549)) (lf 3350935)) (node (node (lf 5436219409) (lf 1008918473160097816) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 126456320278586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025113761) (lf 6125012669280108625942) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 50031738724379) (lf 119852807651368) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768226848774) (lf 126458870415456) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630361895557480490) (lf 101166210400294) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457387)) (node (node (lf 1008894837821505680) (lf 981879282807144492) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16040845519) (lf 8412697199984778100822) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 130857453862980) (lf 2023635) (lf 2023635)) (lf 123154362794024)))) (node (node (node (node (lf 548875) (lf 12482723851) (lf 548875) (lf 548875)) (node (lf 55528357404677) (lf 9150638997438796218412) (lf 55528357404677) (lf 55528357404677)) (node (lf 1008921229322190992) (lf 9371981940512506298464) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712130743)) (node (node (lf 80999653353768227677749252) (lf 1080987063388209163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 1080987063388209204) (lf 1450033) (lf 1450033)) (node (lf 122060489179290) (lf 693631311247785996) (lf 122060489179290) (lf 122060489179290)) (lf 3244303)) (node (node (lf 10403111059) (lf 10469408796) (lf 10403111059) (lf 10403111059)) (node (lf 483373) (lf 14362001480) (lf 483373) (lf 483373)) (node (lf 15504007363) (lf 6125039693076896153626) (lf 15504007363) (lf 15504007363)) (lf 3391821)) (node (node (lf 2214830093) (lf 981896874993221672) (lf 2214830093) (lf 2214830093)) (node (lf 129206509478091) (lf 954875276826345544) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090855) (lf 855785096081817648) (lf 132507192090855) (lf 132507192090855)) (lf 3473785))) (node (node (node (lf 1335443) (lf 14362001419) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 14630469684) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698602707) (lf 7674512142180183867400) (lf 14698602707) (lf 14698602707)) (lf 16712016057)) (node (node (lf 385041) (lf 125351036780568) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 105784551419033653416149022) (lf 127555697999884) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277083)) (node (node (lf 85771907383428) (lf 119857237147676) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200551866543) (lf 131955086458956) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 747685503771656224) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 4228112411) (lf 819749693805723692) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 1117015860944044104) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762365821102) (lf 127556101013566) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 123154362793995))) (node (node (node (lf 10000375941) (lf 16643981323) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 136347495497780) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 828753600028393480) (lf 52232641372183) (lf 52232641372183)) (lf 1148553160883421374)) (node (node (lf 1695919) (lf 15033171992) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 9150620988537844842550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9371954918371161129118) (lf 936849887495585812) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424565)) (node (node (lf 963857191810515078) (lf 9371900838335818137628) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 124258908455107) (lf 128657222615126) (lf 124258908455107) (lf 124258908455107)) (node (lf 136905372803301) (lf 828759099465662500) (lf 136905372803301) (lf 136905372803301)) (lf 3375461)) (node (node (lf 53328528793625) (lf 11543314476) (lf 53328528793625) (lf 53328528793625)) (node (lf 7449747535) (lf 9150593979034708475980) (lf 7449747535) (lf 7449747535)) (node (lf 16175145137) (lf 127558248497246) (lf 16175145137) (lf 16175145137)) (lf 837755301926486044))) (node (node (node (lf 79791760533807327459983364) (lf 1144026463994478603) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 1144030862041055284) (lf 3288719399) (lf 3288719399)) (node (lf 16644833494) (lf 999873890375729160) (lf 16644833494) (lf 16644833494)) (lf 3547567)) (node (node (lf 14026940557) (lf 1080980466318344216) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 139650460008506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843361) (lf 720658408449245206) (lf 1843361) (lf 1843361)) (lf 3227973)) (node (node (lf 102815008792731) (lf 139646432870440) (lf 102815008792731) (lf 102815008792731)) (node (lf 44535120453641) (lf 139653010145376) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973834954) (lf 127555698212902) (lf 15973834954) (lf 15973834954)) (lf 3342703)) (node (node (lf 2885984291) (lf 8043699245025388494892) (lf 2885984291) (lf 2885984291)) (node (lf 62127843434569) (lf 8855446079352376918102) (lf 62127843434569) (lf 62127843434569)) (node (lf 1728691) (lf 1071967769371164742) (lf 1728691) (lf 1728691)) (lf 11543830572)))) (node (node (node (node (lf 1106053) (lf 1080966174479351866) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 963870381587218484) (lf 125355869642914) (lf 125355869642914)) (node (lf 1080987069898653840) (lf 9372063005305799114848) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16577781975)) (node (node (lf 112709673787525) (lf 1144046255204073483) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215841098488869093392) (lf 1053968763756265524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690034775) (lf 720652910891106316) (lf 53332690034775) (lf 53332690034775)) (lf 3178773)) (node (node (lf 14161240211) (lf 1080949679992504348) (lf 14161240211) (lf 14161240211)) (node (lf 368669) (lf 15435874376) (lf 368669) (lf 368669)) (node (lf 8634112179769926238370) (lf 828753601236353050) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833)) (node (node (lf 88521223348365) (lf 981901273039798312) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416439491) (lf 1117004865827602504) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192058063) (lf 999900284157935664) (lf 132507192058063) (lf 132507192058063)) (lf 3219847))) (node (node (node (lf 872488965) (lf 14630871130) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 15704342580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 675614715459846152) (lf 14698569875) (lf 14698569875)) (lf 69826438225983)) (node (node (lf 1187975) (lf 1144008871808172056) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 123710025195727) (lf 1044957168736649228) (lf 123710025195727) (lf 123710025195727)) (lf 3277089)) (node (node (lf 116558702747780) (lf 128653330300956) (lf 116558702747780) (lf 116558702747780)) (node (lf 1144019321196298398) (lf 119860995244116) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13208400242012120989734) (lf 792721500045443104) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473755)) (node (node (lf 6375858207) (lf 1008900880973856812) (lf 6375858207) (lf 6375858207)) (node (lf 1495237412451287052) (lf 1080990361923141704) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856716849) (lf 122058139484228) (lf 62129856716849) (lf 62129856716849)) (lf 196615))) (node (node (node (lf 73735) (lf 117656804573256) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1008918473160097844) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134423) (lf 101164196904968) (lf 14430134423) (lf 14430134423)) (lf 2040049)) (node (node (lf 2214731789) (lf 16107044888) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 9372062982216054931510) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332689952801) (lf 936830091722784788) (lf 53332689952801) (lf 53332689952801)) (lf 3424567)) (node (node (lf 18143619768341) (lf 11543085096) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042054213) (lf 123159932829786) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093924) (lf 999900283352629284) (lf 136355080093924) (lf 136355080093924)) (lf 3506533)) (node (node (lf 87046200935750735069642768) (lf 119858310889516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6375989319) (lf 9372026965513663807564) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 114354578571332) (lf 974947) (lf 974947)) (lf 3489988615))) (node (node (node (lf 79174032212100) (lf 1144030862041055243) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 1053959967663112244) (lf 4228243499) (lf 4228243499)) (node (lf 52232909905947) (lf 936823494653034504) (lf 52232909905947) (lf 52232909905947)) (lf 3227913)) (node (node (lf 11879587985) (lf 1080987063388209176) (lf 11879587985) (lf 11879587985)) (node (lf 16644513974) (lf 9371900854828492554298) (lf 16644513974) (lf 16644513974)) (node (lf 7181475939) (lf 101165136658454) (lf 7181475939) (lf 7181475939)) (lf 3227975)) (node (node (lf 120409073885339) (lf 1053944574500093992) (lf 120409073885339) (lf 120409073885339)) (node (lf 1477224663142137864) (lf 136354743648356) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826572574827) (lf 127554489450534) (lf 69826572574827) (lf 69826572574827)) (lf 3457393)) (node (node (lf 15235063971) (lf 8043744281021662281772) (lf 15235063971) (lf 15235063971)) (node (lf 62128917192777) (lf 9372026971011221946454) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 130857453862982) (lf 8121147495) (lf 8121147495)) (lf 1080958477629521964)))) (node (node (node (node (lf 1597573) (lf 1138760) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 12482723892) (lf 1368103) (lf 1368103)) (node (lf 5704933395) (lf 9372063008604333998182) (lf 5704933395) (lf 5704933395)) (lf 2039929)) (node (node (lf 95118293049477) (lf 1026906483658555416) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833297) (lf 1080992560946430004) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332690001951) (lf 909804095509184524) (lf 53332690001951) (lf 53332690001951)) (lf 3211543)) (node (node (lf 46731190542357) (lf 102265050841116) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216672815) (lf 17046683720) (lf 69823216672815) (lf 69823216672815)) (node (lf 195719848542244) (lf 101165405077530) (lf 195719848542244) (lf 195719848542244)) (lf 3342673)) (node (node (lf 86321998758028) (lf 1117015860944044072) (lf 86321998758028) (lf 86321998758028)) (node (lf 8043708269824413548682) (lf 1117009263874179144) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994799) (lf 936845484885573680) (lf 131407411994799) (lf 131407411994799)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 15301640203) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 112155286896692) (lf 26940786647049) (lf 26940786647049)) (node (lf 186922681647172) (lf 828747002958528520) (lf 186922681647172) (lf 186922681647172)) (lf 1720444884026638398)) (node (node (lf 1302667) (lf 131948911951896) (lf 1302667) (lf 1302667)) (node (lf 3557187621) (lf 131953610063926) (lf 3557187621) (lf 3557187621)) (node (lf 122610245099727) (lf 828750302298767380) (lf 122610245099727) (lf 122610245099727)) (lf 3162411)) (node (node (lf 47832447000599) (lf 1008892084880998428) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 128657088397396) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365787996386) (lf 999900283084193824) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3318163)) (node (node (lf 14966595743) (lf 100067101294636) (lf 14966595743) (lf 14966595743)) (node (lf 114362968260748) (lf 1117024657037197384) (lf 114362968260748) (lf 114362968260748)) (node (lf 202317723467824) (lf 122058139484230) (lf 202317723467824) (lf 202317723467824)) (lf 117656804573208))) (node (node (node (lf 1122439) (lf 128649974579211) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 1144026463994478644) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553951382) (lf 855785093397463048) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162371)) (node (node (lf 3288473609) (lf 119852807815192) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 117660227125306) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321425) (lf 999880487445512212) (lf 15101321425) (lf 15101321425)) (lf 3211583)) (node (node (lf 1261021641035644936) (lf 1144008871808172072) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 47833655337027) (lf 131956025983066) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076604459) (lf 101166210170918) (lf 61030076604459) (lf 61030076604459)) (lf 3457383)) (node (node (lf 123705863938193) (lf 128654404042796) (lf 123705863938193) (lf 123705863938193)) (node (lf 14966989007) (lf 9150611997831264501844) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 127556905418820) (lf 811059) (lf 811059)) (lf 327691))) (node (node (node (lf 106507) (lf 1008926169741606923) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1035947767908483124) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224209946) (lf 7674755336560062316552) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178765)) (node (node (lf 1204243) (lf 10469310492) (lf 1204243) (lf 1204243)) (node (lf 4228341803) (lf 8855419042361449857082) (lf 4228341803) (lf 4228341803)) (node (lf 6913024067) (lf 1071957876451164182) (lf 6913024067) (lf 6913024067)) (lf 3408201)) (node (node (lf 8043492070650799079562) (lf 14362001448) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 58829174300739) (lf 136354877866086) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129856897071) (lf 96761721258026) (lf 62129856897071) (lf 62129856897071)) (lf 3391859)) (node (node (lf 1351717) (lf 8634058105779951190060) (lf 1351717) (lf 1351717)) (node (lf 101553901283135817486237712) (lf 9150593986731289870426) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800663) (lf 1071984268622544976) (lf 8523800663) (lf 8523800663)) (lf 425995))))) (node (node (node (node (node (lf 548869) (lf 12214919222) (lf 548869) (lf 548869)) (node (lf 29139809902597) (lf 9150593961442522431532) (lf 29139809902597) (lf 29139809902597)) (node (lf 123709085556881) (lf 8634112177562782056544) (lf 123709085556881) (lf 123709085556881)) (lf 17114800375)) (node (node (lf 1269899) (lf 1035951068658057312) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 1026943867054456884) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 828743704692031500) (lf 120410684874907) (lf 120410684874907)) (lf 3326221)) (node (node (lf 10403094675) (lf 1053928081825529884) (lf 10403094675) (lf 10403094675)) (node (lf 12752216218) (lf 9372026955618059157562) (lf 12752216218) (lf 12752216218)) (node (lf 15369789635) (lf 999881586957139990) (lf 15369789635) (lf 15369789635)) (lf 3244363)) (node (node (lf 15944730714125) (lf 16107044904) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385788735498) (lf 136355548954736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 114354578571306) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408249))) (node (node (node (lf 1204363) (lf 14227767307) (lf 1204363) (lf 1204363)) (node (lf 100617059360931) (lf 13690830900) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698586323) (lf 828743704423596040) (lf 14698586323) (lf 14698586323)) (lf 2040055)) (node (node (lf 7526974222789667537028) (lf 3489988632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131953275027600) (lf 1144050653250650164) (lf 131953275027600) (lf 131953275027600)) (node (lf 69825364451407) (lf 101164465553420) (lf 69825364451407) (lf 69825364451407)) (lf 3490073)) (node (node (lf 83418980732527781374738436) (lf 112160655638556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911309487) (lf 125358016593996) (lf 105015911309487) (lf 105015911309487)) (node (lf 127558718603428) (lf 936833390257684506) (lf 127558718603428) (lf 127558718603428)) (lf 3490133)) (node (node (lf 4228128799) (lf 1080992560946429992) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 1080983764853276744) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017742) (lf 104465953243198) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 9060024331))) (node (node (node (lf 9463472261) (lf 16107233392) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 126450682888244) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916693) (lf 720650711867850760) (lf 14295916693) (lf 14295916693)) (lf 17114587327)) (node (node (lf 1695879) (lf 13690830872) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 9371909859828724056118) (lf 34638307581975) (lf 34638307581975)) (node (lf 9371954918371161194702) (lf 792714902975676436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3309873)) (node (node (lf 118209782145171) (lf 8412670146501176623132) (lf 118209782145171) (lf 118209782145171)) (node (lf 97322144410151951708749891) (lf 123159664394326) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1108016365720846502) (lf 936836688792567840) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473761)) (node (node (lf 14966579351) (lf 9371765739143089799212) (lf 14966579351) (lf 14966579351)) (node (lf 5436465227) (lf 8412679180088710447180) (lf 5436465227) (lf 5436465227)) (node (lf 16175194289) (lf 999913478834339920) (lf 16175194289) (lf 16175194289)) (lf 136348502523928))) (node (node (node (lf 40134926016521) (lf 1008918473160097803) (lf 40134926016521) (lf 40134926016521)) (node (lf 96768634421388) (lf 1053958868151468084) (lf 96768634421388) (lf 96768634421388)) (node (lf 136354475983060) (lf 127555697967112) (lf 136354475983060) (lf 136354475983060)) (lf 3449251)) (node (node (lf 9731940489) (lf 1080976068271767576) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 128655343566906) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321377) (lf 828747003898052630) (lf 15101321377) (lf 15101321377)) (lf 3457347)) (node (node (lf 85231410240267290920763402) (lf 123151745187880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217821735768159698950) (lf 128657893703776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962059) (lf 909828290939273254) (lf 131407411962059) (lf 131407411962059)) (lf 3506539)) (node (node (lf 123156108132496) (lf 1008900880974020652) (lf 123156108132496) (lf 123156108132496)) (node (lf 1071978771065200842) (lf 8855419057754612645974) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2023603) (lf 936859778536783942) (lf 2023603) (lf 2023603)) (lf 128649974317063)))) (node (node (node (node (lf 286739) (lf 102263641669690) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 9371999926323713490988) (lf 125905692565667) (lf 125905692565667)) (node (lf 1080978823360118928) (lf 8855491120846208843872) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17114783975)) (node (node (lf 81000833945388945089052676) (lf 1144037459110920203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688745) (lf 1117015860944044084) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410617757850) (lf 828747003226963980) (lf 120410617757850) (lf 120410617757850)) (lf 3260687)) (node (node (lf 12013723795) (lf 1026906483658752028) (lf 12013723795) (lf 12013723795)) (node (lf 483357) (lf 14630469704) (lf 483357) (lf 483357)) (node (lf 15504007331) (lf 720660605593452570) (lf 15504007331) (lf 15504007331)) (lf 3440973)) (node (node (lf 88521223397525) (lf 1053954470104891432) (lf 88521223397525) (lf 88521223397525)) (node (lf 120410282221763) (lf 981896874993221704) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090831) (lf 101166881472560) (lf 132507192090831) (lf 132507192090831)) (lf 3506553))) (node (node (node (lf 1597587) (lf 14362435670) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 15033172020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134467) (lf 8191020976244990836744) (lf 14430134467) (lf 14430134467)) (lf 2039993)) (node (node (lf 647199) (lf 94561490010136) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 116560447045686) (lf 3959857203) (lf 3959857203)) (node (lf 105785658228184424664121374) (lf 1071957875780075532) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178785)) (node (node (lf 954848892909928580) (lf 123155772080156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200551866527) (lf 136353133035596) (lf 140200551866527) (lf 140200551866527)) (node (lf 61029808136231) (lf 7674593220167616217120) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 6375596059) (lf 11543150636) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 1144037459110920264) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372026984762097385646) (lf 12348604484) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 126452897726475))) (node (node (node (lf 11074117765) (lf 17046683659) (lf 11074117765) (lf 11074117765)) (node (lf 3288703019) (lf 139646433034292) (lf 3288703019) (lf 3288703019)) (node (lf 12618104422856248672326) (lf 747672309497905160) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2089209)) (node (node (lf 7600842271574581133446) (lf 15301640216) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 9371981917422762115126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9371954918370892693662) (lf 127555698065428) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3473717)) (node (node (lf 963870385950048390) (lf 8486511165991677591580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734143692867) (lf 131955757547606) (lf 46734143692867) (lf 46734143692867)) (node (lf 1117024664621465828) (lf 855785095276511268) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391845)) (node (node (lf 53328528777241) (lf 112161729380396) (lf 53328528777241) (lf 53328528777241)) (node (lf 5302214727) (lf 9150611993433217990732) (lf 5302214727) (lf 5302214727)) (node (lf 132506789224625) (lf 1071978769453793374) (lf 132506789224625) (lf 132506789224625)) (lf 10470088732))) (node (node (node (lf 79791760605864921497911300) (lf 963886874261880843) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 981902372551442484) (lf 4228259887) (lf 4228259887)) (node (lf 16644833492) (lf 127552476184584) (lf 16644833492) (lf 16644833492)) (lf 3383707)) (node (node (lf 10805715081) (lf 1144030862041055256) (lf 10805715081) (lf 10805715081)) (node (lf 1515702) (lf 1144016568389795898) (lf 1515702) (lf 1515702)) (node (lf 15101206689) (lf 828752501456273430) (lf 15101206689) (lf 15101206689)) (lf 3342661)) (node (node (lf 120407194837147) (lf 12214255656) (lf 120407194837147) (lf 120407194837147)) (node (lf 44535120437257) (lf 126459138850916) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772434634) (lf 1071957877524906022) (lf 15772434634) (lf 15772434634)) (lf 3375473)) (node (node (lf 2886000675) (lf 8265060173910305767468) (lf 2886000675) (lf 2886000675)) (node (lf 53331750395977) (lf 9150593984532266614870) (lf 53331750395977) (lf 53331750395977)) (node (lf 135255098540210) (lf 999913472794427462) (lf 135255098540210) (lf 135255098540210)) (lf 11543085067)))) (node (node (node (node (lf 1138821) (lf 589831) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 1008906378532012084) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 9372026978707803340900) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 95118293082253) (lf 819740897712504856) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494582086001678942224) (lf 1080990361923141684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 69825498701915) (lf 828753600296828940) (lf 69825498701915) (lf 69825498701915)) (lf 3195157)) (node (node (lf 1220629) (lf 1144000075715215388) (lf 1220629) (lf 1220629)) (node (lf 1423169371576303644) (lf 15704342600) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1876069) (lf 936833390257455130) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 720662262378037388) (lf 1053958868151468072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129206509461699) (lf 1144026463994478664) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192058031) (lf 127555698294832) (lf 132507192058031) (lf 132507192058031)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 15033491552) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 16107044916) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043744303020015894674) (lf 675614715594063880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1720444884563640414)) (node (node (lf 1302673) (lf 426008) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 125356540198966) (lf 12550824099) (lf 12550824099)) (node (lf 140202833862875) (lf 828744804740546580) (lf 140202833862875) (lf 140202833862875)) (lf 3162407)) (node (node (lf 30238247673875) (lf 131951865233436) (lf 30238247673875) (lf 30238247673875)) (node (lf 1144019321196232862) (lf 123159530176596) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108608643239) (lf 101165807730720) (lf 128108608643239) (lf 128108608643239)) (lf 3490139)) (node (node (lf 10805829787) (lf 1026915279751774252) (lf 10805829787) (lf 10805829787)) (node (lf 1495239061920055308) (lf 1144040757645852744) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317723713616) (lf 15570763844) (lf 202317723713616) (lf 202317723713616)) (lf 1105944))) (node (node (node (lf 188423) (lf 119855827861576) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 1053954470104891444) (lf 3288703013) (lf 3288703013)) (node (lf 16577716439) (lf 74771488653320) (lf 16577716439) (lf 16577716439)) (lf 2040033)) (node (node (lf 3288473613) (lf 16643981336) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 12482838586) (lf 135802505339063) (lf 135802505339063)) (node (lf 193520556818512) (lf 127553281490964) (lf 193520556818512) (lf 193520556818512)) (lf 3522871)) (node (node (lf 13745439023113) (lf 954857684640038952) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 125358956118106) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549880550) (lf 127555698196516) (lf 136355549880550) (lf 136355549880550)) (lf 3359079)) (node (node (lf 10625756950164884652048) (lf 123156845821996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7449731143) (lf 9372062994310682837068) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 122052099489860) (lf 974931) (lf 974931)) (lf 9328558120))) (node (node (node (lf 9195012228) (lf 1008923970718318603) (lf 9195012228) (lf 9195012228)) (node (lf 7449468971) (lf 1080981565829988404) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 999873890375745544) (lf 52232909840411) (lf 52232909840411)) (lf 3260681)) (node (node (lf 14027071633) (lf 1144039658134208536) (lf 14027071633) (lf 14027071633)) (node (lf 16644513974) (lf 8412679170193105797178) (lf 16644513974) (lf 16644513974)) (node (lf 6778806339) (lf 936849887629803542) (lf 6778806339) (lf 6778806339)) (lf 3260743)) (node (node (lf 120409073901723) (lf 589864) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663051) (lf 139653278580836) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 936839987327451174) (lf 62129856929871) (lf 62129856929871)) (lf 3482023)) (node (node (lf 12013854883) (lf 9371909854331165917228) (lf 12013854883) (lf 12013854883)) (node (lf 53331750363153) (lf 9372062999808240975958) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147479) (lf 1044957172897398858) (lf 8121147479) (lf 8121147479)) (lf 102263909990452)))) (node (node (node (node (lf 1138823) (lf 13690830855) (lf 1138823) (lf 1138823)) (node (lf 30239321546787) (lf 1026922976333217844) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107619411) (lf 9150666053121420951658) (lf 6107619411) (lf 6107619411)) (lf 25233924214)) (node (node (lf 112710479093893) (lf 1035913683047514136) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318457409680) (lf 1117021358502264884) (lf 97318457409680) (lf 97318457409680)) (node (lf 69825498701903) (lf 999876089398771724) (lf 69825498701903) (lf 69825498701903)) (lf 3227927)) (node (node (lf 29138736029701) (lf 7822257242551085383708) (lf 29138736029701) (lf 29138736029701)) (node (lf 69823216672799) (lf 116561923440716) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603336999258325028) (lf 936849887898239002) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375445)) (node (node (lf 87971467526284) (lf 1144039658134208552) (lf 87971467526284) (lf 87971467526284)) (node (lf 8634004080183119200394) (lf 981902372551442504) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485263) (lf 127555160539184) (lf 140203773485263) (lf 140203773485263)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 15436144742) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508196) (lf 116553870278708) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 186922681647124) (lf 693629113969360904) (lf 186922681647124) (lf 186922681647124)) (lf 17114783967)) (node (node (lf 1433739) (lf 139646432870424) (lf 1433739) (lf 1433739)) (node (lf 3557072917) (lf 136351656640566) (lf 3557072917) (lf 3557072917)) (node (lf 140202699612375) (lf 720657308937617428) (lf 140202699612375) (lf 140202699612375)) (lf 3195179)) (node (node (lf 84022336846697872777953286) (lf 1035913683047874588) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 131955623329876) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 127555698163744) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342687)) (node (node (lf 10671579287) (lf 819749695013699628) (lf 10671579287) (lf 10671579287)) (node (lf 114362968260748) (lf 1144046255204073544) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175194345) (lf 15570763846) (lf 16175194345) (lf 16175194345)) (lf 119855827861528))) (node (node (node (lf 1237127) (lf 136348502523976) (lf 1237127) (lf 1237127)) (node (lf 96768634421388) (lf 981901273039798324) (lf 96768634421388) (lf 96768634421388)) (node (lf 15101255893) (lf 101164197117960) (lf 15101255893) (lf 15101255893)) (lf 3195139)) (node (node (lf 5435957257) (lf 123151745351704) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 119859250413626) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843423) (lf 127553281507348) (lf 1843423) (lf 1843423)) (lf 3277119)) (node (node (lf 1261025489527685128) (lf 426024) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 56630687899719) (lf 136354072559706) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098570) (lf 828759099599880230) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359083)) (node (node (lf 88521290514576) (lf 131952938975276) (lf 88521290514576) (lf 88521290514576)) (node (lf 16040730831) (lf 9150666041026793046100) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 999913472794427460) (lf 679987) (lf 679987)) (lf 9060286504))) (node (node (node (lf 221195) (lf 1026940568519524363) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1053962166686400564) (lf 11879702695) (lf 11879702695)) (node (lf 1558295504352788506) (lf 8191291192222633558024) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195149)) (node (node (lf 1543675923) (lf 918820090991149084) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 9371927876426256826426) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 82468070260758) (lf 6913024035) (lf 6913024035)) (lf 3424585)) (node (node (lf 8043618172539877081226) (lf 14630469672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 58829979639883) (lf 139653412798566) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574799) (lf 12348588074) (lf 69826572574799) (lf 69826572574799)) (lf 3424627)) (node (node (lf 29139809902627) (lf 8855419034664868462636) (lf 29139809902627) (lf 29139809902627)) (node (lf 101553901350691461298454544) (lf 9371972930014716657754) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800631) (lf 1071984269562069086) (lf 8523800631) (lf 8523800631)) (lf 9060286516))))))
set_option maxRecDepth 524288 in
private def p28540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c37f470d8f161d42381c7970e19004e3c180128d331e0c34c46898f261a2232ec7930cb91b963c987028da31b9436847498e961d2239bc74b0e6d1c9e3a587268e271d2c38943478eee0d1a3aec7770ec91d5e3bb875c8e231ddc38847018eee1c023a9c7770ea51b663cd86d88e7f1e6c3af473d8f361d5a371c6e30ed91cee371873e8e3b1b8c38e46ef8dc61bba330c73d0cc11bae39e876a8dcf1da439d46b58ed21ad232fc7950cbd1b6e3ca86ea8bc31e042f046d98ef617821a3c6e7068d0c5e36c83168cc31b6c18b40138cc2004a32fc65f0025197632e80129df3068c77c4eb780c23ada71dc0511c750e76044839c81530214054422d80c208b21cfc089073d0e8e04483a2846b018411a423180c208c2117c061045d08ce03082328297017c0a5415180be05420a9c05f02a501e602e8078814f021405340a5810a02920a7c05f029d053602f814c9c13021c704417d810e05f20bdc08702f53bee1448eae80e7017c02380729df301fc080818302cd3a6628880328d8b03743624e29808e039c71144e589ca38a2251c4a509463a641924ef789d6104a77ac4cd099e3bce216848e8dc31cf43704075809601d2038c04900e11aa63c986a89de30f7c1df413f81fe055409f418b83160752777c2091c2d1a3e186891c81631a3c0584eed87ba033a74ece9d01213bae02f814d003201ca774c5b507f93b9e37886709d1f1bcc382c7950e090e8604483a093570a7406749a781623a3c0a043a581120e924d1c9a3134e16044d54ee580c209fc0674ee386de0fea770c1ad00fe3b82002c2c700093b8608182c702893b7e05d82a69dbb00d404846c18cea1b0276dc05506da0d8a76cc71507f91a4e34980b09daf01540ac81409c3b135470e4ed58cea1c62344c68901613a6676a80b08efb1e5c3be85e09d0b173c15346b980aa08e401c806a8447056406d823b04da0012007c4d507fd001602a8e990e7a1ae4111800f000a3a1274cc0550cf21a8c74c4ed58d1e1b7e3b486de9d17004c0588e8b0cbd1b0e39e86c29da703342094ed180be071c22c814c8ddb1e0c37646fb8dc61bea74ece9d01611a2e34580b09d1b0bfc0588e8d02cd387605883ff1c3a1a2234bc03700aa036c0c1806d0d2e0492767c0511d593b3633a86809d97293c1858aee9d93107c24a847a9d8f12546024e7b80c239ea762c41b0879092604082489d6b3ad45734ec386162b9a760c63105f13afe38e86e30d0d1a16361873d0d093af6075825d053d248e18589229d7717cc75cc4970dad3a8604280eb04ba3a8275bc27f04591aee3bb86ba9ceb106c73a466b8cd61c9a73dc27f1cf53ad61858a349d671e74398c7970e611e263c587888d231a4405847218f2e1c82758c5fd093618ea3ccc79b0f3239aa34bc6970f2a19ca757c3df019d3ab60f882128d7b1e4c35e4eab809601da754c6b30ceb1e0c33a4ea78306074a362c05904761b120a2c05701623a3c0a24ea581ee13ac0f34ea380921ce2362c03700d519fe3ca867e852f1b1414b4ea1809e029235fc7950d7d3a6e02c8e9a9d3f068c0c280b1011e3a7634487930cf9199637d80b10cca1a4a346c68d01611bd63c186f49d3707bc1124e9980d6000c09f4e978096388a74ac0891d270f6c0674e919d1e02c2363c6c701611a7e3c1869e9d1f1a7c3c1868c8d8f1a3c350813e8cc7198c363469b8f261a6a356c7690d591ade3c986b68d571e5435546f18f261bc2746c6ab1d171e543454e898d5e0752743c0e11cfb074c0588e7d0d5d3a1609f806b0d361e4c3384e838f2a1a5a716c0891c593a0633186b88ec31e7410dc7970ec1085610a801b043505fe043810d02fd39fe14a86c581621b1473ec7930d1139ee0f8822c9cf3018414281f1045d1dd63d085b90cd319a43ba46678cce1e243124e77803a00c41094e0f810e05fa19ac5f31c1d0cce19a80c906651b5e1fa8e428cdb19b436b41f983ee07e42f74e75887e39ce39386230cd719ac3c7466f8cde1e62738c1cf09b139be04c83c29cdb17d430f4e6b8be618ea734c7870d971e5c365466f8cde1e143114e678c020d7c2274e6583920cdc731c0cd099d398615980329cbf17cc3114e5d9c5e00ca72dc5ff0c751b4e3cd86d29cb3135c39087970e85395e20f847a9cab106c21f4e53827a0b32728c22105951dfe3bf85e08e471e2c39146a78cd61a9a727c71f0e5f1e6c39746d58cce1b541664e4d8bc21ccc3c5877e8e571e6c39546cd8f161b32725c6051c9304f42284e478c6e16dc722c7990f361dba721c61f1c83135c20ac7890f161d12205c40b0176105271fc419087938f60f9830880ef017403b4e3b821204b271cc12d005a085a71bc6570cb2156271ac0bb01960782039c0ef00e538ce37b86a18ed21a82718c0c1018e00ca717c1f303ea17ba716c3e1074938ae1f280ce886f042c21b4e2987ba389e0de84c88e7303bc71141e98f261ce20f1c1e9016e078a712c3dd082501d602e80f100e9388e02e80749c4303d41534e1f8de238763c987149c370a0c2d744cb837a077a263c4cb0196131a70cc37b0ac5385e310851d1c2b1e1c3a7c7970e9d384e1bd847e9c2317cc2a385711c1f188431c87851c1b1e6c3cc4e0b8bee188a704c11502f9381e2fc86229c0b10a421580329c071254700c41f08f12f361f883f51799) (ReplayFast.packedGroup 6 0x41763768706a0b713840f2470984e2035c3464587870a161c3758708a0b310bc82bc34b0bdd04d60c9813494c70e2c7a5494780a214a2487c19b033e041c707456787c6159c1a5839e91d31d7439a489d921e23a444e8121128d23a608d812311d1243e45c890f023a298a82ac7870e9e146a829c42520a318642f7504f809201da394c355088a1c9439487530da2147c2eec5dd058141361aa904b89ea146a824c42d08b939a61a9851a8d9f1b3c3a9851d0baa17743108e6905811b3e367878d058217643105045892e41142ed85d7208f157c3b08636a08b125c7d8903aa0870d547ca443b8bb610ec28f50418ee216f281fc39307811d563898754a07b13a41e14f9d89ea3e742af503b892e11e281cc573206f13ec2af50358146098a78dc0891e3540ce14685b8a06336e4634836b1b8140be626902d9ac60dac6b2502b9aba359c2ae8d6ea05307f428e50278e1a1dca812c6cb0581408e08b82c0a0430fcc80fc37b1b8540761f885b6a0370224043848ca033170420950179c1a18e2013c085004e005c04381330339405630884c8a02715c431c4cbb997a32ec0c28c86a023021400b8029042e0992807c08504c5403618d8334a01702240428405077d402627a851c8ac70dec2af4247848e158a803c089010e400a802c6051ca5400e213848ea00302141324fff802e00a41094ffd802e00a410b466d8bf219b236ac6d50f3d19b616686230cda1e427fdc78f1c0d3fe620983be9fef125c23d4ff58112021c7794ff3806a01b4766875e9fe30214043819a9fdf1d443cf47f786261fda332c66506c13fb613f8fe69fd70adc1844fe9810209ac3484fe783e208ba1c3c3cf06820d9c74783869fcb13842674fe381f210427f0c103134d3f7e04183d10d113f762fd86389fb706ec0674fd981ea3f5e0de80ce8f331e643c24fd589ea385a7e9c41b08f53f4670a86209f9f10b47be4fcd89ea147a7e5c0cf1f93021c1844fc78b723f16334878c9dcf3b9c1b04eb39d6611ea7e1c47707053f0602881329f7f02e40f346838d5a1a0c0474fbd8226383a4d3c057134d1b0636082489f7709447dcc1ef04913ede2868fb58c2e17ba748c1bf021a054a0a1c1a51d22050a7d9c31906053ec639b87a30e6a1d742ba855f0baa18da154c33706023c92150c2a901720a827d7c0a3033d3eb6279851c9f57106421f4fa98e7a1d327d3c74f0a393e963a487a29f4710b42454135820e05ea098c135003204c27d0c5750c713e7e07684109f3b146c7cdc70d0ec53e6638883b49f2f125c26c4f4587263d127cac7210e9e146c2ed843c890312942404f93884e11227c8c61908b93e3e30c82e69f033e047c34f8d893613627c5c5e90a493e262498e6a9f0f15d42b14f858a0a15a27c1c39309113e0639f870a9eff1d0c26b4f7d82ea122a7bdc49708f93de63c386229eef04ac2244f758a12141c0194f7387d2135a7b8c43f022e067c1e181cb07d2136a7b7c427091126ae14d89aa9edb07740ed80ce9ed71c4439a4f69810601f47b04f67810602042b24f658c3e3d8e3c487629ec30fcc1d94f5f9d923a0639987890c45159627a85648df3106c23f42258c221932005c0590df21bd4740868d001608927aec08307a61a227adc08501d2033a7acc01904253c3e0e98f0f01190c9617f83249eaf014410b4f558cfe1bca776c1bd01ee3bb27a9c18901193d4628585689e9f00ec1b583631dcf3b9c0364f4d808e029a7a5c4bd1e9310b42444f47837e04340bd448389063822125c27303de092a7a2c42d096612227a1c107036e063c0bd468584e607bc3424f4181b201041d780909e7f065479f4e998a263a62746c08104ea3a3279fc4ef03c53cf63a8873308f13cee15f81249d0b03e47424f39830a074a79bc3cb0d113cd6140829e9e6700d41b783af00da3cc6766808e9e5f00647114f2d8a0a1492795c659054d3ca613b868c9e4f03342064f25866e3c8e19c8f2185620c2278fc1c91c553c762d785ad1e37142c2b74f19867a0d8278bc58f019d3c5608281529df7071402f8efa9e1f19fc35845e187ca3c3a170c2e105b617ba1a3c3470bc138ae1448e2a9e2714142b74f119d520752787c64b1e093c3601a80d30d093c2e1d7808e9e1338bc10b4f078ce21b12125c6c50ce21af4127824a9d131a247444ed98d123b62782c2890b5d3c0e71e82129e031abc0eb42199c5e086277fc67500dd3bf619e83629dc713bc0f24ee1838a3b76082814a9db71c541fd4ed78c960a2419c4685811a1a141254e9f835e1a2274ec2890c8a0ce271cc0491c451e6e3a484d68f2f03dc206479585d605323c9c41b06a210f23c5c18103c51e0e31885568f030c2c09242eb8c320b92171c2e30bce0baa3bfc07d1d391dee06a8e9e8eef037c771400f8796003a3b6c2791dc11a5e08086968ed7014471c413f834a04fa3b4c1a51dad088e0d282228ecb0f2476d475f80fa3b72037c05500dd01ae02a806a80db0154036416780fe059a048c07d0121024e03e809284970204125416980fe05a21b1c05b06c5023603e808c870b020c1c2436180b60d821b3c05b06cd0d9602d836482d701fc0b5422580b208920a0c0570281050e02b81428707020c1c1408f80fa023a3adc3f307610e1e041838680e3017c03847518f161dfa3a5c78b0eb51cb63c5872c8dff)) (q (ReplayFast.packedGroup 6 0x514835836d06d60d1406380b500c2017c6278cf31ac6103c3d585cf1b1d0516835836d06d6051406380b519aa172c2074145868a124c225906b06da0dac1ea806100be422c6d98d011ae618c40d9906708de111c22e86190c2232fc02980db02b21e943e387a9028a1f2225bc015096d422e06380b520ce1032835c36d06d60d1406380b500be335c6f08d03081a11342758d4502b21ef4833c45f20f1351e22e861905e930a62e68c289a870184661826d04f6331c67085c31851338e2bd853099bb017c66dc5e90bc6117263dc4eb20ed30be2f685e708b91ece06280c30ca60ce23d5c3d500a606cc22687ab0f33037411d826d0d12269c338800300d505160a283348a8b1e6472f44658a5e1f0a1a2c54509d20d1402e84650f6631fc1b48c6c9853031405a82a68f67137c2a245d982ea417a25bc45f0265119602e83450a8a137c63b43458a8a0d14030805f18520dbc1b5907908be11942748def1aee34142708d4701b605640d287c70f7a17dc30f87870f0a1b2c706872b0bb2113c20f87bf096e1f2431d8279000a08e416087b29853151426f8c28985b35041b68d429853375c1b684e91bbd1f966d984dd1b69151663d8c2f18f630a43f28887018e02d4030805d185a314c637852f06d215146424c2da0d631ec3f288871852018402e8c4d0a5e31a480c8807900e318a3f2cc7b185230b461780c7016a018402e906b189a317c1b48c630826173c2a48c590fca08dc8338c4a985b30bc06380b500c201742a08c6f06d215162a28c80985330a463d8c2e9853181c02e908a868b0d146168c2919b530b61a28cdd09ba31ec1a28cdf00ba30ac0308cc3018e02d420985cf2126331a1a2c34506d6335c1a28c2d20ee338a849c23b0fc9338e1b5836d19a930be3e080690fc930b61a2836d09be13a46714345868a195c303434580ba30bc26f908e868730a461641458a5e09ec34686f506ce00441a28343028a0b2416290918c3e1b643c240098dee1bd4350868d00120502847c46f211b1fd42364c7b89a631ea845c2f918c131ee8358c7aa1131bd41b34c7b828631ec06380b500ba318c209907f8b96319a83ac5030a4d41ae30382f89fc316fc2d74d138ab2155c686c5030a511dee03f877a997f21ac6a14c7b8c0e0be463d45458b8a104a2a0c5450bc61502644c3b9191132460d28d0c990733cc0ac8d3698f7050c638c0c7016a313c83a8c5b9b6e0dac6df429980c20dac01d8d651a72364413d80db00d619e43318298989f36ec622c36b1b65002e005800d06cd1db60308d6520d6173c6df414380ba1db40a187da987f30fc6898187192930fe0c48183192117662ef85d9089d050e0a187d38c0e11b20a1c7d306de1db402f814310d633fc0ac8d4090d7030c05a81e69043017c6768157197d200618082ba8feb109422447c58be618da1fbc3930ad1050e3e9836f0eda0fac1fb83f50c0e1f1c3e286250f0a1e3c706874909b21e94225806100be014c67f8d71028639ac32887c882870b1c13c81428fa71db402e80c3016a1f4c0f38c468fa71db402e8c7900ba1db402f8c37034a181c236844b00c231441f583ef07ee0fa43e987f5185603fc0aa8c8304f609b463d85c318b51fd6410805d00be30dc0d28607004200541e1812d00c20174628805f186e064c62085bf00fe040c1798c7b058609ec0a247d387de0fd41f4886b20fe073c3e98801108e0c443fa484781460f0a3b6c3f5108e1db41b6805d06d231ba3b6c36d06d21944844876d06d20db41f783e900ba31b424283bb10411db61fb83eb06da0da432885bf211211c406380c3016a018402f805d18da133c2258c4f186a31c461f827b03ce0314061805d00a601fc08181ab0eda3f8434581450d560b0c0b48339039e3112844c0c7018601742668c6ca10f0d041c147818f023be2842c5ed08b91ea602982c704f21ea40a14cf7818602d40f3813899071e944d34c3184f609b463485c318b1181e67b86070c62206402e87db00ba20fe1b6880786d2317a3edd08118c1181e67b90850c0e118406180b503ce0174010801502662064843883f2112055461846079032030c05a908503ce33dc063806100be320c30384cf210e20ac844813d100e1f6c2a185450bd6192c176508980be017461d508780be0db468481591a9120fe02e8c488fb701743ed882b107e01a41af8c78a10b33dc40c865520fd420e01d806d06b61b6c339507b89e6146a614cc2906da0dbc6694c2980ba30ac1b48c288273017c02e907a826f04e409b8e8aa1030db41b78dae9be73d540474c8380ba37cc1b68c82a0ff1f041fa87c49e9f0cf47a74607818e030c3058607099d33de67b87b6a0f732dc83d8c2700be017483ec155186541ee02f8cb700ba310a65bd07b02b2056c65b507b997a055c6755079804200540994cf78c5e33da83bc0b5018e41d62e5841299ef031c06180b50caa079c2098cf69af735ec6f9852f1bfd1e6e3cd863aa0e718dc3cdc79b0f4541c60348c42a0df017c02e8cf518c2056469c4d3b847608e46a64cf780be017467b8c6302b234ea836c05d18c2354611c8d50a0d70174630906984763642833c0150046085a80cc0c7016a4062832c1211f55418e00d822c800f19dc37b836d06c2001c036400b84da002a830c1130212066282fc2b106093bfe1fd8eff0e31) (ReplayFast.packedGroup 6 0x1409f806b034a34141b78cfe80d70d0c005815b00c2017c0a18d771a0a3684362823b04da1e9c03541438686002c0ad80db00c20dbc0a181d50d6619d46cd86c51ae104fe002834301b6002c01b8117018a018402f81eb043e050c09f8d6519ea06943c1819f1d7a41b209fc21f02860d0c002800b02b6036c0298223034a0754359869f027e0b0c177414389a6050a111c05f1852342210fc27b185237c20f5c0050686002c0ad87b080d7069407f815b01b600dc02986710ce619dc34d86891d061ad43b4812703aa112c21c84d30932181c233400584f60d0c005815b01b6030c05a8061004200540c08189030600146bb8cb11a4e02940bd824d05f601ac7508d591b0e1ae40f582730d8101ae01080c302f60bec0308d771b42087c36286710d7a3ee46c340058686017c1b78cff06860dbc0308d71034a002c07f818106860dbc271818902b6036c01b8053000a32cc6148ca5043e1b1411186710ce60b24162869b0ed2326c040824b0f521a24210837d0a020d1a002c343001600141b78c291bb1001601080c302f60bec10f80050d7e1b1c03583c71bd5001610f80c3004205f40d2817b05f60dbc0ad80db090a366c6eb823b044613541e58005058601ac6e987b30f591b1e10f80c3004205ec17d86bf00d60f2c1f583cd078e0fb46f48ded09be16fc44546bf8102020c6c2421f84da09cc6be406b816a0054052824d034a03fc0ad80db006e014c344868b0d8e19c435f806b0d8a087c1248d7c89c7060c691427b84f6069402f81a91a0e138c02f80c7016a104c2e58d0884f70d0c00580c7016a13a420684130eda09ec1d385cb0ba2056c01b8cb31b461e6476686c484f7031c05a8413081a0ee42e585d10b8a37d413d815b01b6014c6f58da31eba3c1a3b6c0c7016a104c03085cb1af11cee06280b5053d0d0e02e800b068612c462387ab0eda134c02e805f186e069407f815502821a7c35986a50e76030c01080e303aa06040c18c4102fa11c426f8c77079612b23d5c05d00be30dc00583430962311c0d280ff02aa050434f86b30d3a1eac63a80e3028607540c081890f5e30920a1c4d502851ebe02e80b5002a02941268c5701c6017402f8c37034a03fc0aa81410d3e1acc34e86bf00c231440618021010209cc0f789a704920fac17d81d502f6060c62047ab80ba311c06380b5081a1eac0228c6a8f570e9c33f805d00be30dc07f806118a2014c3cc8c2518d60ee43d58c728f3306243cc47ab867e315c3d4c08103de197a3ccc0d5011d12c6276886a868701741a1800b00be30dc3cc815509611e6602e83430896002c08b879909be194c63b87c9094a3e4c3df47998cae11aa20ec5e908910d162e58524868701743d78c60801701741a2800b083a0d0c3cc87a918561eac3d7c44b0c5e11b23d5d07905f2118441547a980ba41dc637907707aa031c05a841300c2017c02e833d1876113443581b31892314c2e2806100ba1504642805304f614bc44387c30f5e0d9c37a81d10d191e66063841d016a0d0c209800b00ba41fa1a1c00b00ba0d0c4038c608687002c1a187990c620d14249805f083a1ea23ccc05d18f231bc1b48c80896313b4623441d8016017420e8c6118be0da42748c62828b0174630805f186611341ea80c7018a1bec39d8367096214b42978633028a31a220ec00b00ba10747608c788edb13a463a441d868a002c274876d089a10723b6c05f00ba30d41b48c38883b20ac00584e920ce0d0e02e834285333f142db41458b8216ba005c34509260184005841d06de0a646b28cc31aee35e4274814485331e64274879900160a6483b886b1a910a660638799016a104c2d9841d0076002c1a281cb0f56316c3b6906f2032173c14c8dc08f5706a406d80c7016a104c206805f00a61eac65c8cdf02b2350c80c85cf19c2331c1ec823b00d619c47ef868919b201f464447ab892618bc02f87a988de1ea42364799883a0dbc0058dbb1d8237c2163c2c704451e0e0ac8f1100d5119612c8090883b002c1a2841d08ca1e0c2768d408f07017c67f81590f6d11966ea805f19fe21ac61684d502b21f0220ec00b1b5e334c1a28493083a05146ec44418a06149220ec00b00be33fc2758d4102b20fa46d78dd906e218c438087c7081f1e34312400b881e002c034836d06d60d1402f841d1a02335422690670fc51076274840f80160db41b583450926017c6388783081e05640a28d02881f05144358d44828b18c43d5846c801705141b6836b068a0f5406380b500c20174029840f036611342208c4f18b6358c20e84132032173c8188d8f0a5e037411d800b0f31107622683d5083911061a2836b06da0514207844d03660f5424987bd08821194202906719a911963d2806100a61e0c2328d731bc21e646148d9c88cb1ef43d2806100a61eac6ba87991b3e17242a084651bc91eae02f863108de1ea62238d468f07335483b8cd688830d141b5836d028a103c22683d5018e02d420e841319aa0dac1b680c7016a0d141ea8145081e113420e84131bc2124c3de87a90f0510763de81b309a6118c22f87c70f7618943c387210882107420d8141095a1cec35247a980be185422e844720f1103e06380b500be3404681840f09d2104a207c40520ed05168358ec106da0dac06380b500be313c6798145081a05642758d36828b))) (q (q (ReplayFast.packedGroup 6 0x3a2e1d283db07853a06104897697672ecc4984e75803a02841d284030785393e09684489c57032c19c4e0b894a088a6f8cb5b1c062d325f2c49b17c937ae6f58a249bdb041c0964deb86162b5a42fc00510bd206600288189bd3344c2954de58196052a6ecc61d0cb52ba61858ae89bab1cc47bf4dd3805e00740994d81954a2a4454d8a4f0ae640e46c08d009b8b0c2c5704daf86162baa6d1c30b15d936861858ade9b3f19545c14d9d8c9e2d026cdc2ad0581361e27488469afb00946be4d77824239d2699cd770c492a8e5518d33151d36162ab85249b031cfc3b74d7f8baa187a6bec0c7074931be051884718de0f6c2928d7986960e926b9c32b1ae535de3c3878f0e421d247b84d75998e125c3d1c7370f4618da6b9c6130c9935c630785030a8d356630785469a8f0d2c2924c3f9a6a28e261ccc390f3d1d763ae8319187d350e0df810d02f9177e2ef843e9a8303dc2094d35862624e266fccdf146d34ce54187c9154d34c666b8a3a9a5b0c640b1830499c7152c2818ce29a4f152c2204d2382c60c643a88d0985560c12683c21b1a0b1dc42db4d038c62310a680c3f50b6d33fe2fd857b0c6d33de27a86c499eb3eb42dc82370a6533ce315852499db03e41534ce38c1214f2435c86b14693386189892c99bf0c4c49b4cd199a216d46664cd98b0240c266bc313127533566c98d3309aa36525dac5750b022ed2604c5750b023022451c1230242228a669c349005e182c22e90590562052a663c41b2075320620d8c812075330e01982b9197f10c42f74cb988361be4727843c996716041114cb18862051c7c84ca58b020cd264dc355192b3e543c34c898246048444c4c818be63a0263dc313126131e62e883c292330c4c48c4c7581ca3b62639c4970a8931c62928c6f8b960f0a3a0c72f0e8131ae00e821698b71cbc37c44ef89de211a62bca2918a30c2c56d4c4f8192079a20ac4150c49311e2ba8222910f0d5471f4807910e201a2c4c589177131062ba83348cdf17cc3378eb0987f1e8431c4c3b842214a261cc7891cbd30de2bd8fdc986b28bc618c313125d226e0908123113530b63c38e5e8fff00143ff4c2b9ec639b2614cf9b0a3930963c38624976f17cc70b47e590f21f925d9c1cf119d28865148935862624a2489d04307ea41023e7c7cf0ff5222e1858313123d221e18989228f9f0c4c3e7487986260c2c48e486b862624d2415c5f30bf2286a410ce071435201e510830f12251f96486830f14391f8e06f8efe8b0f0f4c2c347d3835a3a32384c5fb19c5001e06f800688cb01f4384432584ea0c9202ec08500b900fe01f84648f9315d482247c781b23c2a3e1c1bd1fc91f0601e8f528903107c24047bf81b23cca007c0e3001d1a5e0ad869688430f1c210436783860d9a3dec1c302851e6601e87988f7706e40a647b783923b5a3afc0d30ebd0b2629b82c88907070c24147a98f52029a3d9cf9307411ec60ba848c8f5f05d43d6c48b0f5717b418447a9803a01347c983a28f4f0fcc26b47a5861620323c1c3110fdd1de604188791c062202335d0650cd6382a3b6c17509611c4e0f8822c8d8f0ac417246c584121472361ce811c051b0638987788d7f09fc11946bd805a006410b46b983e208c235bc5eb0a851a8e2de8fc50c491a7e0258eac8cf30f940e4864b0999198e25f8fa28b530d5c7e645a78b122edc2b98bba8b1315ec2ba8bb28a03185c281853c80bb01740738e2a89c7039c7a644b1884e122a24cc50f0065088e2f9822288430cfc1d4838286fb04542438e0e86cf0f8424284cc869f03d479581e6868f071419c43438b4e03342d442c98bc617a40fc827f045d0b1603f810303563a2a09dc33d07920ebc0208f410efe1a0409d86f506c10a56078807884f717d427990550c4109b60d3854484970da463f42498322029a111c66f0c6d0016002821f8c5e0be20f5cfc70c3d051623884c8828712140be4139842614a2029c3c10819005612486c31fd1002e06a8f0e800b00140058117027213b467b4005800a017400a880700ba017c00a8c3300c231340028c6718be0cf40a186a30d4a1a8437586fb03d6310c3d281a500a6134c26e814518c9014e02e805f186606940028c6700c2313406380b500a6104c80c8c310b9e40c462c83d701c202c20f5c00500ba317c19e8c6700be30cc0308c4d018e030c05a84eb082640642d98c3120620f5c297858906ce18cc225844d1fca31920a1c05d002a319c63d805d002a0014005805f186603fc62181a50282112c22687d300ba017c00a8c33000a1ef422684dd18c90056002836d189e002c00a800506d603140308c5b1ac61b147428d8e802b005462d413f9b9e37142ae8d8080d706cc2268140802b19c434d800506da0dac005805f1b6633cc07f801509d61f9469b844d0ed10056002836b00c2358c1b68db30ce21adc06380b500ba104c80c85cf2062363c297827104763a6c6bf40058962001400a806b1a69049e274840c80d730a46a44015801600140308d2d022e0d0c41080c300421b1413686710d7a01ac0c08015192a30fc0bd8d3105f63eea00ac00b068600140358181022e20840308d2d0d8a19e4331826d0476037405a8015014a093414a406b80be33b407f81171042018469686c50ce63a0c01b8053024e35041a787a91a6100161a1805f04f6) (ReplayFast.packedGroup 6 0x11e27a6ce2f04252f962f48be49e67058c23f4e8d883e3a3277fc1cb033139d60b18df185620cac1824def85620cac1814ddf86be1c226cfc31113f91cb6396873295a317cc2fc8ad097cb11242f5834b06120e9408380cb07b641b40be495b8cb20d146cf895b068a2d9c328834517ca2d6c1a28b8517ca0e841d18349005e032c1a283770be6188c3c387890e6243446f885e7056234d60a5845c98ff377c6f7836b18fd256e1a28a3512b63bfc1a2906697cb3c1c3b6895b90d60d1632a8344925b125c5f247b3841608244ad47a9893642c21a2c6590ca21ea41a2892d07460d2c1a4803107420f8c066837716be2e2c3d98b6b21962df2496c345147224b477f83452155266e30b850f0bdd24b61a28d348a03129424b8bee868b194432c85010f520d141d1834b069200c41d083e3019a0ddc51d8c2b14661ece79990b70ebb18542364541892e28ba1a2c6510f520d140168031074a033406584030a82211c79145418f520d1401883a508063c1c28087b3056e28ec01883a507c6032c06683c30eba24b42a08a32925b11240c98fea8a831504864475d86ee30aa2a0c5e90bca3dc21a2c3451dfe3c1c04487a91afa0d1473a8e050a020ddc49684f508921d7451d8c2b1466397c3c3874f043614742af81fd0ae209842e68eb70a8124b651d8a3106ee266a3aec2b12146041c18443459e0e14043d486591afa02243d98345125a3d345188a3b212a38141bb8c2b0be613d43ae8a329e9b0ddc1ed85cb0b8a0e941a58ea1147630ac7a68a328ebb3ddc6be808906ee0f0c2248129032600cc1a590b90ae2157c3ae8306a1730c242f38547216e0a14183492d9afa0224158892d061241b47029095813e0f0a836c3c320ab064c224492d87b60e941a590531d410d166be8345208a24b41e183a50562027c863492d868a41141e183a50612027c0b88e308f674154280c6510a0117c6311878706221cc44eb89d51c06274a280c6590f521ecc1d1834b06920e841f180cb019a0ddc28084f50be217cc6158f7909ea00c485d874f165239a458a45f1925a17c42fc85ef05622b02496ceef131514063d487b307460e841f183db019602ec066837703ce24b41a58377212a17cc31187870f1e1e2410d874920da0d2c1a4803106ee14045ab8b6f21a23ccc85c45018a022ca45ac8b15092e43061f784d6a12b2cc45bb85010a4a14a458e8e970b9a3f9c1f7898b05f23354837cd690476318a496cb6d212a2d8a3d9c651125a0c4c3d9906f1dff3bfc423506fa0de17cc4e3506f89ea32ca80cc311139932ce85e8e1698df0c444ed4959841625623d9c4f50f6624ea496c6590ca20c4c3d48377125a32cc73a80a318de09945ab8b6316ee085c15b866721a132ce83b83771f72271c85390a9092e0c4485889da925b24b4498893b125e125c7dc8cb312653fa615890529ee308a42a34beb894a2faa7b2c5eb0605335e102896c8f533c1c3b68c3f0f52335c783876d06ee3ee43288933185624ea66bc3130f520ddc3288a3b133717cc7dc8a331eca41b23fdc6150bdd1f3e101899a8f531ea4783876d20de1ea4783876d20a91ea63d48f070eda30fa3d4c7a91e0e1944213848b02ee1db43e787fa8f6717cc3d94c7b85620c9c18147fb8716194404487fb147628c44d584f50be6430413047a99e0e1db43d48d350f523c1c3b686510f9f335c2f98c7b09ea0c4c3d9ceef11f91ea651c8f070eda194451d8427091605dc1bb87a90f9e3fa480c83030bce17ac15b90b707c6171c3d98e3b04c11f3e6158a328f53194451d82b11e0e109c7b8876d01120ddc3e78c2b1466185c79985ef073e143c05d80330f52099486ac42721a7014422450d1892e1ccc3cf8f7b1a5b34b473550cf8b0241b43b08fdca19b0ac430685ee868b0f6c1d2834b0689432e24b90b0a1930ce418150c781120334065838900660ce4862c2b90605430e7e8904aa18307f470b50b1a0da1d8485850bfa0de415285ec20b0412255282ad055121941be189906ea1773ccc19c83032173179c85bc22d0a8d42d6090843ea16727f41888a7e941f2a841888a0ea16316042fd8636a12b140472f8787212a2d92615cc2b20d942be1569090a15b0d5c7ca50ab86222782854c31113ad429e18889d4a14b28ec4e3c31113c522d64e389f7027a22d2851c2b106123c440be50a1823a22fa84fc163213b0aac1844f2382fa3c8c183509b8412257284cc49b0c6d425e27985f51c2d425610d906ca12717ac184508b890e17ba14fc0f5053e41fe06481dea0f327841888a38a0ef0c444ec4fe59fca28ea544c58115111d561da87550a3d41be188890aa0af0d2482b45018a923eec2a085d30a0239ea822c031003a4112836c4fb0b02157a835c31113a1419e18889dca0ab0c544d75045869604e2820c04f014d406619c8fe98172033414d839f04c600740534fe58b0228ca7e2c5f716a53eee28185490a4d3ee628185490a493dc621a817909153d8e1048fac9ebb0f6c1cf4f53841223f27a6c6150a793cce1588fb692d725a44b6896b0b023f7254ccaa7153233645264f2b8cb2119a791c17d1e453c46158832906053c3e1848f0b860607040be4f078cb219542374eff87723b5e2e882629d7b028413148039b46200a758c6110bdd3ab61ed84129d4319542364e9b825200ca746c4a508f1)) (q (ReplayFast.packedGroup 6 0x27b44e089e50bf20d441f786230f0e1e3c38187210e920edc22284d709b600f409081a9001526fe18889cf137e17e431187870e423b141a889cc937f106c4df89c50e4b0d441f7837b087b10f41d887110e49270e1888a0713de279c4e189f910430d442fc8e731d8904e66f781388ccf208451b4139953a0ac45018139145e199c52d8aa7149a2a0c54f837b06a20fbc6638f6b0761199e51686670e6628ec51a8a2706f6331a09cc01f14a229b451f8a5f14ce29841bd849707de2b3c09c4a9d953a42aa568c199033a03a40544acf82c60c22552c41b1c252a8e1f98d9e953b280c54e8df102c629bc1889067139e27344ea837b06a232e2550c5031f692a765018a6f138e0c448549067139e27541bd8c80952f106c7fb4a95892e275253ac5090a0e4082537c01f20d5296625f8fce940729645018a750cc629fc5374a8da0d628a253aca5902ea29fc53a85250a5614241094a7582ea29fc32885571a26084c53a81f10c8a35c253fc01d013e3a2a53bc29113e929d61098a71856e0c0a165c2ad0bf20b2a52cca590cb529be865830894b3007c7834a5787ba0e2c1dd4a4b87c2133a524c085011202cc0608ff894871d1c1814a4181ee39ba063c0b5018d28462f985f90bea2b3a505c14d05c5031e0638d7d08260eea501c01f08cd27f61bd8a2c90430fcc1fa8a3c81332a8424b8a7e803f007c32780988be33b2424a8dd48133007c04c876d097e11b204cc01f0ca217c46f78099104228e451b8a130bf228b430f87870f1a28d43818669144e0fcc1bd85bd0766096c4d7482194f6295454589b5151e2a3450b8a4506f617e41f88eb90c3d1d062fc85f71429026600f8def0ca211b404c8be50e8102663fa81290c2210941dd83c10132104c06584c31a691d06294846d084a007c3088f731eee084a09cc4d70e8211f200fd0730be2007c2308655027229c44fb9055081627f45058a411bf20fd441049f793ee2a1424a8a7893fb102c538854b0c620d0c5088a030686295c55089fd152a15ec6e54a1194ee29645408a9d154a2a5c24a8a109483295c53f8a7513fa12546fc4a0b94ee29645408aa5149612941f78df8940720841fa8a03150a29741bd8d80940715d46fd89f78936125c5374821947a29045058a428273195467989f707760f040958099082618ac06390bb0a49007e2f8846d0272007c5518a0310423292501c2b11fd23f24501482195a229247208a8514ba26ec41083f306f63ae63c387030d46096c1d94e418aea397c111878d092e19a45298ba70b6d2b4652c8a81154a292c24b8e411cbd292654e8ad114922a8475c8a7e994b29545458a91151a29142ba8e5f05330fc414c401f88da10942248139003e1494294812b194a0adc109401f884a112409590bb003e280a652c4250bde18542ab41398be211b4212844902563ee48498a030272149429485bf1d560adc7f482f3194a2a6654c8a9e94071094224812b025214242838a031c62337606184cd19b932967d98a33146a329451d50cb8bd60adc09c4a7194f629c452a8a8b15222a347b8c37b1ee143265dc830503760662551ca9f1506296c1bd8aa2a16f021c1835093816602f40f38ff0a0431d1c0198ab182e20c223c8c0bb09911d1e15b82b900651b4628481fa8be31d1c2f890b70ed918fe2fc85f7156117c685487470ca237bc3c8863f0be2118426183a108160bcc81045f18e8e193c31f87471bde42a432885f08c7f1e443a3863f0c9e191c84984491eee045c40c86d12177141c50180851d151b462f7852905561b42810c31120ce27544e7902113bd37961d08de508b917c62f890aa8f2342ec2248129022e1d1c6f7864f08da18448638309055617ac29486d183fa0b0436887910c4a42aa863c16d1a692ee60cc819d01d2079a2f8cbb90bf217c25dccab3155a2ac455e8abb14170fcc5dc45f18622419c2f88a0b13a92ee61bd8bb8a1771d1c212864f08d93a2e74583c0a16f05d4851c647060d424e2f683028e8f1d1c839c42702ea123c3b683e1089204ac45a84cf08ae3dcc18485eb027139061f78e40a0db15d43e2505588c2131a7b9c2b70a1217ba78ac37b0f911d1e3a389c6977312546ea8e02974f0fcc1f78ba693ff17f483949fd87e60fbc5dc47a98b023ecc7ee4747a14e27f485487a9092e27fc18890670e8e3c52505c37b139d1d1e1dd8a0b07d21d1c33489df1b3f15d42db4a0b9ee60eea4ffc655215527f63d490a9141617cc6cf9055062227f44ff89ed0aea431a82ac31120ce3c564e7837b20d9367e3d490a914160eec1f48ce31b3e3a6c18889fe9d3717cc2ba90ba99c717cc24b8e429417282c7dc906719c6429a685c49b1689338e24b8311139e276c508c37b2161282e1dd83c10b9614942f485eb20aa0c22501c5e90a12141c74d844893f7424c29249f7889218ac7c549f59f8e397a4f9c57b0b6d1ea63d483e106ce133445ac1c9060d1ea6833895b06ee1db485483112146118467983a10746032c1ed83e306920d2c6718449219a3c543d48a11140627dc45a89f3092a0fcc68547a9941627d43d489fa9417125c3e490b11415428e18889e3062242a43b6906712b6428c50090b713fd431e1f990bb8532188a85bc5751cbe1e3433485b707ea2792851c37720db1f244ef4cf397ca33ca7f5c49b04453dc620f84a51f62) (ReplayFast.packedGroup 6 0x15d420c4c39883630b63c387850e623834696847a9363038c76c420d946a0edc71f820d092e26c461c8e6b141f0c6460449b1892e284c703878f0f121d2486884d706ee0dec1f483bb144d083610689b11c7e283c6f790a4941f28ec5588309141e124c4e2ca130bf22712507c611084a431a4d8ce3f001630b4514874f209a2892106c20d1c7d26b64d889ad092a107c70387850e56392c45749c58ca228dc36b8a24881f103c28e49bb84de039473f43b7876e385485343b79c2a28b2005ce3f0016283c4e289bb076d27161888cd7076d25764b6831112b926e615685ff0ea120860ba800b0bda0ac415c8d811efa13044e080b913890806217850d0ff5002e100800b13b2002c100831114610e0675f83fa8403080452c8a8d1c7e0e046be89b91bde20824dcc9b31372106c6fc8def135937e627a85f91c0e1e1c3be82ab060535f619589af104327744ea89bd09ea106c1bf4381951a38fc1008d7d062237bc51a8a5917ce106c3088a130bf213d430f8fd50f0e094c3be8821070135f61888e3f0656284c2fc8a3518533f54102895e89b31b9433e440f8ea6103a20ccc290ee21d3c10d900904a6181a1dbcdf90c490e06398821b08f6181c24985710c990056135801486ff17e48574201840227da162c3b709b108067208a8d1c7e19446f78200841b26bc51a8a2b12be17dc1028fd48403080418889d313ba17dc6be82bf1fa908064d787f9146a28dc3a08a2b145a106424a86c31faa187c1bf838104a6083410082570f0e1e343c28731043619a4395847b0c0e16f4228857907f20b12720ca8d1c7e05d46f88e410622274c4ee89bd0bee106427a90ae9c8305d46f88a350e8228ac27a84190c3e1e1c3be82ab1c2938fe25e90789c2b05d41844df99c2a40226bec6230f0e1c847d5843f08362d12152c2a501d603d40cd4a7594ea3f323b7d0170edd342605886e709593026158830294d717f420f84a51d6618ea04fc09f033d27de8548a2e938b079c53544bd897a42a44e249e79812279c60949c5897a28ba4acc20912b1270e4dd831119ad26ee84d89ba9043058c68444bd80162a7432a84bd19e51c7e83389b8897b35f44fb84bd138a22c44ea89dd135e13d423089d10242270c72a89bd0e3e0ac43978821061127166fd84bd13ee35f45f384971bf213d42ba89c30622284c15889c51851270e20d84970bfe270c3ce87310efa427c54b4dfb862228d26fcc461151930a627a85b9049e095c614860693ef27dc0b18655097a35f46fc8cf399e628da6fccd0b1bf6274c4ea8df913b937ee6858be7062228ac51a8df98bfa3b242ba87a297cf0c445164a15892e126c5f349f7959e3c8432784bd1afa27dc32a8a1506320c141558d0b062226f44e989df13aa27742ff8dfa942b193c25e8d7d13ee195467990671a1613d42ba863d0f3e0c241558311137a274c4ea85ff083e1d424fbcf2113ee19546fc8319060a0aac50a8a2d146a284c51b8a2b1bf713d44e1841f1fdd37e64fb8df9146928562fe85ff142937e627a8a2d142628ac2ff8e5b083e1e7484e877c9a17125c6854dd586320c1a6bec64f21492b460cc8bb903760c1a4edc58113b5181e27a8560897b193c0ba86071afa3f3c21684bd091e0c241cf82b9003a2b4423081329afb05d43d58d808c0f05d43278d7d1fea3f3c21684c10926123c303838f06120ac43a3809f13823efc0cd4d7d82ea193c3d58d7c9b0305d47be848f116a292a6bec175091e3df41c588b5099d229e10288a69ae30d547624cf38622277a663d0270b7932e6077819e994b13ec3018573181b088429944c987c213225f2c6f9173723a42af4acf80162a72553c17520052a7e1bd83b0953b41dc5184a8fa0322892541d0a7145929fe8338a3494f7273c1888a2694eb1cbc3a64a6f87e20ec239acf990e6929ae0cc819b13f7013409949bf8176133a005c00b02ea26fc31589fa8d470fd43514a678bee3d7a4f8c0cb0819002e4f8800a94c30f942644a5f8222053a52ac42f1d6128663968e02942f0a444bf40c78b72031c3b7401f87c20e82005c01f0015283621785ee940f15d44fa482182c62a5a3f6c3770775031e70687a8803f18ac00f86551492031a00fc01f0fda289a00fc7ed003e28bc5168a2910422892501c35107de39647624a01893633fa4f8c64f137d27be1f983ef1631271e1f983ef17351fb64df864f0fd91fc620f84951c951fb64f787ed02ea27ea3f6c9ef215226fc18889c720ce27543f689cf06f61f2432a89de8fdb1fb43f88a7f13e1031e53f80c713e329d429249efa15226fc2a6854b0622271c83389df139a276c2ba83f50bf6391c24984970f5e27524f6c37b207127a6812879c8e7b1cf43b749e78ae630324e2c76f1c1a3ecc31e49bf8016280c4df49c38aea17fc31b49c186720c1a4dfc1750f5e0c242f6848f208a1c961f0839e8dd30d4471f4445939a1b5c4ef43b782c63bfa09cc65d0dd20d6a005ca030016007c09c8445076e296c5268a6b150610f454f43b78016280c00f8139088a1c945168a27144a106c1a883b71d8a0dec3938ffb1431208620d835107de0edc762837b0e4202647bf47258016007c514444594aa291450b8a8f14c2208453d400b8272280c0c08a6f13860c440058a01141a27c44f4843d88361c921dbc35107de10f2005c311137e)))) (q (q (q (ReplayFast.packedGroup 6 0x368e11d8d6c8863186421882b50bdd302e20f84a51ccd12ce259895e8c7318e45b54b8f81460efa566c5fb159918e64f48638960f357c69d8c58960b36bc51c4afd8a0a14a2505cadb06362aba501c1491f2127a65af849716d526b66d18a3a8217042408585ee933b17cc4d648e98176032c0f34861a01a2872407c1bd0331202e40c80328fff2b5c56f8ad914062b6a010c5050042149225dc1070335008601084bb1a4e1eb67dc865a897714142b783e309763f8231ccb2f16be2d045018b1a897700842c88638876728bc5128a2d144e28a424b8a02804b26741108c0a8043141429285050ade0f8c32c880b016a203c0108211041e15c450580250b5d030e02f80c3066e0b8a012c6170cb2195c04487ff004a217c25d839b076512ee42f861701120e7457e834909761eb45a88b2f16362e2c1f885fd11d100960448025073620641d9cf6d006627a40b980970335009630b865901120ddc1ce802506922bf405b84bb054e2184131808b07652bf67b680cf012e243a4f4cafd019d0ece6d18e5f0f0e1c0c1858ad715b20fc41d947ff8cae28e43ff8089146e18947e3828d04c6025c06789e907362bf60b784b900662bee21a848a93d302241ce8349051a098c04b80cf13d212ee25d814908b927a651d89e90445282e32c86571c7d27a651684a5145523a65af84a51c8d22fe17c8a0a90c30c2c57e8afb1c162c1a407c0a3206a0e4c14182a7016e0774487480b84ca098404b8283054d008605a86570a0a15bc1078211004214923d6c30b160912ce1858970804319641f180890a0a1eb41cd80210bca10d40198061018a00142d7885f10c2202c407831b1c2100861cd83e301121414259859d0a7217bc15d906100423db2259c65907c602242d780c5006605cc24584b309ce186c83085ee8f5b19641f18505073a00bc1a482bb0bde14e42ab46c986160b041568aa8816b14142b580b502ea1eb418382890c96072479240b58a0a15ac29285bf0a0a15ac29280b50b321b223a0c3f5174e2e3a364c64f0aad02d605a85050a4a18e6315865a816b14142b5856f07c602d41ce83490a4a37e429481fd005e00943a0808906ee195c725865305562d7c31c825d05063db40cf819b022e058c7e0845f14720b04364872f171612045a84639816a1d04282856f0ad60f8c1ce8529069214946fc86571c960aac32985bf03fa00940448263012e13b45c58571157e28e42ff8e3f019e05b418381990632045c4f48638816b14142b780890ad6028c61d90350722099414185c7041e0a9c05a80f5006605c40cd47418a0a15ac2b783e301120ddc2b8839d004a00bc1a485290a4a07f46fc8de50ca6196472582ab0e820a3412e82831eda067c0cd811702c618943c386cb0e620b047e0845f11d222fc2408a2a917f29e420f847e8e8314142b5856f07c60e741a485251bf2379472582ab0cb2194c29481fd004a02242b88263012e13b431287870f0a1b2c3698e410892117c08b819305820c1c3a08319066a22fc53c8e53143539067248e409c970c24181816d1d39392631287870e421b2c2b88e49060e066418c8117066a0b045a18a5d0f26293a724c61d02da38fc0674e418ae23904067816d060e0c6419a8b609c83187471fc59d0aad37e601282b11bde3c447db8303064e3c147e585c3012e098a6f2c5050ad614942df85050ad618742928dd90b32155a324c6490bdd23a65b08e5f0f1a19a42dc8b5c883315d472342a580161964152437f9f663e82152ca7f11d210641bf84f513c626bc2f982a488330dfc8528419062228da6c0c3110ffd14fe30a853e8e5b181420f837b094a27143968478868b007c1a24d7d9576234c09e8b4c9a5b289468dc4f51cd11fce00287f29a0b05d42474a7594ea384a66bc2f905c530a605c80b706712f6627a855e938b12944e24acf9422187a562c2810671271620f8e48897b0d5c25e49c189663f3a394c1210e5126ce3a78d0491d323a483c49ad8bfa17fc56248e98cae002a410c5fd094a107c75986368cdb02ec2684565865e05b418244bd86aa2e5223ac41b083e2f62239c4070802033a1bfc6530015094e4748e1280172b3c4fb800b20ce002c51a424f803e3792005c2531c7e002c15884bd06fe0bcc1278311137a13d42fc82a59dde2552127c24f135e28ec2f98c28849f26bc51682b1142613d415882ab0bf2381c3c3821b0efa271427a849308ea11cc2af85650ae2093c112832d060219441528d1a86ff2704410425386fe002c1588e3f04a619b43a084f505562f9c515841f212119b64d689b286ff094c71f84f500160ac4853831106fd094e00581750562094c71f82ab0622274c4de88b1027a0c1c18c866c84a7002c15885ed1b0238fc3a0800b0bda05d47be848f06ee38fc15882b70bd60c1c32590b9146639b47ea87870436159412989ae95a315d41fa8e469383424c15882b9056e17b43b68175091e29642608ad1138204ac06280b90066079c1c780a9033532ce30a85ef0933143424c444582ea0c12106c4a51859002e4fb800b20ce0832005c20d1c7e002c27a85f319650ede18889548017429400583b7041a38fc5588def061205b4188814b137a0c442fc8cd70ca2111266bc611084a124c22e43b7841a0edc71f84f506220dfc8528df102c6299c4e9437f93a6107c1bf89bc8833) (ReplayFast.packedGroup 6 0x1ce40cf42c78d5619ca062c489091e3d2c0e180ce8187185c2a140238e8e215a002c023000a2a247dc8659000a008c06282f917fa0994107821121260b1c0618e05089204a4019850717821492163c819004600145fe8265041e08c40629093042238142248129209e00cc15d846d0a0e14942f785cd0b9616fc22d845706660bc416381cb16022e2c6f58e4b15212c066f58b011b8e42046324b01989e2c02163c33305e20b1c19989ad160237ac627d031210218d462e485790ae00ca615c509041e149a5fecc2b0046001440c852b196e098a5f4c449151720647024a0d8172313a42fc1b71c1d18e60cf819b020e3f02062c0050046098c0028c79000a008c06282628a030ad4707413f8a022fa45fe40c5818a008c5068211041e008432c85cd0a4a141c233885f027e3fd4545413f8c7204fa65bc20f0422173429285eb0a0e3f248104af18376065a062c023000a098c062800518f12a2676b83c2818b3cac32c800500462bc46158f2d04ca083c10885250a0e03141d9cff5151103161d980c49857008c0028bc18b9a098a578c65908ce008c0028af10422083c13185cd0a4a17ac70a8fc90cb21734184852502e2141c66e4af18046001454ac267141b173429549fd806605c418347ff885e0d32062c0c518490ece1d9830b15c22b7c24b87fe8fe7186450647df892e30b239dccb7188641f461340238cb2008c852428b86162bc2123c4290891008e7dc802280c316342b5402388de00146d5800b048e0f041e18089208a0f6c2048e8b084e11247bb81291c460be4236828b0046018439d82130fbd0a2e01985090a4a14a457785cf0b820a2c7174247a0f211bc6d5800b13fa109c224846d025604a480387f3152a41143928033048e14247304a959c823dba4feca9514fe0c4451989fd18552a5654a8ebe93fb29fc53d831113f92bfe30a8cbe95f713341b38af583920c12577ceb914892b361ee84ce93b714144ed4a9b86162b7254cc0f503cd2a162e883be94fb05cc57d4a45885a414250dcef509192846141856a93e302dc4f8496b837e05323e3c0410f8d21862f5852490ab06fc086814a906f00b47ac46c98e5e3dea30dc3a30a0e14a209fcbe3027e30522a0c0ff028104fe6108bc117ae10f460140c58e4203141858a8514da293c1a88a5c818b2bd457f8aef0f262bc204cc3490739001604c8a1119b216fc32c8e49016a02747dc8085018a07f410780050892045c0c98309060e0aac15883190c362e2c0c9830706320ac415582f9022e38a42a0876d12b62e0c4f4813e8a83124c4b5879d0d960b0454c40058bda10942138e050612001442f816310aa20da12ec2e905ca07140a640998cb233647dc8e29018a07f402780990bda0aac2f581f30892149410981930b7e008417c825d135a112408b8b050c4a38fc3c386cb05821504516425d8916124c53e89ac818b38a404285290a5617a42838509089204ac09485cd05f200cc03087de8133218404c80218a0a008204cc86104ba083c04b80a3009e33647dc8085013214942f48507089204a4062409999b221840518a9b04ba3ee42918a1b0b7e07f4714846d084a414c22482f90d72045c0ca85cb0bde115c22d82c7013227a45c54099959e1e1c36586c9135a2c0404c90311449026631a809918ba42045224a9b884e11240c9848f091611b422b83e10bde4164282839e90c3013c10985090a4a16fc2b58cd9009e084c7dc850910c1286e199905308d9218683c81fd214a397c3c386cb08da1094224811720a61b245098d9510c1284632c8525142214140054a11816a027404b80a30cb23ee404285250a5617ac283850904ba0c240b880c492d718ec72d8acc8c37189450887870f0a1b2c70686d3058225ac30d8a1b1ca22a6a30dc3350a8a124c4ad87b10132186a724c6591b56002a336c0b70cd93606142822e8b630a242d847f39b021fca720c4931c812a5654a89d69b57141429289db8b7e15aa123ce49092612241bb824713b60c346d542479cbe1e1c10d824715ca40dc57342479cbe1e1c10d900d1576091c4de4e73871e0eea3cac79505c52a26544880a818b38c4019840d018a39ca66ece3119ba00ca7ccc52b0b9a0982545c033151310d40b98a890e4a123a544c48909160e7c0b98e308c372a24545428b86661ae430d828b1f23033c260c4c102de122a66cc65908dd29f671f8b1b170633645be40998132125c2c08a7c90af04a40b890c890ab215453388568fbf001458387de9eff185c75c85ee9c971894576878f0e920c2c7258a5c9ccf00dc0364d3b82021f4a542ca6d1d8a2a12625ce6712dd2c1e5838c4b1a76352a7b9c2e91edb04442f74f5f817202dc19b4f0790323ae276cc24d2149114e2298ed89dff186465f4ed988ae38ba75fc9db04453ae61598eb88187018406280c29cc332c473090529c17116c22a85ee93b7276c4ee4b079c162c1a010c0210ad53ae615a80329d670f742064e738b62174a733c31b12e13966143822e901f203c5dc4e5395d60c6c55f4e4b87de136a5f4c49b17d1392611185451c920c6c6d54e499576160455c4e41960a38fe1118d95061636ae573858115c936567f28a349603372c31a8da8858f33e46b58d9518ca36ac1638d3c95232c041858a909c1708f411b8c4c9bf30fbc1ba4de58b8e09826d7cc671b2e)) (q (ReplayFast.packedGroup 6 0x44de85580b51e1d16c62d88302a26b041c0be4bcb81d22e9e02680a68e831d045d38bca982b04fc60a51338a26446a341c04101aa06143418168a2630fcc2db45dd8e9e1b2c2ee851c9e2f164478b512f86ae146a534c6530be62d822ebc50d0a7910fe2eb843e929700bc00e812c922b252c08e81211229252e4a5811b14d13f5e04483e11fad2fd624a8bf497f72fec50a8c008993070c264512d8386383a280c2b10a0144ae2f285ed05cd396672c856a8a6b0d7c29a51298a1614142a74fb186f63ec423e49bb89e626ea893c651000944961588a4a841b107c10651238aea4072890c377171d447e1bb8daa9efb001432d4a4b9efa341457a8a4aa23b0724267511b872615ba88cc0ed0149445e2f585e305c944561e581b50d113f6e1448fdaa22704c439d4f4b820e3d2a77ec0e11df9230e46088d90636230a578c1c115e13cde0718f36a2230d0c2d783e30add259e27089669cf739ec13250f986da43e2645c1f9045d321e6438c8a9dfb09c43464ec187920da477e4c879d82321a77bc0f70b820f7c77b4fdf83523f7a757c0f91d5d43de1f290f692cf0f844b3510f8c9619b2886c42b089138760d48e1c9d5f0a0c757400980120d82885c3691e3144260e28152a20f0f1c19f838498eb16d463a4f6d821e3db270ec3cb1c3944160d3826f0d11440e04082750d1944061ef864b09ba133a87fc10d1da143f60e3814ca1f70a040dd834e9dd706e477550f981be01ba87bc64b0f8543d604b819ea1e7109422e50f199060c3450e4cbb991e32ea877cab706362b8a729ce5317152b2e7038aca91df228c4774b9b883e2e6a641c3110616272262fcc8318bd43b61ec86889fe7034c7f94fe587523f927c7c2f91f1d43ae4d3800921d300441b050a19aae35b411c8c6692930c240e083029223227c4a481211221228e45190a1122d439e4548981039e23f2872c11302f5438e0798e38a1c3257c85e8982a1bf10943fd50dd817e02cc04282a704c5436e1f984da97370dec5cd84789437030405e8089010e286a86cd00f0425435e2f385eb0a79432e78e856c8d6f179c35b50c9810e3c82840c0890add183e307850b2101431e216849094ef15d453b42bb806200bc15d5037805e10cc2479037091142ee48686c511f942e614083090382033a857c38f078142ae282802f057215ac789830907c605e41ce50a981123c4a84fc26104ca03ac0534d798a12083c2944c718146211c6d583db09d2427c6bc8c71082603e4131509f908e028c3b6817503363c160de8ea49c4f0d5c8254a87851215aa502c3e31e0926d60778e9692cf121471347cf92ce2a1c10289b48f671ecc3e78a04a13b06c42a0476981be1da229fc5590a7d30363018c0ca137142c2cc856aa123025c1334fb3851a3eca845c2e505d207147b9905302993de67ca8f7885b317bc2a381f905b142062cc853c85b30a1416c822c96032c040194cb787ca32da663ccc70a411ec61c987b095eb070c57a41d789aa075a06ec05501ba09ac058507d892e1f1282ec5f7092a390a054c33f070a41741ad4047808e02a27e8cfd1209941ce84583089a230f9483340618a160182647d0731a22323a83bc57b0bf6391a2c6c58d1ea141ce0c48c8ea0d72dfc572831b1571324e069806e991f324c0c18c8e9a23061c6885067851216b2832c83702594186016812ca0b300d4046410382060502085c10b025941567178f56a0a311c40be5045806a01b281bc1c302f540c60e38150a04f072c39d5025810201fc64646ef8dde1a1a4a7c0f300f1246e48d89030442253a810cbb9202f06e40cc496b821a25aa099c0490265400e07781e69e5f05440a780b71e5d3fee5b688d9039e24ea7fcc2831dbe386a164c2c91fda14a27fbc3d9079a135a31bc3d90b15015e02b8059059d15fe1c9848e893f15fc24f86369feb04140a74287850e08ca7f7c72120c93f961e383fc9fc314342a14fcd8bd2122c247834b0e493f1e7f7863a9f7f15d44d99008937716dc813851a8ac315d48618bd9075216da255c4ab016114c61e581b513750bf61cd8488802b15d42f984fb1cbe0cd41118a770f0e1e340da821b0eae19a42b0853100b60bf400a4fb581ca0f2c73f4fb389ea1d4c702851c9a0f341c2af4f9f87723e7a02fc05f060e04340194fab88ee34527acc52f1b7d396e3a787210a420afc22146d58bfe1b5472d4e93836e021c07b8e929dd303947744f4b832605f277fc0370202060c06d82c782d20b1c0364ee7879e0d041b04ed7821a1ef275fc5050ad53aa6285856a8dbf02c436f830b064139861bb856882cb05947644e518ae2088a725c0db03a63aa40364e49892e30e2720c5eb0bc60ba271fcc4d0a5e3182702c1fd04c133d6279879d0f3e1e843a7874b0cd233d266cc41d0a5127ce7b2856a802b15ec2fa903909f615844f989f507a214cc0f780e500290c960d6832482ab055466c4dab81460f0202ec1c900b900fe06b803e8f8303543e04d95820a1eea09dc057027504de02b813699bb03b4771400980ae002266cc1a50a811da61b7803b00d9001e0ac800706da1a843b4801100063b9a65fc74f0a4132de1418fd898f3125c72d4c4f810a02241e04bfd828e0ba25e0c3d108ee421a580ceb91dfd2a4616b85ee9513021c05e80bf1e4a42da054c0e70151215e283852488af) (ReplayFast.packedGroup 6 0x193c54781810c660934589881b102e2c6458d88c5144a194c58886250f0e1d3c3498b090146391458b82f923051a4e312878f0e921e3433487870e9e27bc89890db0f4e16f47fb8271039a074473f8693041233dc37190970c6d45268a48846a30709342ad826504c6426c03a8fed0a9e360c6338d6d195a00d40698684a303071422e517f84c209948abc0eb054d408642a9020903320648ab4435903210d2580c819160123be40c88ee9cbb206472e4a9190322a4275cc8191d7139c640c8e709f2320647c84ebd90323af27ebc8191fad126640c8498996720646594f1790323c5a74ac8191d293abe40c8eae9fb720647ed50b9903242e27bfc8191efd3dd640c8f74998720646614a439032290a749c8191d2532de40c8cb693fb20644fe40c590320312011c81900452bbe40c8aee88e72064239474790321d1a7ecc8191fb13f2e40c8fca935720644d54f5b90323d6a776c8191dd93c7e40c8f1e819f20640674e45a01207f4722517d82ea37c252ac51114a945ee4b582e6a2f33a642b546458c8a15aa8bbc925062a27328bac92522e70c4c51251719032028c7d788471b563a4c0ce512f8bb644ba8b7c3770b193cce0518dab033a0ddc7994fb3814609927cec6691f6616e2722c8471b56458407c8eac97330dec7ce49c7938e2e626f1c3f31b8530968568c249bbb2b5c18689cc9a4b378c6ee84771a49025640c857f02f23e0c1c98e450ada3c7c2048095077d45b67b2856ea2d705d41834947928e112277ac5ed1a092ec61f28ef4973b0e4c88d856d0a16178225ecf830bd2446a17ecb9d097a2ec2019c819086a0bf401951699d3217ba7e6c1791f99459e15c812c9d33206474c516586ae2c2a42fc85f033d458e2268f5485330a6430f4ee581f23b927dac10502993db67b6814c86b30cf41ac4d559f6a16da6a9c3a908f134a66948d5509aa354a632cc4318ca135463151618146099a055c0ab00d91dbe2b8876ea2bf17e40f5515d8ae616da6acc5991ab113f61fb85e91f0504e627e8138a2b70c2418385eb0562072474e856a8f9f109c70443ed8aee0fb42db455f8abe16da293c52704610b2e11082ca8a4f14240f885268f671ecc3e74ca3a2b632ac0728ca2a2b7035c06c8d928d3f1a7c875c0751c52098a004d0eb001a0022280c4850a020c0c7074edb89aa3b6a8acc55d20b12b1e2fb8ac696031fcc5804325835a0c9417f86dd0d5605aa8abc5ef086b10d42198032a2ab0f342da83fea2a733b40668c1c90f321e4486443f8e4210fa702c56f07c615aa674c04f042d33961468e04924f249c5134c919922068c0d58ce8992332446724fdf8a2615aa607c9e7181d3d568228f551e813a7e03f8e9e9db70f1c0718fdf1db545460e0830121c93d6605b80cb08252fae5f58c049747125c24a8ba28abf0ea42af48bd92b63dba450cdd11eb235b2091c9151142048c45e4c75879a31d275cc3330e8e0c22548ceb91521453e040826b0d19307607c84129833306460e4e8fa10e3a3c773514d81463a2a8a5c4f31cd1442e1c98f5094db2844676494d87e616f2477ceb90066144c82948a3914623bc4a6811b14d944262f59140a20f2cec2c08b3c924f0c4c493427584f209d46ae4fa388b23d1c7d150efa1de2dda57bc10f2211113e20f84a5089d29ce539830b15ed2b1e2fc85f3158d44064ce860515a9300e09f8c029dff068c77f50f18392440284cc5fd213140de1c7903681bb020406e4ee9879a3ba2843c3cf210d41661d49106a08b0f2488545d78c2a175a812c24d21e134460dc8ea48c97192c6884fe181a64112649c03519253e7e30a8fe09ef30f6c7cf4bcb832a2f2a7b9c07d204905fe0df817e82770da409d4afb87c22bea062c42d01892ea615a8f72938b17f44e2499b8566266a5cfcb9f1752126c5d2424981d20922264c485099139760288e5c820706ac0814dbb84a241623edc7db1b7539c60958129093135fe14282328e8b0d5c7bc4415882a39c23a1d0c10e861d143a787891afe39a2818d03104cd325664a8624a2930a341f485bc8f37126c3cd413989e613fc09c46618cc21a4275ecebd0e8d451e2bd876e98470ac42f745ad845616b20fdc22903f530862bd8cf519fd307e1738c1b9a860c122d6c3e50b5930362798c0c846b08d41814c199832306c2c08c1e983315d42bd8c18983b3074611857318411e563ca814a84db06a41364f91818a0e647c849b38aea26cc825476f8ede16da8a2c57b1375450e27587968ff7140c3fd514185ce0ba41428c8aa27f34ac6788159189908d6142823484a70dec129855ea0cf07f484b5013897e10b47c146ef80820d64377808e8bab13c42ea90130ad540c613182149c8b3a642b7463d8c7a391481944b785120724325819b07ca0cdc0ba8171033e134433c84b705120724325819b066e05d433c90310cb21782818c2890392192c0cd833702ea19e43db83e509a2067c15880872062142c829856f20ce11cc1e140078792001a83fc1a503a9419e6e9839ca0630a240e4864b03360cdc0ba867907ca19648334eff82b63bfa532c459206128fe282911a850f14ec143468f8d1e242a488c0b920fd23ae51e8357147d22ee48888eb023a048c45d48eb91d6046c532513d87b60e727e1c3d11f8544ee0cd804d033144e6028804f0339079605980bd03c9))) (q (q (ReplayFast.packedGroup 6 0x29644f7840b16ba186c80f423982ba08e416745799a5a15e42fc861f0f0e1d3c3924d2d8af217e430f87870e9e402469684151ea628a482684808af33cbc2fc861f0f0e1d3c2bc4f2f9f7634b420a845f1e5d3f562ac8cfa9e5f187417b91c91e5e46b2392c8cf217a1c948194f2f827a12042ac8cfb00d23cbc63345799faa22a209bd13107e6436c2bc85770b7a074409b823d02b93eee30e82f7082a34b485d85f90c3e1e1c3a78fd5082a34b47dd50bb83c6439c87a4fbb83c618742fc861f0f0e1d3c17b8c47235a13d485d8fbb039e43d62ac8d3e997301e4714904f197134b620a85f90c3e1e1c3a7861d05ee42f46968fd5090215640348c6700f2413c07790f49fab233c67b88b68e4b1c9459c4fbb96c633dc5174d2d8bf2187c3c3874f217a260c7ea91ca882b34b47dd84149c5b38b44ad4fbb8cb242fc7dd8eab03fa17e430f87870d96187417b91ad20e2366c8eb8c8999122882838c1e3121a28bc45b8a25039e41c28ebc5f90c3e1e1c3658d9b022e47363fa917a9f771874237852b0c3a0bdc8d68fbb19b235e482785cd04622c1a44cc899062622da8a4c12b02523dd2818ccd90a5204ac0948c4f1ee934b630e912708292ac61108a32943b0ae45584415a06217e430f87870e9e311c804878f0e9219647a9890d116e28bc0e7841509b6124c18783e9143a34b44ad83ba9ea70c4c7a950318bf2187c3c3874f217a187417b9149239a1c9459c903123ae2c9a818c425119e260c0518f77162601dc0348c670b9a40c28ebc61d05ee473432c91d716c537e60348df8a3af1094467898308922c4c827806907de319c2e58c62a39b17e430f87870e9e42f480481fd1f66472e2fc8d2d89ea472c7778d2d144d472e4bc8d1b12ed42f654e9009040b42f48708205135d452632c917aa067472c5a44e6da292458248acab9157a39b42b9878d0cd240cc13045318aea281c620906d0a6216da476c7a707e644c486d81a90b7a3fdc13891cc8247048c48a88eca3ab0fd48ae51d391aa35dc5ae47258bf2187c3c387210d96233c21c8a31188e0ab409082c11caa46f40fe8b571f9e10b426089c102ea34147d987251ba62ee2262c5732261130e26284c2a3a3438c8e7c36b18cd47360e88e7e922324447ad4fd59faa405e0fe8fb29d2305447488ff5202d472e59c866b146146e68dc8b3ea39328ac189892a97672ecc5b14a1f943e42fa240c61d0901461e2f39186a2ab03948aa51018bee4402227c5fd089d30862fd8c209b77034c6dd41d781c6075a003c0db000d2bde16d8af6a20b3ee46894c7584e231d285cc085217104ee06c813a9f2310b47c840e181c2441279bc1a91e6d075e0d481d680bf42dc02f4a43a16e290a7f7cb3d11a63fbc5a651c79fea40824dec311137947166db8dbf06d237228e1c01d01423a2a7e5c32f065a3f2a1dbc3b712bd31be6378a32a383124c3d7493192622b8a8dfce551f2e3be454b4ae995d228da8decae323770c2c51849b7801626da498c30f126142662ba9098a37328dc3358b4ea36f28cc1898932a36b25243e78308988f311c4984beb83823a72496c92d17d5065e028819683e307c413051b394e233a28d8c30b15c905de0bb91b1091a17b457a51b182ee123a8d7c95b091934d64aa88f991f20c4447d4a1f8016320a4e5c4c1085a29f469a49b79396287c18689b69907320c81289aea327464c1305177801645da396cb81165a2e2446a8b4f0e5a2d728d6c95f062623f24aac31512a9272e1858311139543f608290fca357013c028819ea35303b413151a790163dd43f95049897e41228d2c1210bbd468e15887a88bbf188c3c387210d96177c16051a1819202dc15151178bc617ac2f49141020a053406481c5222d09fe13f822ea33f02e40668410a33b1414218519b8392133288bc509045e445a13fc27f04c146667f68262a32f2a6c51551958e4a256a8c9d04104c54646755852a9393102420180ce8d1f1a3c1878315139144ae8958c8a97d72fac5fc44c1885a13024acc95912c9463e05b80bb099926fe05b89bea31b2424189896ca317109c2f75189864e0ca406751878bda0b7422e5185898e133c0e1848ea2f718742364d5585623552674c26119d2098a8afc61d08dd37560a3812c96072a4c1858b029837306c1764d55a2f60c12061c2290185169618c866e8b4716942d180ce988f0c4c5184ba9820a0ba25c6cba904b9279678385ee938f10bc6594817892e1db44f246cf8632175228cc9c7171912068ba85191626458c55585f90d2637ac72f8dd50f0e1cc458c881b102e2c3c51286cf06320c7c18e8c4709022c5a623c3111cbe1e3433487870e9e15d46238cf71aaa457a240d16d060e0ddc32d81630902460e22f8b0c8a332c4c8b18aab1bd614646eac1750bf22c646ea86cf9cbe1e147068335186e3e842b88b151d522c5a28cc5f91cbe1e1c3988b0f1616289420d82ad0622396c3be89cd06ae14645848f330d9d458e3498b1c97432e7c24b84a517413cf6051819a8dab04f425286d49e67045c799459b8b3616740674e45883e3cf2349c6510d25181e3a6873f0c0d32ae2128cb28d271a4c8ba4ca99b7e32b46e68dc919f6458c6db4ca78176032c0ef44c38986033a42fc85f19520eac1d48ca6995336c41d78ca890bf32ac6e183ad1b651b8e42f819c8d27) (ReplayFast.packedGroup 6 0x1ed66c88d8f06d63162396cba1173e2e8c5d746a7806e00d464345a78b4e1a9a392c0db03b115766ff8d8b0aba37da36fc36d1bf91b763ed883f188a318a369c44d1b8119866338dc906da36fa31cc6390cc11a9e5da8bbe8cd70fbc5e9466197da304c2528bfa8c7328545fa8bfa8bbf360417445898b122eea2c5cd03189115e67ba8f0720a5029666c8c4f048e3a2c0278be91af2029405d80ed074a0eea2bbc21b0fda2f6227cc2b1206e3c1a27bcfb709323dfa228c693149d10fe5928357166d10568978e5a881f0fcc89890db0f4e16f47fb827103523a1a1f6ccd91af208445f4437988363ccc72a43739c523132191d01720110c7e32c8a1e863b3384516431786a6459216cca27059f0c2c56c42cd9b4228b2165d0011356424406742998c3a449a11cc41f161d089615f9008840f0c244a49134826f3ecc152411994560c444e9405780ae2aec02b88d30232015c435411980ae29fc09b805702322dc451a85f90c3e1e1c30e8ec30616089459e8fef1aee2d6c4e08206844b26142fc861f0f1e1d243c2872b0da61e343348c7116560894329845f03fe2e145a689c516b508965c08845108618745b3865b21b60fcc3d391310c6607340e885bd07b20a3c34886e10dd60c8c165858a8233015c08c8a34823f176c699411980ae211442189850bf2187c3c2872b0da61e1c39086cb0e9e0ab436282091d860c2c2ed84f709f2366c85a8117023e046459e865f08923e4c36e85ed084a2d6c6be8b4d059e0b34228820d04f206d4191413780ae187409b912716e104de02b85f90c3e28d44c287870d9617e41568eef04123b0c16085db022e048459e86590ca211247c98b67170a17b43ef8b5a80af015c460813700ae05864de8a12826f04dc02b815f9232284a09bc05712de057c31287851c1a1e343348abd1012201450981370ca62b046208575140e41b413781b50b6e0a4c1e586de826f015c509815f026e2adc312878f0e921e3433487870c3a0bdc0b08aaf024210fc2ef81fd122a441483a4161956a284c55e896f06162aa46388aad07e6436c3d3915d0396124c55c850318762aac03b840b00d231920afc0570c3a04dc8938ab6826f25bc50984f50412103a02bc057026e226202bc13700ae42fa0aec1cf13ad015e11281370af210542fc861f0f1e1a9c3c286d30f1a1d5c30e805702ba17e430f878f0d4e1e1c365861d05ee46b4098815f062628a4512811d00d20584613818d1c52321a0afc92906f224320aec2f7235a32948db8503187601dc11c8313144a01a422f91c9027a05740af8c330306215461e4239921a2494156806908be24ac09e9005186621540a78151187a3154087894905fe247202bc1e30bf2187c3c286d30f1a19a43ab87010c3a0bdc8d68ca5236e140c61d807720e20ab418980570fa245ec497892508960fb40348d0107ea310c2de837506e6073477e833d2111089620a8cdf026f04dc11288b1062222da112c137044a17e430f878d0cd208e432988d90aea16dc1f488c50532211c4634239826e1ee43da88a9044a06042fc861f0f1e1d243c68669119a08e42de85b7051e0a4c2bb84db1c8606a473e423987ea2312112c137082a235209bc225026e105411c8cf305b20c7c09b82250472257c16cc5f9062227443358d771906274c4e089d484730894329823905b209340c085f90c3e1e14706878d0cd21ff44af87f9147631042ba8a0720da0c6c18e85b70526445418b42d98472105451b4239882a15e411281370bf2187c3c686690f0e1b2c11c82d906f318740908d9b03fa37a216cc65316162d0c2ba8a07203a0a3458f84ed014618e48b042398bf22cfc8dc91d313822ba2112c13722bd081e52c865a826f10542bc8137040e06042fc861f0f0a38343c68669044a08e416c831f935e29dc3298a3a85b31fe43fe824d0ca6289451d83ed1882281c18e831f06360a4c33042398bf2187c3c686690f0a38342bc8137082a081c11284d303021e3c35386d30d760ab4188805704721fbc22f89d3027a401480c83ed00d205740af82bf034e090c14980e11e0108e618584150af204dc10385f90c3e1e34334865304722bb42ba8ad70b6e0fc41f4884715b108e62bc81370ca6105410385f90c3e1e3433487851c1a08943c786a70da61e1c3658c711512117c11c8d9b022e091c66c820f042228744054239855a17e415f8239027a2d4c590857505322c32112c7d90fba257c18885310ca6262a103ca370622277c3298ae918e2117c39681ff89be1db209bc7250c3a10542bc82f70bf2187c3c687570c3a212c6528669026e28bc5198503144a340436b85710aea124c23681ff147504de50f90930bf2187c3c687570c3a212c652878f0e921a9c33487870e061b2c185813715c246c42818ad71a021b5c2b88575092611b44d681ff884a184416c8224826f27bc09b8d9b022e336209bcc71040e07fc15f81371a1a2ca209bc65b18e211b452c840b0c3604dc5888b5507e2407a09bcf6907e604dc1bc8dc2909717e430f878f0e921e34334898112be1f743ec8a1f06220c2c476897118e225e2392c415146e2ba42bc8415130e17e430f87870d960c444ef884b0c3a1e3c35387850da60bdc638865b0e4a27be0fe820f0422366c0118117048d1c961568725238e2d3c09e8cef057e08e2392cb2d16d2)) (q (ReplayFast.packedGroup 6 0x17cc7e24959856213da102c51704091ece3dc856f07c63f6a2bbce291d2e03cc1e143b39f2203141d9440986aa0d4c58f44058aea15da1fbc15f07ee311420285d1206910160af884707ef057c02b8c4518c6101430e84090ca2320c1fb83e918d6174417b807918ce365c30e82f70a2e08546ab87b3047a2574671895898d731142e58c63988a196430e8057188a145c6318c6580c21552631c517042a1874178815f00ae31143288c8315120fdc6ab87b318c6315684a8c551485318e6e484571852466c79a8dcd0ba613547ed8d3e98ab0e441dd4c4582be3114051903d18a931661c8880a98ab057c30e8517188a424c7d986bd182a11bc23684250cb63ddc3088e2f101524e649c83f6988b145c10a82a10c3a0bc42ac8d971aae0edc12b8209135d0fde3d885e907ed24e60ba8938806729f40194c43871a0f7c1dd409f8256027a620ca8b22d1239662088e519cd31060d581af19f12ec660a8e5c8f630e4c68243f787260fdc3d8817502ee2ec260ac03118d52fee2cf89f28dd71e3c3a4878d0cd21e1c3818f69081d057e02b86eb02be42fc3f2909b1056419c8db482b84ca028404d88db010a1d1c52189491f96167c1c6856c82bf1bac02b882b0fca2fec0af4bed84c2099446d808501421d1c521845717d92fee69885f90c421e3433490bf19be236c5c083350b720c64146830317f60c1a5c0c5710af63aa48db482b8ca242fc32c8b810dd620ac3f28c3100ae2ed418c8d310a8a125c6704bb591b627cc18183070b8e2fea415c82b0c421e1470687e51a6228bc02b8a2d176a284a5c0c65900ae1bac4a087e494770e4c50d842d1de63e0c0e18a3b077e026c78b856c947717142b644fd892613f24a0ca1b012924fe2b88ea8927741f45c0903a812b0e4c2b7916d0bd20252493ce55152e060c7cb46eb8a2e249a2cecea90b3a271231bc6eb0c6d249e493893b0626015c49f8c0303fa28ec84b909b146524fe60181fd1cbe1e1c3a78c150a4124ee49f8c0303fa015c49d9097213624ca49fc5f3180607f449f8e5f1c2e1e1c27a874f0a420d4c4a0493f980607f484b8e5f0f0e1d3c2908353127e01842404c039576311c6018926987b12945cd4c038fca42fc6018c2514422f7461e8def1a6130f643585f3218630561a9917488870d5c2214c138a163dfa601cc03124d30362bd8c0c9807015c85f87e504c22f741468a2106ae09ec8db909b1d520184698857113ea337a600c4f31bbd031601580c483f7143c0fd4bff8896440246dc51111b52e760718e1c897b18448244033a03600ca04ac095173a12f23cdc5fd0f352fee0438ebc8d07068c3414bf5a2fa44925f6c0eb21712426189890897bb427c4ef8019003a3e4c5e785eb1e1d2f3e2b78e05073910563a78414979b082465f4bc595ea133a5dfc56b1292166c3ef4bb598f241f418c857113e5157e2ba855e975b0d446fc4371a2960dc21c3c57b20390dc686083ef06a6346c24b849b07620e1c1b8441586ae10524abc31112ad254e4a9831315252e8e1cc895a90a71b744294ba18656355255dcd0d15752e7e1588c8295772e7c3288aba972b051c8a04abb8c3a2e547be8aba95732ae413f4b9f8c3a37a25cac61d0cb237a2537d01d14de2e062b88e6095771f945c08def15752e0655d8afd0c4a1e14706886b1a621f948d191b696cf17a48a4844895ff17a488441fb856607ea425d0851095089e11387de95db14146ac4aeb98023b145f04ae192b6431a55ec0f104cd2aee57e80569573089c8bf4ab58b6226ac2e94aad9eea206253ad0a90b3d1e4605b87908c0f181c8044a65965e2e0c1bd8b5e8b3f16842cf80ce9397184425f89ca949f15cc1bd8d06943b15cc1bd83f31a0d24e61c9857f091a17a432183f6814b3e4c052430f92720c3c5754a1588e60efa505d057078124366df8db723a2471217ec90d05f9245648a880a92870fd41f8894293df0d5c53a49e18ad615b4288839c93bf427c3f7c04d04c91fb63f687ee807300e487c4915886a24524e3d007138d14ce27985328aef16dc1f48576938f3a648c549c58606252419c430d861a278246fc51311bd26f642a8a6509610c6e556831b15b125e675683c092e3406c21a848a8ebb310c3ae8d36861b0c34575496f82ea10cc1cd848e88af03347154047808e115a497cfa90a3924a62f285e30699247605c80bb0b5d237e74c80bf11bd24561cd834c921b243448a8bdc9233282c5a1491586a20d545e7490d86a60d545e24805979a201247ad0811e2e1ee23aec36b1a711826304875c91db093c1a648e79d8e2ffa472c1b31a41238e2f385ed03924602470c5fb228d237e28887b91c6216ba46dc3910add13061f0856c872b06541e040c589820e54062415998ce34fc0ac8cfa827f04fc60a8c03092a2fda429c089010a217c42948d98aaa1982469c3911e251b7e6fa86df1909231e1a185891ba1230630a84990a8d227e46e88e3092e237a127c24f005e0e8a44cc221113d212e57f89c71015210e28590de907f140c88b4805977a2e541f98bac8fdf238446d83f311bd1fb63f788f507e22392143c2871d7d0e561ca80ce8b4f1fb462645898b4e16223f7c3ef07ea239a3f6cd6506da35a23efd1110ad5092e636824b18ed1f6e3dc8e1b2222144471847b98ad615b40448e9884ab352c64b82551ab9) (ReplayFast.packedGroup 6 0x33040a18d668f7b0244232cd6908b735941b48d6286cb345487f8cf084b700fc7558d4a8123034407680f3192e313401a83650122074e817806c812303cc8178090828706040c28d15020e050a0a0c5170d2502460488d6f01ee34ac0768c9701f2357c0e9825b0282330212dc6730cfe096c3e041d38352069c0d28d6b1ac233c422c90f08283359433b86b50ce21a6c1b280911ade03cc626805501ee34ac0768c9701f2357c06880b708b60f3c57f8d6708ca112c22c8cf10206050468a80fd0f7a06040e9446589ba132479c8d1488b719c4378807d01c235846c7844b21e235ac1ea8fb519e10d960488d6f01e631340768c97006a01f407b8d2b01f2357c05b913f02b633047da81050896116422a845b1aca2bfc6b581a908ca0d9433886f11b1f3c646b1446581e640ba1b2c05501e603e406880b300de368c58385c11cba2c6419d828f0cc902460798c4d01da325c01a80f71a5603441b28d6b205e024403683d7a27e056c22c90fd198102466b283d706ca35ac07c8d5f04e203cc626805501da325c03e80f71a56034433880910d12068c68a436581f2357c2b880f3189a01540768c9701ee34ac05b83d90352119437a8675205e31346958fe1227e056c6608fb508960d946b240918ce619fc3388d6301f2357c13880f3189a01540768c97006a01f407b8d2b01a2363c34481a519e202441d68d671dae06046dd8d5c812302446c8c2511ab9363e1eb8d649afb11646784d779a56313489f815b1dba3302173c4f501460f0c1f482e6955b0d0c6e8496382ea35da480c9390015234680b851c9157083c1088aac823724044b1811b11550c7e18f88d4888f111c4684d79871a3bc47c242eb9e0e0baa53ac5af14ea16aa140cd79206a211c8a98d79206a3ecc44c8d7d1e7a021c67c82111f5e041c4238ee505023dd44968eaf0a8e215c32b8556850335e42f38d7d1f5e3cf4083808701463ecc81a892d19f2211c8578ced0502383a6c0c54d224d35f62768d7911d235044234d798caa449a2cec0b50b3935de8ad87ae9ab319e457d856c9a8f1af42e385d1212a45e267ec3030bd61f7a5b4c5ff092e106256ac0db1d111b4e6e786d319f9297672983f721dd293678d859a93ff180c2fd8ad489b3126c4ff433f867e0eb47e184d9011d281600d906093b3020479444b79b9631a41b68dc080bb017425b499b9e3e021425b48d388e2131a1b2cf1906ca36e42978d628b3b141461d80950ad615bc4698a430e8e281418489490b3a3824609497183c632f24accdef0c910bce60a8bce83cb424c0f242d185a20bca49bc6dd1635170e75f85c304c524ce18d8a5c925b0844107880a8d4f1a9c03648539a8e3d722ebc6251499165e07490408b2b016c04183cf0d19164e0cf819b020e04ca29dc20521c228c410189d8888f24cc0e78b64876701e403b80b70032052a18fc937039e2da207dc06100ae185c07d42dd8b9a33a207dc0fb0c3a196484640fb863e018402b861d05f203ec015885281f7111c030805701f6187416e812b0252266c40585d712590b76095806100ae187422382f90252413c1658d5881f7018402b812b0252111c165831f0c3a03ea165d0c912b103ee17c85930b2a165c094812b0a2e214c018850d182a0ecc05b8f5f059614ec7da8ed10ffe413c1d0905712e20b742e38f4303263e7c2e580fa8a770b8c29d82051aad0ece2ca859702561964236850d005600c41d983a10ffd214e223812b1aee02cc8498ff11c4613ac4294d77825639c47bf45c59ffa2ec218fc31f0bd2171473884488b8b402c849431f863e172c2e2853c863f0184423831e9ab3172c5f9c6dd1bd524b632c846c91cf239c4968bf29aab1954893821489a32bd42684d33861234be2f5856e8f630e4c3d885e90add146e27a8e130e661c3428d4649812a141475f8c3b11b6290c3a38289061225244e28e090c9130762e88c1c9a5b1e1c3c287311c1a24ea113c2271cb134860988cbc878f0f1c1d487769a0b0c047de43d58d361bc422683d521d201aa681c03b00da1da406d8d2e91cf24b44734d019a0222c267cc0c919f1340614888d499f302dc1534c7180f201dc05c90629133033476f48979132225a0cec19f18e20672677ca9901923882673d05707390a06140830299c323a46a04cdf81723c9a668cccb184e0dac6644c8799a2331225dce2902663a8c25d4ba9929604b47838ba8990b067c0ce81b7200531fe1ef85ae971b17945c64aff9aca0f546b548a38246228c2bd88ba92a3178c57f442f885e1ffc22e83e109990b2611782c90172464a4a1cd810605092e1258c7e927b24f44a18950972b18647838b95101531e61088de88497092c1b6836f1bad2e4e2ba8b9283f7083c0fd4c778bd230ec5454c71836e2a625fec61917f91bfe37f877298db109c86a8f4c98d7126c26b8fa519fd318e2bd8e468e83125c3a049798aaa388c85047db94221f6a173d11f1a0d097612e8e791fce0b9c064814c915f25e420548a58c1a44ac171420b8416229410488ae8eeb1dd47ee4bfd856a2ff21c8d05707450d36285839106992e362f485ed171929461aa8a5098ab3ddc0114bf5884e2fd23cdc3f50f3530460279118977b2f5c1ab8be2900b0fd47df466b900a30443358bbc914f4624862420b8416229a622cc5500152e863098ba092bb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38469584d507961ef4068818900b9038605b80b901763d6c64b800d1ad635940a98b9c8093003400085ed091600e40c080911ad200346b583cb000202dc089915102f6358415881b51aba012464b80e701d603a46268d5f1a56037426a86b51aee1c92024c001007206048a88d611aba00346b581b5012235a41e580d10092357c07a80f11a56313402a910304d63592024c0010072060408980b702f635748a88d6104ea00346b581b504a2038462680ef1a5606240248cc081c302446b4800d1ad60f2c0688055006a363c3bf4039801a127406880911ad21ef40068d6b079600e464b805d9ac60ebc1c087c6807302446b4800d1ad60f2c00087bd016e039c07580e9189a357c6958055007201746b081d70b6a1aba02ec10f05b6052a01cc0911ad200346b580e91a5613540738c4d0f7a0344678913f20fe1acc33a8d031ac5003600087bd0072038469581431ac6181c62681090076392c02e800d192d01766b187bd012203843038109189a340c33886e50bc234ac0008d69016e061402e8d151ace044c0be84710841181e2f080e11a56000405b80e7192e181c0c281891a2a330487280498092459a303c5e10f7a24922f0cd630f7a02446b485e101ce325c1d78e6f161117860c08d63000200e40708d2b02861ef46268109043300ec7254143834e06946b08af719e101760c4805c82773bfc68a410981c200e400085eb0bce02dc7b6913e81c3358c05980bb01723f646af80b71eb6325c0778c4d0002179c2f687bd012235a406883af01c2345409d87bf1fe6061c12682591982352c08480511cba086419d8517210504ee0708d15016e02e405d8f5b192e02446b483af00fa03bc626805501663f646af8039000217ac2f387bd1eda33c40d58c751ade43dc6b0826f1b2202446b480010bce02dc2f58f6d19e204ec6b240e1816e02e405d8f5b192e02446b483af01663f646af80ef189a00e46c8875f0cfa1b942708791099211c40a14039812235a42258d6301c200e4626825b8ed219c40c6c6f1208a35920a1c4211acd038607080399aca358c0738c97008202446b483af0896411437987050cfe00e2070c4590896358c0488d69189a359482286f30cfe02ec05b80b9227e3d6c64b83af0f1501760a18cc08073039c64b80ef1a561e6466080d1016e023c3038181030a11c4001d1351a2900060008d650bc2325c01c8d63012235a41d780f11abe1ef40018d6f1dd21c5c33f825a8007016c0488d6907920ebc02e8d610f7a03440018679221e134c22583fb1c3e411202ec0ef1a5603c46af807d01c219f412d4003808202446b483af067a0f2402d87bd08e2017468a84851ace1084747870708961bb4001814182820d6a02ec041012235a41d780ef1a5603c46af87bd01a206143bd86830dde09bc07e810108723584660805d009204ba001c0ef1a5602446b483c90f7a034405b89bf0cda134c23883fb0e2e1aac382867f0c0e421c3cc80031ace3304242814321fa345464881688073178464b80911ad2359400080bb017202cc626818d1a563f643e080391ac607f405980bb017234ac7ec8d5f012235a401a87bd067a1e2c34086870dea1bb438e90451d820d6c77486010a663ea47d6478b89c200d4068878b011d00fe22590448073357c6a580391d9a00fa3e0c5e10eca325a0c6cc97189a02446b481cb07ae06346b1460781a202dc3cc808f210e1f020c6c18d0f7d1786000800d81ce03a41eb800d1ac516d640d80e0801b03a469580eb1abe039c62680911ad235941e4805b0f7a034401d8f4f00da14b4338867b0cea1c7400685b30b6a35bc2f08d61034e0ffe8818d5c801b02446b486f1208a112c0748d2b01d6357c1e4805b0f7a03447f283ff1ace134c2648d15034600321ebcd2b07ae3132000c001093b35940a9c0b7017202ec0488d691ad613546958f5b192e363c05b80b9017602446b484d51a563d6c64b80f51abe364405b80b9017602446b484d51a563d6c64b80ef189a00d402a80f51abe0f2c3de80d10ebe1a0434386f50cea1c7464983fd051e1dfc24e8152800335ac6b28001192e181c6958b9d81de313407a8d5f012235a41e587bd01a21d941fd87170cfe1f8e6c8875e8ecb02446c78d688c0f01f402d80911ad20f2c3de80d10c0e3cdc6dd46078c0e31340788dce8c0f02446b483cb0f7a034413587191b4509ae03181cb0f7a02446b480b70dea19d47f0913f02b633047da844b02a741146b140019aca016c6b587bd012235a407580e91abe34ac0008d670106054c6b782710b6a2e720a9cd67068203a469580eb1abe039c626805b012235a46b587bd0ae2358c1e5803b078e0ea43f187190e2e3b6c11e86ed0e0a09ac1ad860720b100e66268b070072352a006d14f1ab900060748d2b035203ac6af805b012235a41e580d1000235748a781530dea00320a9c33d1ac500363de80911ad203ac6af91551ade0f2c06883fb074e159c1ff85b301d234ac0d480e7189a02ec05b83610eca112c226852d19e224746ae863301ba1b9c257847101320e742f7802f0c26054a000c0e91a56039c626805b012235a41e587bd01a21c6438a86f51ba23cdc0008e9f001a44fc68a8361089625aa6e8c0eb1b9f357c6e6c26b1ab9000602a87190e2a19d479b800100d936ee38a8da387f6363e1d78d628f83) (ReplayFast.packedGroup 6 0x34c798405d8352000c38d86b50e4900ee00083a7075e2e9c64b4035806a000c0008d631c723134234844b0076096c6b4403b80ba00d401d8d2b08d2112c6b180011c7231346b2808d0ce21bc478c8f0515fd0236001808c80bb000471c902e807700ec01a81308077000471c8c4d1ac6000c0c0803b1ad201743df8c9680bb03440c08001009a064c68a81a31c46000c10c8c4c8077017400090e3189a036c06c8d15011e00ec33886e50caa38942058f791ad6359c6b283a7178100ee6b190e3189a00ec00181d2811f358c8718c4d00760604001808e81b3358c8718c4d007606040018193011f325c06c808f0d02037633a902f1fc1036600083a7075a27c466f8e951acd01762378035806a35a406280351ad2358c06884390006000471c8c4d007601743b440d180020dbc71c8c4c818b358c00183af192e38a4626836f118900d60018001006a03142058eb31ad63dbc871902f0ca2227a062c03500020f6c206408d9fc23cfc64b4035874e00d4695843921c631346b1902f01b600ec001806d00bb19cc36d83591ac900d601a8d410083172c6b6403587b60e5471a4003800634ac0208d6909d6078c0018d2b008235a42758ce10302017464b800d189a00d4069805500fa01046b480031a5635b477b85cf1ade357c13880c5011a19f47528f05034243b46b540c5849a09646aa8d4a81233a8c695405d800634ac02e8195198238a4626815719e201046888d6880bb01046b480031a5600047718e29189a01046b480031a5606e467881571e7e3302020c00100ba000c695809103be01047148d65000634ac0dc8cf1037a35ac226805d07d231342d381571982460c0984091800634ac0f1805d8082000c6958001032a330402e8c4d02ae33c40dc81e7000613b4695405d9c5201066b1800100820dbc03c8c4c8083325c1d783e9000634ac006804100ba43ec048405d800634ac02e8c4d075e0364062824d1e821a1c38e877707fa134c2d98cee818b000c69590fb1ac201746268055075e036403e8001018a06043e3867d0d0e1b9438e83fd0b660a8c8d0826905061a2488a8d5d1ade06c40d68d6b22b233c468a8d67021a140442a40c580060a7c69540919ac2021c04490b71a2a35741de82ff102501060068c4d192e357c04886ed001a31346af8c97008202461d786810fc501066af8c4d00aa0ebc020807d0dea19d46498b07047a02446608051018a359466080031a560cf41e4836306b241141ad86010872112c279812f1b2a3e9c0c78cf10eb234540d58c750a650316660805501fa04140838cf11a2a06ac63a8d65067a0f241b1904506b6180409c892f0a6502460018d2b02ae33c46b2833d208a0d6c22585170d7a1eea037c7bb19e101761e683cb1ade32dc6b540498002388a001c0030073003462640119c52325a006c00100f1000e03181cb07ae35ac0ad8cc1227e041406d8d6500923454001800d026210e42588d63205e00ec19e812d1296013464b8185067e1bbc1d78d67074e44f46b4400d838a06046b581a9020a036c031902f0022053c1618d151ad606040e28d610352036c02a800d161900460318d611a2a2bfc02a844b0021000e024806303960f5c57f8d650006056c660913f020a036c0008d77029a186422584551c1600e464b8085009a32cc7ba89fb08c2358c817803b1e321bec33d806f176225e201ccd1515fe35946b581a901b6061401a8105029a112c03f8055000240b46b18f19067e1bcc37a80391acd012603181cb07ae2bfc0018d6b0352056c660913f020a036c02a8001010e06fc42a896b0f2a112c02e8c9700fa01240c081cf1a8605ec23891891aba342425682770dce35bc38d8efb07c635a42d38d6707560fea02ec087026a064c7a5918914c62e9a024c96b0896359401a80491ace40b46b18ee7075a37ca024c07d12d6112c0df8055000240b46b18f190de61bd401cc67f0d1a1f1c1348e951ad1000e03181cb07ae35ac0d4815b198244fc08280db00aa00042f685e70bd6000c64b807d00920b0c16d82b11ac640b46b28aff00ba00e468a808702fe3d1c0df896b1e92031474a844b1cba35a412a8f54807335ac0d480db030a00e202ec0c904d23db4346844b0dea3c6201ccd611ad6015401c800d9aba09d400640498006325c03181cb07ae35ac0d4815b198244fc06d8d771dc221547fa80c91a2a112c6b28aff030a40bc01ccd631ac200d403e805500023c6437986f50cfe1a34046826f04fa09346af8d6f0b8e0a8a001c06303960f5c6b581a902b6330489f80db00aa013400181c5037e345401c8ff50092459c8178dea80932bfc2258d61030200466b28d5d0fa6440c00886f5205e0d8201cc1bf1a2a01fc0e28d61009a02146b581a9020a0b0c783812d067606046ae8275001a359457f902f0cc9003617f807f09460bfc03f816b064a1ab42554003809a02142f585e707ae44fc6bb8f6d05b60bac2258d610676359457f902f06c21bd41ff4001816602dc00085e701c234ac0018c9701ce313401c8181001a056c6bb8cc1009a2ea2006c003192e039c62680eb1abe00346b580e11a5602446b480d11aba06a426a83cb01ba1ad40ec4003801a35ac0708d2b012235a426a83cb0f7a03443b283fb0e361ad40eb805d198203846958049016e06040c2800280bb02446b4800d1ad6)) (q (ReplayFast.packedGroup 6 0x33046268037002233c407f80091ace35941a083cf001e34ac0018d63205e038401c8d6b089606f4270803b1ad213945668471210e1c1c37681408077003c69581bd0012359c1e780030ed2037c338867b1e9e1b9438e905908423f942b9847114c235ba01cc0451e321bdc37d86a10cf602ac2a04011818a35a41d3800f1a5613ac020840a801f358c0088053192e003c6b484d50012359c001803b06e500466b180091ace00d46608011192e0eb43cc867f00aa3592008cd65002238a48174011802200d46608d63008a003c0d480091ace000c02485950cea01b401c400d89d200342094055802200246b3800f07a206a4041805b00921a2a008c03900c640bc6b1800f1aca000c01a8cc1008a02b4036867104d200246b383d100023d3c1ea852d19e237346af805500220f7c2e48c7f14ea1a4a008cd6f0afa35b40088b1880ab00246b381bf1f560362008c5cf0b82023a007c00f00aa014c00885a680ab35ac1ee84dd00020104209400f801e35aa029c0351982062401f400f801e012606a80db06e6325a007c05507ba00246b38d65079e0d040078d6300ba012435880351982016c041800300020234345826900a6021406781c31d4e3452029c00100aa0f74004805d00a501560048d671aca0f3c1a0800f1ac60174024871700aa0d8c02d80831ad2038c1d48fe500e21a2c046c1a3034a0d92038c5b30a5a00d466080450012359c134857d1ade0f942d585af0ab61a4c28b80a880bb358c0048d671aca0f3c01a8cc10006134c26e8d6901c60ea401d83fb189a1c5c33f87990021015600780091ace35941a083cf0de61bd438c804909a613746b480e307520fea024c6db0e0a00d466080450012359c00080551ad20f7420683a700920e0a02ac6db0e0a0ea4210804986b611c428b8693098d003e6b280091ace00d4660844b08b23b9c0698cf0801b195423340098012325c0068d2b006a33040c4803f1ac601140018091074e253c626902f011900266b2800d1a56003c1dc8d6901c600d46608d63008a000c02d83c90012345403f81010346060c024868901621a543568780809301540248089000209a406781c904ea3582004c0550092003c1dc8d691ac60da41e4800d1a56038c04480030002070c067826909be1324225845919e206940044055801e0ee46b48d6306d20f240068d2b01c60e9c01a8cc1000635ac02a81a909aa07541fd81830e32345437a80712089012600783b91ad2358c1b483c9001a34ac07183a7006a330400183e1071635ac02a81a909aa07541fd818103061c5468a83d51a8633c2007c00d1a56358c01a8cc1000600040488d6901c6012406583c507c20f8c6b28d6b00aa35bc1b481a909aa07540c0818309c6029c68a8c4d00321da47a7805d02fa19c4007847103d215ec2574049812235a40068d2b1ac600d466080d10092112c22c8d6519e20f241b48f1901a738cc0aa40499aca034426f8049189a138c068800d006a13240cc4049812235a41e48d63067a016c22d80d10926003469580e3006a3304022837700061da47a786710de21aa482286010092134c2648d1500fe04040d181830d2e05a477c865d1c02107c15784ff1c99012600180911ad2358c3b486770d6a0f2402d80d1001a34ac0718089006a33040008049019e09a40698d1509be1322069c07f0346060c56a40d1801a34ac0488d6901c600d466080031ad606a426a818b00ab000c6b186b30cea1da401c400d801a325c02a83db0772450a02acd6900aa3592057c471074901560018d63015e31343b4867501be0154068800101a633c406e81b902a2345403f80d7035e06b46b58d6107c23f5c19887c281af0f2404480010d1a09a406783e31ade27646ae40d38792034403780031ac602bc62687690ce21a6c33a80df00aa00040358d6b09c213247eb8d1504d201fc0d5868c80df00d466080fd01fe01ba068cd63000603443388769015e3132068c44b031a358a057c011001b0034068808b189a034c626844b1ac600d466080031aca40bc35386710de21a6c78c80af15fe15046be40d1806a330406b8d15030e00fc4a7902f006a330406b8d15030e00fc4a78c4d1ac60114001808d074e034206bc07d006a330400180dd19e203fc4b38d6b036603a474982691aca2bfc22689a701a6035c62682951abd03a606e8cf112ce35ac01a8cc101fe358c0018d691aca0da41e480e180d6113435286fb1e31037608687ba81b300d466081b9037e04ec695403f9ad200d4660803d000600046b187bf0f8e313434086f50d3200fc74b8125057e352a01fc035198203fc0808cf11a2a25ac01f8d6481a300d46608d15030e31340018d630f7e35a41ed914281230f6c000812680e3112c226896b19e1012601a8cc10006071c0de81c319e234ac68a818320fd00ee3b48ed5078d00d60008e39189a35940488d690792358c024803509a6000c01d87691daa1dda024c03509a6000c0c08071192e01340ca81931a5634540d18d63012235a407181d50d6619d43b48049189901c60388d62812313a401a408f9ade09c46af407180e2034c06a8091189901c601a800100e233c471c818109a6000c62687bf1ad213ac695907f01ba1aca038c0350302134c0018001020a3b446b58071189a1efc6b484eb1a5606a40ea86b30cea40b47f0408d9fc2) (ReplayFast.packedGroup 6 0x6f604987e4832b118406b845f056a0acc2f581b70c3210940e584491972171417c819505ba06f4486827f214225da0e5c42503960acc0e9d0d3042d072e21289df0891035e06b82b5056617ac2128c4f03ae1fd4405812d0ffe3cf41c781d2837b379429e41958816156433086930396065206bc0d7037a075e21280a103ab1124028826483971adc86b85ad230d06f606b82b108c210940e58448832b153c4634149856a461c46040d788be035c0f28f0681af0acc01581c10bd6078c06b8247032a07540a481bd03760b8c09c919883ab2a6413140d783c610941328fb31796035c0ea41c188c20be20dbc1b70bd60ac415982b50fea075c0ef81e10112202c22f839708c20704751879705f22fca0e0c1d7036e0acc15a81e10fea0224405812d08c210941cd81d308be17ac0cd80970ad607b40e08493140607a20f6c61905c2266c22e41c1836e17ac21281e103ae0acc15a808910160e6c0e987f5025a066c2b5809708c2117c0e0814903d3167c47a865a838306dc2f5842503c2075c15982b50112202c1cd81d30fea04b40cd856b0ae2077c22f8397012e103471484610562186422e864319ae0b4c36e81c11635078669781b683bf15bc0ecc08918b1075e3fa81b7056204ac3f241cb80a204ac0e541d5901e280c5dc41d3856a0ac48968a031c1d073e7148abd1c45072e601830e838f1b740e1c73b118907061118eca837f404c51d865a836f11840db845f211d06de82981b708be144428981b900a21fba0dcc80b212604b20dbc84308c203620d9c03b1cba09920d8c02d19d103660a382b5005a186406c8f8e800f37246338cfb1a7e001c6df41af8a0e1ffa0d5c2810fc9069674291a8834726745ff8bf6834307cc7858e3c83231afc130418f81723b4a0c6c2090e51062e632855883133f2c181415d91620574485418791fe0fbc4814185862228ba02ec17500b9060e8048a3482fb279c603417b82e2236c74c8a4317d615aa06bc0d70322329a082c105186d040e081859c823b0e4c8c28f828237046c08e812111f505de1fa8c6a82d717dc30f878f0e921e147068f8d1fd6280424d826d0b0a160c4d884d682d3107c252907719fe1e743a787311aa641ea0abc31312bd03ae85480ea81af06dc06b40ad815a4652021c7b1008505562fb86c28227044c4004153884a0d320a1c3e11745030e28780c28283313c1f6413b8382341209cc615109504d628588de825f0adc67441279b8a28ba012c0251591049627d8562822319a438887531cd20d4c2788a6e821f462460441098e421cc41bc410589e615ec3ce879f0f421d3c3a5866920f61c241b485b682070a044ac41018c9e2ab207fc0692322314a07ec29b04c501360268a9481eb08ec00040f18c2243ca077c2bb14a903ae0228afc81d30a444c540e189d6338206fcd011151037617c883e81b715ec4fa40d985f2177a06bc191122103566a48d4506d63122069c57509b103462cf9178818b28643f840ad801a38b2055c57b18021cf42db40a98c6234e2053c73d1949024e2a68004805300a400b90d88123462402b408f8bca17b4215825c811b014483240738562306a037c61900dd003632c800d120242fa038c9c3133e28241018a92801f082c007406f85f20b92036c057187d003603781770ca2196450d807102f201cc4d58261001a24b442b85cb1ce5003632c865100de286c0368177001a01cc4d58261014602840388483230a114c10b407394ae0032038c7ab091d01be1c5800d090a022403788b5135501be037838f001a121404482611c7a24b4674406f801a121415c8308801b406c04a895b07761224036809b085a3dbc201800c80db2a14131406b82ea15d45ec837700bb3bd4184405b8aea0b9a02acff514be1122029c59b1d5101262928c4f16cd0116282856f041e0844855839b1015010e02b82b11c29010620d8d2c807f101c737403d850233ca01dc04d020e064c096403984420002001c003134500de04e8262806b31a411d8d98802738fc63440118a7608542ac82f91aad003e45988b9040622b2004c5f513fd000e2bd857513410006000800f1a563444008400188ca00040078d2b030200fc64b8d690022000c06f8036800700246b380131aca3b9c37d867b0002003c6958181007e325c00880351982000c733803780e63132000c00f1a5600440dc800103bd004e009844b001e34ac00881b90012359c00180010f76037400c81110996078468a8d6b092213ac39c84770b4e2372009c44b001e34ac00881b90012359c01a8cc1000606040098c4d006e01bc06e8d15007213842758d6b1ad2169c0d7847701be0b1a01cc00f1a5600040f340138896003c6958eeb002335940078d2b000233c401c8011089a35ac26581811c52325c4a7803e802300e40088035198233c407f80091ace35941a083cf00b6003c695808300261a74382867f210e0e14238803b1ad611dc68a80410302064464b803d0126197c1228d5c8083003c69581b702fa006439c403b99e2004c34e8e83007200d466080ff0006000474b8d4b008600ec0c08f3a8077003c69581bd0002416a009c0091ace3594678801106820f3c01c8035198203fc02d8083000600040358103213a35ac68a8d611d2e352c021803b070a1c1c00981ed1ab900ee00080871e3e00248154039806a))) (q (q (ReplayFast.packedGroup 6 0x5a40bf860b185e117467380cb06f905a60ca807b17d211a2029c0a3032a064c04b809d00f605b40b88053101621045f48cd3107a208c427808300fa13cc3aa835710e621bc0b488708293193c32a807b03be05240b7c097013a028c4b1816d02e209840298195026a1f6a0a4c1df029200bc1cd8e0f0caa33e4130414983be193c1b38655013a028c1308149006622641ce4149812e028c0a48fdf02de0e645268e1a83bf193c1b386550326028c41c882303da208c041807d02da05d41d1861b03ca334c0ef870b1ed20ed459f83571121077e397873f03be07843bc41f5904607b6424884503b2200a0f4c85b10c6214442e81d9163107962248f9308520e8a0f0cf6710fd077e03f80830df2380c437411b823622a20ecc08300fa02047c08f6083af145c30e81c103ae011c4eb81d9008e07040b085f903be1d0c4e641df8926057c02b81df03c237ac40b89ea83c318843c3878d0f1e1d3c38187010e920dc485241df8a2e1a4c32886250f1a044467941d9808e0fdc4e781c10a2e18740ebc0f108d907562f48427039b10a45e741c187ee015c0e081cd163e2abc58583170bf20fbc13d862316761e1c3c6870302220ec48b78b3e839b0fdc6128b09081232520e0c3f7087e325459b41bf861628a20aaca6702aa380a0c2c30b145505560b183771a65039e4b18b23092e01042f58c38810f397c3c78749093643043c2872b1fd6151413e85f3089e055460586d706ba161a023c047030a3b62023d025037e07040c2824d0a2e1874005917b03aa0074288896f1fd20fdc17b81d701f6210c240840b010e0c440e680472042409c45b4087810e039c36e41d7849a0c4472f8787144e31bc547874f229507568bd824d0016061454481c103aa04ac094874714863a644778a87138907568e681c0839b397c3c78749062228bc7cb8a2c8383061412690a5151a2a3c2f98c9b0c3d061618881850c4a1e3c3a4878d0cd218cc18a824d143e1ff43fc855b0382289c3288a372262103c3d3894d21b609c47fb81cd03a2095c34890970c6d07061268c831bde0fda0dfc24d217d06e604480bf0182432a0d9c195042d03c600381b101df109422480ef000e06cc078830922b60c1c7708c2e81e303bc2128f77025206cc0788461224e404409680310382117c073800700ae07540cd8097037e22f475981b8837f015c58d82f7037e075c2e5890c83af0bdc46c41d580ae449c808812d0062070407388e90f2e06e20e0cf3d108e36ac78281d912b503c622f846101e106fe0158615093223b20dcc2f7126d06ce01d80070666117c07784251eee039c230803b000e0bdc32d91271bd606cc72990ef14ba03ec8358acf09e61e1c3a78e6912660c6c14541b39b4a31741b78da90b9636b2073cea31c46039c0cd40ef88c203ba089c0571609021e043812b0252126430a885502ea05b43a3845f085d03be22f80ee81f303e445740ef81de03c601d865a81df1fd40c98129025600ec00380ef053a0a6c73d8e390caa449c2e385cd01e21ee402b40f185de2624850821703e627141998e531b5903be3fa819304c500ee00386530382044c07781bf007603c442a81b3033a028c20e84bd179d06ce07881bf0ca607048498007022603bc3088425025206ca078c1bf0ca607048498007022603bc30884251eee198c0788129037239747d9814881e3194c078403b837e194c0e09093000e044c077842503aa00ec7bb8663032a202c09480f1a042203c078403b884a112401d826283ab06fc308842522c20a047bb8f08837f1f94089c1c10c9e194c3088007084a044c0df882b11b6194471790d314862924011864703be43ca089c1c102260c2418385eb0c89044e0e081d714b2065432986510816193c84d80b50a9e001c17b9093049a21540b681d50bd6044c2b58bfb0c86025c65441d583ae05c40e08653212618442129169013a07520ebc1c10c9e194c003842517ba0bdc0eb86510816078475891372252471434941e1884a38ec22441df9a860c2418382b9065e052a0ebc9bd09790706327800700ae001c61f89cb187e07040eb86510ca640d420541d7987e194432981c1081603e405188ae838330fc3288653000e1094423866b0c22093c17b8a651b8506c661f81af82be311a0d0c2f116fa217c4c880391585065601881498a262f3a0a3c21703ea2f3a096c7470611007e0d0880a800f186400384251c5e035c0e940078fea1fbc096900108c2007c30c8425039e117c8298147029207e4405812919b6001c7c786470cb5001e30c8425003e414c0db80d703f2145429b880b08be118422582f903c606c42e880068293007c829812d08c20be47204147803e414c0968147043e39020a3c01f20a61434018827e825b04b4230801f04ca00ec17c8309121a37aa096c12d0256051c80080d708c2007c21284f70aa904b623081b7025a37548e18c03187d04b622c8fa301ae11840db88bd0ab1035e0e084250892186400f84250ff645040a390530a12141c230804d18f243745ca404da24e04b4028804c803f11842f581950a4a14a40fe8c3b01ae117c15a82ab036e01dc0eb840b0aae0be486e8579035e1b7400f8b191f26045c32d84bf0cc6052401d857104c60a342dc87710ee61b2c3c482c10bad007e00f83a107c605220ebc1950bd6149415881cb8ca2) (ReplayFast.packedGroup 6 0x2da4683849309362cd41bb8f49166509d602b8a2906162b6c13a8a8c84ff15c413dcea9167909ae328865916862cdc1358493092e2cd4514830b15b61ebc49a426b8caa2d045a1826b044615142b89107063227cc62b427798ae09d605a8a2084d719441358061167909ae5a18a291f722ce427a865504d62edc5a0426b841225ea124cab11425068602b81a0834b196400840e984d60c44014c0290a06185c15885ef034a03a486481c383f631da074c0291bde00a428185251f72187417c80e8834b185c014817304d6140c15885ef082e18943c3872113a242d4458415b9bde196a074c61d02b603a20b9c61d1e56185c28182570052432415881fb103217bc0b9828118120ca4704830882e7185c28180290562432408182571576083c40c83910bde3e2c312878d0cd21e1c390861d1bde0c241818949063238240b980bb11323a5c1318f4b0492196c0d2826d05aa38440e18bd515d60d445f0426d89d21b720e1ce110a8e15c480e8b30834b0c6430b81a51c222c720d2c2d505be070a0b9cc7b05620c0c6f790c90c2e3c7426891890a8e025c0d2869f05aa0b7c36e817310be2c645c98b96820738142b7810320e6339a014c1ab04d60c2c56c826b005218943c387210616315c56e86e915ad00a6014868f04d60c2c014826d0fee1f32136cabb041e07f413586250f0e1b2c13640298c3a320c89382811576083c13586250f0e1b2c0fe830b0f1a19a4014826d98ee140c30b826d0bdd00a64088813005220541f8828d0b7909b62f682ab20461122135c26b1576187417c8eab09d21b74512426b84d618743d6426b8c3a194c23641ab8356320a134ceab0a51097630e846a808742fc0218c8284b715c475f42598c3a004212bc211157505ae370824e80a7014c0b5425580a614c2128c053081d02c602980b0849f014c348424580a60a5a11dc0531cfd086639d88d681d32aec547861705420ac417283190a0638440748eab0f6903a65c480e913c5056e83c82a1151e08ec0ad82188477156455d907882b708740fe8ecf0d3e334411d86dd02b6037a11dc6250f1a1aec12083b682b7056c070875c84331a7c3da420b9d7e062a101c46d000e11ba0fccdb7239e36fa0c8c6b9032107d622b911c83db23ac1a98a50814f029c8ea41e98c66077a0f2c517202107860348375179a1bf20efc64f16c1076650b89d481ff0884161852701fd05fe1a5854682e71b4c6dc8caf1b963d546e0416996722d0c6108b3a82933e6c67b40f786ae1cd4552409f850240d46a38fb2810704fc6bd8b7c8103013c84a809f01ee13a4457407f871a310c2b4405380fe05a44248053010602040b987870f0a086c70681d9109e3e1c422817f18120c6419a8c370291076603f8def02fd01fe3fe878300a6015c03f883d03b20c4c3e841d9816a1e9203fc053101217e402b807f0106057c31087870e6205fc4b188330df211fc413841f01de20b20b4c65902d2077c41e81d90ff9077e0fe8abb00a505a60ef884503c220f4029816905321f420f0d0091f363d9a0efc83902d21f4402981df107a075c3fe830b101a0ac432889630606213c419831918e5077e3fe81690fa20c2c40680b50f05076610487dc82e71894029c0530fa205a618987fc829324fc4204053909a195c02940f9855a1b5203ec17512de109c8b58f771d71014e02987830ff9014e0bf805300fa211c32a80f9206901f6327817302d20524029807d15e23dcc09d81d919ce098c3068ac483b3014c0ec407d80a605240b981df03c20e841f1884f00fa02046508c9f0c6a32620f0c265016a27cc2b382f283bf01fc03e808106ce32320ecc8e9033d05ce029807d0106020464e416980a6020c03e8081193a052402981730196193c1f081d90746334c0a48655107205a441141d984ca02d41cb8051028d05ce1d08265032a02d47ab414980a601fc03e808102fe05d464640538c9e014a03dc30905720c1c19780d080a719540518173109201ec0298839010601f40ef870b03c101ee03f8083111e221443681491ed211843858c5b10e9014e02981731092025c04e80a3107201ec03f808103b20c2469985eb05723de43dc8d17060e1ecc78f8d0f09aa34620ecc08303ca21943e4886882e720e442480a302e605fe406830b0ff905ce4b18823108a076442740538c9e1954029817f107205cc0f48175014607d20f4c09d032505fe32a864f0146020c03e817f1072077c385884903c33d8441141df90661cbc03f80831ef6200a0bfc0530caa193c04e80a302e2064c0bf8493098e11840ef882303c20794449888310e610f40f441e580fe020c03e8f6103b21c2c364888083c301fc041807d112a221443a8f611ed63f4a0efc07f10ce2224446888f1f6221f20c9c1350add05fe02986550c9e01fc041808102fe2224446888f10fa3e1c2ba876710421cdc43b86f908c22cda0bfc0a300fe020c03e882302d211840bf8895110a21d47b08f6b0df105fe0bf888103b2220a0bfc0830102125c6c4414980fe020c03e8895110a21ec7b08f6b1d91014e32a864f01460d9c0298839104605241d083a3019600bc7078cd302d3213c424808300fa3d840ec870b0e5e1de20a4c82302ea07b2029c1490c9e0d9c04e8053090e00cc3138e2e80a7193c0a4802103fa0d9c32a8193013a028c029864f06ce)) (q (ReplayFast.packedGroup 6 0x4343288258821b033442389e0820f03243288653233e320c0518a0d121d03b63288def01da06ac62b80ed0ca6041c0fe86250f1a19a46418e6d15d1041e31287870e9e049c8de8c830a3a028c08f40ed85b2315c329812701da30948de86250f1a19a4574825b226103b63298a1f0c3a194c10140bf81461b8a05ecdef0fc902ce8378d9281072fe40848b36809b005c089402b8fca005e036886101062bd4015865900da30ac32880170882250c05983dd1e0a13344d5800d085a214c247865502f20be402691911b5e22a487f873a816701b461586590ca2020c00b844115ea2ad432a808307ca01b4615802b0882250c17c88a116fa015c30c8bfd1da20ba2015c6591d41005e00b802b017e432405980bd0182133a041c06d010603b486485250a0e3e64658892c81db01b4076852a80bf0d1c02f40ed8ca201b40b9844101da02e406480cd01fa215c807821100ae19440368747125a290c75c85b102e2043408385d30caa337482082f10aee0862076c06d0ca203b20b9c06d053603b643089c4816727142f585e71986290c05e8338810701b42928f650ca2020c22b86550127196410140838bd63f2428185e912b619440368c2b0cb216c432a8489012626ac2e9808323524622041c0570105024e2d88fc9016e0ca40488083846a020a036c651037a072c0b98523041e084432c80b301da43241588b01103208a403682d71252290a036c65902e6072c05980ed0562148c8648211041e2c04114843502ee024c03681a104562f141ee86dd161108ae0e5854d0cb222f423341a18b960682114c143178a256a0d0c1a12082217a0d0c9bf091105de74b89bf12b61222076c17303961524036820f01260b242a680570a920bc40bb40b38a9201b40b9820f01260b240e5854d0456068405b80b90166024c03681730a46084415882290492165c71480ed040e0c247918d431c1200bc54881c68493068414e8262845305cc2a6820f0126417c0d080b7226a084429180b305622c0432c8be908cd06862a4806d02e6083c04982c90396153432c9041045202f406589f10742068419488a700e624a4496422980da05cc0498549041e0b240e5854d045208ae178805702ef05dc00042298b9605cc0e586590a464324108820f05622c04263895b00da024c82080fd019e16fc1f341cb80da05cc0e580b501d63afc2e190ab0ca2164482080b71e4501b64ed82810fca01b411486250502152432882b1037d08a62a68281187d01b6140806d0fc907ee124895e80db0a0403690a90c9101b62a6828100d902b600680ad12b6415c1c48af5202a2bea0bbc177131106fe3c28e0d236e34c43d4886a82ef2df41108abe82e7153455d8d81187d05a60fd850305624324126817304ae2c0208ac26b167e045458f817702062d04312878d0cd206fc59b913114520c2c56d81691bde2d0a0dfca2904d62cfc0bb8103168218943c68669058620941858653168605a44fa85b7066a088c13780e5079606d40b54169818e2cec1358b3f0ae215d413d4115951a045413a8b38822b28841358b3f02062d04312878d0cd21e1c3a78a8d018e2cec4238e6d07d207f42db900904fd040e317864f0cae031c59d81771686315c081822904562a34158826b14522cfc4bd8b0b0c2e20a459b8169167208244028a21167a142c70283090ade258c5df85ef0132045482b8fb3148246ac4054169818e349c59d41038cae05dc0638b3b0c2e1b1c1938319161609ac59f8b370f362ccc5fe8a210206349c59c4103961623241358b3f07ea28a44bd8a8d03c210248b88fc11f65031e546826b167e031c2b98b3d02d209dc59c40c798ae2a340bb82b105222d0430681bf168609ac0b48b39167e20a414b8fdd0f4219a40818b3d0532031a081c50502050a661468291168206fc135852d167e156c1a1826322ba0fa45858e29096e18c436f4297941e05da127c0e50796093a148c1bf168605dc19a83191812315a0b5c16b064105a60b48b43037f28a40bb8def18a105a61358b3f0a2e14b43198291037e05a44bd429184d62cfc2fd857b1fba33d44bd41bf84d62cfc2bd81bf052216da0dfc26b167e15ec0df85b905231dc43a78a291ec625ea0dfc3cb036a05dc161882504de039412786e1037e0c820bbc1111682195c1358b3f02222d04557828b1676180c5858b3707ea315c0bb8b330522124c631829682ef2c2c1358b3f166e0fd40bb8b3902222d041458b3b01560a5a148ca21161609ac59f8b3707ea04445a0828b16763f3c59a8291052f193c5a14291892e41da0bbcaaf05162cec3018b0b04d62cfc1488b1f07e20a5c5a188e118c624642498299166e05dc24b8b33166a3f3c510429985162cec5578299044225ea14cc291163e0a2c59d8b0b04d62cfc14b8b43070e1dcc3a58aaf0c0615ec0888b410a6a118c599429782223672148ca8d04eb0a045104111822209d459c4111961609ac0888b3e851709ac59f829116722c2c1458b4102232abc2fc83f7163e18843c6811100ad0a46145827516810a2e6938b390cae2cdc3278b4305162cf455785ff161609ac59f83f5052e0a4420584091b6618b46f042979a4e2ce432b8b370c9e2d0c1458b3d155e17fc585826b167e0fd459a8497127e391a148c941221624643b7428b955e17fc585826b167e0fd427a8ad10aea) (ReplayFast.packedGroup 6 0x28b46048da081b7036c5af862500520c740898659106a2d5c5ad8adf022a2d5404f8c2501cd044e1858a2c81b718cc0148005063900ce05a80168053036c5ad802903662d72014c16116be0c7408990dd049a036c02b8b6100662d9c01441b396be036c02b86250f0a38343c68669058617cc503906d1f42367c516830b04de06d441883210dc2093a0b0c11316be036c31287870e9e0c745878b5716b6346c1918b22822728b45ae811316c22c3c0a48b5f0d460c4432989f88227036c5ae8b5f2166052450340db837a2d745ab80db029243745af81b307ee075c53486530c422d843c68757156625fc60681610382142c2b88335201a0c6456f82f30225036e5af81b316ae075c53481eb0ae2194c5b080db03833aa45ac41b383662d5c0dec31d150602d416641b38a2e00440d981fd063a3ecc0e085170ab206cc0fe831d1f6606f4077846d063a013c5af86250f0e0be465c8c6709d237241f8836f14a62f344c641c196be18943c381c1041228b20e0c965131a10544ca41bd930e082454041b3945a2d7c31287851c1a1e1c3a78da10a3a37bc60486cf16c106be08f81d504ca434c0d941ab87e2013a0d0c355009d05ee130882b04ca2fb463d915682ef0ac460f4173a15246742828425128e23ba0b0cab3181a2d620a4c1d916b9051e16181ae8227015c1838bed04ca05bc60140e581ca074426d40dd884e001c22480dd05622a846c240ed80b60a92062cb37113628ba03eca1104c5013e0768657162205848b180c5161e45d4027817316322a3c0b08b13018a05ec0bb404f81da19548ba8497151e013c49f804f1e3601f46f58b191812047c13183190c790316076864f01da0314693804e818b45cc5898977144a2c744928deb12c606f40a48b1680fb45d402780ed00fa349c589407d9bd6013c089828b155628941568147163a17fc58880ed0caa2c6403e8b17001613d42ba80ef161a126c84c90470f3a0ddc3be8aa7047101f6027811305162894555881d1622051c285807d161e4064077856f161a0ddc06288c4822728945558b11028e2c740278deb02c22c4c15685ff02261b340d5411383421ccc3b181bd161e044c54b831902c60c1a0dec0ed0caa258c58c806b162d06ae2ff81a10e1a26e4740843b1b35068627884f5162e258c754856f161e15c41bb8d7482f7016c58b4161809e349c0764113892e0582088ca0b2299013e58a917502e6013c0898111162d044e0768657022505e620d89b882ef2c5c5878b111e2a2c22089c17308162c6408980ed028e013c29681730b120d0c6e5862d1bf9044658c8111151e0a0402d8b12809f013c088c1471639013e0b98b190af62a3c0278c370f3a37ac8ba874f016a2c4c7d68ce50ee9013e0bb8173163215ec54781470a5a0c646f584d3037203b467e830313e645b418380c9050617ac15c82b706ce058c1308263009e24545218b0f19a604420bbc0ed0cae2c420b9c65501d9058620d8fc6828f193c076411396120fcc588411190422c32076cb1b0c4a1e1470687870e9e2a3c089863322ea04446f58a89016a2c4c07681379812047c18c82650baa40a2076d17502222a3c6f580b5163603b4240411f812e027460482b123120c2470281711d31044e8ba81111bd62a3c05a916282230444089917482232c6c08886250f0e1d3c28b869308a22eec740900882272c6c08886250f0e1d3c58b900903fa37ac09b811f163637ac08880570c4a1e14706878704362c5c15887a9148e1d3c82585f30f1a19a451e81ed0ac2044a08fc11116362c5c27a85f31dde25da089c0fb1631044658b91751bd62c6c08881131626005c02b90dd0c4a1e343348023023e051a011cabb0422083c12680bd0052141c0114147963604440898b13002e2c645d78281172e0fcc2db8589028e2c340748ac720ba390c8e08b0e828f03bc237411f963604440898b13002e2c641408abb0422083c0fe89770302397c5038575002a1e1c3c6828d05260cd411186cb0e62086c334900f0632124c6cf89fd0f5e0f2c39680ef0a32047c3a0885917222eac5d282011c322a941558d3b0581047e3338a2e822745dc6ee4111944a2c4c58d901900ae45d458d86250f0a383458b86591632194c4bb8abb041e084486e8b1d1bd617cc7d0801505620c6458a89fd040203a2086ce291c72067a014c257017a184c01d8abb0052083c2ab8a8b10ae2792024c557009101b63cf837e809b01b4796804c820f3d1451d40ed9626034632c81d6817b00cc06880bd00ad0346019861d01a21414292861d0ca2155c07681070b323afa083c0ed0066194c02b8a1f02d21f92076c033188e00cc51086250f0e410c34940d1817a06c2019c0ed0ca200cc068861d00220bc402b8f2d050e0004576816118de08841db40d180ae156c0c0861d049a02d44b1909b00f6098c1328fed0aa20bc486e8c151b0632b4000827303de3c34633804b028e05ec096407b810a025c04e807b02e205b406840338ca603b40e091bd020e03b4641805704ae2aec10780330c863afa083c10d01da015c6418281032a041c1168aed0c3a0bc400086530ca206040888059157607f4089812703f617e4311878f0e921e3433487870d960ab41608ae905b20484128411394260c2c554410d8ca603b40e091bc820f03b402b85a11d7e03b402b85a1020e)))) (q (q (q (ReplayFast.packedGroup 6 0x4f4072840b1d56092a09ec639098e0d0c2ab8d7b16f504de027866109d211b2095cc7b22fd0446158820f15721b42072c14101ae4334317883e8157432415881c3154101ae6da8db108ee347202dc0ab0caa4724515830b15ba04445a48137169a13d45a7805b164225f40728cf70ee21d3439f812b16a615d4035855f173200a209bc05b0156195c5a3818515ba258c0ca8a2b02222d245a7811900b62c844be8ce901ca0a343b8894c8223046408891c9016a465a088d1c9232e016c5908b4f02222d1c1f98b4d0156349c5a584fb0ae6293c683802901db0ddc02e405b8232016c5a482812391016e4be8a2b02562d4c055830b06220c4c0728add13a624ac3b880a30cae19545a38b4f00b603b45a68d0b04c630841468b4b127e16e2095c64f0155044632b80ab81562d42072c74f01ca3d8c5a540aba39204ac5a48111022a02f44ae91970c4a1e1c8568b210e4202ac02740ed801a1ec45a780ed169902ae7e88d7101562d32088c12b02222d22095c04b145647241858add01d22d2c51586250f0a383430e831113a602d417c8b4d174204f2088c61d14562d448e4882f026e011c0eb89d30c4a1e1c0958b4d02221774185811715ba047c0ce826282572d4431287870e9e04ac804413da3462d4a053c7a7226225341ec8271014d04de5a88137169a18943c3874f0222402209bcb51239220bc188862513a61e1c3c2874f1c1a194c5a98049026e2a6a095c111145503960958b4704120c2c56e87310e9e40245a6850b213615bc5a986c506ee176c189903b01ca24aa095c12b0cae2d42095c20906162b743a7851720120c445a689d300c2426c7548b4f16a625742b8833503d60c6414691b2822308244be4109858a11ea081c47906ee0f02075c2b10016028c32d861322fa0442046cfb5221a0532040d0c91812043c78f84c080830104014404b81d6187402482f71d56013c136846e809303ac75580e7009203ac0258057215242fc3f28211041e31dc8558e4e809b07e4027404b809203ac02680e70c3a015c79682f50a0a013c2ab804b18f20504085826d0c11012e17a804f04da0232024c049009a187402782f70096102c846904f0db9012e07380570a0a0124075804d0c3a3cb4025801b005a00c40f9855704162f3c29c89c68097039c02b861d05ee42a4075804f01022a2c025826c8103020407590d30425020630e804f19720bd4136807f81de11b2024c0e701d6013430e80490aee0bc430e80e7009a03ac02b8103189e2d9c03f8281009e20dc51f8f131cee1b747ac8d411ef20204487846d0e8e32aa081c04f007e0be474b826c81d72aec073404d81ce013455d86510c3a001432c808d811a423a026c0e70c3a0132073c0d103ae057c073865301d607fc4d6861d009e03440af80e703ae03ac32981ff06660bdc71b8cb91b5a319c4618069189503ae02780d1022a0d540eb80e70ca603ac0af861d07ee1d14598865305ee11ac4e0833306363692075c5f30bf22b02073c04f01a200a407380bd022a35c4393878f1cbe381c56040e781a2075c02783f701d6117c53d83530c7e187c3c3874f01cd03ae068815f01d6187417b81d7025613a402786dd1d56073a075c0d100ae0fdc0ea844881cf081429040d181a22adc0a380e7169203bc54e40e781ce03aa07fcf93005103ae225917a81cf2a740688ab7028e1874077865916923a4417b88cf027a3f52068c04f0c3a02f402b8b3903622a748de896301a200a43c381090e421e4c59340e592c600a2068ce5f159502ae3d88028814f1e9c86d80e5035208ea02ad0a9012a03aa014c0ab16b201540688ab3037a00a45ad80e7050e00e44bf402981562d640b08b55005219545ae80d11566013c053897e81cf02ac5ac88cb00aa0344559804f01fe25fa055c0551a4e00a202ac0550052013c0738b5d07ea074202ac02903662d5c055802911960524081831d01a22acc5a288cb027a01544bf804f00d20bbc65c8c328293013c1aa8a2d03c225fa055cb5701562d6401481e916c2013c0c6810306aa26cc5ad850b0b6625fc51682090382331c1468149179e305413041c192fe16cc18e8209198e0a3481a8148815700a40f48b61009e02ac0ec81c11689077e36e804e83b3013c01481df06aa4512068c0d1037b18bc014418d945a0c7407790a681a300a40e888cb12fe28b4027802903b203445ab818d038103460688b6103b2232c4bf81bd16b228b40148461005219545ae804f063a040c18889d505022c8c1c386ff1759076602781bd16b200a45a2835f03be134c3198d0b098e36f20dec029037a349c5ab41bd805206cc01481bd03a3195c5aa41bd809e00a40f48b6107ea06f45a28d0b0bfa391c20c85711d522d6a0dec97f005206f40e0c461020506f6027802903d22d845168209100a2d6c2d98835063a244c185828d02922b7c08f8262836719545ae41618cae00a2073c6550051036e08f826481a318cc0ef802981a22d84328802881a303443198029063a00145ab40d196be036c068802881b72f9c166802913aa036c2ad801701cd044e0518a852069039e1588b5f0c4a1e1470680db0f522d645ab80db16be18943c3874f00520c7407d8323022a389c59140db863a036c5af86330052196400289d5008e2d5a06dc0db16be00a418e80ef168a19645aa866f0632) (ReplayFast.packedGroup 6 0x151411187870f1e0fa41e6831904fa1cc43a48f9701c6069c1dd837708f211f421181670d5a02c462287ca80a712cc17d807d0122397c3c387850f1e1c843988e0d0e92014c01484971d8a46fc54b8c8119c641f47cb85450d5a06b41e983a904fa038c3f080b080a7007c55d89550966014c47c4091803e2aec4aa84b3012623ec02980290122013a029c17500a5024e4aa804f012200a44ab801f157618cc259807d09a601242138c6d056218645258d34812301f400f84d30c3a3aec6718987224e061a043c0bd1211020630e8de90aee013c074855705f207e203ec15711fa002c4c189810cb2261c1db824d0ca612cc05a86250f0a38343c686690fb2262c12a898480a744e4781401f9306002e28b80e70c3a007c0298c0305f2002c32c84e9009e32e468986608017002c03e861d000e11b2029c6250f0e1d3c02981fd0a4201b61a9804e80a7020400f807d0a2e187400580f100a6021c02b862505621e1c3c687890e9e1cc4048900900da07f46018b311be245f40b180291f3a15c46b984931cae2c82048c01f1656021e0298517010e039c2d9800b00fa194c0dc801f0a2e0ac478883090122258c0d7409180fa007c60187cf21a637b422440878b6618740ad81d680a701f400f800b01260204029815f000e2cb432c8b3116422c942d28c0880a7007c596807d001603bc0408093003e196407d81d7164a016c5988b2905623fac0488581164a207c014808700a5024e00f8651165902462138a4a8103007c16c406d8be601b200fc01f00fb013c31287872086045200fc00b012602041fb801f020e028c048401f801640d4005809307ee4324040807d0c4a1e1c08c81fd0bba045c1238f9308923a2c21580a1003d024615890c90c3a041c050809b0612252405f87cf077611240488206820f0f041e183db09d2307205fc2b11bde31ec4a484731392196a049c081009e01f43128787001602fc08e810706162be4077809315e60d5465f4107820e0474040892300f9047603e831307ee18943c3800b0e9e40240fe8fb3009e413405f811d123e001c490411d861601f205fc6250f0e1c840278887017e020403e874f023a045c112830b1f262bca08ec1070c4a1e1c040807d0e9e002c2ee830b01260c8c43c4107862601f205fc07d061601f41fb86250f0e041c08b85dd0412002c05f800712e60524083811700fa18943c384f50bba00a43c285f7083e04720a4c07d0c4a1e1c08381170bba08240408974820f01f40838209017e0204224897509ea01f410483f70016001c4b9841700fa18943c285f7023b0af436c4107801618943c3807d010202fc08e874f020d0476051811d048e3a2a08ec0a3022e17740fe8264817f18943c38721009e00a46b8808100fa1d3c0058af30646222a040c07d07ee18943c3800b0a2e02040fe85dd022e1af408e80bf00160ac46f78c7b129245c479140bf8a2e002c03e80810c4a1e1c0fe811d0d7a177408b80bf0fc90476899903f0142085a040c00b1f66002c040817b0fc902061fb800b02320a7408e87e52192043c040838d0b1e100c1f3411d8ba2211a08cc2610015041e8048806812339cc521838b0121024e104897480fb0fdc005851702ee01f4049814900fa05dc1fb800b02c204641c9800d226619442c68107023a028481f411d89f210d42bf8f83223604747a38e650bc6033464582ec82330fdc03e8149001605dc0aa81b7017a28bc08c8d3082ab0fdc0bb807d029219440148a2f0c4a1e1c39881550233046418c8c090fc9055653c815502c9052632c807d02ee0fdc0058517012740440a487e480fb05dc31287870e9e002c05180930cb22344278807d108e33b4131409380160fdc30e81830126196a0c1ca2f0016028c3288a37009e1a8c146826282ef0614312800b02ee28dc51787870e9e060c0fe804f0d460a3413041778ca206141fb86250f0e1d3c0c181fd00163ecc0bb800d0fc905de30e8a2f0c4a00a43f282b11a6206fc639861706320be40bb41858c4a1e1c3a7818303fa28d40058fb30f1a061432c8a36830b194c33484051a61059648b8a2302ca29e20b0c1e50015052651b86250f1a19a43c3874f00160ac463d8f11061202546f788db1e46382400c8c130fbe13c428e81fd04c20a342dc8b811a61046631287851c1a0cd47358c730ae20522023c4b1005100fe864803f021e10041c683ba8017002c28b861d0349002e00580bd214a42fc5468c8303ae011c4fb8a1f0c4a0ac46128e49005224e44e7400ba17e320c28b80e72192002c50f8119084a3fa4289851118a9002e85f8c8303fe00a4329800a8233075c85f8c83023205845fa802882c327dc0eb8c83001639d4533400b99064294544800b1cbd053632c8cf28017053485f8c8303ae27dc0058625056231cc24b820d063230b408c8305082e18640b88f7722d10536641851708be046410682b101cd052627e8028828f0d44027413d805a2fa2089c0ad022504de0b881930ade15b401b850b1ff104ae03d826481d70fcc6f881630be200a48be8c4681a704ac59c80d301d6311a069c0071692193c0278b7716c60fd4069412b96e6039659f812b0156035c072865705f23aac2ab813681cb4324055811118ee0ac409e80dd0c1a43340728fcd115504f66f7804f056202ac0888943219231dc06b84c70c72)) (q (ReplayFast.packedGroup 6 0x155400585710b1e043c0138319088a290c8c787f311ce088c0388d5a804f002c19a8b76800b007c00a80070c3a14140028d84803f010485f8015000e187400f81cb0aad007e0038f2d008100760e58f2c802b005400580d1003a0ac4013401d802a007412c8061000d0076003850b0c2e17bc312878d0d760054001800b0c3a3c6c00e803d0cb2007c215804f0ab2150c061821d188202841e18a6d04be07f41208069119d007e00f825c807b001c2858617004e00ae2f78e050ade011404c4027801600548de401d800e007c28586170bde105c3128015003a009c05e803d005601140218126808b41cc2b74043803e00540058043093629ca021c0bd002a002c581402b800e007400a86250a16185c2f78417003e009c05e800b007a00ac2438309237900ae3c787490f0a3834005802a807b1e3c3a487851c1a1e1c398800b0052239c23c8377005716347a885710f8a30145e887a7182d009e28586170bde462c0e6401d800e3c6c00f850b0c2e17bc20b86250f0e1cc400a861d003a10ac8c58029004e310401580a1020500ae00a80070016187447386510ab2183a013c18b0185007628586170bde105c312878f0e921e1c398800b017a00740518a0b207e00a44738083086e042200ec00b1e36142c30b85ef082e189400e80951261007600580bd12a600a44738c2d0039007e003801f0a16437c013401d817a1e1470687870e62002c00e4027800e02f430e80610cb5007e003801f002a002c8de803f188d007e003850b148a1fcc013401d92a624ec0934015800e0054285804f0c3a09a417c826c802b001c7968007009603a42858abb003e084400a8b9f1489005600a801f003a009e003850b179d007e00a8abb000e012c7dc850b004e007c01e8bce804f03a430e80d708dd0056003804b01d200548af401f9cee2aea00ac15302e5001e003861d003e449c0038015003e00ac50f4007800e376400ac043004e005400f8007050234c2013c015003e001c02b8043004e01144d64027800e009c00a86590c4a1e1c10d8b8517122dfc81c8d3101da26b2013c057003e005432c8007004e03a459880290c4a1e1c10d8b8916fe27b45c24027803e2aec0218211041e005401380071a61009e00a8007003e035c30e8027135a0ac402280d9234d010e00a8007214900f6291861d0aae3ffc73b8aef01d1005601e8015217d00f600a87e500ae007c00a8e5f000e0ac402281be802b17cc00f8659000600f455d81fd0086015c0278015146e2ba407291a511a9005602b80491cbe1e34334801522462ca45138045059d012602b8e5f0f1a19a451a830b16560e1c5bc8ae7008b02ac0b44043807a053472f878d0cd2000c027804513ba448c4e7403d800600f4021804594ee37ea021c03d003e0a0402180031cbe1e14706804520da29fa022c04500ae0b0c01484a9094e1c7c50387eb135e0a4c147830b02d5011672f87851c1a17cc7d0871e807b007c32c803c803f0104003800b16ee17cc00f80570c4a1e14706878d0cd20b0c005800316e220ec5b98a071b3e3e84836828f036a093c3708321001646ea00fc65900ae001c024801f008a014c31282b10f0a38340398055005217640ba83191f1246ba039c00b16ed01563c4800b092e08348688c3900aa03bc5e3837b17e101565ed837b1785014e02b82b10225012600589b6808b002c5b14007800e015c6f78653024d001e32880bd000e00ec02b804501d202046f78ae90c4a1e343348eb500920c2c51384c51465012657284c515b1011605e800700ae002c3288a31008a0c2c571404596e22dcc01d8b4909a610e407580d3164d01060058c46803f002c8de400789a6287a001c3b7000e12cc00f80b500064634011c0bd1bde0122003c01f0966000c03e84d30c3a005c0038049056243240558111128601044d486130656008c06e80728083001c02486250f1a19a4259801f015643240278017130e000c03e84d30c3a47544b489a50626008c48240078966007c00b8987049a000c03e80bd12da1fa418980870c4a0a043c6878f132619a43a480a70dd5000e03e80030936014c259801f008a015400b89870082013c1fa8e9b132e26640038048800712cc00f8053008a015472f87851c1a005c4c380410c66088c8368003132e02ac0244045803e014c2f984b300fa00a424b8045002e261c36b804e808b00a424b8e511d7d010600f8053096601f472f80450a0a01540204045808a007c0488abb03fa01f472f878f0e921e3433480530be612cc00b898701261f9c51a898f234a0942049c5f300fa397c3c28e0d00a612cc00f8017130e127c048878d0cd20934551906d1b3e3e8450387e109420fe4137823a808b007c0488abb00fa397c3c6866900a612cc18980930fae25840148045002e28d45518986812301f472f87851c1a1e343348053049a18cc25984d301220c4c3ea8093005200344a0898704aa28d2049ce5f0f1e1d243c387310e42249a048c01f00a60a0403e8e5f0f1e1d243c28e0d0f0e1cc439084b305f61f2c0488029092e32048df8a9719c641f47cb8e6b07a61ab40d6827d01c602c2048c01f00a60a043e5807d1cbe1e14706878d0cd2093431984b309a600344a0898704aa241a029c4b300fa134c02980910052240469a409180fa125c029895509660bec2698e5f19c6) (ReplayFast.packedGroup 6 0xce544913b03323c846e98eb88063001c03e40158632002454480c9016e032c0ed8329038a44ec096800922763cf40068a890cb2001c018802f002a117c04e85af00fa153c8bc80c71a49005679e800d000e000c086809b05ee010c0368c5e801b00340238029013e11aa006c30722b6008418c8027015a0c242f685e70bd60ac405f802906ee00543db90cf050a151c04a4009801202b4006400980120036019800d060d00ce02585b30cb5002632d816301d601040068021000e000c0298009004e13d40198733060600ec03782b1010605e40114009892e0034030916d13e6302404a83770ae200243d18f7a80670dec7bd8e8d154a01540778b368037007c00d809101b9004601b9178800f00447be8007002200cc05a8027050200e2024c04b0aea008201cc041009600847b8805b0356039c22f81470105009604a8071008213ec0108c3d00e6016c22f8114802b0c2418381c90551001e0088033151202d401380ad000e124c32d80b1017a139c89d819b012e033c1848307025a17b42f3864b050a02fc1bb817f012a42c401040119bde0bc40088033002a22641304015802200540128266802b03b403f8011002a02d414080c70066437432980970822033c0b6808101c6370a012c03301da02d414080c70ca6009c7f1804106f6012c6f18052802b02e4196826103120a0c2f3864c802303b43298281006602d40138011019a31ec063802480230844107803301da437432980b5004e0a0400a80bb018e00442818025056202ac5808466804b0bc4020805306f6012c1f9840b1b8500461078095045e37bc17880110072008a00ac20f006603b403f90dd0ca60a0405a8027004a02541178def05e2004400a8039009100963298025056235cc2b285a2804b0a9c1788011045a102c0408e97016500561788001012a009427d8039143a0052060c41b010501fe05a828101ca194c013803301f601fc1bd80c1019a02ec1ee80f1012a343474b808118fa376c06b8de680ff02d401380fb06f60a040728653006603dc04b84110102376c0a3807f010503de07d80b505020394329803301f203da07dc281008103e66f782f081ef102c42f40ed815a428c003c0ad0186001c01480890bd20d2407640f18926130c0788573009503c627d8b9b00b503b64968528818702b406140eb8caa00345da86511512028c07e8dab12b60d9c4238eed1e7901162778f3c80870114024801f01f2010a074cc2701ae332a073ca9f0d82367a072c3e1018d038e6e384771a3d035606a8dc881bb106c28d404f86ea013a06dc369009d03661f5804e81af0dac02740d586da013a034c069009d034e1fa804e81a30d7c02740c788e20e82014c48b0051030e2468028817f123c01440bd896a00a2058c4b9005102b60ba8028814f10cc014409f885a00a2042c085023d027624c8138811f1094047408b87d24482039c4fb0bf604941bd841b0ec62f9469190ce80df196403f405d820a013a00ec0d5009d005e71781d2801b003432c80a6801b1944006805712c600340308095003a2bf400184f304c20a6c80086590632036c4e28ac511c601ba006c01d04c20994045829b053a40040068659004e005c001865100e601740148345013a0ca47928163010601041bd80f6813b00a44e2845705e204ec8cd807d00d5017602e89c5158a0c040e48ae080e7194400e826105360a74800865900e601744e281f50bda0c044ad849080bb462402b814300b901ce32c865100e60034013801d04c2131c1a285c70b9a1572037c2ab056201bc010401d8ca20072033c3ef009d007600686590632027400e802100c2025400184f303fa17ec02080c706ae147c02b874d12c63834033863a813b005c02b809d02ea38f489c8216813b00340fe8027002e000c014809d02c6020c020841b13dd027602b80ad0612027c04e8196813f005c15b821680df00a4039806f01323f1a006c00d0cb202b402b80331e7a40d4808813b0ba2027a056c1bb015a0a6c1a740ad84c6196402b81bb012e079a04fc09f015a2e3a053c07f00ad02863b680288007000c5ba409b8006235a04cc003034500960018024812b000c5be409380062c12048c0031779021e001830c8107000c5a04081800619aa03ec00305f901ce001813e80e3000c60c406f800611d2033c00313d10196001907880af000c61f405580062fba029c00316d5012e0018b868093000c56140458006296a021c003179101060018b2e807b000c5e9403b800628e2013c0031705008e0018abe8043000c5c5401f80062f5a00dc00317c500560018ad28023000c4c4400b80062f7a003ca7d0051001621380288007007c0018011000e001401040038016000c8de40118006320a002c0031906187432980bd007611b2001c023003e060400a80070006002c30e804f000a15540738625056243243c686bb002209344b180db023e302463d81fd0d7a098c146823f0486019c03280270cb2006c078846e804f1f7c7fc889919da04d484a89e08037156c6ac88e71b161a1465a4011800e006c28985110bd2007c00280e70c3a004432c90c918aa11ba00dc007000a039c30e801121920ac400a803d003600644a180410ae2163c013810f063202dc03788be808315ac003403d800e15ac00f8007000a039c30e80110cb2085486482b1002a))) (q (q (ReplayFast.packedGroup 6 0x6447888f711e6034424d88a91b7a11a4004804b11a60044002803b1916005c6308d51000100665bb846916de260c02d8b6300d2034424d8dbd11a600ec6304009803e002400c805300463d640a5802d1dba063c42a8003003a08b401e80211772019a011c01d03bd0066004814f005e05447488019005a0324015805f0fc900761d980088027111c65e400f8006009a004c01b001e260400d800f0012004c466400f8036003c454801f11aa034c020894f22a6063c01e8c671b5e365c11e87131aad003e00f8009001e261c009c03d197200fa007c01f0036034c020894f19c200f40ac400d807a319a004c01b0066000c0f1800d001238a4827829500f23aac03b894f0076010c65180b9016e02ec00c804120a205142d98651046632ec4728c290002246c030805901b233546948279046e42fc126824480130034019801b03c6003c05c8233003e002402481df003a454c8738b071b5e0144291804f0215002600f8033001a003c05c8233000202dc00d81e30e7622a401c88970042154c66c8141089200240ef8c110f9e323a007c01f001a006c01981e3001e1cec4548013005635fc35f86b90462008c0fb83031185004e0078039115201940108553028202940ef8c111af2104a007c1e3001e077c00e915308260f7c00990e6801b00cc00d801f001a009402e4065915200f4850405d8086078c024873b115200f401040498086078c3b581df003a454c58390e68087078c714904f00f201dc4a7803b016e0064020905119760f0c02e400d98e2007c00d800d001f281411680b9019a104c0ef400d8036007c0f1873b004a010c8a9800d042a003c06f8d4c8087006c0f181c68073102c3f68040806b00d45b6403781a630d2019c01b00ca46b400f81e3004e010c00f8027026200cc45b8c31199e012401b8c27006622dc01c801f01a60c44020815d22a633140c880f480cf04c40f1811b21ce32f2032c01b003e078c0138065008703140698041129e444c0214065826200e45d9811503423322030cda501b6369a01ac17d0af6303a009c447000200d4009852f20d1017649e806701a62512003c101000d015e452800680ab4334003405388c6001a027c629000d012e30680068093152c003404795720642022c4bb1909010602080068087322445b40418c56372201fc06918cd0076003801d0c6202a42c580d71a6d00f631580068077413c07f4039800e195c4b840278246009a019c033006f253c6648ccd01b6332a019c069184d00c60d0804f1f2a1bf2015c64f000d00a671281de804f078c18f8d20804b349c003402398ba353c11e8d8c8017002c6df40219b7e36bc8a9800a803f1954003401b8cae001a00ac5ed236900460648e62800f001c02b400d83e233a2005c0d518cd00260748cc88007118402b846101de021c2308002800f024c001c065001237bc005855b00121944006832d0006028c3208007015a0c0481a8a0b113233b4008400780063cf40048653001a0cbc1968007212629040674011815e0efa003c0031e7a002432988e88007002400686470012194c004800b0ab600ec32880070022000c05680290186029c044812d073e23a489d4003800601041bd804b00a6045420d83570eb61c3c38687230b520afc2214011800e000c005803b01de02840088053092a016a008c4f50046010402d82ad06f61814722400d800e0c0c0978a711d6e002432983030bd6179c2f68307015a05b4003800d0ca2455c8bf8e2120aa067a006c651019a0a0c32682f1028a14fc04a85511141002e0048651000e09340c08027213604ac6f7807b0322154417880011b0632b413981ef1e1a43ac633400980121964544800d02da05c400a83010016009c0128011064e02141318e2123563a643ef8617007e00aa008ca89158a3a74008400b801a002400a8319015a05b40b180070006002c5629035003e006c22f809900820dec01085751f421d845ec401b89ea006a00fc0090cb2012a005c55b001a00541808009015a05b432c8a89064e007c22f8619006e00cc005841b006100de32c80a3206a282c50a8899015d00ce004801f08be001c00184f5001a02b40b1801b803615d4020837b17ca020a00fc05b002a0c6400680ad02c629ac01040158012007c22f800d015a0054004801f08be003405681630cb2001c001830314e217b415582b10132361c019802703a60092019c4f50ea21ccc7098040803f007c1814031800e000c27a800d015a05b40b1800915121964041804904a62f94020837708e62e3a00fc00d015a0304004800d015a058c32c801f0e6600c4013813706ee1be408a40318ee61ccc7098041206a0a34025804908fe022c2dd401f800e00ec15880030062009c27a801e80631b34004803b0556003432c802503fa0b04041812101350096544816f04c9007e01089b9004500360068306802b107c02d400d8012005400684e71e7900360048659002a456c0e4864b001a3c8418483390bce17ac1428547004a009a00ac319001a00245448659000e000c3d580150062117c7bb809b008a00cc01c8027006e01b400f803d00860174165809480732a248bc82891e4900de0048045001a156c18482b105a2115c01b4033825204f2018c009008a00c47908009006607740068a890612115c17b85eb1fb615ac01bc0c700d5) (ReplayFast.packedGroup 3 0x2c06b803d1b6d002e01e8dbe800b078c45d80128003007c23480010a2e00142a9800b1972010a002c4690012063c7ac80010096023402b8951066e0ac402a82e9011e089c02382a500290006000801f00b60014234801101a60104070840b1eb2063c63f808d159a1b4c00b80191ff615ec2234019989e00240258b6720620a047f38e77011e422c7bb8f06802f34e469e844d19d5004600f8b8900b6007c00880d116f5004602d8005093611a400f8dbd11a626fc07f8e39005100162348001003e002402580050a0a09a41138b8d1846077c7ac818f011a0cdc02b400580b6007c1a1803516ca03446e0400196de)) (q (ReplayFast.packedGroup 2 0x7c00280071c523a5c4da80750d3e03cc48e8bfd008204cc2c9800f01a60314643400780160032002c00b001a004401e80011c52000c022801f0002000c0988005199e228c0098505000d004e000801f001e000c44e80c51146034c4dd81a10229004614a80011c52000c0048267086204cc64290be8017) (ReplayFast.packedGroup 1 0x21f0056006c01e804d197200040128c47003e000c1f4804300c600c451040038082007c001801f008611a2001c037001d000600480010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28540 : (runProg 6 (evenMask 217) (s28540,get4 s28540 0) p28540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h76 h84 h85 h90 h96 h98 h99 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s28540 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4302 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z871,Z5290,Z871,Z871⟩,⟨Z2058,Z5836,Z2058,Z2058⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4635,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5394 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2321 u61 61),(R Z6876 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3375⟩,⟨⟨(R u1 Z392 1),(R Z4911 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,Z5571,Z1485,Z1485⟩,⟨(R u57 Z2524 57),(R Z7267 u98 98),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3656⟩,⟨⟨Z652,(R (R (R Z5120 u32 32) u84 84) u96 96),Z652,Z652⟩,⟨Z1888,(R (R Z5647 u32 32) u96 96),Z1888,Z1888⟩,⟨Z2836,(R (R Z7649 u28 28) u85 85),Z2836,Z2836⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4426 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5336 u90 90),Z926,Z926⟩,⟨(R u57 Z2097 57),Z5871,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z292,(R Z4748 u76 76),Z292,Z292⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5414 u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2411,(R Z6981 u85 85),Z2411,Z2411⟩,Z3427⟩,⟨⟨Z456,Z4970,Z456,Z456⟩,⟨(R Z1574 u32 32),(R (R Z5599 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7359 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3708⟩,⟨⟨Z705,(R Z5183 u84 84),Z705,Z705⟩,⟨Z1921,(R Z5673 u100 100),Z1921,Z1921⟩,⟨Z2866,(R Z7713 u99 99),Z2866,Z2866⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4451 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5354 u90 90) u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6772 u99 99),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5442 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2440,(R Z7097 u28 28),Z2440,Z2440⟩,Z3521⟩,⟨⟨Z515,(R Z4998 u100 100),Z515,Z515⟩,⟨(R u1 Z1672 1),(R (R Z5615 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2662 u99 99),(R (R Z7461 u98 98) u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3758⟩,⟨⟨(R u71 Z745 71),Z5214,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5707 u100 100),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2910,(R (R Z7753 u28 28) u99 99),Z2910,Z2910⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4510 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z5375 u90 90),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u108 Z2271 108),(R (R Z6841 u28 28) u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3321⟩,⟨⟨(R u7 Z342 7),(R (R Z4846 u76 76) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,(R (R Z5514 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u108 Z2487 108),(R Z7157 u99 99),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3611⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5077 u84 84) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1787,(R (R Z5631 u32 32) u96 96),Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7588 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3803⟩,⟨⟨(R Z806 u76 76),(R (R Z5245 u32 32) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2018 71),Z5787,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7810 u52 52) u98 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4145 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4319 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,Z5302,Z879,Z879⟩,⟨Z2072,Z5844,Z2072,Z2072⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4659,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5398 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6894 u99 99),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3382⟩,⟨⟨(R u65 Z421 65),(R Z4920 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z5587 u32 32) u96 96) u100 100),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R (R Z7276 u52 52) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3668⟩,⟨⟨Z663,(R (R (R Z5125 u32 32) u84 84) u96 96),Z663,Z663⟩,⟨Z1898,(R (R Z5651 u32 32) u96 96),Z1898,Z1898⟩,⟨Z2850,(R Z7675 u85 85),Z2850,Z2850⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4432 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R (R Z5342 u32 32) u90 90) u96 96),Z958,Z958⟩,⟨(R u121 Z2117 121),(R Z6740 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u108 Z3105 108)⟩,⟨⟨Z296,(R (R (R (R Z4755 u32 32) u76 76) u84 84) u96 96),Z296,Z296⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5418 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2417,(R Z6995 u28 28),Z2417,Z2417⟩,Z3441⟩,⟨⟨Z473,(R (R Z4981 u32 32) u96 96),Z473,Z473⟩,⟨Z1591,(R (R Z5603 u32 32) u96 96),Z1591,Z1591⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7401 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3715⟩,⟨⟨(R u7 Z714 7),(R Z5189 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,(R Z5686 u100 100),Z1925,Z1925⟩,⟨Z2873,(R Z7736 u28 28),Z2873,Z2873⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4459 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R (R Z5359 u90 90) u100 100),Z1044,Z1044⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z6791 u52 52),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3255⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1361,Z5492,Z1361,Z1361⟩,⟨Z2449,(R (R Z7129 u28 28) u98 98),Z2449,Z2449⟩,Z3563⟩,⟨⟨Z538,Z5016,Z538,Z538⟩,⟨(R u65 Z1703 65),(R (R Z5619 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2693,(R (R Z7472 u52 52) u99 99),Z2693,Z2693⟩,Z3762⟩,⟨⟨(R u71 Z751 71),(R (R Z5222 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1984 7),Z5723,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,(R (R Z7761 u28 28) u52 52),Z2914,Z2914⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨Z161,Z4539,Z161,Z161⟩,⟨Z1129,(R Z5379 u90 90),Z1129,Z1129⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6847 u28 28),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3335⟩,⟨⟨(R u71 Z362 71),(R Z4862 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,(R (R Z5518 u32 32) u96 96),Z1391,Z1391⟩,⟨(R u128 (R u108 Z2497 108) 128),Z7189,(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3632⟩,⟨⟨Z621,(R (R Z5083 u84 84) u90 90),Z621,Z621⟩,⟨Z1819,(R (R Z5635 u32 32) u96 96),Z1819,Z1819⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7592 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3823⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5256 u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨(R u121 Z2961 121),(R Z7820 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4185 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4376 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z5311,Z909,Z909⟩,⟨Z2080,Z5850,Z2080,Z2080⟩,(R u121 Z3056 121)⟩,⟨⟨Z270,Z4683,Z270,Z270⟩,⟨Z1195,(R Z5402 u90 90),Z1195,Z1195⟩,⟨(R Z2347 u125 125),(R Z6925 u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3388⟩,⟨⟨(R u65 Z428 65),(R Z4947 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2550 121),(R Z7297 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3675⟩,⟨⟨Z680,(R Z5146 u84 84),Z680,Z680⟩,⟨Z1903,(R Z5656 u100 100),Z1903,Z1903⟩,⟨Z2855,(R (R Z7690 u28 28) u99 99),Z2855,Z2855⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4437 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5346 u32 32) u90 90) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2125 121),(R Z6746 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),(R (R Z5434 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2426,(R Z7017 u99 99),Z2426,Z2426⟩,Z3470⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4985 u32 32) u96 96),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1597,(R (R Z5607 u32 32) u96 96),Z1597,Z1597⟩,⟨(R Z2634 u52 52),(R (R Z7427 u85 85) u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3735⟩,⟨⟨(R u7 Z722 7),(R Z5199 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5696 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2877,(R (R Z7742 u28 28) u98 98),Z2877,Z2877⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4471 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z5363 u90 90),Z1079,Z1079⟩,⟨(R Z2212 u44 44),(R Z6811 u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨Z334,(R (R (R Z4833 u32 32) u76 76) u96 96),Z334,Z334⟩,⟨Z1368,Z5505,Z1368,Z1368⟩,⟨Z2453,(R Z7136 u28 28),Z2453,Z2453⟩,Z3570⟩,⟨⟨(R Z544 u76 76),Z5039,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1723,(R (R Z5623 u32 32) u96 96),Z1723,Z1723⟩,⟨(R Z2714 u84 84),(R (R Z7524 u28 28) u99 99),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3778⟩,⟨⟨Z776,(R (R Z5237 u32 32) u96 96),Z776,Z776⟩,⟨(R u7 Z1992 7),Z5742,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u128 Z2924 128),(R (R Z7768 u28 28) u52 52),(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4559,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5383 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,(R Z6862 u98 98),Z2295,Z2295⟩,Z3351⟩,⟨⟨(R u71 Z366 71),(R Z4870 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5541,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2507,(R Z7217 u28 28),Z2507,Z2507⟩,Z3642⟩,⟨⟨Z631,(R (R (R Z5102 u32 32) u84 84) u96 96),Z631,Z631⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5639 u32 32) u96 96),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2825,(R (R Z7605 u98 98) u99 99),Z2825,Z2825⟩,Z3827⟩,⟨⟨(R u65 Z840 65),Z5266,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2042,Z5803,Z2042,Z2042⟩,⟨Z3018,(R (R Z7825 u52 52) u99 99),Z3018,Z3018⟩,(R (R Z4204 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R Z5323 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2086 57),Z5864,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3060 121)⟩,⟨⟨Z288,(R (R (R Z4738 u32 32) u76 76) u96 96),Z288,Z288⟩,⟨(R Z1207 u32 32),(R Z5410 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2406,(R Z6973 u85 85),Z2406,Z2406⟩,Z3415⟩,⟨⟨Z443,(R (R Z4953 u32 32) u96 96),Z443,Z443⟩,⟨Z1553,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1553,Z1553⟩,⟨Z2570,(R Z7340 u85 85),Z2570,Z2570⟩,Z3691⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5161 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1911,(R Z5665 u100 100),Z1911,Z1911⟩,⟨Z2862,(R Z7696 u28 28),Z2862,Z2862⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4443 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R (R (R Z5350 u32 32) u90 90) u96 96),Z973,Z973⟩,⟨Z2136,Z6759,Z2136,Z2136⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z4793 u76 76) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R (R Z5438 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2431,(R Z7046 u99 99),Z2431,Z2431⟩,Z3505⟩,⟨⟨Z499,(R (R Z4989 u32 32) u96 96),Z499,Z499⟩,⟨(R Z1604 u96 96),(R (R Z5611 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2644,(R (R Z7446 u28 28) u99 99),Z2644,Z2644⟩,Z3750⟩,⟨⟨(R u71 Z736 71),(R Z5204 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1954,(R Z5702 u100 100),Z1954,Z1954⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7747 u28 28) u98 98),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R (R Z3999 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4485 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5370 u90 90),Z1088,Z1088⟩,⟨(R u108 Z2222 108),(R Z6829 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4837 u32 32) u76 76) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,(R (R Z5510 u32 32) u96 96),Z1378,Z1378⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7152 u99 99),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3598⟩,⟨⟨Z551,(R Z5065 u84 84),Z551,Z551⟩,⟨Z1734,(R (R Z5627 u32 32) u96 96),Z1734,Z1734⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7547 u99 99),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3786⟩,⟨⟨(R Z783 u32 32),(R (R Z5241 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1997 7),Z5759,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R (R (R Z7801 u52 52) u98 98) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4607,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R Z5389 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6867 u52 52) u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3357⟩,⟨⟨(R u71 Z370 71),(R Z4904 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z5555,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2516 57),(R Z7254 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3649⟩,⟨⟨Z644,(R (R (R Z5116 u32 32) u84 84) u96 96),Z644,Z644⟩,⟨Z1877,(R (R Z5643 u32 32) u96 96),Z1877,Z1877⟩,⟨Z2829,(R (R Z7616 u52 52) u99 99),Z2829,Z2829⟩,Z3831⟩,⟨⟨(R u65 Z853 65),Z5285,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2050,Z5817,Z2050,Z2050⟩,⟨(R u57 Z3022 57),(R Z7846 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4261 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4311 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z5291,Z875,Z875⟩,⟨Z2059,Z5837,Z2059,Z2059⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4639,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5395 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2334,(R Z6881 u52 52),Z2334,Z2334⟩,Z3376⟩,⟨⟨(R u1 Z398 1),(R Z4914 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z5576,(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R (R Z7270 u52 52) u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩,⟨⟨Z653,(R (R (R Z5121 u32 32) u84 84) u96 96),Z653,Z653⟩,⟨Z1893,(R (R Z5648 u32 32) u96 96),Z1893,Z1893⟩,⟨Z2842,(R (R (R Z7650 u28 28) u52 52) u85 85),Z2842,Z2842⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4427 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z5339 u90 90),Z938,Z938⟩,⟨(R u57 Z2102 57),Z5872,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z293,(R Z4750 u76 76),Z293,Z293⟩,⟨(R Z1231 u84 84),(R Z5415 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2412,(R Z6982 u28 28),Z2412,Z2412⟩,Z3428⟩,⟨⟨Z459,Z4975,Z459,Z459⟩,⟨(R Z1577 u32 32),(R (R Z5600 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2590,(R (R Z7370 u98 98) u99 99),Z2590,Z2590⟩,Z3710⟩,⟨⟨(R u7 Z707 7),(R Z5184 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1922,(R Z5679 u100 100),Z1922,Z1922⟩,⟨Z2868,(R (R Z7716 u52 52) u99 99),Z2868,Z2868⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4453 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5355 u90 90) u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6783 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,Z5462,Z1341,Z1341⟩,⟨Z2444,(R Z7100 u99 99),Z2444,Z2444⟩,Z3524⟩,⟨⟨Z518,Z5005,Z518,Z518⟩,⟨(R u1 Z1674 1),(R (R Z5616 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2663 u99 99),(R Z7463 u98 98),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3759⟩,⟨⟨(R u71 Z746 71),Z5215,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5711,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z2911,(R Z7754 u28 28),Z2911,Z2911⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4511 u100 100),Z141,Z141⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R Z5376 u90 90),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R u108 Z2274 108),(R Z6843 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3326⟩,⟨⟨(R u7 Z343 7),(R (R Z4848 u76 76) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,(R (R Z5515 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u128 Z2488 128),Z7164,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3613⟩,⟨⟨Z599,(R (R Z5078 u84 84) u90 90),Z599,Z599⟩,⟨Z1788,(R (R Z5632 u32 32) u96 96),Z1788,Z1788⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7589 u28 28) u98 98),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3805⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5246 u32 32) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u71 Z2019 71),Z5788,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R (R Z7815 u52 52) u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4322 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,Z5304,Z882,Z882⟩,⟨(R Z2077 u100 100),Z5845,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3047 121)⟩,⟨⟨Z247,Z4662,Z247,Z247⟩,⟨(R Z1177 u85 85),(R Z5399 u90 90),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6899 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3384⟩,⟨⟨(R u65 Z422 65),(R (R Z4924 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2544 121),Z7284,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3671⟩,⟨⟨(R u30 Z664 30),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1899,(R (R Z5652 u32 32) u96 96),Z1899,Z1899⟩,⟨Z2851,(R (R Z7685 u52 52) u85 85),Z2851,Z2851⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4434 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R (R Z5343 u32 32) u90 90) u96 96),Z961,Z961⟩,⟨(R u121 Z2119 121),(R Z6741 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u128 (R u108 Z3114 108) 128)⟩,⟨⟨(R u7 Z304 7),(R (R Z4758 u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1235,Z1235⟩,⟨Z2418,(R Z6996 u28 28),Z2418,Z2418⟩,Z3443⟩,⟨⟨Z484,(R (R Z4982 u32 32) u96 96),Z484,Z484⟩,⟨Z1592,(R (R Z5604 u32 32) u96 96),Z1592,Z1592⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7413 u28 28),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3716⟩,⟨⟨(R u7 Z716 7),(R Z5191 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,(R Z5688 u100 100),Z1928,Z1928⟩,⟨Z2874,(R Z7738 u28 28),Z2874,Z2874⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4460 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5360 u90 90) u100 100),Z1046,Z1046⟩,⟨Z2189,(R Z6796 u28 28),Z2189,Z2189⟩,Z3257⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z5498,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2450,(R (R Z7130 u28 28) u99 99),Z2450,Z2450⟩,Z3564⟩,⟨⟨(R Z540 u76 76),Z5018,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5620 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2694,(R Z7491 u28 28),Z2694,Z2694⟩,Z3763⟩,⟨⟨Z758,Z5229,Z758,Z758⟩,⟨(R u7 Z1986 7),Z5729,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u128 Z2921 128),(R Z7762 u28 28),(R u128 Z2921 128),(R u128 Z2921 128)⟩,(R Z4049 u84 84)⟩⟩,⟨⟨⟨Z162,Z4542,Z162,Z162⟩,⟨(R u7 Z1132 7),(R Z5380 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z6856 u98 98) u99 99),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3337⟩,⟨⟨(R u71 Z363 71),(R Z4863 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R (R Z5519 u32 32) u96 96),Z1392,Z1392⟩,⟨(R u108 Z2498 108),(R Z7192 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3633⟩,⟨⟨Z623,(R (R Z5084 u84 84) u90 90),Z623,Z623⟩,⟨Z1822,(R (R Z5636 u32 32) u96 96),Z1822,Z1822⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z7594 u28 28),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,Z3824⟩,⟨⟨(R u1 Z814 1),(R Z5257 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2035,Z5796,Z2035,Z2035⟩,⟨(R u121 Z2962 121),(R (R Z7821 u52 52) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4380,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5314 u32 32) u90 90) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2081 u100 100),Z5851,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3057 121)⟩,⟨⟨Z272,Z4711,Z272,Z272⟩,⟨Z1201,(R Z5407 u90 90),Z1201,Z1201⟩,⟨Z2401,(R Z6936 u28 28),Z2401,Z2401⟩,Z3390⟩,⟨⟨(R u65 Z430 65),(R Z4948 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2551 121),(R Z7300 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3677⟩,⟨⟨Z683,(R Z5147 u84 84),Z683,Z683⟩,⟨Z1905,(R Z5659 u100 100),Z1905,Z1905⟩,⟨Z2856,(R Z7692 u28 28),Z2856,Z2856⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4439 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5347 u32 32) u90 90) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2126 121),(R Z6754 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3211⟩,⟨⟨(R u71 Z318 71),(R Z4778 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R (R Z5435 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2428,(R (R Z7020 u52 52) u99 99),Z2428,Z2428⟩,Z3471⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4986 u32 32) u96 96),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1601 u96 96),(R (R Z5608 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2635 u52 52),(R Z7434 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3737⟩,⟨⟨(R u7 Z723 7),(R Z5200 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5698 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2878,(R (R Z7743 u28 28) u98 98),Z2878,Z2878⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4472 u100 100),Z88,Z88⟩,⟨(R u30 Z1081 30),(R Z5365 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u108 Z2216 108),(R Z6816 u52 52),(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4834 u32 32) u76 76) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,Z5506,Z1369,Z1369⟩,⟨Z2454,(R (R Z7145 u98 98) u99 99),Z2454,Z2454⟩,Z3572⟩,⟨⟨Z545,Z5046,Z545,Z545⟩,⟨Z1724,(R (R Z5624 u32 32) u96 96),Z1724,Z1724⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7526 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3780⟩,⟨⟨(R Z779 u32 32),(R (R Z5238 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1993 7),Z5750,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2927 u118 118),(R (R Z7769 u98 98) u99 99),(R Z2927 u118 118),(R Z2927 u118 118)⟩,Z4110⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4579,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1141 7),(R Z5384 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2306,(R Z6863 u99 99),Z2306,Z2306⟩,Z3352⟩,⟨⟨(R u71 Z367 71),(R Z4883 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5547,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),(R (R Z7249 u28 28) u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨Z632,(R Z5106 u84 84),Z632,Z632⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5640 u32 32) u96 96),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2826,(R Z7607 u98 98),Z2826,Z2826⟩,Z3828⟩,⟨⟨(R u65 Z845 65),Z5267,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2044,Z5806,Z2044,Z2044⟩,⟨(R u57 Z3019 57),(R (R Z7830 u52 52) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5326 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z5866,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3069⟩,⟨⟨Z289,(R Z4744 u76 76),Z289,Z289⟩,⟨Z1212,(R Z5411 u90 90),Z1212,Z1212⟩,⟨Z2407,(R (R Z6975 u85 85) u99 99),Z2407,Z2407⟩,Z3422⟩,⟨⟨Z452,Z4959,Z452,Z452⟩,⟨Z1566,(R (R (R Z5596 u32 32) u96 96) u100 100),Z1566,Z1566⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7343 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3692⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5172 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1914,(R Z5669 u100 100),Z1914,Z1914⟩,⟨Z2863,(R (R Z7705 u98 98) u99 99),Z2863,Z2863⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4445 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R (R (R Z5351 u32 32) u90 90) u96 96),Z976,Z976⟩,⟨Z2145,(R Z6762 u52 52),Z2145,Z2145⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R Z4794 u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1282 u90 90),(R (R Z5439 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2434,(R Z7058 u28 28),Z2434,Z2434⟩,Z3512⟩,⟨⟨Z500,(R (R Z4990 u32 32) u96 96),Z500,Z500⟩,⟨Z1659,(R (R Z5612 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2646,(R Z7448 u28 28),Z2646,Z2646⟩,Z3754⟩,⟨⟨(R u71 Z739 71),(R Z5207 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z5704 u100 100),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7749 u28 28) u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4487 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1090 30),(R Z5371 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u108 Z2225 108),(R Z6832 u99 99),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨(R u7 Z339 7),(R (R Z4838 u76 76) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,(R (R Z5511 u32 32) u96 96),Z1379,Z1379⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7153 u99 99),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3603⟩,⟨⟨Z557,(R Z5066 u84 84),Z557,Z557⟩,⟨Z1735,(R (R Z5628 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2719,(R Z7564 u52 52),Z2719,Z2719⟩,Z3787⟩,⟨⟨Z788,(R (R Z5242 u32 32) u96 96),Z788,Z788⟩,⟨(R u71 Z2007 71),Z5775,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z7803 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4138 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z194,Z4619,Z194,Z194⟩,⟨(R u7 Z1148 7),(R Z5390 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6868 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3359⟩,⟨⟨Z386,(R (R Z4905 u84 84) u90 90),Z386,Z386⟩,⟨Z1447,Z5556,Z1447,Z1447⟩,⟨(R u57 Z2518 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨Z646,(R (R (R Z5117 u32 32) u84 84) u96 96),Z646,Z646⟩,⟨Z1879,(R (R Z5644 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2830,(R Z7630 u52 52),Z2830,Z2830⟩,Z3833⟩,⟨⟨(R Z859 u85 85),Z5287,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z2052,Z5820,Z2052,Z2052⟩,⟨(R u57 Z3029 57),Z7847,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4317 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z877,Z5292,Z877,Z877⟩,⟨Z2070,Z5842,Z2070,Z2070⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4647,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5396 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,(R Z6883 u52 52),Z2336,Z2336⟩,Z3378⟩,⟨⟨(R u65 Z415 65),(R Z4916 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5584,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z7273 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩,⟨⟨Z654,(R (R (R Z5123 u32 32) u84 84) u96 96),Z654,Z654⟩,⟨Z1894,(R (R Z5649 u32 32) u96 96),Z1894,Z1894⟩,⟨Z2843,(R (R Z7667 u85 85) u99 99),Z2843,Z2843⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4429 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100),Z940,Z940⟩,⟨(R u121 Z2112 121),(R Z6724 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z294,(R (R Z4751 u76 76) u84 84),Z294,Z294⟩,⟨(R Z1232 u96 96),(R Z5416 u90 90),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2413,(R Z6985 u99 99),Z2413,Z2413⟩,Z3430⟩,⟨⟨Z461,(R (R (R Z4979 u32 32) u96 96) u100 100),Z461,Z461⟩,⟨Z1579,(R (R Z5601 u32 32) u96 96),Z1579,Z1579⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z7375 u52 52) u98 98),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3712⟩,⟨⟨(R u7 Z710 7),(R Z5186 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1923,(R Z5680 u100 100),Z1923,Z1923⟩,⟨Z2869,(R (R Z7733 u28 28) u98 98),Z2869,Z2869⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4455 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,(R (R Z5356 u90 90) u100 100),Z1030,Z1030⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6784,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4826 u32 32) u76 76) u96 96) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,Z5479,Z1355,Z1355⟩,⟨Z2446,(R Z7118 u28 28),Z2446,Z2446⟩,Z3545⟩,⟨⟨Z519,Z5009,Z519,Z519⟩,⟨(R u1 Z1675 1),(R (R Z5617 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2664 u99 99),(R (R Z7466 u52 52) u98 98),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3760⟩,⟨⟨(R u71 Z748 71),Z5218,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1977,Z5715,Z1977,Z1977⟩,⟨(R u128 Z2912 128),(R Z7756 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨Z157,Z4523,Z157,Z157⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5377 u90 90),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R u108 Z2280 108),(R Z6845 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3328⟩,⟨⟨(R u7 Z344 7),(R Z4852 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R (R Z5516 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2489,Z7175,Z2489,Z2489⟩,Z3620⟩,⟨⟨Z609,(R (R Z5080 u84 84) u90 90),Z609,Z609⟩,⟨Z1790,(R (R Z5633 u32 32) u96 96),Z1790,Z1790⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7590 u28 28) u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3806⟩,⟨⟨(R Z808 u96 96),(R Z5250 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u71 Z2023 71),Z5790,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R (R Z7817 u52 52) u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4371 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z883,Z5308,Z883,Z883⟩,⟨(R Z2078 u100 100),Z5846,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3048 121)⟩,⟨⟨Z268,Z4663,Z268,Z268⟩,⟨Z1182,(R Z5400 u90 90),Z1182,Z1182⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6920 u85 85),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3385⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2547 121),Z7294,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩,⟨⟨(R u30 Z666 30),(R Z5140 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1900,(R Z5653 u100 100),Z1900,Z1900⟩,⟨Z2852,(R Z7688 u28 28),Z2852,Z2852⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4435 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5344 u32 32) u90 90) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2121 121),Z6743,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z3115 128)⟩,⟨⟨(R u7 Z305 7),(R (R Z4762 u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R (R Z5432 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2423,(R (R Z6999 u28 28) u52 52),Z2423,Z2423⟩,Z3446⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4983 u32 32) u96 96),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1594,(R (R Z5605 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2613,(R Z7416 u99 99),Z2613,Z2613⟩,Z3719⟩,⟨⟨(R u7 Z719 7),(R Z5193 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,(R Z5691 u100 100),Z1931,Z1931⟩,⟨Z2875,(R (R Z7739 u28 28) u52 52),Z2875,Z2875⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4463 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5361 u90 90) u100 100),Z1076,Z1076⟩,⟨Z2207,(R Z6808 u28 28),Z2207,Z2207⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),Z5501,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2451,(R Z7132 u28 28),Z2451,Z2451⟩,Z3566⟩,⟨⟨(R Z541 u76 76),Z5020,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1706 u98 98) u99 99),(R (R Z5621 u32 32) u96 96),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2703,(R Z7512 u28 28),Z2703,Z2703⟩,Z3775⟩,⟨⟨Z765,(R (R (R Z5235 u32 32) u96 96) u100 100),Z765,Z765⟩,⟨(R u7 Z1987 7),Z5736,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u128 Z2922 128),(R (R Z7766 u28 28) u52 52),(R u128 Z2922 128),(R u128 Z2922 128)⟩,Z4068⟩⟩,⟨⟨⟨Z163,Z4551,Z163,Z163⟩,⟨(R u7 Z1135 7),(R Z5381 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6860 u98 98),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3339⟩,⟨⟨(R u71 Z364 71),(R Z4865 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R (R Z5520 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z7195 u99 99),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3635⟩,⟨⟨Z628,(R (R Z5087 u84 84) u90 90),Z628,Z628⟩,⟨Z1825,(R (R Z5637 u32 32) u96 96),Z1825,Z1825⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R Z7595 u28 28) u52 52),(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩,Z3825⟩,⟨⟨(R u1 Z817 1),Z5260,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2036,Z5799,Z2036,Z2036⟩,⟨(R u121 Z2963 121),(R Z7822 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4412,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5318 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2082 u100 100),Z5852,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z3058 121)⟩,⟨⟨Z286,Z4727,Z286,Z286⟩,⟨(R Z1203 u32 32),(R Z5408 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2402,(R Z6939 u99 99),Z2402,Z2402⟩,Z3412⟩,⟨⟨(R u65 Z431 65),(R Z4949 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2556,(R Z7322 u28 28),Z2556,Z2556⟩,Z3689⟩,⟨⟨Z689,(R Z5149 u84 84),Z689,Z689⟩,⟨Z1908,(R Z5661 u100 100),Z1908,Z1908⟩,⟨Z2857,(R Z7694 u28 28),Z2857,Z2857⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4440 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R (R (R Z5348 u32 32) u90 90) u96 96),Z969,Z969⟩,⟨(R u121 Z2128 121),(R Z6756 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3231⟩,⟨⟨(R u71 Z319 71),(R Z4783 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R (R Z5436 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2429,(R Z7034 u52 52),Z2429,Z2429⟩,Z3472⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4987 u32 32) u96 96),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1602 u96 96),(R (R Z5609 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2638 u52 52),(R Z7437 u99 99),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3738⟩,⟨⟨(R u7 Z725 7),(R Z5201 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5699 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2888,(R (R Z7745 u28 28) u98 98),Z2888,Z2888⟩,(R (R (R Z3997 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4478 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5366 u90 90),Z1082,Z1082⟩,⟨(R u108 Z2219 108),(R (R Z6819 u28 28) u85 85),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,Z5508,Z1372,Z1372⟩,⟨Z2463,(R Z7147 u98 98),Z2463,Z2463⟩,Z3575⟩,⟨⟨Z547,(R (R (R Z5060 u32 32) u84 84) u96 96),Z547,Z547⟩,⟨Z1726,(R (R Z5625 u32 32) u96 96),Z1726,Z1726⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7528 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3782⟩,⟨⟨Z780,(R (R Z5239 u32 32) u96 96),Z780,Z780⟩,⟨(R u7 Z1995 7),Z5751,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R (R Z7798 u98 98) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4587,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1143 7),(R Z5386 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2308,(R Z6864 u99 99),Z2308,Z2308⟩,Z3353⟩,⟨⟨(R u71 Z368 71),(R Z4886 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5550,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R (R Z7250 u28 28) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩,⟨⟨Z635,(R Z5111 u84 84),Z635,Z635⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5641 u32 32) u96 96),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2827,(R (R Z7610 u52 52) u98 98),Z2827,Z2827⟩,Z3829⟩,⟨⟨(R u65 Z847 65),Z5277,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2047,Z5815,Z2047,Z2047⟩,⟨(R u57 Z3020 57),(R (R Z7832 u52 52) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R (R Z5327 u32 32) u90 90) u96 96),Z917,Z917⟩,⟨(R u57 Z2093 57),Z5868,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3071⟩,⟨⟨Z290,(R Z4745 u76 76),Z290,Z290⟩,⟨Z1224,(R Z5412 u90 90),Z1224,Z1224⟩,⟨Z2408,(R Z6976 u85 85),Z2408,Z2408⟩,Z3424⟩,⟨⟨Z453,(R (R Z4966 u32 32) u96 96),Z453,Z453⟩,⟨Z1571,(R (R (R Z5597 u32 32) u96 96) u100 100),Z1571,Z1571⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7354 u28 28) u98 98),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3696⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5176 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1919,(R Z5670 u100 100),Z1919,Z1919⟩,⟨Z2864,(R Z7707 u98 98),Z2864,Z2864⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4447 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R (R Z5352 u90 90) u100 100),Z982,Z982⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6769 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z324 71),(R (R Z4796 u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 Z1293 30),(R (R Z5440 u32 32) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2438,(R Z7072 u28 28),Z2438,Z2438⟩,Z3517⟩,⟨⟨Z503,(R Z4995 u100 100),Z503,Z503⟩,⟨(R u1 Z1663 1),(R (R Z5613 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u99 99),(R Z7450 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3756⟩,⟨⟨(R u71 Z740 71),(R (R Z5209 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5705 u100 100),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7751 u28 28) u99 99),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4499 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z5372 u90 90),Z1114,Z1114⟩,⟨(R Z2241 u99 99),(R Z6839 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3317⟩,⟨⟨(R u7 Z340 7),(R (R Z4841 u76 76) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R (R Z5512 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u108 Z2485 108),(R Z7155 u99 99),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3608⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5072 u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1767,(R (R Z5629 u32 32) u96 96),Z1767,Z1767⟩,⟨Z2735,(R (R Z7568 u28 28) u85 85),Z2735,Z2735⟩,Z3789⟩,⟨⟨Z799,(R (R Z5243 u32 32) u96 96),Z799,Z799⟩,⟨(R u71 Z2012 71),Z5777,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),(R (R Z7806 u52 52) u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4623,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5392 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6869,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3372⟩,⟨⟨Z387,(R (R (R Z4908 u32 32) u84 84) u96 96),Z387,Z387⟩,⟨(R u30 Z1449 30),Z5563,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u57 Z2521 57),(R Z7256 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3653⟩,⟨⟨Z647,(R (R (R Z5118 u32 32) u84 84) u96 96),Z647,Z647⟩,⟨Z1883,(R (R Z5645 u32 32) u96 96),Z1883,Z1883⟩,⟨Z2832,(R (R Z7636 u85 85) u99 99),Z2832,Z2832⟩,Z3835⟩,⟨⟨Z864,Z5288,Z864,Z864⟩,⟨Z2053,Z5821,Z2053,Z2053⟩,⟨(R u57 Z3030 57),(R Z7848 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4263 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4318 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z878,Z5296,Z878,Z878⟩,⟨Z2071,Z5843,Z2071,Z2071⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4654,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5397 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2339,(R Z6891 u28 28),Z2339,Z2339⟩,Z3380⟩,⟨⟨(R u65 Z418 65),(R Z4917 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),Z5585,(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R Z7275 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩,⟨⟨Z657,(R (R (R Z5124 u32 32) u84 84) u96 96),Z657,Z657⟩,⟨Z1897,(R (R Z5650 u32 32) u96 96),Z1897,Z1897⟩,⟨Z2848,(R (R Z7668 u85 85) u99 99),Z2848,Z2848⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4431 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z954,(R (R (R Z5341 u32 32) u90 90) u96 96),Z954,Z954⟩,⟨(R u121 Z2115 121),(R Z6738 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u128 (R u108 Z3103 108) 128)⟩,⟨⟨Z295,(R (R (R Z4752 u76 76) u84 84) u90 90),Z295,Z295⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5417 u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2415,(R (R Z6993 u28 28) u98 98),Z2415,Z2415⟩,Z3437⟩,⟨⟨Z462,(R (R Z4980 u32 32) u96 96),Z462,Z462⟩,⟨Z1590,(R (R Z5602 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7378 u99 99),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3713⟩,⟨⟨(R u7 Z713 7),(R Z5187 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,(R Z5684 u100 100),Z1924,Z1924⟩,⟨Z2872,(R (R Z7734 u28 28) u99 99),Z2872,Z2872⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4458 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z5358 u90 90) u100 100),Z1032,Z1032⟩,⟨(R u108 Z2166 108),(R Z6786 u99 99),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,Z5480,Z1358,Z1358⟩,⟨Z2448,(R Z7121 u99 99),Z2448,Z2448⟩,Z3550⟩,⟨⟨Z535,Z5015,Z535,Z535⟩,⟨Z1680,(R (R Z5618 u32 32) u96 96),Z1680,Z1680⟩,⟨(R Z2665 u99 99),(R Z7469 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3761⟩,⟨⟨(R u71 Z749 71),Z5221,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1981 7),Z5719,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 Z2913 128),(R Z7760 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z160,Z4527,Z160,Z160⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5378 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6846 u28 28) u52 52),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3333⟩,⟨⟨(R u71 Z361 71),(R Z4856 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,(R (R Z5517 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u128 Z2490 128),(R Z7178 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3627⟩,⟨⟨Z620,(R (R Z5081 u84 84) u90 90),Z620,Z620⟩,⟨Z1791,(R (R Z5634 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2757,(R Z7591 u28 28),Z2757,Z2757⟩,Z3808⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5251 u100 100),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z2024 u99 99),Z5793,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2957 121),(R Z7818 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4173 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4374 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5309,Z897,Z897⟩,⟨(R Z2079 u100 100),Z5847,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z3055 121)⟩,⟨⟨Z269,Z4671,Z269,Z269⟩,⟨Z1189,(R Z5401 u90 90),Z1189,Z1189⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6922 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R u65 Z427 65),(R Z4946 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2548 121),(R Z7295 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3674⟩,⟨⟨Z679,(R Z5144 u84 84),Z679,Z679⟩,⟨Z1902,(R Z5655 u100 100),Z1902,Z1902⟩,⟨Z2854,(R (R Z7689 u28 28) u98 98),Z2854,Z2854⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4436 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5345 u32 32) u90 90) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2123 121),Z6745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 (R u108 Z3116 108) 128)⟩,⟨⟨(R u7 Z315 7),(R (R Z4768 u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),(R (R Z5433 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2425,(R Z7000 u28 28),Z2425,Z2425⟩,Z3469⟩,⟨⟨(R Z488 u76 76),(R (R Z4984 u32 32) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1595,(R (R Z5606 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2632,Z7418,Z2632,Z2632⟩,Z3733⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,(R Z5692 u100 100),Z1937,Z1937⟩,⟨Z2876,(R (R (R Z7741 u28 28) u98 98) u99 99),Z2876,Z2876⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4467 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1078 30),(R (R Z5362 u90 90) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2210 u44 44),(R Z6810 u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z5502,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2452,(R (R Z7135 u28 28) u52 52),Z2452,Z2452⟩,Z3568⟩,⟨⟨(R Z543 u76 76),Z5037,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1714,(R (R Z5622 u32 32) u96 96),Z1714,Z1714⟩,⟨(R Z2713 u100 100),(R Z7522 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3776⟩,⟨⟨Z771,(R (R Z5236 u32 32) u96 96),Z771,Z771⟩,⟨(R u7 Z1990 7),Z5741,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2923,(R Z7767 u28 28),Z2923,Z2923⟩,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨⟨Z164,Z4555,Z164,Z164⟩,⟨(R u7 Z1137 7),(R Z5382 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z6861 u52 52) u98 98),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3341⟩,⟨⟨(R u71 Z365 71),(R Z4867 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5531 u100 100),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u128 Z2500 128),(R Z7205 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3641⟩,⟨⟨Z629,(R (R (R Z5089 u32 32) u84 84) u96 96),Z629,Z629⟩,⟨Z1831,(R (R Z5638 u32 32) u96 96),Z1831,Z1831⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z7596 u28 28),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩,Z3826⟩,⟨⟨(R u1 Z823 1),Z5261,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2041,Z5800,Z2041,Z2041⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7824 u99 99),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4421 u32 32) u96 96) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5320 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2083,Z5861,Z2083,Z2083⟩,(R u121 Z3059 121)⟩,⟨⟨Z287,(R Z4736 u76 76),Z287,Z287⟩,⟨Z1205,(R Z5409 u90 90),Z1205,Z1205⟩,⟨Z2404,(R Z6961 u28 28),Z2404,Z2404⟩,Z3413⟩,⟨⟨Z440,(R Z4951 u90 90),Z440,Z440⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R (R Z5594 u32 32) u96 96) u100 100),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2560,(R Z7338 u85 85),Z2560,Z2560⟩,Z3690⟩,⟨⟨(R Z699 u94 94),(R Z5153 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1909,(R Z5662 u100 100),Z1909,Z1909⟩,⟨Z2858,(R (R Z7695 u28 28) u52 52),Z2858,Z2858⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4442 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R (R (R Z5349 u32 32) u90 90) u96 96),Z971,Z971⟩,⟨Z2131,(R Z6757 u99 99),Z2131,Z2131⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4786 u32 32) u76 76) u90 90) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),(R (R Z5437 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2430,(R Z7043 u28 28),Z2430,Z2430⟩,Z3498⟩,⟨⟨Z496,(R (R Z4988 u32 32) u96 96),Z496,Z496⟩,⟨(R Z1603 u96 96),(R (R Z5610 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2643,(R (R Z7445 u28 28) u98 98),Z2643,Z2643⟩,Z3739⟩,⟨⟨(R u71 Z733 71),(R Z5202 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5701 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z7746 u28 28) u52 52) u98 98),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R (R Z3998 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4482 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5369 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u108 Z2221 108),(R (R Z6822 u85 85) u99 99),(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1374,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1374,Z1374⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7150 u52 52) u98 98),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3579⟩,⟨⟨Z548,(R Z5063 u84 84),Z548,Z548⟩,⟨Z1729,(R (R Z5626 u32 32) u96 96),Z1729,Z1729⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z7529 u28 28) u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3784⟩,⟨⟨(R Z782 u32 32),(R (R Z5240 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u7 Z1996 7),Z5752,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R (R Z7800 u98 98) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4595,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R Z5387 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,(R Z6866 u99 99),Z2310,Z2310⟩,Z3355⟩,⟨⟨(R u71 Z369 71),(R Z4893 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5553,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u57 Z2515 57),(R Z7252 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3647⟩,⟨⟨Z641,(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100),Z641,Z641⟩,⟨Z1871,(R (R Z5642 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2828,(R Z7613 u99 99),Z2828,Z2828⟩,Z3830⟩,⟨⟨(R u65 Z851 65),Z5284,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2048,Z5816,Z2048,Z2048⟩,⟨(R u57 Z3021 57),(R Z7840 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4425 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z919,(R Z5334 u90 90),Z919,Z919⟩,⟨(R u57 Z2095 57),Z5869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z291,(R Z4746 u76 76),Z291,Z291⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5413 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2409,(R Z6979 u85 85),Z2409,Z2409⟩,Z3425⟩,⟨⟨Z454,Z4969,Z454,Z454⟩,⟨Z1572,(R (R Z5598 u32 32) u96 96),Z1572,Z1572⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7357 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3707⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5182 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1920,(R Z5672 u100 100),Z1920,Z1920⟩,⟨Z2865,(R (R Z7710 u52 52) u98 98),Z2865,Z2865⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4450 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5353 u90 90) u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6771 u98 98),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u71 Z325 71),(R (R Z4798 u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 Z1305 30),(R (R Z5441 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2439,(R Z7075 u99 99),Z2439,Z2439⟩,Z3519⟩,⟨⟨Z514,(R Z4997 u100 100),Z514,Z514⟩,⟨(R u1 Z1666 1),(R (R Z5614 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R (R Z7451 u28 28) u52 52),Z2661,Z2661⟩,Z3757⟩,⟨⟨(R u71 Z742 71),(R Z5210 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5706 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 Z2909 128),(R (R (R Z7752 u28 28) u52 52) u99 99),(R u128 Z2909 128),(R u128 Z2909 128)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4506 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5374 u90 90),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u108 Z2269 108),(R (R Z6840 u28 28) u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3319⟩,⟨⟨(R u7 Z341 7),(R (R Z4842 u76 76) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R (R Z5513 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u128 (R u108 Z2486 108) 128),(R (R Z7156 u52 52) u99 99),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3610⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1773,(R (R Z5630 u32 32) u96 96),Z1773,Z1773⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7578 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3801⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5244 u32 32) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u71 Z2013 71),Z5786,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z7809 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4627,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5393 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6875,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R u1 Z389 1),(R Z4910 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,Z5565,Z1461,Z1461⟩,⟨(R u57 Z2522 57),(R (R Z7265 u98 98) u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3654⟩,⟨⟨Z651,(R (R (R Z5119 u32 32) u84 84) u96 96),Z651,Z651⟩,⟨Z1885,(R (R Z5646 u32 32) u96 96),Z1885,Z1885⟩,⟨Z2833,(R (R (R Z7644 u28 28) u85 85) u98 98),Z2833,Z2833⟩,Z3837⟩,⟨⟨Z866,Z5289,Z866,Z866⟩,⟨Z2055,Z5827,Z2055,Z2055⟩,⟨(R u57 Z3031 57),(R Z7852 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28540 ok28540)
