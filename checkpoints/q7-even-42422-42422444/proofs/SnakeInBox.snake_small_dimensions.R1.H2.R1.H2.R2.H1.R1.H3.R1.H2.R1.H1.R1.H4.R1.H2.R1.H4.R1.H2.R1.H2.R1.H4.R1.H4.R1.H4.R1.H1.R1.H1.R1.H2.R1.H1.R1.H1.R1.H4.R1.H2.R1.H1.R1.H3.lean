import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s39643 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7969741119849947774998) (lf 90117)) (node (lf 100617059360931) (lf 1035922479140667416) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023060679) (lf 7379562420672666271798) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859683) (lf 15033253984) (lf 1859683) (lf 1859683))) (node (node (lf 42334217805837) (lf 3506539) (lf 828759099197227040) (lf 42334217805837)) (node (lf 7449468967) (lf 123152416636952) (lf 7449468967) (lf 7449468967)) (node (lf 15906480325) (lf 105565599039546) (lf 15906480325) (lf 15906480325)) (node (lf 7047274569) (lf 7453115184498247565320) (lf 7047274569) (lf 7047274569))) (node (node (lf 14161240211) (lf 819749693805658123) (lf 7969786164642314584102) (lf 14161240211)) (node (lf 105015642841255) (lf 7822320292945868685340) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832836821) (lf 963875880890449984) (lf 14832836821) (lf 14832836821)) (node (lf 679987) (lf 7969759126551875895304) (lf 679987) (lf 679987))) (node (node (lf 6375612447) (lf 1026937272601968724) (lf 999903583229689918) (lf 6375612447)) (node (lf 869299194036617376) (lf 7822284272944942678060) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1008925627905638600) (lf 117661435084876) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227907) (lf 8560009903114404757516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3342663) (lf 972878684648833046) (lf 1335435)) (node (lf 7046832165) (lf 1008908577555300376) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745221) (lf 8265060179407863906358) (lf 57730333745221) (lf 57730333745221)) (node (lf 107598678076773038304034852) (lf 15435956326) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 253963) (lf 3424633) (lf 8560172043696106668064) (lf 253963)) (node (lf 7583703087) (lf 16643981336) (lf 7583703087) (lf 7583703087)) (node (lf 1827023) (lf 954865383100809274) (lf 1827023) (lf 1827023)) (node (lf 136355080093924) (lf 8191029983444245594120) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 84023517546408279781031942) (lf 918834388602028086) (lf 7969885243834116915238) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 8486457122796149047324) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610110881943) (lf 8265060189303468556360) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 972878683709308936) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 1026943869671735392) (lf 1044957171689521246) (lf 1318945)) (node (lf 13624729795) (lf 8265060173910305767468) (lf 13624729795) (lf 13624729795)) (node (lf 6510321749) (lf 1117004865827897420) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 7010555458514021908492) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3473749) (lf 8560289131788860375062) (lf 1155205)) (node (lf 783720904639398026) (lf 12885426200) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13490495625) (lf 963870382929657910) (lf 13490495625) (lf 13490495625)) (node (lf 108203214782563847118798886) (lf 747685507328426016) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433759) (lf 94560952975371) (lf 855777391849848868) (lf 1433759)) (node (lf 1466419) (lf 7527091322972686172188) (lf 1466419) (lf 1466419)) (node (lf 1008919579920498832) (lf 12483117114) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 7584194605) (lf 7010483398720960593928) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269787) (lf 12483387450) (lf 7969849217236121141290) (lf 1269787)) (node (lf 4094009373) (lf 123155772080156) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882133) (lf 963880278936961096) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956299961) (lf 7969885227341442498568) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 106113677910173) (lf 1106026) (lf 8191246189211708604484) (lf 106113677910173)) (node (lf 97926681079912863791333380) (lf 963864885371519020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 1026937270387376212) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 8781541968785162420236) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 855785094605422618) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 963886874261880856) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198019) (lf 126456051843126) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266394310) (lf 122058139672670) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456905) (lf 125353654517784) (lf 972881979022753828) (lf 11879456905)) (node (lf 30239992635415) (lf 837755299711893532) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134467) (lf 918839884214009920) (lf 14430134467) (lf 14430134467)) (node (lf 16040706222) (lf 1044909887320260616) (lf 16040706222) (lf 16040706222))) (node (node (lf 33537319477261) (lf 13422911560) (lf 8781505959779352690736) (lf 33537319477261)) (node (lf 1581121) (lf 8486322023603420708908) (lf 1581121) (lf 1581121)) (node (lf 66526963769369) (lf 1117002666804641864) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007709) (lf 828744804203675660) (lf 1007709) (lf 1007709))) (node (node (lf 6644097059) (lf 963856087935844376) (lf 8781695136252470034526) (lf 6644097059)) (node (lf 7822338331541218279556) (lf 94565517049900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401323098144) (lf 1026938370301657174) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162411) (lf 7969714098252183502870) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3473729) (lf 828755799991205910) (lf 548883)) (node (lf 819750800901554310) (lf 11543085080) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7896134315035445444742) (lf 8265006136212335362102) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181492323) (lf 1035953266137808996) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293082253) (lf 3408241) (lf 855785095008075808) (lf 95118293082253)) (node (lf 12819243183) (lf 1035953265466703896) (lf 12819243183) (lf 12819243183)) (node (lf 121509793800333) (lf 109963645616186) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500738633) (lf 5682272789415183171592) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1745053) (lf 900814488306286603) (lf 882806693175001126) (lf 1745053)) (node (lf 9076653869361651925142) (lf 900805694495195164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1008911877164236864) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 828759097586614280) (lf 2023603) (lf 2023603))) (node (node (lf 6375596055) (lf 14228217940) (lf 972885284000301124) (lf 6375596055)) (node (lf 1153027619828400288) (lf 8486367059599694495788) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1117015867454554312) (lf 1008918474234003532) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3482023) (lf 972854491231846412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3195211) (lf 7305766419586253045782) (lf 1597603)) (node (lf 1333122667527847944) (lf 102262098051096) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 12101532535098123534404) (lf 112162400469046) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 130307766132933) (lf 16643981418) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81605370723245044590002182) (lf 3539321) (lf 8191327234213792120864) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 7379472334386467536924) (lf 4362477585) (lf 4362477585)) (node (lf 16040714443) (lf 963872582355566650) (lf 16040714443) (lf 16040714443)) (node (lf 136355080077512) (lf 6493947543058389352456) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 963857191810515078) (lf 963870384875814966) (lf 8560262118987189125158) (lf 963857191810515078)) (node (lf 105015911276715) (lf 116558702215196) (lf 105015911276715) (lf 105015911276715)) (node (lf 118211661586583) (lf 9150503904843137646664) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 7231979435594699227144) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888220177) (lf 15033171979) (lf 7969876249829001691198) (lf 18143888220177)) (node (lf 15235375299) (lf 9150503889449974857772) (lf 15235375299) (lf 15235375299)) (node (lf 6241820701) (lf 8412679184486756958292) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 7969786150348663422988) (lf 3211535) (lf 3211535)))) (node (node (node (lf 73735) (lf 3178841) (lf 891797393312612378) (lf 73735)) (node (lf 1417261) (lf 1008916274136809496) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 8412724203990356328502) (lf 15638143177) (lf 15638143177)) (node (lf 128108608643239) (lf 972865488697360416) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187857) (lf 102263909990424) (lf 101166881308708) (lf 1187857)) (node (lf 1499315) (lf 8412535038512355262492) (lf 1499315) (lf 1499315)) (node (lf 123158994157712) (lf 7896107289032050409536) (lf 123158994157712) (lf 123158994157712)) (node (lf 15906676941) (lf 8191075019440519381000) (lf 15906676941) (lf 15906676941))) (node (node (lf 102815008792731) (lf 963875879145439243) (lf 8560181056392919564330) (lf 102815008792731)) (node (lf 34638576148527) (lf 85769424027676) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287348761) (lf 123158724870216) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956185305) (lf 8191264170624869285896) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 123705863938193) (lf 917515) (lf 8191327254005001420868) (lf 123705863938193)) (node (lf 125907571876035) (lf 8412724198492798189612) (lf 125907571876035) (lf 125907571876035)) (node (lf 1576312102153994270) (lf 1035944469642133588) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3244315) (lf 6272586621870053474326) (lf 3244315) (lf 3244315)))) (node (node (node (lf 109960357789828) (lf 3424613) (lf 747685501624156192) (lf 109960357789828)) (node (lf 1062946280693907596) (lf 116555346771992) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 42336231399437) (lf 12214730806) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 999906877670932548) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1450129) (lf 136348502523928) (lf 891820483057057828) (lf 1450129)) (node (lf 11437512784544503578662) (lf 7379562406379015110684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 7896161332227578953792) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171752) (lf 828753600028393480) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10478164998020038606860) (lf 963882476215304203) (lf 8560172052492199690288) (lf 10478164998020038606860)) (node (lf 1441187619047702560) (lf 7379535393577343860780) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 103972048137830297584074776) (lf 8265096220299510841420) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 761917) (lf 8559964867118130970636) (lf 761917) (lf 761917))) (node (node (lf 12013887651) (lf 85769423388696) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 11543642156) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 141302345490649) (lf 117655261233238) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375405) (lf 765694402843934742) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 7231916392896497319958) (lf 1204357)) (node (lf 8486322024707295297670) (lf 963870381587218456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 7896107283534492270646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007363) (lf 1117018059967381604) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552966797) (lf 3506545) (lf 999900283084193824) (lf 112711552966797)) (node (lf 16040452267) (lf 15301640216) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 918836585679126586) (lf 5302214727) (lf 5302214727)) (node (lf 8121098345) (lf 6272568599774962565128) (lf 8121098345) (lf 8121098345))) (node (node (lf 30238247673875) (lf 94567328989228) (lf 999900283486847014) (lf 30238247673875)) (node (lf 12953526455) (lf 7822338307344378200092) (lf 12953526455) (lf 12953526455)) (node (lf 47834326425623) (lf 125357211287616) (lf 47834326425623) (lf 47834326425623)) (node (lf 135255098540210) (lf 7453277314084833198088) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12819112095) (lf 1035945571099918422) (lf 972886383511928902) (lf 12819112095)) (node (lf 5570601027) (lf 105564659515436) (lf 5570601027) (lf 5570601027)) (node (lf 14966939803) (lf 1026932872743518284) (lf 14966939803) (lf 14966939803)) (node (lf 3178761) (lf 8191102043237306908684) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 7305793441184017317910) (lf 2483101701)) (node (lf 58827831861283) (lf 954868679756480536) (lf 58827831861283) (lf 58827831861283)) (node (lf 128106595147973) (lf 8486457137089800208438) (lf 128106595147973) (lf 128106595147973)) (node (lf 129757741859012) (lf 101164197519368) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1433745) (lf 3391869) (lf 765703198936973348) (lf 1433745)) (node (lf 106114751783085) (lf 8412490002516081475612) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893214409) (lf 1008908578226700346) (lf 13893214409) (lf 13893214409)) (node (lf 109412288167125515646877738) (lf 7453178234893030866952) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 18143619768329) (lf 1116992772206690358) (lf 828759099868315690) (lf 18143619768329)) (node (lf 104466155454618) (lf 963856089681149980) (lf 104466155454618) (lf 104466155454618)) (node (lf 8191327264458147414166) (lf 8412670170690432434248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 8560145008904202862600) (lf 16577650871) (lf 16577650871))) (node (node (lf 35736342700049) (lf 15301927012) (lf 8191246185913173721150) (lf 35736342700049)) (node (lf 55531042021443) (lf 8412670155297269645356) (lf 55531042021443) (lf 55531042021443)) (node (lf 1810645) (lf 117661971955796) (lf 1810645) (lf 1810645)) (node (lf 3326223) (lf 972878683977744396) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122439) (lf 3178845) (lf 7231889373497756303386) (lf 1122439)) (node (lf 26941055082509) (lf 13422362648) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262138234951729288) (lf 9150593966940080570422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 135805324288167) (lf 855780694075883568) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731785) (lf 112159514787864) (lf 972874282441244708) (lf 2214731785)) (node (lf 12550856883) (lf 7084387479601361141788) (lf 12550856883) (lf 12550856883)) (node (lf 5704933395) (lf 900825485704495168) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 792708304429416456) (lf 1957999) (lf 1957999))) (node (node (lf 12550643867) (lf 12885426187) (lf 891813893100847152) (lf 12550643867)) (node (lf 105015911309487) (lf 136349911810076) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332287332425) (lf 9150611991234194735176) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315186392) (lf 8781623031379431981064) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1008894837821505680) (lf 16644137080) (lf 8560199086184591867974) (lf 1008894837821505680)) (node (lf 117111747322053) (lf 9150593961442522431532) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025162959) (lf 14227947604) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178785) (lf 7305604289999667413014) (lf 3178785) (lf 3178785)))) (node (node (node (lf 221195) (lf 3359079) (lf 972865486348124192) (lf 221195)) (node (lf 3288719403) (lf 1008923970718318616) (lf 3288719403) (lf 3288719403)) (node (lf 13758980293) (lf 7822284280641524072506) (lf 13758980293) (lf 13758980293)) (node (lf 66527500755045) (lf 5903588682303826657288) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1237139) (lf 774704906874748956) (lf 1044943972181000228) (lf 1237139)) (node (lf 101717107957927) (lf 8265006121918684200988) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262711230546) (lf 954868681233039424) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1007735) (lf 7453232278088559411208) (lf 1007735) (lf 1007735))) (node (node (lf 10805813389) (lf 13690830855) (lf 8191327243009885143088) (lf 10805813389)) (node (lf 106115691389105) (lf 8412553061706957799468) (lf 106115691389105) (lf 106115691389105)) (node (lf 136903762043093) (lf 954875278705459276) (lf 136903762043093) (lf 136903762043093)) (node (lf 1941725) (lf 6272586616372495335436) (lf 1941725) (lf 1941725))) (node (node (lf 6778363941) (lf 837764092583575576) (lf 6778363941) (lf 6778363941)) (node (lf 56630687899719) (lf 7822257256844736544822) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490593) (lf 136353804124246) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359031) (lf 891795194289356822) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 8560081966206000955414) (lf 1204359)) (node (lf 3288653833) (lf 12214255640) (lf 3288653833) (lf 3288653833)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930162274341) (lf 136354743648356) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7527046286980976582794) (lf 3473779) (lf 8560145022098342395936) (lf 7527046286980976582794)) (node (lf 8781505959783715651750) (lf 7517061144) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731143) (lf 8265096210403906191418) (lf 7449731143) (lf 7449731143)) (node (lf 128108608659657) (lf 7231799291609604079624) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 47832447000599) (lf 11543085067) (lf 8560145025396877279270) (lf 47832447000599)) (node (lf 136352328261814) (lf 918820093407363100) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441748167) (lf 1116998268758130752) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 8781442887394336833544) (lf 2023543) (lf 2023543))) (node (node (lf 14966579355) (lf 117655261069323) (lf 1044946176573243466) (lf 14966579355)) (node (lf 13356277955) (lf 900814490588217388) (lf 13356277955) (lf 13356277955)) (node (lf 122060556288154) (lf 1035940071998275660) (lf 122060556288154) (lf 122060556288154)) (node (lf 3326217) (lf 7969759128750899150860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3342675) (lf 8191246163922941165590) (lf 4630814725)) (node (lf 102816082665643) (lf 1035933474257109016) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906183) (lf 116560447045686) (lf 128107668906183) (lf 128107668906183)) (node (lf 61029942616103) (lf 855760903269236748) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695883) (lf 3506557) (lf 891803990382395428) (lf 1695883)) (node (lf 97318457409680) (lf 9150359765465805717532) (lf 97318457409680) (lf 97318457409680)) (node (lf 13758963857) (lf 1026922977138868282) (lf 13758963857) (lf 13758963857)) (node (lf 7315742797) (lf 720650709586149384) (lf 7315742797) (lf 7315742797))) (node (node (lf 1261056276323049494) (lf 963872580610506763) (lf 891813892698193962) (lf 1261056276323049494)) (node (lf 4094124077) (lf 8486511165991677591580) (lf 4094124077) (lf 4094124077)) (node (lf 9076798001593970114710) (lf 116561655005256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264583272) (lf 8191237149027105013768) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 87046200935750735069642768) (lf 1117019160485757030) (lf 8560262132181328658494) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 9150539918246993887276) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305037) (lf 1008922872280514644) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 7453367388276404027404) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122313) (lf 3342687) (lf 8781415875692177211418) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 1026932871938015256) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 99740291179273090748661770) (lf 1026920778115612726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008828350631) (lf 1044931878828441648) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 123154362794008) (lf 108863999754276) (lf 10805715085)) (node (lf 12550824083) (lf 7896044218846057807900) (lf 12550824083) (lf 12550824083)) (node (lf 1745107) (lf 7896125303430559924288) (lf 1745107) (lf 1745107)) (node (lf 13503516619794991923246) (lf 891787497707962376) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1286173) (lf 954873077803057163) (lf 7231979457584931782704) (lf 1286173)) (node (lf 864796144299327646) (lf 7822239236948668891180) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 48933972287513) (lf 126457259802696) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153058409375531192) (lf 675616912335618060) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1335331) (lf 864776894657298456) (lf 8781650087062056714310) (lf 1335331)) (node (lf 125908377247941) (lf 9150611975841031946284) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 8412724221582542372950) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 6125039690877872898070) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1269899) (lf 3359083) (lf 7969741125347505913888) (lf 1269899)) (node (lf 3154468903) (lf 1117010363385823256) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 8486367067296275890234) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454243913) (lf 6493884492663606050824) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403111059) (lf 963856091224653852) (lf 7010528451209908797478) (lf 10403111059)) (node (lf 135802505339063) (lf 864776897878818844) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530437) (lf 8265105220901695832128) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007715) (lf 8781397851398063046664) (lf 1007715) (lf 1007715))) (node (node (lf 1302559) (lf 963886877550231636) (lf 882809992917844030) (lf 1302559)) (node (lf 106115288670369) (lf 9150422824656682041388) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622493385) (lf 8412679180088710447180) (lf 123709622493385) (lf 123709622493385)) (node (lf 17248821441) (lf 7453178237092054122508) (lf 17248821441) (lf 17248821441))) (node (node (lf 3691307043) (lf 954857684640038936) (lf 3691307043) (lf 3691307043)) (node (lf 98531217821735768159698950) (lf 8486340043499488362550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248821465) (lf 1035951066711900256) (lf 17248821465) (lf 17248821465)) (node (lf 3359035) (lf 6494001593950499291158) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 8191102048734865047574) (lf 548869)) (node (lf 127005338427555) (lf 94565113888792) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486173379) (lf 7527136373262611120182) (lf 127007486173379) (lf 127007486173379)) (node (lf 6913040483) (lf 1117015860944175200) (lf 6913040483) (lf 6913040483))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 7010555469509138186272) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 123152819290136) (lf 7449600047) (lf 7449600047)) (node (lf 13758931085) (lf 7896107285733515526202) (lf 13758931085) (lf 13758931085)) (node (lf 66528037642341) (lf 7969624018563054534664) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1286291) (lf 819749699509993516) (lf 8560081975002093977638) (lf 1286291)) (node (lf 135801968320663) (lf 7896107269240841109532) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368581) (lf 9150548936441364922432) (lf 14564368581) (lf 14564368581)) (node (lf 111830139851395718072385586) (lf 8191120055436793167880) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080595991) (lf 1117009264881107028) (lf 1044939579503476798) (lf 2080595991)) (node (lf 1153027620231119024) (lf 7896071249239915102252) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1117015867454570708) (lf 8412724216084984234060) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3318163) (lf 792710503452672012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3408201) (lf 999900282413105174) (lf 1597579)) (node (lf 7046733833) (lf 1026922976333217816) (lf 7046733833) (lf 7046733833)) (node (lf 48933166948361) (lf 8412634131997808754742) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307766132963) (lf 136354877866086) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 647179) (lf 3449251) (lf 7969885240535582031904) (lf 647179)) (node (lf 4362477613) (lf 6715389547731715719196) (lf 4362477613) (lf 4362477613)) (node (lf 1958095) (lf 9150539925943575281722) (lf 1958095) (lf 1958095)) (node (lf 128108541542600) (lf 8559964864919107715080) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782145171) (lf 918834388870463542) (lf 8191246172719034187814) (lf 118209782145171)) (node (lf 94905178124558541550665770) (lf 954848890023739420) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415303) (lf 8486421118188385828936) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 999900281473581064) (lf 7986798647) (lf 7986798647))) (node (node (lf 18144022470681) (lf 1035951068658057312) (lf 1071978769453793374) (lf 18144022470681)) (node (lf 14161600707) (lf 8412634126500250615852) (lf 14161600707) (lf 14161600707)) (node (lf 6510321741) (lf 13691125836) (lf 6510321741) (lf 6510321741)) (node (lf 3293453) (lf 7231916387398939181068) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 765696601867190298) (lf 13221601413)) (node (lf 837765199746654346) (lf 918844280247222296) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128107668906181) (lf 963870383332311094) (lf 128107668906181) (lf 128107668906181)) (node (lf 108203214755541699262988326) (lf 792721503199559712) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695903) (lf 94567328481304) (lf 972870983906312228) (lf 1695903)) (node (lf 3959873587) (lf 7822239228152575868956) (lf 3959873587) (lf 3959873587)) (node (lf 113263389507728) (lf 12483166266) (lf 113263389507728) (lf 113263389507728)) (node (lf 7315693645) (lf 7231844327605877866504) (lf 7315693645) (lf 7315693645))) (node (node (lf 85231410240267290920763402) (lf 900825483422728203) (lf 8781505956480817807402) (lf 85231410240267290920763402)) (node (lf 11658630518499585654812) (lf 125354795368476) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 48934106603545) (lf 9150548940839411433544) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775456473) (lf 8191246156226359771144) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 123705863954589) (lf 868363) (lf 8560181070686570725444) (lf 123705863954589)) (node (lf 97926681115941660810297348) (lf 963864885774172204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 1026937270790029396) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 7969903243938975268876) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79174032212100) (lf 3539297) (lf 909828290133966874) (lf 79174032212100)) (node (lf 130304007577741) (lf 1008922871206674456) (lf 130304007577741) (lf 130304007577741)) (node (lf 927853687049044106) (lf 100063075188790) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870068535266394278) (lf 882809988824203326) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187977) (lf 126452897726488) (lf 999903577189629988) (lf 1187977)) (node (lf 34638307581975) (lf 837755300114546716) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 918839884616663104) (lf 14430134419) (lf 14430134419)) (node (lf 131407076245678) (lf 1071931485487136776) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 51129505521677) (lf 954875280248963148) (lf 7305793455477668479024) (lf 51129505521677)) (node (lf 35738356162593) (lf 819749697698054188) (lf 35738356162593) (lf 35738356162593)) (node (lf 66526426767385) (lf 13422690376) (lf 66526426767385) (lf 66526426767385)) (node (lf 958557) (lf 7305586270103599759372) (lf 958557) (lf 958557))) (node (node (lf 11476983971) (lf 1008892084880637976) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1116987273641803820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212121) (lf 9150611998930776129622) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195179) (lf 8191075027137100775446) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 7969759134248457289750) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 864791188308672536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 8412580088802280210486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023779) (lf 9150621013826612281444) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479126669) (lf 3441009) (lf 882806692772347936) (lf 112710479126669)) (node (lf 16040468655) (lf 125351439925272) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 7822338323837052616762) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032805) (lf 5903633718300100444168) (lf 8121032805) (lf 8121032805))) (node (node (lf 1745029) (lf 900814492802809900) (lf 891813892429758502) (lf 1745029)) (node (lf 9076626847213796245654) (lf 900805694897848348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775721031) (lf 123158187999296) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 7010555456314998652936) (lf 1859795) (lf 1859795))) (node (node (lf 6375858207) (lf 1008923973335646294) (lf 999906881764573252) (lf 6375858207)) (node (lf 1597507) (lf 864785693569187884) (lf 1597507) (lf 1597507)) (node (lf 14967087259) (lf 123158993305676) (lf 14967087259) (lf 14967087259)) (node (lf 3514795) (lf 1044912086343516172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 7969849206241004863510) (lf 7158066364012550996100)) (node (lf 1333122667527831560) (lf 12482723864) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12101532535098123534344) (lf 7896161326730020814902) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1062977070778040516) (lf 16643981424) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1187979) (lf 3187075) (lf 8560262115688654241824) (lf 1187979)) (node (lf 7583834161) (lf 7822194192156302082076) (lf 7583834161) (lf 7583834161)) (node (lf 14966972615) (lf 117660227125306) (lf 14966972615) (lf 14966972615)) (node (lf 61030076604459) (lf 828747002958528520) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 963870385950048390) (lf 1008906381149601846) (lf 8560289140584953397286) (lf 963870385950048390)) (node (lf 105015911276699) (lf 8265105201110486532124) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653068487) (lf 112163608428616) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130743) (lf 7305766411889671651336) (lf 16712130743) (lf 16712130743))) (node (node (lf 35736342732825) (lf 125353386180708) (lf 8191237178713918963774) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 112161729380396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241755165) (lf 963886875604074580) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 8560081960708442816524) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3227993) (lf 972862187813240858) (lf 188423)) (node (lf 26941055131685) (lf 1026930672914726936) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270217) (lf 8486511180285328752694) (lf 14564270217) (lf 14564270217)) (node (lf 135805726957799) (lf 1044923082735419424) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1140957193) (lf 105557411430411) (lf 855780690384781348) (lf 1140957193)) (node (lf 1532083) (lf 819740901605031964) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 8265042170506912530496) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 8560009900915381501960) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671595675) (lf 1035933476740448320) (lf 8560262121186212380714) (lf 10671595675)) (node (lf 106115691405495) (lf 10469851164) (lf 106115691405495) (lf 106115691405495)) (node (lf 66526426882121) (lf 8486529204579442917448) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185273) (lf 8560199052099731406856) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123708011454621) (lf 16643981319) (lf 8560262135479863541828) (lf 123708011454621)) (node (lf 117111747289283) (lf 8486511174787770613804) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321431) (lf 1035944470044786772) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 6493947550754970746902) (lf 3440925) (lf 3440925)))) (node (node (node (lf 109960827576454) (lf 3457381) (lf 792721498568949792) (lf 109960827576454)) (node (lf 129753983303820) (lf 116555749425176) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132458639373) (lf 136351656640566) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870067985174806694) (lf 1044953869060997208) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 196615) (lf 1044942872669356068) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 7527136358968959959068) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972369477) (lf 8265096213702441074752) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992432) (lf 7010510420318724866056) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10478164998020239958028) (lf 1008918476045942860) (lf 7969885249331675054128) (lf 10478164998020239958028)) (node (lf 11806208975238779502624) (lf 7527109346167288709164) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 103972048137830297449857048) (lf 8412670172889455689804) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14020074998952721350716) (lf 8781325796003048243212) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 15235113123) (lf 1116978477548142616) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 136350985551916) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 14362165334) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391789) (lf 792716001010810902) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 7305703369191469744150) (lf 1335429)) (node (lf 3288653861) (lf 1008906378532012056) (lf 3288653861) (lf 3288653861)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 15504007331) (lf 15301689444) (lf 15504007331) (lf 15504007331))) (node (node (lf 6346382602072256233604) (lf 3539313) (lf 1044936279357980704) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 126450951569432) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 918836586081779770) (lf 6375989323) (lf 6375989323)) (node (lf 7584161865) (lf 6493929528659879837704) (lf 7584161865) (lf 7584161865))) (node (node (lf 47830433718291) (lf 94567060602924) (lf 1044936279760633894) (lf 47830433718291)) (node (lf 16711622839) (lf 8265060165114212745244) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 1035933474928508992) (lf 52232641372183) (lf 52232641372183)) (node (lf 991349) (lf 7969786148149640167432) (lf 991349) (lf 991349))) (node (node (lf 14966595743) (lf 117656804737110) (lf 999907981276201030) (lf 14966595743)) (node (lf 5033746499) (lf 7896107278036934131756) (lf 5033746499) (lf 5033746499)) (node (lf 14161633435) (lf 9150611993433217990732) (lf 14161633435) (lf 14161633435)) (node (lf 3211529) (lf 7010528436916257636364) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 7969876227838769135638) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 963875879145439256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270279) (lf 954863183674900534) (lf 14564270279) (lf 14564270279)) (node (lf 129757943210180) (lf 1044909888193232904) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 1695889) (lf 3416479) (lf 792724797103849508) (lf 1695889)) (node (lf 106114751766673) (lf 8486276978811053899804) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101190349) (lf 1008908578629353530) (lf 15101190349) (lf 15101190349)) (node (lf 1941613) (lf 7969687068957837836296) (lf 1941613) (lf 1941613))) (node (node (lf 48930482233367) (lf 12214919222) (lf 7010555475006696325162) (lf 48930482233367)) (node (lf 104466155389082) (lf 9150548916650155622428) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076798002144061571222) (lf 8486457146985404858440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117028512710705334) (lf 8781505937789120135176) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 53328528744465) (lf 15301640203) (lf 8560181067388035842110) (lf 53328528744465)) (node (lf 46734412161093) (lf 8486457131592242069548) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810637) (lf 8412724220483030745172) (lf 1810637) (lf 1810637)) (node (lf 3391763) (lf 1044936278015803404) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1237127) (lf 3244383) (lf 7305676349792728727578) (lf 1237127)) (node (lf 33538393350157) (lf 954875276826345496) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 855780694478536752) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473609) (lf 116557292929048) (lf 1044931877552914468) (lf 3288473609)) (node (lf 12282388643) (lf 7379535384781250838556) (lf 12282388643) (lf 12282388643)) (node (lf 5839151123) (lf 900825486107148352) (lf 5839151123) (lf 5839151123)) (node (lf 62129856929895) (lf 101164196855816) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12550660251) (lf 12886040640) (lf 972878686393663536) (lf 12550660251)) (node (lf 105015911309471) (lf 6863008545114027376684) (lf 105015911309471) (lf 105015911309471)) (node (lf 66526963769429) (lf 125357748158536) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315186360) (lf 8560289124092278980616) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1008911880453079196) (lf 774704900767711256) (lf 8191327255104513048646) (lf 1008911880453079196)) (node (lf 125907840344261) (lf 123156845821996) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038159) (lf 1117009263874408532) (lf 14967038159) (lf 14967038159)) (node (lf 3211553) (lf 7969687076654419230742) (lf 3211553) (lf 3211553)))) (node (node (node (lf 352267) (lf 3408231) (lf 1044923081459793952) (lf 352267)) (node (lf 3288719399) (lf 1026938369496236056) (lf 3288719399) (lf 3288719399)) (node (lf 14832738507) (lf 7896071256936496496698) (lf 14832738507) (lf 14832738507)) (node (lf 57731273498697) (lf 630578717038575624) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269907) (lf 774704907143184412) (lf 1044953867785797668) (lf 1269907)) (node (lf 101717107957911) (lf 8412580074508629049372) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308436063486623812) (lf 954868681635692608) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974947) (lf 7969741112153366380552) (lf 974947) (lf 974947))) (node (node (lf 14832378013) (lf 13691314252) (lf 8560262124484747264048) (lf 14832378013)) (node (lf 106115691389089) (lf 8486340038001930223660) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622509769) (lf 9150539935839179931724) (lf 123709622509769) (lf 123709622509769)) (node (lf 17181802716) (lf 6493947545257412608012) (lf 17181802716) (lf 17181802716))) (node (node (lf 6778298373) (lf 864785690750451736) (lf 6778298373) (lf 6778298373)) (node (lf 98530627489893313900199942) (lf 7896044233139708969014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101305049) (lf 1026943867457142880) (lf 15101305049) (lf 15101305049)) (node (lf 3408183) (lf 972859988789985302) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 855785094336987158) (lf 1335431)) (node (lf 7046832167) (lf 864793387331960856) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745223) (lf 109963377180726) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678076773038304280644) (lf 126451354255462) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7305793446681575456800) (lf 7527046286980775231620)) (node (lf 1450033) (lf 868376) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 8412670162993851039802) (lf 7449862223) (lf 7449862223)) (node (lf 136904835915977) (lf 7305586267904576503816) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 47832446984211) (lf 11543863340) (lf 7305793449980110340134) (lf 47832446984211)) (node (lf 1531963) (lf 112160655638556) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 12885819456) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 855785093397463048) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095703) (lf 1117010364392734806) (lf 999917876880851032) (lf 12819095703)) (node (lf 13624713411) (lf 900814490990870572) (lf 13624713411) (lf 13624713411)) (node (lf 120960373571738) (lf 126457528238156) (lf 120960373571738) (lf 120960373571738)) (node (lf 3178765) (lf 8191120057635816423436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 8560181045397803286550) (lf 9463472261)) (node (lf 102815948431523) (lf 105560230330392) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147913) (lf 8265105215404137693238) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273252903) (lf 1044912087619141644) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302663) (lf 3539325) (lf 972868784883023908) (lf 1302663)) (node (lf 864788446912544912) (lf 94568469331996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101173905) (lf 125356808634426) (lf 15101173905) (lf 15101173905)) (node (lf 7315742765) (lf 6125039683181291503624) (lf 7315742765) (lf 7315742765))) (node (node (lf 1261056275853262856) (lf 1116994971229945914) (lf 972878685991010346) (lf 1261056275853262856)) (node (lf 4094124061) (lf 1008892085552283676) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 8265105225299742343240) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 8560172030501967134728) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 87046201075363972919820304) (lf 15436144742) (lf 8781623061066245931070) (lf 87046201075363972919820304)) (node (lf 55530505150469) (lf 116559775957036) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101304989) (lf 9150593983432754987092) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 7969876222341210996748) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4899020805) (lf 3408225) (lf 828759098794573850) (lf 4899020805)) (node (lf 90673421238059478307602444) (lf 112157702848536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12175328513094792527882) (lf 9150611981338590085174) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 135805726941383) (lf 104465953628222) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 123154631229464) (lf 118759604551716) (lf 11879456909)) (node (lf 1515699) (lf 8264979100320919928860) (lf 1515699) (lf 1515699)) (node (lf 14295916739) (lf 8265060184905422045248) (lf 14295916739) (lf 14295916739)) (node (lf 16040902862) (lf 909801896485879816) (lf 16040902862) (lf 16040902862))) (node (node (lf 18143888236557) (lf 963880280480464968) (lf 7305766433879904206896) (lf 18143888236557)) (node (lf 864796144299262110) (lf 7896026213243641315372) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66526426865689) (lf 109958679838792) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007723) (lf 6124994649384040972300) (lf 1007723) (lf 1007723))) (node (node (lf 2885984291) (lf 900805692213133336) (lf 8781695123058330501190) (lf 2885984291)) (node (lf 125907840311429) (lf 125355869110316) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018337) (lf 1008923971792142422) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 6493974572352735019030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1400971) (lf 3391851) (lf 8191102054232423186464) (lf 1400971)) (node (lf 4228243499) (lf 14362001432) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 864793390150582330) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161895) (lf 828739306377019400) (lf 7584161895) (lf 7584161895))) (node (node (lf 12013723795) (lf 10469212167) (lf 8781415882289246978086) (lf 12013723795)) (node (lf 101717107859607) (lf 9150449837458353291292) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368595) (lf 8412679173491640680512) (lf 14564368595) (lf 14564368595)) (node (lf 1007699) (lf 6494019600652427411464) (lf 1007699) (lf 1007699))) (node (node (lf 2214846491) (lf 963886874261880843) (lf 891817192172601406) (lf 2214846491)) (node (lf 141300197695665) (lf 102266124582956) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904298930389) (lf 8486466156383682871372) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303889002688) (lf 7969687071156861091852) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3691372583) (lf 963864884028997656) (lf 3691372583) (lf 3691372583)) (node (lf 118210990497987) (lf 837769593363054646) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101272225) (lf 1035951067114553440) (lf 15101272225) (lf 15101272225)) (node (lf 3391803) (lf 828753600967917590) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548875) (lf 3408193) (lf 8560036930209727168534) (lf 548875)) (node (lf 127005875298467) (lf 94565516541976) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 7822284278442500816950) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181475939) (lf 15033303136) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000833945388945089052676) (lf 3342703) (lf 7969786161343779700768) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 1117015860944044056) (lf 11879702699) (lf 11879702699)) (node (lf 14832738445) (lf 8265042167208377647162) (lf 14832738445) (lf 14832738445)) (node (lf 62129454227529) (lf 8190984947447971807240) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1745043) (lf 864785695783780396) (lf 8781442903887011250214) (lf 1745043)) (node (lf 7010591510958326464662) (lf 8265042150715703230492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804037) (lf 117660629778496) (lf 14832804037) (lf 14832804037)) (node (lf 2023651) (lf 8560054936911655288840) (lf 2023651) (lf 2023651))) (node (node (lf 4228112411) (lf 14228185172) (lf 1071961177267748926) (lf 4228112411)) (node (lf 1153027620231119008) (lf 8265006130714777223212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117012018962530504) (lf 8486511192379956658252) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326211) (lf 855760899175383052) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3457353) (lf 1044936278686892054) (lf 1335443)) (node (lf 7046832137) (lf 1035930175722176536) (lf 7046832137) (lf 7046832137)) (node (lf 57729259970569) (lf 8486421108292781178934) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474425541) (lf 136347495825514) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 385055) (lf 3473785) (lf 8191246169420499304480) (lf 385055)) (node (lf 7583703085) (lf 6862963500321660567580) (lf 7583703085) (lf 7583703085)) (node (lf 13893198023) (lf 116560715481146) (lf 13893198023) (lf 13893198023)) (node (lf 1117020816129425608) (lf 693629111821877256) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 118209782210711) (lf 954863185621057590) (lf 8560181054193896308774) (lf 118209782210711)) (node (lf 94905178124558541550665754) (lf 954848890426392604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441649815) (lf 918844282260521032) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 1044936277747367944) (lf 7986667575) (lf 7986667575))) (node (node (lf 35736342749209) (lf 123154362925152) (lf 1071984267011932264) (lf 35736342749209)) (node (lf 15235342531) (lf 918828889097732140) (lf 15235342531) (lf 15235342531)) (node (lf 6510321693) (lf 136353133035596) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 7305703363693911605260) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3539285) (lf 792718200034066458) (lf 1613957)) (node (lf 837764100167843978) (lf 954873077803057176) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119310502109321) (lf 9150548930943806783542) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407277777123) (lf 792721503602212896) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695919) (lf 100064618266648) (lf 1044928579017981988) (lf 1695919)) (node (lf 3691405347) (lf 7896026204447548293148) (lf 3691405347) (lf 3691405347)) (node (lf 123159128408208) (lf 136351925076026) (lf 123159128408208) (lf 123159128408208)) (node (lf 7315693613) (lf 7305631303900850290696) (lf 7315693613) (lf 7315693613))) (node (node (lf 10404098780955983101962) (lf 954868683447631936) (lf 7969876238833885413418) (lf 10404098780955983101962)) (node (lf 1564735) (lf 1035913683719208988) (lf 1564735) (lf 1564735)) (node (lf 53332287348809) (lf 117661166649416) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775456441) (lf 8560181037701221892104) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123708011454623) (lf 136348502524016) (lf 7969903274725300846660) (lf 123708011454623)) (node (lf 112713432342723) (lf 9150548925446248644652) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690001951) (lf 9150611997831264501844) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162395) (lf 8560262104693537964044) (lf 3162395) (lf 3162395)))) (node (node (node (lf 900799099506311300) (lf 3375461) (lf 1044936278955327514) (lf 900799099506311300)) (node (lf 96768634470540) (lf 1026937269984591896) (lf 96768634470540) (lf 96768634470540)) (node (lf 1679437) (lf 12214681654) (lf 1679437) (lf 1679437)) (node (lf 8781695141208057757862) (lf 1044939575409836094) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879587985) (lf 7516389383) (lf 1044939574134423588) (lf 11879587985)) (node (lf 65424633159703) (lf 9150422815860589019164) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728707) (lf 9150503900445091135552) (lf 1728707) (lf 1728707)) (node (lf 131407076245678) (lf 6272640657369000624136) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10478164998020239958042) (lf 954875280517398604) (lf 7969876242132420296752) (lf 10478164998020239958042)) (node (lf 35738221944865) (lf 100067101294636) (lf 35738221944865) (lf 35738221944865)) (node (lf 103971162662587912732344344) (lf 136352864600136) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 893021) (lf 7453160222693544607756) (lf 893021) (lf 893021))) (node (node (lf 12013854883) (lf 1026906483658555416) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 11543593004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321437) (lf 125358687682646) (lf 15101321437) (lf 15101321437)) (node (lf 3244331) (lf 8560009908611962896406) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 828759098526138390) (lf 1106053)) (node (lf 1035927981061849222) (lf 918834384642424856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466154191170060422) (lf 864791191529979958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789635) (lf 126459138850916) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479093893) (lf 3457393) (lf 891813892027105312) (lf 112710479093893)) (node (lf 11745452199) (lf 125351842578456) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 8265060181606887161914) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047258185) (lf 675614713312362504) (lf 7047258185) (lf 7047258185))) (node (node (lf 116558702723204) (lf 954857688062918700) (lf 909828290939273254) (lf 116558702723204)) (node (lf 9076653869361651826838) (lf 9150485866255372320796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 8486529200181396406336) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 7231916385199915925512) (lf 1859763) (lf 1859763))) (node (node (lf 10805829787) (lf 1026938371845161046) (lf 1071964475802632260) (lf 10805829787)) (node (lf 4765294659) (lf 864785693971841068) (lf 4765294659) (lf 4765294659)) (node (lf 14967005387) (lf 8486529206778466173004) (lf 14967005387) (lf 14967005387)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3342667) (lf 8191210135125922136086) (lf 1089541)) (node (lf 1400875) (lf 900825483422728216) (lf 1400875) (lf 1400875)) (node (lf 12101532535098123517960) (lf 8265096208204882935862) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 129757943210210) (lf 720650715424620552) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 1187975) (lf 3219847) (lf 8560289137286418513952) (lf 1187975)) (node (lf 7583703057) (lf 7895981168451274506268) (lf 7583703057) (lf 7583703057)) (node (lf 16040714439) (lf 8412724206189379584058) (lf 16040714439) (lf 16040714439)) (node (lf 109412288176133265261609034) (lf 7231817306008113594376) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 963870386419851398) (lf 1008906381418037302) (lf 8781650069469870669862) (lf 963870386419851398)) (node (lf 105015911211163) (lf 8412679153700431380508) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976533143) (lf 7896161336625625464904) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 7969849198544423469064) (lf 16577781975) (lf 16577781975))) (node (node (lf 53328528777241) (lf 1117018060974129252) (lf 8560172060188781084734) (lf 53328528777241)) (node (lf 1613893) (lf 7896161321232462676012) (lf 1613893) (lf 1613893)) (node (lf 12839366271999003951132) (lf 963886876006727764) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 3260687) (lf 855785093665898508) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3277145) (lf 828753601236353050) (lf 319495)) (node (lf 26941055131661) (lf 109958679560216) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012041) (lf 1008906379203444790) (lf 15638012041) (lf 15638012041)) (node (lf 131407277777095) (lf 96765278027812) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731789) (lf 109960223064088) (lf 891809487940616228) (lf 2214731789)) (node (lf 1466531) (lf 9150404801462079504412) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 8412616123096857378880) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 747672307484622856) (lf 15906480301) (lf 15906480301))) (node (node (lf 102814874558611) (lf 12885426183) (lf 855785096081817648) (lf 102814874558611)) (node (lf 106115691405487) (lf 1116978477548830748) (lf 106115691405487) (lf 106115691405487)) (node (lf 48934106505241) (lf 1026930673317609544) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956054201) (lf 8191327221019652587528) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 123708011454609) (lf 16644104312) (lf 8560289157077627813956) (lf 123708011454609)) (node (lf 125907840311491) (lf 1008900881645305900) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321423) (lf 126458065109076) (lf 15101321423) (lf 15101321423)) (node (lf 3490077) (lf 828747003898052630) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3506533) (lf 101165807468576) (lf 1138699)) (node (lf 129754184654988) (lf 1117009263874179096) (lf 129754184654988) (lf 129754184654988)) (node (lf 12249124504285601153036) (lf 7379562422871689527354) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1908841) (lf 5534653800828964536328) (lf 1908841) (lf 1908841))) (node (node (lf 5570256915) (lf 1105944) (lf 972886377069330468) (lf 5570256915)) (node (lf 11437512780695877238806) (lf 7822284264148849655836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51132995625029) (lf 8412670166292385923136) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657386792662138928) (lf 7231871349203642138632) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805813403) (lf 1026932874287022156) (lf 8191246178216592326704) (lf 10805813403)) (node (lf 1441187619047604256) (lf 7822257251347178405932) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709622509781) (lf 8486457149184428113996) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105581) (lf 693631310845132812) (lf 2105581) (lf 2105581))) (node (node (lf 1017911383730471075) (lf 10469212184) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 47833655337027) (lf 7084387493895012302902) (lf 47833655337027) (lf 47833655337027)) (node (lf 17248821471) (lf 1117010363386036310) (lf 17248821471) (lf 17248821471)) (node (lf 3457325) (lf 101165136379926) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 7969786155846221561878) (lf 1597573)) (node (lf 2617548809) (lf 1026920777309929496) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964805) (lf 8412616117599299239990) (lf 48933166964805) (lf 48933166964805)) (node (lf 1035953273856082082) (lf 1117018059967430756) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 7526974222789667537028) (lf 3359091) (lf 1071957877122252832) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 126451354222616) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 112162668904506) (lf 7449731147) (lf 7449731147)) (node (lf 8121032777) (lf 828744803935240200) (lf 8121032777) (lf 8121032777))) (node (node (lf 30238650343447) (lf 1116987274648551468) (lf 1071957877524906022) (lf 30238650343447)) (node (lf 136902151184567) (lf 8412634117704157593628) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038939215151126) (lf 126456722931776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958565) (lf 8191147077034557440008) (lf 958565) (lf 958565))) (node (node (lf 10671579287) (lf 117654858416139) (lf 1044943977549987910) (lf 10671579287)) (node (lf 5570617411) (lf 8265042159511796252716) (lf 5570617411) (lf 5570617411)) (node (lf 122060556353738) (lf 125358016593996) (lf 122060556353738) (lf 122060556353738)) (node (lf 3227913) (lf 7305676342096147333132) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 8191237156723686408214) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 1008911876090232856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15638012103) (lf 954863184077553718) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 1044909888595886088) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 3441021) (lf 101166210138148) (lf 1302667)) (node (lf 864788446912544912) (lf 774704904928591900) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101190345) (lf 9150593969139103825978) (lf 15101190345) (lf 15101190345)) (node (lf 7584194667) (lf 8559982879317617229832) (lf 7584194667) (lf 7584194667))) (node (node (lf 48929945346057) (lf 12214255627) (lf 7969786166841337839658) (lf 48929945346057)) (node (lf 102816283967642) (lf 117658213859356) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076770979996205891734) (lf 954873079279550536) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293657) (lf 15301959780) (lf 7969903271426765963326) (lf 53330676293657)) (node (lf 55530505183301) (lf 954857686116761644) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810589) (lf 8486511196778003169364) (lf 1810589) (lf 1810589)) (node (lf 3162391) (lf 8781505939988143390732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3277151) (lf 7453250302382673575962) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 963882476215304216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 58829174317131) (lf 8486529194683838267446) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407143526599) (lf 972874284387729456) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 116557561364504) (lf 1071953475719790628) (lf 3288604689)) (node (lf 12282388627) (lf 7527109337371195686940) (lf 12282388627) (lf 12282388627)) (node (lf 12470386349580669698066) (lf 109964048269376) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 62129856929871) (lf 855758700152127496) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12550627475) (lf 918844284206678088) (lf 999900284157935664) (lf 12550627475)) (node (lf 7084410014100092207262) (lf 7084369473998944649260) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332287332377) (lf 1035937872975020104) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058410315055288) (lf 8781695088973470040072) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1008911880453079184) (lf 819740897712504856) (lf 8560262136579375169606) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 1026915280154820652) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 14227996756) (lf 14967038111) (lf 14967038111)) (node (lf 3244321) (lf 8559982887014198624278) (lf 3244321) (lf 3244321)))) (node (node (node (lf 614411) (lf 3424615) (lf 6494001599448057430048) (lf 614411)) (node (lf 4228259887) (lf 117654858416152) (lf 4228259887) (lf 4228259887)) (node (lf 15906480331) (lf 8265006138411358617658) (lf 15906480331) (lf 15906480331)) (node (lf 7047274597) (lf 6124949611188743929864) (lf 7047274597) (lf 7047274597))) (node (node (lf 1466515) (lf 819740903148535836) (lf 1071984262045827108) (lf 1466515)) (node (lf 105015777091751) (lf 8486367050803601473564) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879364) (lf 9150539929242110165056) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974931) (lf 8191102041038283653128) (lf 974931) (lf 974931))) (node (node (lf 14832345229) (lf 13690830859) (lf 8781623053369664536624) (lf 14832345229)) (node (lf 141300197744825) (lf 837764095804915756) (lf 141300197744825) (lf 141300197744825)) (node (lf 136904298930391) (lf 116561923440716) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018081) (lf 7231817308207136849932) (lf 17249018081) (lf 17249018081))) (node (node (lf 10773348923200854310916) (lf 900814488306286616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 8264979114614571089974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961569) (lf 1026943867859796064) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424567) (lf 999881586956861462) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 882806692101259286) (lf 1597575)) (node (lf 7046750217) (lf 918836583665713176) (lf 7046750217) (lf 7046750217)) (node (lf 48933166964745) (lf 7822338321638029361206) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076773038304280612) (lf 15435907174) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 139275) (lf 3375481) (lf 7969876233336327274528) (lf 139275)) (node (lf 3288719405) (lf 136347495825432) (lf 3288719405) (lf 3288719405)) (node (lf 1695947) (lf 8486457139288823463994) (lf 1695947) (lf 1695947)) (node (lf 136904835899593) (lf 7453160220494521352200) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 84023517438318590189256710) (lf 837769595577647158) (lf 7969876236634862157862) (lf 84023517438318590189256710)) (node (lf 34638710399019) (lf 8265096193911231774748) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610110881991) (lf 136352327729216) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 882806691161735176) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966579351) (lf 14362402902) (lf 1044953873154637912) (lf 14966579351)) (node (lf 14161584323) (lf 9150485875051465343020) (lf 14161584323) (lf 14161584323)) (node (lf 122059885199514) (lf 112157703094348) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195149) (lf 8560054939110678544396) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122437) (lf 3391829) (lf 8781541974282720559126) (lf 1122437)) (node (lf 102816082649251) (lf 105560632983576) (lf 102816082649251) (lf 102816082649251)) (node (lf 14564270277) (lf 8412679167994082541622) (lf 14564270277) (lf 14564270277)) (node (lf 61029808136231) (lf 792716006044074006) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 3383707) (lf 1044926379994693668) (lf 1433735)) (node (lf 105564995960976) (lf 6863008536317934354460) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101141137) (lf 126456320278586) (lf 15101141137) (lf 15101141137)) (node (lf 7584194661) (lf 6493974564656153624584) (lf 7584194661) (lf 7584194661))) (node (node (lf 10330573015638421454856) (lf 12483354682) (lf 1044936280029069354) (lf 10330573015638421454856)) (node (lf 4362575917) (lf 1008892085954936860) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348821) (lf 8412679177889687191624) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988130267224) (lf 8781532959386884407304) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 87046201075363972919787536) (lf 15435874315) (lf 8781695118660283990078) (lf 87046201075363972919787536)) (node (lf 55531042021381) (lf 8265105209906579554348) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832804045) (lf 123159530176596) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 7969885229540465754124) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4899086345) (lf 3440993) (lf 7305703371390492999706) (lf 4899086345)) (node (lf 97318390292621) (lf 1117004865827602456) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 125356540198966) (lf 13893214411) (lf 13893214411)) (node (lf 135805726941351) (lf 107764488560708) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187981) (lf 125351036649479) (lf 127555697704996) (lf 1187981)) (node (lf 1507506) (lf 8412553052910864777244) (lf 1507506) (lf 1507506)) (node (lf 14295916691) (lf 8412634137495366893632) (lf 14295916691) (lf 14295916691)) (node (lf 16040902830) (lf 972852292208590856) (lf 16040902830) (lf 16040902830))) (node (node (lf 33537319477275) (lf 1026930675263766600) (lf 7969849220534656024624) (lf 33537319477275)) (node (lf 864796144030826654) (lf 8264961094718503436332) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66526963769417) (lf 1117002666804592712) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007675) (lf 6272568601973985820684) (lf 1007675) (lf 1007675))) (node (node (lf 2886000675) (lf 918820090991050776) (lf 8560262138778398425162) (lf 2886000675)) (node (lf 125908377182341) (lf 1035922479812231212) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348696) (lf 9150593984532266614870) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457321) (lf 828750302432985110) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1663115) (lf 3441003) (lf 8560036935707285307424) (lf 1663115)) (node (lf 7449468971) (lf 1026943867054456856) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871693) (lf 864793390553235514) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500755017) (lf 7231754255613330292744) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161207443) (lf 10470088732) (lf 828759099599880230) (lf 14161207443)) (node (lf 135802102669479) (lf 105563585773596) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916741) (lf 8486466149786613104704) (lf 14295916741) (lf 14295916741)) (node (lf 811091) (lf 828755799051681800) (lf 811091) (lf 811091))) (node (node (lf 2214846487) (lf 1008922874092453972) (lf 909831590682116158) (lf 2214846487)) (node (lf 141300197695649) (lf 7379562415175108132908) (lf 141300197695649) (lf 141300197695649)) (node (lf 136903762026697) (lf 963882477960216652) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162371) (lf 7453205258689818394636) (lf 3162371) (lf 3162371))) (node (node (lf 6912663591) (lf 1008900880973791256) (lf 6912663591) (lf 6912663591)) (node (lf 127007083520195) (lf 837769593765707830) (lf 127007083520195) (lf 127007083520195)) (node (lf 17248821409) (lf 126458870415456) (lf 17248821409) (lf 17248821409)) (node (lf 3473723) (lf 7231871356900223533078) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286739) (lf 3440961) (lf 6494019608349008805910) (lf 286739)) (node (lf 127005875364007) (lf 1116987273641295896) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 7896071254737473241142) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778806307) (lf 136354475212896) (lf 6778806307) (lf 6778806307))) (node (node (lf 81000834017446539126980612) (lf 3375473) (lf 8560081971703559094304) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 15033171992) (lf 11879702695) (lf 11879702695)) (node (lf 15906480269) (lf 8412616119798322495546) (lf 15906480269) (lf 15906480269)) (node (lf 7584161893) (lf 8559919828922833928200) (lf 7584161893) (lf 7584161893))) (node (node (lf 1286277) (lf 900814492534374444) (lf 855785095410728998) (lf 1286277)) (node (lf 9076653869361651925158) (lf 8412616103305648078876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990910679573217476) (lf 8412724209487914467392) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023635) (lf 8781415865796572561416) (lf 2023635) (lf 2023635))) (node (node (lf 6375596059) (lf 14227767307) (lf 891820490707484740) (lf 6375596059)) (node (lf 1153027620231053472) (lf 8412580083304722071596) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1117015867454570696) (lf 1008918473831350348) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3449251) (lf 909804095509135372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3162443) (lf 1071957876451164182) (lf 1597587)) (node (lf 1333122667527847972) (lf 102261695397912) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57730333745161) (lf 9150503894947532996662) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307497681093) (lf 917610) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 647199) (lf 3506553) (lf 8560181050895361425440) (lf 647199)) (node (lf 62126769446957) (lf 7084324429206577840156) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 8265105217603160948794) (lf 14966972619) (lf 14966972619)) (node (lf 136355080093896) (lf 6125012661583527231496) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 819742003734659206) (lf 954863185889493046) (lf 8191327237512327004198) (lf 819742003734659206)) (node (lf 94905178115550791936065562) (lf 9150539909450900865052) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976631495) (lf 918844282663174216) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 1071957875511640072) (lf 16712130791) (lf 16712130791))) (node (node (lf 53328528793625) (lf 15033491552) (lf 7305793463174249873470) (lf 53328528793625)) (node (lf 14161633475) (lf 918828889500385324) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 8265105231896812109908) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 7453277316283856453644) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3359063) (lf 882790193923653658) (lf 1105927)) (node (lf 837765199679471754) (lf 963880277192015896) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608643271) (lf 855771897982861344) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7600842271574581133446) (lf 100064886702104) (lf 1071950177184858148) (lf 7600842271574581133446)) (node (lf 3691405331) (lf 8264961085922410414108) (lf 3691405331) (lf 3691405331)) (node (lf 123159128375440) (lf 7822320312737077985344) (lf 123159128375440) (lf 123159128375440)) (node (lf 7315497005) (lf 7969714090555602108424) (lf 7315497005) (lf 7315497005))) (node (node (lf 10404224882845061103626) (lf 963875882433953856) (lf 8560172049193664806954) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 126454307012636) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769431) (lf 9150593976835685220424) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775325369) (lf 7969903241739952013320) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 106113677893777) (lf 1106032) (lf 8560199085085080240196) (lf 106113677893777)) (node (lf 117111478853827) (lf 117659287601196) (lf 117111478853827) (lf 117111478853827)) (node (lf 12913153249393488019486) (lf 125358553464916) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195163) (lf 8781650055176219508748) (lf 3195163) (lf 3195163)))) (node (node (node (lf 900799099506311300) (lf 3391845) (lf 8560262112390119358490) (lf 900799099506311300)) (node (lf 129754184655018) (lf 1035944469373550616) (lf 129754184655018) (lf 129754184655018)) (node (lf 51132458688581) (lf 1116992771199991862) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076843046387410583718) (lf 999906877268279364) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1319057) (lf 9060614168) (lf 1071961172301299748) (lf 1319057)) (node (lf 11437260579116744491030) (lf 102265050841116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728659) (lf 112163071557696) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 6494001586253917896712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85837127663781805736280076) (lf 963882479503720524) (lf 8191237171017337569328) (lf 85837127663781805736280076)) (node (lf 1441187619047702576) (lf 7084387488397454164012) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 103972048137830297584173080) (lf 7896161338824648720460) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 892989) (lf 7969669056758351577100) (lf 892989) (lf 892989))) (node (node (lf 15235080355) (lf 1035913683047514136) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 1116987273641852972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321433) (lf 126458199326806) (lf 15101321433) (lf 15101321433)) (node (lf 3309867) (lf 747680004066017302) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7010555464011580047382) (lf 1138821)) (node (lf 1035927981531652230) (lf 954863182198259736) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466157489772093574) (lf 105565330604086) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789603) (lf 125351842627684) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552835717) (lf 3482023) (lf 972878685319921696) (lf 112711552835717)) (node (lf 12819226795) (lf 1117018059967332376) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 8486421110491804434490) (lf 1695823) (lf 1695823)) (node (lf 66528037642313) (lf 6124994647185017716744) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1237015) (lf 963864887317676076) (lf 972878685722574886) (lf 1237015)) (node (lf 9076653868811560468630) (lf 109961632350236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 1026926275673751616) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 7305703361494888349704) (lf 1728691) (lf 1728691))) (node (node (lf 10805829783) (lf 1026938369496236043) (lf 909835988728627270) (lf 10805829783)) (node (lf 5033730115) (lf 9150449846254446313516) (lf 5033730115) (lf 5033730115)) (node (lf 14967005339) (lf 1026932872340865100) (lf 14967005339) (lf 14967005339)) (node (lf 3383707) (lf 7453232280287582666764) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3375437) (lf 8560145016600784257046) (lf 872488965)) (node (lf 58827831877675) (lf 918839882200645656) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512069) (lf 8412670160794827784246) (lf 13490512069) (lf 13490512069)) (node (lf 127558718603460) (lf 765686711698407432) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1302673) (lf 3375485) (lf 8781695102167609573408) (lf 1302673)) (node (lf 62126769446929) (lf 8264916049926136627228) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 8486511182484352008250) (lf 16040845519) (lf 16040845519)) (node (lf 109412288176133265261609002) (lf 7305604282303086018568) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7896026205551422750854) (lf 1035927978913873974) (lf 8781695105466144456742) (lf 7896026205551422750854)) (node (lf 104466155454634) (lf 963856089278496796) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798002144061571270) (lf 8265096218100487585864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 8191210127429340741640) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293661) (lf 15301640199) (lf 7969885257028256448574) (lf 53330676293661)) (node (lf 55530505150531) (lf 8265096202707324796972) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843421) (lf 9150548947436481200212) (lf 1843421) (lf 1843421)) (node (lf 3293455) (lf 891813890684928012) (lf 3293455) (lf 3293455)))) (node (node (node (lf 581639) (lf 3342681) (lf 7231871359099246788634) (lf 581639)) (node (lf 24741897609229) (lf 1117002666804314136) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906121) (lf 1008906379606097974) (lf 128107668906121) (lf 128107668906121)) (node (lf 135805324288199) (lf 101166881923120) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288473613) (lf 109960491499544) (lf 909823886718533668) (lf 3288473613)) (node (lf 1466515) (lf 100066027552796) (lf 1466515) (lf 1466515)) (node (lf 5704933443) (lf 8486403099391829803072) (lf 5704933443) (lf 5704933443)) (node (lf 130307430383788) (lf 765686706262540296) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10537361555) (lf 12886007872) (lf 882806693846089776) (lf 10537361555)) (node (lf 106115691405471) (lf 10469900316) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526426882073) (lf 1026930673720262728) (lf 66526426882073) (lf 66526426882073)) (node (lf 136904835801273) (lf 8560262102494514708488) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 864779649745649808) (lf 16643981323) (lf 8781695121958818873412) (lf 864779649745649808)) (node (lf 125908377182403) (lf 1008900882047959084) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321375) (lf 116555749605460) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 7010456384819777716246) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106507) (lf 3539301) (lf 855771894291660832) (lf 106507)) (node (lf 1433647) (lf 14227767320) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601103884) (lf 7527136375461634375738) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129454243941) (lf 5682227753418909384712) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10109185075051814371347) (lf 196619) (lf 999907975236206628) (lf 10109185075051814371347)) (node (lf 11437512784544503480342) (lf 7896071240443822080028) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632900) (lf 8486457142587358347328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792527921200) (lf 7305658325498614562824) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10537361549) (lf 112159515033676) (lf 8560181059691454447664) (lf 10537361549)) (node (lf 1441187618913386528) (lf 7896044227642150830124) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 119311441764553) (lf 954875278302806092) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105565) (lf 6125012663782550487052) (lf 2105565) (lf 2105565))) (node (node (lf 6778298403) (lf 819749693805658136) (lf 6778298403) (lf 6778298403)) (node (lf 47834058006599) (lf 7527109351664846848054) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101321377) (lf 14362214486) (lf 15101321377) (lf 15101321377)) (node (lf 3522861) (lf 882787994900398102) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 8191147084731138834454) (lf 1138823)) (node (lf 7046750245) (lf 1116992771199516696) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 900819988146356278) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 15301738596) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3391859) (lf 7969849211738563002400) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 15435874328) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 7896161328929044070458) (lf 6375989319) (lf 6375989319)) (node (lf 136904835916005) (lf 7010438362724686807048) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 47830836387863) (lf 11543085063) (lf 8191210143922015158310) (lf 47830836387863)) (node (lf 16711688377) (lf 918820093004709916) (lf 16711688377) (lf 16711688377)) (node (lf 103367511405016791359471638) (lf 12885770304) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958549) (lf 8560081958509419560968) (lf 958549) (lf 958549))) (node (node (lf 12819095707) (lf 117656804786262) (lf 1071965575314260038) (lf 12819095707)) (node (lf 6644359235) (lf 8412616112101741101100) (lf 6644359235) (lf 6644359235)) (node (lf 122060556353690) (lf 1035940071595622476) (lf 122060556353690) (lf 122060556353690)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3539277) (lf 8560172038198548529174) (lf 4630618117)) (node (lf 96218878664867) (lf 1026926274868150296) (lf 96218878664867) (lf 96218878664867)) (node (lf 13490512009) (lf 9150539923744552026166) (lf 13490512009) (lf 13490512009)) (node (lf 61029942616135) (lf 675616918174089228) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433739) (lf 3473789) (lf 855775192826560548) (lf 1433739)) (node (lf 105564995961004) (lf 774704905331245084) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101173961) (lf 123157785346106) (lf 15101173961) (lf 15101173961)) (node (lf 7315742821) (lf 8781343808202534502408) (lf 7315742821) (lf 7315742821))) (node (node (lf 48930482233353) (lf 12214951990) (lf 8560081977201117233194) (lf 48930482233353)) (node (lf 4362575931) (lf 8412724189696705167388) (lf 4362575931) (lf 4362575931)) (node (lf 9076798002144061472918) (lf 9150539933640156676168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164312) (lf 7969876220142187741192) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87045020344130017658339344) (lf 126452897808486) (lf 8191327250706466537534) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 954857686519414828) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305045) (lf 1008922871877861460) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 7305793435686459179020) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3318163) (lf 7969759136447480545306) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 1008918473160097816) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12175202411205714526218) (lf 1026920777712959542) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143526567) (lf 972874284790382640) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 117656804573208) (lf 104465953177636) (lf 9731940489)) (node (lf 12550824099) (lf 7822257242551085383708) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 7822338327135587500096) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929839) (lf 882780298319003656) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 6862900449933387776138) (lf 918844280247222283) (lf 1044936280431722544) (lf 6862900449933387776138)) (node (lf 864796144299327662) (lf 7379517379178834346028) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66526426865737) (lf 9150620998433449492552) (lf 66526426865737) (lf 66526426865737)) (node (lf 1121531562716496056) (lf 5682272791614206427148) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1008911880453062800) (lf 837755296490422296) (lf 8560289158177139441734) (lf 1008911880453062800)) (node (lf 125907571875973) (lf 1026915280557473836) (lf 125907571875973) (lf 125907571875973)) (node (lf 1008928926440472734) (lf 136353669906516) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277089) (lf 720658406167543830) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155211) (lf 3457383) (lf 828753601639006240) (lf 1155211)) (node (lf 7449485359) (lf 117655261069336) (lf 7449485359) (lf 7449485359)) (node (lf 13758980237) (lf 8412580091001303466042) (lf 13758980237) (lf 13758980237)) (node (lf 66528037642343) (lf 6272523563778688778248) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1728659) (lf 900805696441352220) (lf 828755801064947750) (lf 1728659)) (node (lf 105015777091735) (lf 864776897476165660) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308438262711230532) (lf 116561118134336) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 974899) (lf 8560036922513145774088) (lf 974899) (lf 974899))) (node (node (lf 990879889489084556) (lf 13691347020) (lf 8781695110963702595632) (lf 990879889489084556)) (node (lf 106115691323553) (lf 837764096207568940) (lf 106115691323553) (lf 106115691323553)) (node (lf 136903762043081) (lf 8265105227498765598796) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249018049) (lf 7305604284502109274124) (lf 17249018049) (lf 17249018049))) (node (node (lf 1368103) (lf 918828887084204056) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8412553067204515938358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101304993) (lf 125359358771296) (lf 15101304993) (lf 15101304993)) (node (lf 3522871) (lf 1044917583901655062) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 891813891356016662) (lf 1204363)) (node (lf 3288637449) (lf 954865381221548056) (lf 3288637449) (lf 3288637449)) (node (lf 57729259986953) (lf 7896125297933001785398) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076771388835266596) (lf 1117019159479058534) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 647185) (lf 3408249) (lf 8191237162221244547104) (lf 647185)) (node (lf 4362477615) (lf 917528) (lf 4362477615) (lf 4362477615)) (node (lf 1695943) (lf 954865382698156090) (lf 1695943) (lf 1695943)) (node (lf 1117020816129425608) (lf 7969669054559328321544) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 84023517546408279848181766) (lf 864791193341919286) (lf 8191237165519779430438) (lf 84023517546408279848181766)) (node (lf 34638576115755) (lf 8412670146501176623132) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804653084887) (lf 7822338331533634011208) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147447) (lf 891813890416492552) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966841503) (lf 14362001419) (lf 1071975470918910040) (lf 14966841503)) (node (lf 15235326147) (lf 109962706092076) (lf 15235326147) (lf 15235326147)) (node (lf 1810525) (lf 13691076684) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 828759097855049740) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 8560262110191096102934) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 1116998268757737496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 8486466144289054965814) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 101165137043478) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695879) (lf 9059893259) (lf 1071947978161569828) (lf 1695879)) (node (lf 105564995944592) (lf 7084369465202851627036) (lf 105564995944592) (lf 105564995944592)) (node (lf 123159128408264) (lf 102262098444346) (lf 123159128408264) (lf 123159128408264)) (node (lf 7584194637) (lf 828750301493461000) (lf 7584194637) (lf 7584194637))) (node (node (lf 1261056276323049480) (lf 12482723851) (lf 1071957877793341482) (lf 1261056276323049480)) (node (lf 4362575901) (lf 9150593952646429409308) (lf 4362575901) (lf 4362575901)) (node (lf 48934106603593) (lf 963880278534307912) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956299993) (lf 7453376393276635529224) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 87046201075363972785569808) (lf 136348502524010) (lf 7969885260326791331908) (lf 87046201075363972785569808)) (node (lf 97926090784102505085681668) (lf 8412679162496524402732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832803997) (lf 8486529211176512684116) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 8191246158425383026700) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899151881) (lf 3490145) (lf 7969786158045244817434) (lf 4899151881)) (node (lf 130304007577771) (lf 13690830872) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980291) (lf 1035927977370370102) (lf 13758980291) (lf 13758980291)) (node (lf 135805189808295) (lf 108864000139334) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715081) (lf 125353386082328) (lf 130854232637476) (lf 10805715081)) (node (lf 1499191) (lf 8486340029205837201436) (lf 1499191) (lf 1499191)) (node (lf 1761491) (lf 8486421113790339317824) (lf 1761491) (lf 1761491)) (node (lf 131407076245678) (lf 999873890375467016) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 51129505521691) (lf 13422878792) (lf 8560145030894435418160) (lf 51129505521691)) (node (lf 860289795624386718) (lf 8412535047308448284716) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332287234073) (lf 13422641224) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007725) (lf 6493929530858903093260) (lf 1007725) (lf 1007725))) (node (node (lf 3422871587) (lf 954848888546885656) (lf 8781695132953935151192) (lf 3422871587)) (node (lf 8412670172896167502018) (lf 126455380754476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517664) (lf 123159664394326) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522857) (lf 7010483406417541988374) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1155085) (lf 3457387) (lf 8781397864592202580000) (lf 1155085)) (node (lf 4228243495) (lf 1035951066443415576) (lf 4228243495) (lf 4228243495)) (node (lf 14832738501) (lf 9150449853951027707962) (lf 14832738501) (lf 14832738501)) (node (lf 8121032807) (lf 7305541231908302716936) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013756563) (lf 10469212171) (lf 7305703377987562766374) (lf 12013756563)) (node (lf 135802102669463) (lf 7527172387765978988572) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237829) (lf 963875880487796800) (lf 121510599237829) (lf 121510599237829)) (node (lf 811059) (lf 7305676339897124077576) (lf 811059) (lf 811059))) (node (node (lf 4228128799) (lf 1026937272333533268) (lf 972881985465417790) (lf 4228128799)) (node (lf 141300197630113) (lf 7527136367765052981292) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904298930377) (lf 9150548943038434689100) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 7969714092754625363980) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952352403462) (lf 1026915279751708696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 102266795671606) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445746397716005191840) (lf 123152819372128) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178813) (lf 7305658333195195957270) (lf 3178813) (lf 3178813)))))))
set_option maxRecDepth 524288 in
private def p39643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90e03d8242847f01ec11f424580f60912205c0570815049e0298126825b014c096412f80a604ba035c05100d5025603b8094812701dc049409980ee0262095c053025504a6029812880cf0144033415780f2055a206c0570819103e02b840e8813015c204522b874248aa9a3c6c90ee54d1609b81b8a6871dec3b947ed911e1fb299bc0d900ee025404981d1266e073a9a0c77923ed4cfe029818f024d4cf63668266a67715dc3948750a67303c402992cf024d4cde3bc91f88823015c20853358bae4cce26f859aa663039c261482d900220b23e2c8ab0f894cbe03780cf04a200d4041529f80a24a7a996c18f018d4a4e14a84af0dc11f8e2008534846b1f8c11a520380f6480a3d6c0d9252502a63d680a8a56700ec02892b2a65703a424f80c6a65303a4993c4a1018d4aa69548086a57b015c95e532580a64a7a991c5eb0a694c8640c87909127224c407880d06dd4c7e3e3881a8f5302a440e87a888b70e4c22d48299036207645688288f5701ec14280c68f4f03940e8400381521e9c3d588ab11361e4440e806100060fca98ec0db2637015414380c6a6334ae40de5317852a4b0298ac2950dc14c4e0178086a6231b4c5a3530f81660af2986c4a90dc14c2e14b86e0a6130a4437047b18f6202a2983c5030b114c16024813102394c0e057930181820ae222dc6ab08b54bfe1518d1aa5b31e9c05448979166225c38147dba5b21f6a97ec0c301821b8297dc34714554be60248033084a018297bc0af01820af297ac28925891f263dc87c8a51f002c054928f0efd4a26029818f25111f9e42b87e6a5e703c497752f1818a131a977c053033a1484094481591362052410c80110414aa695480a8a5db1ea40545291864202a49488142a5d74b5c1b752e981ca0af2973c0490196020c03092e58f2a1e7a119c32104654b8e144835aa5c301cc11952df832e0c3a96ec33d05460dba3fdc8b30ff54aee02892ba8ff301443fc52db8fce4b6642b87a2a5af228440352d5850e0822969c73925a31dac44f88b311611f7644787dca59f02bc05d929e8f171e2c42152cd886a130a965c2ab06cd4b260da85e09143228c45047af8f5e02a241ec8b310791fe6070929e8f1f0d9c3c787f8a58f072c1c352c5832e0d7a961c671240149f606c927ca583128c37046e589461b9295fc4a3018d4a0e029819b25051f8e054928f0fc51f8645587e0a57b10dc03552bb81be4a7a031c051007a038c03152b98faa1e5644d8794a56f014c94452b580a6066c17b9288a567035c031529b809602a494d8120a56322f43fc52af81860d7a032c03d00c91e76456879ca50b1c0c9428864a55b22b43f152ab83960e22954c7a711561e6a953c7ab01514a9605483f50f564a8e44d881ca5430e4c28983f8a53f00f4031529d80fa127406347b991361ee294dc7b911361eaa93ec07702e249f23dac8ab0f6949fe054927f0f214a6621783e2a52f20643e8529585260c2a949c171039d1f1e45687c6903322ac40c52918f8e4a3e45687a8a51b03540db80a924fe1f42945c0af05694a260788126a50f1ed44558790a50b22f444a528180f64a023c1c7830fb521ee459887aa5070bdc0935281851e090a222c44500d149fe45587a6a4fb0104049527b815e2236058835e80d3014403447898f122232907c03f241d0d664fd854b13e90d5e1ac80c106ad49e6061835aa4ef0f443fbc5bd0a0d1e363c687f6a4eb15c43aa527383ca079c388524f8b82493a938c1f705d149be2be926d8d361d423c5c78b114d49ae2d281ad0bbd496692c87f88f0f22843c3880706cd49a614d8366a4cf1cac189875490071cac3bb83150ea91e3e3c78802a4cb0da4175926390061fc645e87f0a4c303142eb473b8e261cea92fc5b30ee5497608c82ea907f228c41f47c18f161f0292dc05f0a9a3a7a92cc8bd1139211e45e8846a4af0cc419982d7048149563889253804a009c30a52518b82022c0e48176a49f071c04581768a2b046428a42af855e06c41b7524d851a0902925c57b0eea1d42924c5dd09932284451885c897f12fc05984c8a48f18ac3b88506a48b1c5c29f84cd09dd490e008802707c1490602880e100c548fe3238710a47b1dd43ac523b8166030c0e8523980ae102c396840880cb014406f80648f77220c3dd523780ae129491ac40b2467191c3278710a4630b2c16e522f817202fc015522d8ed621a445188b48a631cb42988057094a102a915c057094a1022914c4af018d489e382870b0a6548963bb8758a4471c9c3ab522181be487e028806283af03c408641d383ae02bc0e9521d8d9a1dca90dc5ef24331284263521785161b8a29bc5370e0e14c22fbc5fd0bee1dca90ac5ed0bca1dca909c5330a621cb4908c49f00ae10bc1cc840aa41f0144071844100c9483624f84370811482e38782dca4131dac1b388b111662012903c71f0ac21cea902c5c10ee5480e1488242847f078c11f52018e261ce430e91ff913e219e4598866a3fb09548fdc76b0fda223c45b51f98d9a47de2dc8772a3eb12d425e80c6a3e71c4c38e854f0e7547c638587070cce198414a8208a3df1c4c38f873aa3db47b419b833f15c547b657c833b18f947ae19f8341171947a657c833d156d137626d84dd0055479e36082a70ddd47963ae82c3068e0cdc19151e383fa089a39bc7130e6d) (ReplayFast.packedGroup 6 0x40ec81e86391ffd0b9e17386f705dd3d8e31e8f62a8a702c40ea4143830603ac0a1545185120ad2a27c28906b9513642f8894a89701ec14780c6a8930a4c1045447890e1312a22c1db049e4b82a21c61128831cbc388543f816602c4370543d893218dc1fa412f832a03e409743e9894a0fa2a1dc35b06564d8a15fc26301b6025a15bc2bf01620adaa1cc34b05a20cbaa1bc28906bd50d69948388a8672b5c19f8c70a863180c30e542f899a14f4278542d8eee1dcaa15c5b7279d50a62db8506a84f137c2cb542581e6055aa11c5070e1618aaa10c4d924ed507e0c8941d851e0d72a0dc4d90a0d506606e84c487d30e8420543df87be00541f454178ffe50563c486eea827037404b5411808611ec1cd83e0a81f1d44382862ca81b1c34318540b90862252a04c7750ee54f6635b93d8a80f054496c5405907a219c30d86fd09dd500e3988538a8031cc418453ff8ffe21e435847e990e21fa29fec3d90c614fee3bc81cb07094fe62da93f782a2165a923c3d5248d4fd6307802aa7e7210c453873aa7e320fc27853ef851e0d6a9f6c85b10ba20f49f5c8a109e21bd439d446d8d7e11b29f4c60f0c1a00aa9eac5a527a920e64388838a7cf154c27853e589b2165296bd2d706d14f8e0e481c3018d4f8645091ee8f9f0a9c12b47cb8f961f3c450876b0de21cea9efd2d10e6d4f76165832ea7b701d4037846ca7b301d403993d0a7af228443e53d580e201bc19f81af02cd4f4e450873aa7a3181435853cf8ef21dca962c28f065a4b129e6c075092a209a9e5c5c1249e031c03b8176a79316cc2cd470390ee1c0a9e3c04301294c9e0c980e7264d4f16019841907ea4f0e9908060a2c74f048b5842322c54f0620c841d22c94efe14586e4a77b174c26f8594a777065407c8156a7731b3424653b785120ae29a9c08326a606e29dac0ff0596055a28dc51b0b294ece0ca8126a763137c2d785cb0b294ebe079818d02da055a080c157020216529d6c2b92757031426153a98bf21dca9d3c19103a94e96225806aa747067c2eb53a1889222ba9cfc0e90571196e14582bc8cab195432d8710a73b12dc033539b874a0e8c3885399a4fa05c4020826327314a46039827b252108d6039827b064208d29ccd3370bee4e4c0e953978bee074a9cac8b107c14e4e1bf8772a723127c205538f89ae141a9c6c433081d48de1319236a7170dec3b9538985920b729c3c43108154d7e074935ea70b014c0cd80c6a707036c15e538180c24dfe9728084a6fb17bc0ea537b833a049a9bcd26306cd4dde14582b4a6eb0a2c15c532d80a64cb29b9c43700cd4dc60208092a6df03040e7536d81d20af29b5c37701ca4d729b4c0c509814d9e07284c2a6cb16f43b9536386b60d749b0c2d106694d7e1b8935d85120af29adc34f018d4ca6144819f265148a60cf9228a6b3043407a82dca6af15bc26b9276a6ab0e341f953538f3a1f4a9a8c8b107c94d3e2d3876aa62712bc9895229852e48a29a6c49f08114d2e24f84c0a69302c4057835aa66f03740ba848501294cae01483e2a6270a5c3715305823a1f263e48144a5cf0e6420852d985960cd2954c39908154a8624f8410a46f121c04b523583364ada8f5c80d0ed547a60c881ce917b0e6421883e4917748b430f48b981ba120c04b48b787320f9245ac0e703a122ce3b5880d06d122c61cf839d0e2122b64568128915f1d3c353430d80820c32456c731060d0c360b89336860b0c14384830c915701bc95448a380ae48d2298c5310a65226e1d09236846701cc119445b80ea116a44cc4932541223e03792e6910b015c995488382fa4c1243fc06f2625018602480608d631d6c35846af8eb61aba356c75b0d59187e38a861e828701c40a1408780de021a0a2c0710289051e038814687ef013c1fb43f5809e0fd2041c06f0105116603a845887e7013c1f943f9809e0fe20ffc04d03fd04860258120823b012c08e411f8096047a22bc07508ad0216037808489e71c5c27944f78e2e13da27ac71709e913c638b84f08e731c4c39c43238eba0c8a193c75d064d0c963ae83248e7b1c4c39e44ef8e2e13ba43ad1eb23d1188638a86208c371c5430d461d8e2a1872434c8a310e91fd645187f48f7f228c3df4861914621a2428c8b310a103be45980ee906322cc41847eb91661faa3c0c89b0f01212e44d884a904f22ac96c477d91561df2407c8ab104d2036407880c8fdf203c3f747df901e1f7a3e7c80f0f9d1f0e40787c290bf218442f484390c2210a41ac86110691f3643087cc90f3223c43f4877911e21da419c88f10652096447882490d7223c4354785917a1e12438c8bd10f1200645e887089ab200426a48599002221242bc80110b1213e400884e902f200440b47d990ae1f6242ac88310a92136441884c8faf220c3eb477f915a1dfa409c8ad10251dae45d876a912b22e43b5485191621daa41cc8af0ed51ffe45b876a8f6722d43b5470391321c0a3c2c8950e0516b642885ac89ab20e426a43438ffe0d0a077c7b301dd002e3c2800a8f031e04005477f8efe002a3bec77d00154b5602a92d4a4df1c9c93752758e5249d2926c07b2499483602b920ca437039c90d409b80ee026a04bc077012d082602a820888c701f4231421180aa0842106c0550419082e02a820a841f0154107424780f6091a120c07b0481)) (q (ReplayFast.packedGroup 6 0x262c8aa895b1e9a26444a388d7017602b402881b503aa3b224c8c05300a23a8418a88d7125204cc82083731d91256e497912b22aa014c02b8537017e02f402a90a9062a235c494805f03fa256c4c887270d365482854c053125e015c29b898b128e42a446b80bb015a014c0da81d51fc542a6029892f00ae14dc4a3898b017602b40ea88d7036a04d4854515580a6015c29b805500a2449c77a9003225b04d446b512b925e44ac02980570a6e01548cd919320464444287912d0e4e1cac4c881fd125144b68cd80572326014c811850f0a6e02f43aa8777132e251c9b682ab22a944ae05f80bb00ae014c2eb8729215b137c29a50919e4204cc74a507b82624242497c92f2a09410602980511d420b8c797492f91da02ec05f85770bae1124029912b2082547ca91892f29422642820c0bb017e15dc2eb88ed089241ec0288053215a3a8410e9040a15b02ec05f85770bae23b42248051215a3d4c18b80bb017e175c83d80bd015a0af4a8a50ad817602b4098831703aa42b283dc0bb015a015402980511dea400c098911120f60c5c0ea512b817e02f402b80550c6a1b8c8eb912b224618dc89651d7a3c2475c31c91d8a3c318ec31e91e0aa4b464c31e91a2aa4702fc05e805700aa1c9ca90c6e10cd1547e05e80bb00aa014c182872b061652dc168835aaa3b084c78b551b85c64262a8cc1fd11c5545e23f8772aa2b014410b821b1da142b602a805120f63b2410e90acaa27015c0298051203e3c7c098908caa23086410a90c8aa1f1b2ca06d40d05b9543602a805305920c2aa85c6cb0c6554263058666aa0f015c0288f1f04324542a82c0bf015a131aa81c44f00d549960c1818524c9498e9318368aa031c2c38781eca9ff0b4419854ef871a10541f9403b807653ba222c03f0889205622b83bf102a20aaa7ed22f081553ee256840aa9f3030c05981d4a9ef49cc10454f586e60cbaa79c4e129e30ea438854ef81ae019aa76c1b529d74b5c39e54e98ae61bdc8fa54e782520c3aa72c0550416008406354e3913e219c30d54e18e361cdaa6fc4d729bb1cc438854d58d865352950d2a108a1536e01e8068a9b30edca6bc6050c3553561da86890c35534e0c8944aa9a30edca024833868220caa67c771299b05dc0208096a963182ca5848338d8e02043ff883308dd532e398852ea9931b4c30486aca98f1b340488268a98b0f241eb802aa9871b1419e81f10546096aa60c043013546368c68f270832465aa5fcee92212106488554bda1ee44343559114a977218444554b98e4e52de3bb8752a96b403487e82e3229952ce2d494a4a9631a6431553e1a7c218b2a57c1f10c4152b638b93f0a95715dca4854a980fa01e42da8598a94304648115415817202ac26353eb8aea52429e5d4a7279641129f0c70d05b94f2e2da93caa7a7210c27753cb91aa25f2496c85f0bc1246e2d085e091a32344496891aa5a301dc03d826aa16f01dc03d86cb04d542c603b807b04c9410e2bc85069303236c14d8980925b52844964941835a15842f048d191a2250246ac07700f223523f1c72d0fc53e869e987b292df25bc127824b1f413e1615289a191b62606a0a88a492fb02e405a807d00f24b942eb859892df3e1412690ca924f1c4c493496b8c0a1872468d48f062e2744468892c92cb0d7c1c3492da94e4112493d2d111b71a4439c48d180ee01e446888d58b76072c0bb48d18156003c90f80b70042082419c875d017202d400b807911aa23442e093cb06f20dcc1be81090ee61acc364892711b624b449189a0924f02dc0108209124e2604491c1f12085236e2d0896491ab248c36383390eba1c4c08488d512ca236c496855b27c21eca4b2c7130aa622543d9884327d5235638988d5124e25f496892069247169c2d1810912f9234619c875d0e262344491896b240e22844b787b30b4204244b2496f8d7625ba821c07b208642c419090b71daa086486550b1a1823fa417190b0a94f01f403c85b129454976392925ca94b13342a184f0a08b007c007810ca08701dc03d80791eda410c1269044a94713642cd54a180ee01ec03c826504d60de4a4fc77102ed191632287108ffb21e43fe54978ffe21ac30d4937a92e24daa4ec0b701560af2a4dc22f107320e4357478d8e3e1e32a4cc7fb0fe5525e1a389528f1b0bac39d878d11514b9603e8079266521fe017806125ca21faa4ac3370e3e0b0c1a39264a9271e2c27854918e521d52a47c01f016a049aa46c7890ffd4fc69f887b2a817502c277548b8e261cdc44f948990ce214437c861ca90f0a340f1820aa90b010c04b548383d207ac38854818e2207ac19a547f80e609c43d7547d8bae02bc262547b81d213129c3c399270d51e623185b3284d51de03a8493104d51d611291129ce3033c06a8e70a8e7036c12e8096a8e3065c1968156a8df0644063546d86f20adaa35c0e50326031aa34c2850571519e24f84c2a8cb009ca2184dd0219518e34486831aa9518633b867d0ce2353aa2fc6830c4251768ff87388a57138429583a50e211bde02986f692db137c9fb461f8c0a187a4aed44b018e01e419a495592ba25541db896c92bb0ee41d9895ca8b70cf41539208a8b34f5c35754578dd651563c488a4a83f0d5c165941f06ae06440e7816d06694f0e9e183f2a07b15a4427c84f0f311bde02b853685df) (q (ReplayFast.packedGroup 6 0x14c764821920253b260ef83950b861bdc02b8ec922d63c0e286899c9d9308644aa4e698432454a4aac66903be170c02b805300a225547a08e9f0a26264637b899c92ab077c1ca89548843106c2108f3492ab170c37b8413017e02f4056805700a6014400d84c313223c3c74d850d12aa1dcc3668487121e09044c58e7e9323170c37b850b133925563bc90a8872b077c2e186f7082602fc056805700a601441ca89551e3e3a5479084151e3a131c0f085f72a6a3afa4aac5c30dee104c05f80ad00ae014c26389552322407c286912c92ab170c37b841300a6106420e90212312144c0f085f7295e235a1cac1df072a0dec4a3c0bd015a0af22f6c5ed237e109c8e145ed884610948ea45e58832107c20e91ca872b170c20983950bfe54121cac773017e02f4056837926ce1b3415d41df882619a40ef8947072a106420e85e512aa104c20c841d0bca17b405f80bd015a3c0c26145e59cd217948e44955928e0e5433481df0bda107420c8413017e02f4056805500a6011c00d877303c24724819911d278217bc28880d304e6427426191c502fa11943668487092209047dd89552289045e08b88aa872b251c0ef8057072a0154890821521d9078605f80ad03c10e564a384230cd2077c1ca85e50bda104c05f80bd015a015c26189911d92458c781d21d05713b2602b80550432446a4aac02f12a926460568413017e130c33481df128e0e542f285ed12ff12043b948c58536086482043958bda104c05f80ad00ae474c21191c112fe0e522f6c0bd00ae1de476488c50bda2642462c779017a10742f688c49d930154764841d043217b48934ec980ae015410c85ed224539a600e800d0a0a16e41f04947882602fc05689470985399e7a284151e75251e33481df128e399c23285ef0bda179420980bd015a015c0298051008e006c7648f411d3e3b1c76e8f3702fa00e43b985110d9a121c7a382b904823a0c2488f131cd203344c588aa9d9317b42f28ec9242a014402b8ed900aa3bbc05e80ad0d9a0ae4772c2131e1d3b2605e80ad00aa014420a8eed1dae1dcc36682b904263c32742c13302fa06f2734c05500a209cc1388ee49ccf120433481df242a251a4c5c24d04a23b3a4b1c24f1df5251e20980bf017a02b402b80511e9a3d0c37b898b082a3ce44bf89630eda1de49b689470986265c78a8483054e09b4487497f803a003423f850507c1258e02880571e863d3420a8f39082602fc05683958ee6078624084c283bf19a4209805700a2007400681df0bce17ec2f985f91e463d0c76483951ea6105c0f08f38872b01443a783951e2a54843b9439580a60144750817d01aa02fc05684c300a20e5479c877308ca014402a8ef504e6015c7a180bd008e006c28886cd090e3d241208e8509223c0c01b8955849a22aa1cac5032a52140c1ca48bf82a253fa1cbc95512c60ed44bf41df8cd2104c0ef83970b6e13ec2f385f90b2a1dcc288c0bf015a11d426143978832104c05f80ad00ae014c2f385fb0be617e481c90a50262234c3b983b709861b2446f41df8cd254cc2f381de872b007400683e50d920f820efc413003a00340ef85f9072a078628183e503c20f821cac5fb213d0786364952883bf015c02a81df2246085487741df81a20e5429d841300aa014c023841f0be617e41cb856d0af6140c46b88bf11d240d47338e692316447c1f883ef0e3a144439b889d03be078413f827323564d7c8b34397817e02b41cb91cd23161d3c3b9953789861e0e36486a8872f007400683e5268e0f821cac413003a006400683950a060f941f0810d0d9217e4902439580a6179c2fd90350262427a0f0c17d01521ebc3eb878302fa07fc16f811906320d840de41df83c2077c3c242e58c7a0a0495392a307f200241cb839525360b9417087370f0a2272a9ac1330a1e235aa99c5d90cd154c630286b70c3954be305862caa5b16f4a94552b8e161c1429a551daa3a3bdaa94c019001a549e902810caa471aa4353860b0c61548605e80ad0d521b2c15c551f8c06186a46cc72d11b119a620995048ccb19a43828664aa3310748ca5515a03a04c484554afa04204c484754a1883246529e2c73d0c0a1adca71526f8a12175a8f0c39308ad47662d88772a3af18a41f1519b8b42177a1e0c03300c20f044098792a3271b14a575171821207428b6c1191d29044608a8111251d45563658772a02f085410c901706f24342895c4cd09dd43fe39583132a1942e6155836ea15b0e349e250a9928e0aac4cb504180ae01540288eef125f42e410f90fe919b084c10a8f12862b0c54466892f017e02ec02b8053215a175a80bc05300a2268e7f98edd026241c24adc05500a60144779892ba00204c483c48e380aa014c0288ecd026a3f9a46cc05700a6135c29a48cd817e02ec39485d6862b44ac18b892f062a256c4c58055224e02f410c88c5a6da45c218ac92f12b6233418a898b00a6015480180bd04324db480b431580aa014c4669003125e256c8958777062a231439387510d365412462c8c50a9224ac0fe89a2918b546446248cd925e256c4c5912b00ae01542878135224641043bb831511b223142a2853d03fa2334469926f11c541064ad850f125e262c02a8057224602f410c8991a6da45b24c5c05700a601447a68ea10a1e3d0a4adc053125e015c29b912b00a2) (ReplayFast.packedGroup 6 0x462a2f2c5e50bd9051e0c38146a9b31adca6c544781ba511aa31c67128c554860749466a7b71afc9ed423384f608ca22dc49108b522660278898911f00bc44750438b6e410aa57c5b5295d51de2d89476a8670794a195505831e04a2a64c6b5299139c60698e70a85f1684a17496d8b6a25b29d9c0f9276548de06e9236a40f1c4c90353eb8eea4faa99bc041266d08fe146823eaa07433ca718096a9f7118c01483a727ee0912a71c013002a09040628462a95f05442cc547f82a2165c3878334a19f02c405982410052118a76dd47f1db60864867547f84260854788547782a24292a30c2d1060d51561d69428a89b532c94454318ade141a9e1c67503e21b14a184005850e083a001c003000200149e1543385e20832a0fc6bd0c354f363868666a7831bbca2a873ca7531c3c185524d86e6507a8e9c2cb0661473606e8098a39312a414886dea38b50cc19b833b15d9470e19b833b15dd470659a833b195546fe41e84f08c3f0ee430f51aba35646fc35f86bd1b1d46fe8d58e0f0d8636728d5c6b50d721adc6c8518f976a1b046e7518b8a82133428b51898e421c747115187951a296c1dc8a6aa28b1cc4397840c8d1f1a1433c868f1c1544e66ac86d31abd44b6397860b0cc1355e348867b1aad449e07082bca2471a4c3488d50a23719bc34286831aad352e6a894611a9543be01e81d6a153017c55050a589b2165a84fc1992849422e38888b12083184c015503987324d32819c64d29f524be0f1924c872b24bc10c8394a063037ca81501d831e1eb2179c0f105e6049a36ec19b06b91b6e36d80c50db93ffe143820a9e9b01c40758183251d3cfe2a185490a9e36ea755c0e12a053a66361861a9d0f1c6c30194e30e7139fe10c821f1fcd39ee35e86e88f0f0cfc3c3873c9c6b51342f049a5a5c21f9ca3f48d784ee209a462c5d71e9920861b785e110be202a3dec6c924091e0e387830e8cd30624289811c8a230a9c19e836e89ff09dc9e64397918a015c8208395842a4332172c4690109077e20980bf015a131c28884ff072a015c02881df05ca0e5c2fd8ec4872f01441cb85fb1d850e5e02885fb082e3b2c3a7878285cb077c288839500a217ec75f41df8f7a144427f839503be104c02b805103020b9478f8f1d092e0e342f98397104219a473d48218f4a02fc0568051008e006403780cd006e1ec413f827909863c6c77e8465010a05640ad94711d550e5e02880571e3e014c74a8513092e02fc05e882107f218d431e86e31e4d0b963de851109fe0e540ef84130be60b9402b80511e6a19a473f8037019a06042fc83968cd317e474c8772872f1dcc05f80bd015a015c02880470036130c23286cd08ea090479f8eff092609e4455824d05723c3a172c39509fe14440ef85d911ae15ec2b682e50cd2144c4cd868f13490b9620983950a2217cc0ef83971d32060402980511c6a3a8c74380cd05c93a6605f80ad090e130a71ac39511ae15ec3c1c5f30f060e5a46bc7bd0a2213fc02888d7082e085c76b4e3380ae0154396866691af0e5428881df0826014c02888d70a12144c2c2874f1d45235e209839509fe144474c85850be60e5c7ff847527610e5e9d4839485cb01bc1ca84ff0a22077c2898e99092e1ef42ec853b082601440238e331c6a235c2fc87730d660e5c2b6899b05ca269439e94550dd10e5e0288f3b006e170c2098019001a16140868ec902b218bc1cb80bd015a014402384650d9a11d404282b91e961e6c78b827328ed3a660288019001a1d3c2ba87750af63cec4bc810d076e0ecc2dd898d268e259a334c41300a6014474c84170cd23a8a3dec51109fe0e54209805700aa01447778ee91dda105c77b86698be617e43a786688a230e54209805700aa1ef480e84250a22442c892874f2a0a235c2fc8669a0661dca288c3950a2219a47d7c5f90be61dca46bc019001a140408685bb0b11144646b901d00661ef41ca81df082602fc05e80ad00ae014c023801b203e144481881890986463c84684650d9a121c24980d104823ebc89c82791156093415c915091af407421287bd11ae015c10a90f091af235c1ca5033817e02b4a9b50318bf6541280ec413017e02b4263805709fe1ef402a911b043a13fc3de805700a640c41ca85fb213604c48c3853b238610a43a7882511d2234e452873c8f7b13fc1ca805308321ef433488d320664072469c3950cd217e47ff85b9083e106427f88d30ee60e5420c84ff083e19a42fd87bd0262428446bc74f0f073ffc209878291a7104c02990370e9e1e0c3b947bd83be104c1ca84ff0832107c81c8513092e02fc05684c711ae062429d85d90aea15b447488d30e7a227c41e84f309a204742e388570f7940e602a8053206b3ff410a8feea06704c42fd908a9fff104c05f80ad098526964d2856d132d3eee11791e48f171e2c39e4ec980ae014c38587050a7113fe20984ff072a02fc05684c703c24ea227fc413003a00341ca84ff08fe0f821cac3950032003476489558b7625527a4c71d0e753d0e00c8f03801a0432764c3950ee2104c05f80ad09821dbca964991835e17824aac5b702190e561ca81df00a62554764841d1e06264410c90149323077c76485130b862642781c5c30dee015402990010a262672764c1df0b861bdc02b805500a63b248908f031ffd3b261ca895500ae)))) (q (q (ReplayFast.packedGroup 6 0xa949e0564985961b2408396612c9218b2b50c141068a474ab4ac2cb062e0b72af8c2cb23a657c491883132d295a7e29f855914e15a762a2855f14c1594e16596610056594c05e835d27b95a6e3a987590e521602448c85f11215a66497969785ea0cbab4ad41d015e0644a67541d866a50741985693854e1baab48c3d70c5d5a3e383859a910f2004443568d8b4e3622b45c6d31bf9495eb2f8177299e01dc05880b324ae4d8ca819334ad130d7492b56878eb638a2b1ac4df0e6258d2b42c4a708c557c619a8331051e57c2b41c3b324895a063ad8850acff229443b8640ab5b182cad6567d852a08223f2c1db0f021f94970567b8eda18cab3cc60b0c5d56b620095acaae71c74ab95677836a0dba924d2490e7557c6af882412ceb004c01483e0acd359a431654418c1651025d0d6750d721aec5d056759b0e1b1c5e656498c1e1834b2456738aa6155c2ad8a48a8b3516439c518fa31e1ad435d8bb6ace336f42ae8d38acdf36f42b08a6eacdb1824320478b8f1613cab35d289242559a6386860f2c19599e1518366acbf02d4b13565d894e175aaaec079002e593aa9ad65f2a6a5574b2e5665ac8a0cbab31c01b03da08f4063565facca598cb2f5653aca65922b32cda71b76152c69756638a82155c69d566180f20084b06565f9a8e14fc6ee4e69a21e39a4790565d9b5e151469b565b8e3e1c6c63056599ad20d2c0a481290609595e30486d30d5d3e863898fa0acab02b405f84c4aca702f41205651850a036c15c564f86620ccc03d9644ac9b01e403d8332ac9715842a3855d148d5926b22802b029b0534b065647ac8e153c2b18d3aac8f29242a58a70ac8b0b5c16c802aac87183c0f656418e3e1c74603563f83aa05dab1ec0c501660ae2b1dc285048158e638e871f187558de1cd8462ac6b0b5c3078710ac3b587435d86b517d1586eb0d873a9b3b367435c86bb0d6a2e9ab19c6970ead58c635d86b516c558be307860b29f958b626b85710a0d58ae10296298cce198c2568408ac4f03040cf9256aaef1b24abb56258e560b441978331125e05240a694e6ac47384c1dc8d9eac432144402836eac3b389c3608be4a1d300ac16b908a9fdf43a42898fee9b3b58746ce86c717c1587e2d285a3162d587635f86c11749560626b9580ac371c7c6325619824e14e2b0bcbe50d8a384aac0c5712b0158560b79362ac271cbc3098710ac23017c09f560f925e0cbab05c70b0e0e582ab06c33506620a3c120560b840a19aa9efc71327bd58262839607875a5172b02d1ff0e6d580e1cd9601808a0f8aaffc23b04d557f638d8d9aabf71cb438855d38d6e574aafcc2d106a20cbaafad5f50b46169458a55f7abee336c2d58af0abef168c2d28aeaabeb360c2d58b36abe757cc6c585ab168157ce2d185a5163557c6af28240a8bb1adca2e94d6abdf1b1442855eda7a6535aaf5c3b729b24f4e9e9886cabd31c24104866aabcf0ee41db8d24abcb183c31855e390c2201aaf0c22d0669577e1dc9404abbb07dc33355db83e24802aecc33d1129575e39894f2abab2d945e381191411574e35d8b86aba308b49e855b7ab6e21b2ae7c5a70ffd5736400889ca587180c38d92c2a7eb18cc31683db27e949a61a29268ab97203496e54cb89be532aa05c71728155726148832eab8f0464ae2c8450f8604e2ae1c72d080214baae0c68929b153c60d592dc8ce31c6c338547f8b6a51fa1d3c3a729e12e8e35b8ba29ad30b441a5833097ab2f5436286c317492f565ea86c71b1d2e8e35d86b917452c4e26584f096232c4c6b48b110b462c726b4c5a50b5635a2589c5a70b4216a458955bf99ae16ac57655bd8536099aaddc6b90d6e360aadcc0dd012956de42184f6ab6b1c7468255b387521852ad8c49d08c519c63388738ab5f1b0c74355ad8e5a1982ad5c2d1288556a61d084a508c5569e35b8850ab4b1d6c30286b72b4748b430e55a18a96292aa26d44d0a6d567e24e84c6ab3b1c9c335559b835e06ac53e55998e5a19aaa9ed53d15e5565e2ae856114955656061835cab274ebc2ff5591868e552aac7c1df12bd56361428246aadb1af4ab6558b828205daac4c4b9018d561e270802aa5d74bac39d53d18d6e4f429f3c89f107a4f9aac2c0e702ed55be3ad86090e36225cab755838aea5606394852eaaff13d4abec84310d955ee33b94e0aaf31c2c382852eaaef0f4ca58557581ce131aab9c5411f4155c634186eaaadf227c39c556d8d0655ae4289569913e1cf2ab3c84309e95596301866f0d7a525aab1c87b11121ba2ab0c7290aee14baaafc7270cc154ce2aa9532aabb151c2ae8d2caab7138c3885559a80a227a455c28311554fce9f984f6aaaf03040ea55558bc21326264873caaa71b4c6e6555187e218faaa7c66b0cc61a6c204554d87a618c2aa5d2d723dd4ffe3ad93feaa9328cc1f88a38aa8f1af43b555458d6a3852aa1c2ab282d550614282bcaa7f227c39b553d835a28da47bc1df11ed53b638a94ecaa771a14a6c553983c60a341235537886a19ac35055358aa2154c29e8d42aa67154429e8a46aa5b151c53054ed8eb61adca76552985c64452a76c60527fd384671286bd1c2120ce2d58832a8fb1584a7647cb8e261f2a9a9c0cd26a54a460c29290846b061411a4e878ce23a1a9a2c0d12689462e250947c8c3f1adc30f45ed8e3a) (q (ReplayFast.packedGroup 6 0xa3ca1c94fb2d120be4a4084cb2aa2493c71396230d061e2a927c15105ba0cc4b308335051e53ecb4482f92902132c046861f249e2fa45d586830b4e57c2927c715249e169cb2c8d80a49f493c42188a72bb256d439d55519ba2023430f8db117761c74aed543982a20b741988335051e1cd4b6583530631174616585d092db0ee4a1c47e98da6554230fc5cb12d91746b73861e83d75984198960d066a0bd40f59662829b02343ba87290aea1d442dd814d2cc212dc2ff86a30ba2597c25d81270fd2041c38584e12ca6006cb31820324ad58960e1816d28391fa638885350a56191c9c8461fade61fa4b1296f50c3e38a2b7ac5a71b49187e5f5861f1b495bce3f496251bad187e0f8861ea9f702342dd80c30b9e53eca575625811a16ec36794088fd358943f4565f8292597a3f4d6c90fd238a2b67d6cf04b52f8e18c82dc8fd32fac68e833d17c638ac153808d0b7605441988335045a0a3cb6585cf038652bc0bb845300fe4f443f48256ade30c5c1c256e590ce22248f356db8e4e5b6aaf6c3b70d0a57b2b6dc7750afe49b2b12d6952c495b260a88331069a0d3cb655625ad9258941a883532d955b2604685bb2d925022b65d661011a0544b0692510036031c22e85cd295d50e61db8d28a4af12ec25980c69bb329f42a78dd8811b495ca1c8df724ae50e470982cb02120232b0dc5472de10236a1c92572de60232927cb1329010236b0d924f24ae50e40468de51b8e2a44b6d91f2ac370b2cb0d815109be5b92b0dd6cb2c361684a1c92571b8d5bc62b08a72ad9702343ad943924ae5bc438996cb10a2227c6f291f315215bce2d08dc6ade31aec5ed408da872023492b8e18a8730b2ca1c56ef8e5a1c44820c61120815bb6b09802aac3713640a896e52c355b8e0a88330adc3153c543543982125b8cb7094391b7a5bae2ad8a86add31c7caed56e3a8725b9cb718e00adcf054426f924f2dcb0cc4a40962705f20b72b71d6e128722f4c6ef96598e3a5962b70d439011a381ab6dc89f107a5292b2cc6b72cb1576e30286b72bb5234e469861cac4f0544b13896ca49f59840a8960d066a24bc92756d182323f72b13c5d52839586e26c96d0a8730424a1c54618d6e5b62a1cd4392c365984a308151066a5834497924f2c4e5b42a1cd61b28c25b6c6e88bbb287229bc61c85610e3e596634581f12db1576e34595daac375184b2c85a10aa6586c0a8960d066a0cc491882f92906589e265868b2db9586e0a88335045a16d4b309461283a589c9fc85990996114c2788841108621e445393d12c3559660a88331068a33dc5dd833d14de1a2ca3e5461a4ae0234a308e18a49f054419a81eb00520cc41a785b512da137c2e9859b2cc6493c2315461811a5184703543985960534a1c5461acb25182b60c4e10c2257ea30fc3b92b6e187ab2cc2cb02a216d48e9833524620dccb60837502ee121c9025461adc202345f5808d17c61c542d096871a3a572c5504be38d8a1adc5f15439a8720d2c188892f28c21cc4b2c56e1811a375ab6fc80f0f35234e43588d2adbb154c2d096aa92d707c44b5873c934b09c44d256db8d8a1adc5da56d98e6e25ae8ff896aadaf156c2a08a70a927524c39b56d3863248c2b07c86f0fbe478aa30c2d12c1e5182b59c7ff0fda07c415196b32da55b5635b8685076e1564af6414d804a0532b69c33d05464822b45d68b1c090236b4a808ca73f0a249cf42d985b25832b65cd11067a2f6ab0bc2ab2c2d59a62bb8756ac2f1a1c37554f3854e0cf4b3b4bd7ac2e1ad435d86b717ad514e30286ae811b054404696690e52137c1659480811b16d40a894f30e524b944b684df0baa170c9e4831508be52041689645011a5a24a298176a9035204b0654f382a25b2c38794f324620c4ca0e96cd815e030c26354f38b6a0544b6696690e5225b426f85d30b36118c16594f2acd35b443879668ada316d40a893f90b36597cb2e566982a20cd4b3492312cbe0c4ca0e56cf8fde21bab66d6cd062648c2b66d6cd0b6a054416591d32cc2583419a941d005224bc14781eb246202bc061962703221b843a0874d0e964a7c4b6859902ee553c23d92a0ad9b16d4b648772ad9705449e493f908ba597c2eb56c98b6a054416591d32cc25074b1381910b3211f40bb56c7ad7e1bba449c8930ddd04f608c805f027a1784431c7c310c55b1615391e72d7e0d9ab61c2ab210d5a7e1558be0ad3b182439186d32c9307f4320558989625622abec4f52afa535a5eac8b107c52e8e5d18bd4985f30bc53281191b5158d69cd8410ab4b1c54ad255f1877257b2696c29529ed2916b4e8d2d0a92291292bc2cb02a248c48e9960d0036495c3de964906ea1d2c3bd4d3bad3e34ec2a18a48a4af0424165815124620cd4b0691d30b6a5b04af8877b0ee659a4b2f9257283a0754b1a80b30bad59a62da859929f6540c86780c32c7d57160da95c4abe3474c1658335051e48c418995f106ba1a740578191299e59a2aecc75b0d765762b60c5b502a20d3c1ba83730ee6533c05990cf266a52bab5fc78910115af606184c0ad670d14b598254857703a406282baad771a4415593c0ad73039c0ea96b781861312b5ac3452d6708b49ee56b185562df2b57c88b0dd15ab62b096a4ad57524c39e55cb867a06d4ae5876aad530a9437556a789c21c42b52c6912d47) (ReplayFast.packedGroup 6 0x5062bf6c7750afe1d42bf5c33b1c695fa631e863923295f9e11c808cafcb06340ab57e38d9a0adabf0d27304195f7e3299386a86750cc208963500520bf410657dd892e53babedc07b051a031abecc49107260fca9c0c42308d24e02bebc5db03024d12852c5b12149208e41e8822afab04c47f957d3a21e0b8c8bf57d18e9e3f92a58c3d50d9652c2be7d1910a264082be6d01b0a2645ea83dc5a310a13c8e811907b1e455f2e398899caf93461431e917aaf8f08bc35857c58b46177236fc0bf017a1b7abe1c2c305d106de06881b72f834ae4030565588ea5952916d22d1d315efe02a80532f7b1c34382830aaf7716a49ef57b99dd218f478f57b7899a524abdac2c3068e0ba2bd9c11920095ec627d8710af5f227c41e912aaf5b1cbca8657ab82220bb2bd4c72f0cd55e8e39497a2ae2f0244b8b55d98d6e5762b30c5b52cc1514e35b9452a9af1adca6b53fd8d924ff2a90c4352a414f6e2d193daaef316bcbbc414f8b6a053abc4c6cb2f11506e2d8941aaa0b03c4a82546580525192088c04b02210b5e16b832ea4cb05ec93255ef8e2a57baa44c71529115e9e15982b1018d5e96022924302195e8e2ba8750af4315e42ff579f8e3a153c39b56838b4e5a0a96bd2d70e710dae19e82a706d551ae145946aaf3b09b413582b1048d430e03c807721855e6e03b807d09195d4e2f28f372ea63d3abccc1232f2f14d4bae8532af2b048c185579389264782b9dd7332e755e4617c8710aabb0d1c1b3536380f201ec05a80b726c65572bc7c60d079e18aabc3c5b52f0d5e363978666af174fbc0c8819702ed5e26307862caaaf02c4aab5787a5ca5d440155759aeb23472bc2d107042a3c6ab53c7312d4d5e0e8798f4f042a44a2bc0c16d2eff474c0c8941cac7f05dc081963eaefb0b24a21577b845e0952bbcc5cb284d5c9e3ae875b1981556e396955aac7f01e4015513580f201ec19a4f9392de44cc7c982512181430e05580b52c7d3ea6b938dbd0b4e362a7ccc19f06613e267c491351f52093c8684f899f12092c1288f989f133e2412690c2aeef5ccca6e5333a6665cb42cc42b5815602dc15a577581ca07520a7c14f2e0d5dce1428242a9bb137ca6e5771807e01a2b5ec0af2d795dbe0ca8128aedb0be4198576b854608aa945c0c125155da619b8b7aa8a34d24a28536981624da2bb3c04507c15d9651097638aa6287abb0c28f048d599e19e9666aebf59742cd575d8956102abadcf4f22e60864894573dae7a2faabacccc5068e31aab9bc1072e6d5d5e389956aaeab0b24a6e48ad915a0c12ba9c4171e815d462da84e7029e5d34ba7d6850b355d362da97130b2e118c0a7922eae97052c2cb574986720cf464057478e5e5ccc3885745868e3302ba1c6c704b55c861cc9734ac9706d496e5511ae423b4ca8890b4ac8f592cb235741a2ba43841259140ae7f03f4388573d9c5208bc662573b8e62556ab9cc62d0c1a183cb9bc10300555cd616682cf00555cce1699732ae17015405e970a9173010c45c556f8e2655bab92c4df2e255c86b929720ae670b5401544c189421302b98cea30a263d12b97c29504155cb625085d6ae57168c2f05729a21e436c10a8f20ae4f16842d18d74ae4b087c1098ee8947f0d1c19b954a92bf257c51f57238e62138c16a8710ace73c948ab8219222559c6b9196732ce15c8e6b28dd70aa2381aa99d17f22a60d8c8474a45aa662912b90d0fd2a223c22001c04f00055c7e02283e1059222c2193c337064d5c762dd9408ae3703d407b8710ae33064c2eb5625ac4a43f410e8f08ae2f17049dc57159aae355433f8d60ae2716d42ca5711939a19fc4dd570f98d20d1c661570d81f614d2b85c05301760d6c1825709811205dab83c4e70b2d5bf639c96c98e3a1c6c6f3562584360894774535b8d7e249a92bc09104d5340e1a6935a99eb16ec9e74a3f947e33d24afcd030a82340c2ad8a3283d74fe4a5784e508c505362e8814d03d602342dd853b0ef2072c2ff96c912be155cb7e495facbe023446a81cb09761de44af838728d24f724afc4b7069a257c92b41eb811a174429d814d096e5b24b4a96251bad05360f5814cae0b153c5354d0399d2153c51841eb85a202340a891d324a212cc1a981eb05b928fe6818543147d5c0e5dd855b14115bfeb7f85572e03156c52856ff9a725bf62b18a6e94c3156c54d4a47adfa291c2ab856314c1291eb7e8d390ab6291ab7ec5410a9634e2b7cc54f13e927eeb7c85410ab627eab7ccbad0a9e27e2b73c4750ee5589655085591ac9053616585d102125b9cb7b9625029a5b4ab7ac72d0cc5589604682cb2c495bceb7a96f92de55beeb7d8a9b0ab2150c69f56fb9b5629a42a68d34adef5bdcb7c8a510a7e29eab7cc5590a863512b7bcd391b62153453756f59b5e29b42a68d36ade7293c29f8a78adcf12dc04656cb97722f142a18a06ad9302342dd87790ee61204a0d56898a6a4dec29754d58c0a5352b31c71f18d1241e354919c83bf077c4835659845a5962b30c1510b35596622986b0aca702c4057835cac4705b42ff55d98c0a1ab22e8c1090ba156d63398e1e8ba30b2c2e8808d0b76072c0a896c92c1a05dc0099412aadb046481045d185961742aa8c72f0cc553ee3ad8dd08a2b133428a54398e2a55b2927c3ad1d0d17465eb96610ba20544198833505ba))) (q (ReplayFast.packedGroup 6 0x78474944ff8826116e25083f487f311c4c10432b865603341b085d903ba4cbc12887a10fae06ec0be925b27622ab20eec1dd026e5f52195c8e7026207860998f1283bb3b740998e8c837f083c10582fd24e5050ea158109103a159c22d83f906c217640b080cd037e1f4c3ce87c7034606843bc85b70a0617fc25084fd241e12040f083f507120e1c46f831b06960d3426180ab10964cbc473814309fe03cc195832d0c4e0772473d0151d261074809484b8902011418d87c709fa140c42592c509fe050c7f98e8d083a3fc2425c07f04ca239c1f1862910962aea473c07f04ca0f3c36748e580460f8a46fc5b70ef2140c2ff84fd213e166a46ec02f0105212e03f8f8910963b8420e90f09097106c213898b1e1d207622d81a10ef216dc28185ff0b9640e22b5c0eb0239159e0b0845b0212276a22dc3f906c217640b080cd037e1f543ca81a30a06483c03f806f08260f5421f842f304e13a42ec8361037e1f54425841308b606842db92a30fa21de42ff856711aa05dc0cc881d11ce239454691f504de23a4345856a903b235427485d90826116c40e88df11ba47d413788e90d2215aa474ce9f1e823d1c0be8491104d2076341866f0ad63d04c148f468acf279434389e888b73a8c7a798311e890fe62db87790342140c2ff816100fe16440bb89ec84e303ac0a241a38b6e140c0d141dd806a4cbc4b1808283471de40d085ff01e25fbc9bd41619d6a483c0ac815b0346104c0d0877906c216dc2ec84e9008a140c27e85ff09420fd44d8831b0ee60d341a583890902078495a84ff00f203cca38832b0b224ec481c862703ba058474d841b1d4618a41f188b10e8a1aa20b0c16102c603341b0817d1d0a04cc3ea87d325461ee442592ad103a09c47888efb1e1e12441c9845b0a1e0fe478c8635262509c635985670a1e3bfc13894451db1159e08e811f0ace001c38f8d811bde0204150892725c238ba0eec0cd1d3e3d047a38f131e02012c0be8491049a26940ec81dd04123bca313d2b5019a01fc313805f037a05f432e862911d24054112903e91d3109c20e903a8c4f01fc3e9881d008a189c32e862911d224c4213916f043e43c2498d1d5044a45aa474c41d083e47748a5845b23bd197613286ce8c4f4c4c845864b0cba0e5420e841f2f0513fe95a84130902128402280cd0bb223a47e5804b02fa06f43e884ff12620e6491c921107c653dc31486270dc2198a27fc48109423aa4c1086e11d6213fc75b49b18b6e1de40d085030bfe056484f81a308260334907815b1d6a12841fa804506c2176427487730712120495a8fcb11d205f40de87d50f72212c7e7903912623abc75989b10a1e18a42b38e9d8e6a1aa2498c931083a3a727e7c481033e12842098509023e0b7c744c35f0162130a474c4131fa63a2447484270732475c7ea4fcbb04a3acc0988fd29d6b06843bc85b71d6a140c2ff4eb58ef206842db81a3082612841fa83869d3b3acc82f821f209526c64d8841d08363ad24d8ceb3083e419a498ceaf2092087c82e48e99d123f4c20e8fd087eb1dcc240884e8347056c0ac920f03421de41b085b70bb213a428185ff094250ac240810503460e141c3831101d2213c21783f526f660ac06697c1305a3a247e7982702fe4c621fac199284a606c9ee80bd04be0ae20d1c105285616dc281920f03460fd2427c0e909850fd60f084810ef206842ff815b06c217641fa884f30562942427c7790bfe4a0c1c4896126510fd60ac807f00f251c499482653039068e2db87790342140c2ff819f020a12840ac920f0bb213a41ea843f097a10bc7e58079284a51c42c8834d0696340c9d8938507ea068c47689331362271c4ce81190d06153c81f41a380aa011c0d188e9126204644cd43f5862e48f20d1c1a31d3e400410e903e83470334037884f1d463a6c7488e8f1d3a18ec13c839309220fd440f92a3109a4a9c0d1856a909f033409b9827109e15aa7e5c779034217fc0cf815b0bb23f2cbf781269f970d84be0982d1f9a0dc47e5582d819a04ccc164fcb9d123f541128fcab063143c2b2582f885e40e2c16ce850faa1e5442598270aca143c757582bb04a5f02c14c39309220fd2c13c02f00c1609609b81331d115f060668eb31fa600bc0be81312f8206f2c11c0af0186130ac10c49d2c6d607e2298594b03b2e7c0408d2a864b0b0c192581b8f564f72c0cc19902ad605e0ce812cb02b01cc0388f70b02757540408c2914be04646c053a5a2160b8c8bd4b3981c64e9257acb3913ce06d457a58118c161a5c316576f83c60a3410440fdafc2083c07e80c1024d03e607c976eb01f04b409580af0022019ac06c4a507421042c05d80b1a1629040d68afcb017602c5a081ab150d602e0da81af13d96026145930f242d22be22188aeb00f2ee42cd85970c5e60161cd96848bbb126c2ee404d809601341765803870660063b68266afff03c409557fd852a083abfdc19b02595fe62e6849d0b295fde2ad85a91f415fd614d86eeaf471dd4bd156698e5259a2b65c2cb0e21522e34186bd0e2a522c37986f12b452f469d9853897731c2c2cb859b07525a124fdc9fb13fa154c4fc4baf97722f442aa8a0693f715842ad8bae8e0727ecb65463f8e0618fabf9c4e30a695fc619d8850afdf0c449c4556b8e2616ac19f956aaac7558c356541988ee) (q (ReplayFast.packedGroup 6 0x4fe4b308e0b2cb9446e19e95eea09f5bd42d485a51b75411e3b7876d091a03740494fcd8e1a1c141834ead9d5a413c10a904682eb0b7407a804102ea02542de810c852f0a5ca374f619f9a056c7b050c5a18a44dc12790d2a18b094412690c49a97352ca31911b1ac111ee23d9484b0fb0e642045877898661dc26386cd279d61eebf78004b0f349cc105403f807e487ac3bc4c30b72131aa1ec41f28794afe07492beb0eb0cc412358738cb2197c3885871886a4d32b05c2d32c16584a95fc28b257d61be068813700c161b63668fae8f1f0cdc3c7586ba906091ac34c38f08b1619e07d973eb0cb01cc13d92a6a41b4e6c9065863833a04a2991c0b101661b8a325d3230a7119163258644b0c31a643659522b0bf277c4f1855313d561762ad85611b65616e112821f21e5616668a8cbd068e3182c2bcc5d1a220d1c65d58558a461464388585397222d941a38b7aa5f7286497d8a40b0a3423c75f81351fb9613ec27824f04963d7ac27cf59049a3faa5d7c9fb175d5006b999400b09b1cc4299574b8b6a5d2ac25c38d287921fe065887eb093054c8e9584780120fca86ed84521ba444c10a8f24b08b611410e82171da5611685a82231dd159ce19a8197065d5896b129672b0872ce44d8583b842e087477150b3a16641a410e8eb8aa373f94a8d907ca167088c10b8eba9d9b25f406340ff81fe055a4d8c9b1307642cc7669842a65716849955843936260ec8598ed0b083082c187583f987232941a38cf6b07b32ac62383471a0960ee4d882210446085c7734ecd84363b32c1cccd5067e0cdc569583782c6530ac1ac0e100d560ce26b95fab05b1fb412b4937899a1504278401f803e24dac15c6c93055496638981ab02cb22543e68164a3cb47bc92c91e4b05716f41ec979aac7f0f54425401f803e003ca53810d2c7e17bca54563f8b6a25f249bd4a7002e01dc011801f001e008408685b52c7d247649b891cb05316bc3b958258d9a4812c10c7090e1a1982a2dc6c128b511be040846eb03b4224098901ab0330b2418982dca1670874112822321654c7e05b80b5263d5f7e364941507a65e6a9b0c07b00f24d82beac6e10cc93b3e76797d51ce6092c73c57d5849a093c76853cd8e124f3298fc89906b54b660ad81b89df7140c1f2489980f601e496c414791324c7c0a34ecf9cee3b3c1288efaafa3137c2ce53f58d924fd2be1c70905b95f06364862aaef71d6c35c85ab10a13f867f097d11fb95cee344871d2c094f2601384e527925c36c0c8594ae0f33ac2d28aecac0b5814a6b56f5964e168459f56498b4a168458f55bdab7a08ecb3255c189b20f2c2fc9428ab7b00ac0aa964eaae309acaaec0db012954763ad86b51f4151ae1a085a510a1517e1dc94d6a8b31af4ab8544584720cbaa18c6bd28bd50ae40c8848a70b05446b45321a6425f629bdc47701ba1274261532b8b46294a26ac1cb0bfd002e26a800aa50b4a1430d531988a24b8606e8483278d4b5e30194969af31af435f8d78a55b1c7c96b4a679b6a158453352698aa6156c53f51d78aa6156c54151d58e5e0c3a881d6f52b32100435450f18e46592285ed113204a0b8c8c150918c121b4c33b9458a1171b4c374506784ce49a49ee505f866e0d1c8f28367045a56f282ec2ab20970d1c824c75d066e482281dd70d2d11404e149900b8412079416e4fe383e254c27eac29329ed3f4e9e4909f0b293f4619c977a9f9f5014a9f43018e2219ac93983009f9708ec19a4f998da21ba2788c01326550c06149830104113bfe96a8eb7859a0b7275ac2b71d631b2ca974eaf8d9618b2748c3372ab93a162de83d90a0d38beb9d802a9c3f12bca354e0b83323e623f4c1fd2f8519e633c87e8936326c4a8e8ee0936326c410c821521a526c685e821f2205061e0c1817b030e3f8a4d2c0490096013c74d42358442084c77b41b186421254355823518f606c4513498b84be0ada4b1d5c10aae5812498c5b70ada23ce022850691e31c7c46d48e9895e4c2a473c6c90c65237e07997069097135ca18481d88be0eaa148c291048d1f8639181fd2f691f6624f840e8f1f47941a3878e8f471e8c86e91570426444a3d1c7a30442085c87e47a3a192086c85a4627876a3a622b3c0e70bfd13fe38b85a910a106ee0dd832b8cfe1a2c3488e08837706ec70a867b1c1506ee33a86871c3d068e3468e1482c31f643d1403180620182052c1090149050e10c9000814b483c28181a3028605841b085d9065609240ee80cd006a020c3cd87a10fc21f5c0dd8179014a05fc0bd817d1f9603cca12831b288a13fc09b900b065a40aa27fce9728e23a42195d20f0a06068c0a1832b03b9116e848813702624082195c32b0b6e1de40d085030bfe116c21f85d906c2483c0b0850303421de42db85ff0346050c195803509fe093c0748567026204cca348f008acf159ca348e908acf04dc111903e89ff033447888f301064ca43d087d7037605fc0be8e97026e40aa195c32b0286068c2818161241e078427f81dd04a22aa410f8221087e3a8a27fc0cd241e140c0d1814302c20d842ec862686570684066920f0a06068c0a187790b6e17fc250816106c2176420983f909fe0cac81c81e10ace189e0be81bb0fa61e7499781dc8acf017c74f856303ba09441098ab91d1e5f7cbd141e183c204dc098901483c3) (ReplayFast.packedGroup 6 0x159ac9cd9390fa96526b2e829327514a5605b9733252964e63dc856aa80364e457e52958e624a54a00594789ae50a22b3c567039e17fa9c3c647270d65161a388b2b287168c2d58b3cb28338ac1558d1c810f0334043593f857a0992c9ec347064964ee59485a51b7964e61a38ace81ff03fc92a8156ae0f5c1c2d485a115e164de6ea85a11c0964d66b786b51ae164ce1329487136164c653e86b7150164be35b8d9eb25b06d40d58adab257316435b8c62b25364a454686b7153164a635e86b51515649e52c86bd14b509fe13f827b21ed64965418a3d035e27a2c91cf1b21ae087c10a914d000a441ac90cae9036a2c12c8fd3bb284d564ebbc85cb2b256476384870f30d5646e38687090e1e520ca9c82910cc55c36b86859ab2331c7c62359178e4a31aa96cc17b25b15a4e3609692b1cf16c4c7355df8d86577a14bc0e7052d6276019989cb22b0c5ca4e53c988be4f227e8c6bb1fa108d610f8234a6fb064c9be59138b5e5fe2ba8c0252ea1053630b814c8ba3185c2e85475843251d28f0c49123c1644607498d689ab1de426a590f8d9a497ab28c25d2ca14dde0749376a63b01dc98e58278196609aa0cc49d283164362549308afbb142cbee57db80aa5f6a9b1c02326c54f962d893e4b12305c4c48581580de6052498c4d7126151960119464aa6f54dc35455738e2e55caaf6c6b72bd95b1619e96c4abe31adcaf856a58d8e5a92aa7c7272a9d3d360258f4caea30044ba856f38d825a92b56c6c12d594d8e0079362948f291cb79446d8b4611b2b17c60d2c5d584e1699612b21710bc9a552d9819a4b622b5c1830ad5237612688dcb213065ca25584b882e612a9d4c707275162ee3bb98baaab30a4c107529987324a627e7c5a30772154c7e744c98ac21324935436586ca5552725d5590e7938b67168e4b089e3922c83c7290ae21d42c82c34731d9640ec12808cb203046483247e98e461fa223fc47f271540ce21c9032b1ff16fc42558fd8b4a637ac7dc5a1249163e634d94b8b1ef15f4a1058f5894202bc2eb56f583265bd2af1d3c32bc64b72c79c58f0a691ba635f86e8a527182ca8492930cc1466e0da8555233563c610281ec85e716dc17958ef8582225ac76c2c324b963ae0788128a86b1de4a1a93faa8af515c39c58e9875a13daaefc5a72bbd3e7638b8f9c89ab16ec26a57f58ece5fd41c458e7a8360fe49f258e58c0643c2c71c3410d821eca14bc4a3052d63862a7956cb1bf0cfc3d9566bacd650a2c6ec5670985636e7118e2b0da638a2c0ed81d1e35636684a902702623c9ac6bc4a3098d5d2e2ea974aa3f70d0404085ab23f6096a698c7150e2e34c2c6ac613048d613e363946a9a7736c42ad8a7a948b291469d8d2f14c615346d34efb808a3bea7f4cfe9309e3d72c69c3f9276159aeb3585feb1a3182cafd58cf8a6a03c4b4458cd82320bb2c65d76f041e0a4c197569d8cf65a72c64c1512c19631e08c902ab18b0a2415c80af286d630e83b8ffb02623ba2c60d76f27ba0cd4149819706b962fe1ab914cb17b18a435158bb862e62e616e87090ea948f62bd923cb16f0aac8ab42f389ae141c02283e3004e0e7c1cc852f0a6a067409382f329bd5cbe939972eb16b06bc44958b38eba0b0c44b58b1911621a487858af8eee0c5ca5556d98a8e5b627a4c5471e9162b66b28d490a8e3512290c52101f162ae34286831ac962a622484beb14f133438e94929d0704c40998e82b14b05f40dc56f18eee5bc2568c3d311cd2a965688aa7066e2a92568c33d06722b42b90c341067e2e125bcc34106762de2803c0572e413fa603f984f1fd209448034ed7805e00d401b8ed6b1474e6c20458a180260094086536f81624dbabf8c025005259d49fa83e4a6a3041c081904081b301149a8409981b20262a15c75d2fe1159624b85db0a160fcca158564b13f0d1c66a589d88465f5c95c986eb137124c22b5899808205dac4bc22f28dd5df63d986f90c3555f61dc957cab0f03dcac347fd893e14da191c6af0ffa0c8ab76c2c92efa5bb2c4ac6c30d72384ac49d3e928c556e602095b8b1230364adac0410129352e9cd840c925b24b4453468fb016074c8474689ae6a1c4233ecd4b0d1e56d4344867d1c1156d634795b51c29623e2e7974aab6b185c34795b4b11b00a4122588b8aa64f7ac44d88931163af410a9074b117087c1098ebab11341ac75c821920d15b3eb67861cb10f1d7419d8fa0b10b4fa4317583bb07644bc87a82151ea960eec1d8ef9044642fac41c34703564ab2c40c7250d165ede2a097b6b0a30ee474c56bf8df24802b48c60b0d325a42a75c1ab06d220342d5876aa7e306aca7552698dea1bc47ce50658e7a04e43e088a684571a2c0f886c505461874469886f101a1f7c96e813704550c868c1913d06424192862c4012a113eae02f8f249f3b16a49f8436b854e0dacb5f86ea9f1715cc29b4f3f9e7e61442ad85611b4d299e9348a66849743147d58f8b04963e72c3fc76d0705614679f8ddd1e7e15546d756d79bee1af4702552daa5a2a14536853d14f154b6a9696d714c554b62a9952c94bb294c52b855314b95bd691d85d6acbb1c1c3878308acaf1b3426154bb8d7a19bc30186e92976186a28ec51d09564e8a22dc45b30a1521626b8e84a8df1ad4b2b513785a244daa31c6cb0c614c160759304a26f))))) (q (q (q (ReplayFast.packedGroup 6 0xa7e2e1926a83ab26ec4e3894f0556552c00d80470e9e19b44e691b11381011e023805103aa3b7494389471e2507560ea8219128e669a0eac04711da02f402a895b21764ba49439100808f23b405e99ab25d2011ccd38219043e238a023c0bd33564ba402a805300a2011c090ce931d1e084c7464047817a66ac05d92e9015a073c0b8816d02b20754476894f00aa014402381211dce3a9c73a88e305520a7c0388183265e1e6c41385ef2749048605e99ab01764ba405681cf02da056400d805700a21b7c1098f0f1d52143c09082df05c64934785412181d6060c3e481208dbf02f4cd580bb25d2006c05681cf02da0754ac7954b129e015c0288ed91da23a9428782ab05520a7c038818301d61b7c18c82df2536125c2f78ede8dbf014402b8ed90d3626dc36f863d1dc566ae4a388ed00aa014c02899a9b112078409b813303ba3f6e1098e8e83ab23b44a780bd017602b402a8051134e07540da936d3111050e02a80530286405275ecebd1fb604d484259a791da0154cd2813521a2085488059a580aa014c7f59997842a3fe2be9cecf1f1204d47f4574d80aa0144859d0b320e65c2e765821520f9552e02a8051017a02b415e89b0a96b441410a8f18a92b0c3c3878534a7531b4cb4948538212160a33bc6772361171e2e3885325464d541f984cf09e54e9602b805500a23bd424b8eeea62711247fb41a5834a46da943c05500a2087c1098ef2a3631c6c35a86d328ad40b68d8902ca45b0eb4a0d50df81223f76366826c9f9f1b2cb8e4973a50e15aa49ec6c31f9d24963618603245923e619b993c91eb015c029901f2042142c811401b803623b2182d7d32041006e47a898511f20144029801b1e46006447a800d021a544c02a98c3129e02f405d8305303a0d74bd689bb0c7a4c4cc6c430580aa014c1a28305068a24cc1a3893d12430b2cb71401b80a6014447c845b11ea437c49285830b86248400c800d021a14ecac784b71fba665c39d889f107a006c26584f10b4e25ca00dc01d001a006cba64fdd8b86006447a800d021a014c02a93a927f25c2a50bc05700aa014c9d49402924b014447c894f2b1e014c22d8573134e06d42d0853b12424fb42f04921a1be273247cd0df139a249449082df017602b40e7816d0342253c05e835d23a623e408c899c924b02ec05681d5124a563a494c55b1309248605d80ad03aa563c49089258ae64df437b4921817602b40ea88f52b1e437c9c499971252249450b873b113e20f449b85a7096e248247cd495127923d605d80ad11ea04240e748f5ab1e437c4a780bf0176014c028845b2a2615bc2bc8109134e06d47ee88f51336144c2eb8f2291eb014c4d381b51fba014422d853b2a260154c6180bf274a23d4182950d068a1c6439d93a311523c8c406851306d20cfc47c48f5b32e1cec453885f125223d4289926aa74b046417188f9067e552a86fd0ff2749436686f90d8a053015c02a805320514e9605e80ad057a253c05d805500a60d744e38933055652d2814d3a52051437e31e90deacff180cb3f59a38d6a422acd0c05500a60c6416491d4b33f087c779599da36240aaccdc6030cde186acccc1c72e11559638a9564b32f1c7438f8928b32b16949ef582186720cec55c4d2d8e1a1c2438786671a5a6082554c33906762aa2cc9c28f32396646062835eb31f2d4c1a08abca8471a741ea857d0ea21db43b79422a3c719d48f14887ad3a221c375567b8d3a59ec34e998d8ea21c1431752478e0a1c1c2be9246b31716a449b5123aa7209926b0d5352339353e3f78fd08347068c34591230d2a353a0d1d98b03463582cc5c687224566261f283e1330f1b24a974f7980de01d47bc58b78d2262dacc2d2ff17d1660e39885352a561c3c717598185460aac5f3597f8e2a1c5c6e259198e3a6462cbec07300de01d47cb515ba2ba143c8ad552d9bde0aac68251b7871a4a92717d6a71c5d3cfe79f952ca36346c4289850d235d46c68d8850f236d4a96027849925495b9e23996e6b2f7142c80f56d98e3a5b62cbcc71132ef139c272802ab2eb42bc853863d20f9652e9b680c532d1650e2d7877509be1ca42e5994b0a655cc624493c6a1231c6c84857058ac6152c53b557b8eba33127a9d7311ea5500609a9078860f08fc9408306a6eb1504b824d89b2862c642d28d88a5a71c4c9694d8d8a1a15aa691cd231ada0edc6c6465b81d24dd425198770cb54f5ea008ae6a38f55ec9eb946ea28f473c8a386ab238d6536ca69226b2e716ac2d38b00b2e319f434f919cb2df16ac52957e9a34a5fa48894f6986822db2622c0811ed1285ecb78c45142e15045084c458a86156c622596f941e30ac2a78c36b2db1364273810cb2d7375c2aa8e06af235cccbc8596981d2131a7cac07300de3e52414d1e110525f62b67c33d0d8a0a8c0f896ceb2cf169c1dc95b730a1059619f8164a48b142c286902897531c2438686628ce719cc6c986c717b119ce36286c3175114fe29f9245104610a2313c6730c06189acb2d8a30cd5658e742870b27f9658638a86bd2855657e1a393790fc15266c9e94990fc165762b8948491cb003c472595b8e3619fc39c59598d3254bacabcdcf0d7235c286dd0db22a6084c88759559682154c59459538c1243c2ca8c6bf0d7a3652ca7c20b290e0a1c132594daeba54aaca5c5ff031e) (q (ReplayFast.packedGroup 6 0x218437e861c922b1b3492b4913ae2e437c074959e921f1c7c969490d9a9e21ba47ed5df2ad105960d5816491ef0ce419b8b7c91eb1c6c96948ed866e5592471c75b1abd2366353862c918b34dc4b68d50912306bc5244853820e19e23e4d5df11111e0e1dc8cc68def22443744679801a51fc9fc823b32ed0c560c6816d039d093e17a976e83170f2c3fb4083806a093c0ed808325b608ca05dc00d2e6d006e072954080330814aa84017b0ce04a2006c00d0176006c00b818b062e43fcc5d92310af64d6400c943727f5062e00b83150b86563c33c801b001a62ec16e92310afa1c3c9ac818b275e05cc2cb418b802e006c33c877703160e2236fc33b1f3919e600b83170035178e30486788b8f1694a4545159ec63d6a1cbc38d077d0dce2a7990086db1bc437d949285531bec8df40bf899a52b205ec6cb27c102b6b2b82b880af1b249a04055a322443c31e919e8033006c00c800d021a01463bc92aa802f563c4e6805500a2167c00b89a711da24cc2b09207114e217c2da88fd035a178202ac01b06225434be589cd00360c44bd68051002e269c2a389bb2e22538444f883d285e261428085052835014e26698b280a3014c02880bd00ae01440298017088602ec0569171072d014602b805500a2437205ec4492835015e02b844900a6015c21f941a80af014c00b805500a226c400d8057017a4e2a02bc0bf015a015c028845107a213120c5c01b01764e2491894370709050e28988c4817b02fc05e80ad087a511cb2a82b927721312029c0191e0623b44c28017139a050c0c589a70b4215840d0893300a64fb42ef40538036015c02a80530b860aa450b873128060dcc3c142a98036015c0298583133a0c44be7418b802e269c2d089cd0ac2050c0d0892d23dd045608a818b0f19050e00b836d0286160c29d89a700ae015447682a91d92273449989850b8e14543689599137607f4224805700aa014c0288ef7200a04c4cba45c78cda38ccb884515a3de229443b889f0b4220f402b80530a2a43c44dd872d162614e228ac6fd09e10aa600b89a706da050c29d85c3139a0aa4499434986ea1dca154c71f31f626120efc2c303f60d24174414380a601440a188ed002e269c0ef85610aaa260a0efc2a903be24ca1cbc05300a2050a1b6c0170036014c02883112a1a1cc4429814388b623b200bc01b002e0c4400b801b0ef2050c1cb87730d960db21cbc019001a25520a1c0bd015a0ae40a1436daf7e02fc05e805700aa014437090dd2f521a8200bc0171265050e02a80512a2100762d592d2802f23b400e85c3002e14ec2b98579139a1c7c8f7889d108e267428a8984802f005c0a189291399050e1b680170286006c3bc85b70ee61acca0d805300a20eb421f83d5072e23640dd974d026e04cc751439780aa01444cd8997131a1c7c34889a1046a50c21b6c5ef0039005e00e801703be17bc154c05500a60144c4481e1250e07720efc01b00a601441bc837112b6405c0eace9f05c63cb20a1c01700360154029805102320754392801700361de405e80ad0a9e150c4e289830b6e1dcc359814305360dc415c825f0d964f744df89ad12761c5434386050dde222443398b329ae132ca2a41438232015402981431cfe66920a1c05500a60144090401d802e006c3bc805700a6014400e84d50dee077c4cd81191e8616dc2ff837902860aa4750850b1d350aa602a8053072e669428582192005050e029805102863a7a0efc6f7003601540298051133a153c08c81d59d3e405c800401d8a7615cc2bc801d23de227c0ea899712f21a4425b8faf2de6259c48795df0d9626320eac11903aa112402b805500a601448028f53042a3fda0eac0bd015a0154028866d0d2219fc34589b713563ac415c89b0803b15cc05e80ad00aa014c02889c51336046400e866d0cf61a1c4dc89ad1d620ae448a82a51ff20874749401d80aa014c0ea801d089240120eac05300a21124751401d842a014c989401780aa014c02880170ae615e447682a9003a266c08c8ffb1d2a08740ea401d8af215cc29d841300aa014c02891ef003a077c08c8ffb043a3a52154c01b0ef202f4056805700aa014400c800d0bd6178c08693fb07121dcc15c86cb05ba4374474870f0e121c3418086a083bf14ec8f785790ae6104c029801d023207562249024803b229c3e0889f107a176402b805312f2077c0ea801d203e0b8c15441d5822a408c0c08138803b176400d805300a2006400681d5003a3c8a154c01b2a2640a41bb950683bf015c02a80531ff6442c888811503ab125c2e3401791da273400d8779017a02b402a805300a20064006845b03aa072c08685b70ee6005c4cb869111e2227c45288670f12077c36582b92a21077e4cb86b300ae0154028898d03be0eb482184510e0e1c2c7cc953683bf535c4c94017817a02ec00b85ef29d10756029805108b604642f788f4808f1334af6401d8396043200dd54b0036011c3a789cd0036552c023874f03aa66841a2853b0cda253c39e88a9101a00741b6894f0556271a00ec94f0036552c023874f03aa66841a2866d0a761cf4454880d2cce23b40da89a7003a077c2b985791226243c48682ab0e3a13341b3876929250076aa58047129e23b40d58449017a02b415e81d50036552c023874f003a003435488f70c16042486f83e128c5) (ReplayFast.packedGroup 6 0x544e38586590a715436498856d07c6651aa83c5631a8934ee69d85410a9e29baa75d4eb1bbe158453d54eb8a8e5b82a74c49f314553860cf80c6a9a71a2ca0f51f58eba47d26edd4d31bb6153c54154d38ac2151c53b54cb8b96532a8fdc6c723f55316082802aa91713347ce547f8b5e17fc2e7899ca8cb0814bc65455821e4752410c5a30b4235aa373c6e71041512e87f8f52a88f1d6c7095435af1a0ffc370541f8d22385aa01d6490b522cda9c7c33f09fd4d4680195faa65313847b14d2f81e6043268fc4dd03152c067a7978330b64b548b9496792ce34bc580497992f265cc68f4ea18b7e4e3a692cd250b562c224b0c561035a5caa4aacd031d41244e2ad9492853f49741a292c6846b244c5878d531ac61af460d871f26a2500c471823525a6167c2d285ab1a9234ac9e786cd173e5ba46af42359ac64d44994889f10ce0c946a986bd18361c7c14f834527ba357ca9894db0d525dbc11a89a0853f0c946a98c1b1ac64d44994829f12aa356452882cb021622743f886bd0e3e258490086010dfe60cc92e8d4492c3294419282cb26a2306c4b0810529b63e6435498331a8a5ffc08c82e7042a3a8a4aac8a510ee5a746af429f92262c3c1a08b9f26a24ca444f8867064a354ca018d39053e0d149ee8d5f0c0a614469592310d9a536c354976f136216cc9c5429f92262c3c6b193512652229c42f889d0fe2227c41e83250596306c6a99403283e294469c8341173e1da438f855b331625542788d451a56132c380872d0b661b3438882eb279e043c6a48589053e489aa0fc32526a2306c34f8d5924626284a6d820d136207f41b8911892270c946a98d630d7a306c38f93512806238c48992d3283e50c60848d38a83f167c2d085a71a9234ac3bc898292274d4419294030212358c5288d5306c234e42ad89551a56244c124814ca8070c9444c94031836238c6a98d63161e4d4466a86bd067e4ca448788a90b4a16ac2d4880d1a9234ac69c810b14a206ac9568511068a2e7c78195c1321d500e1928d5302124d8c16593f92c4e291c2e853f982a20b2c4908853033e50729fac191111a07429f0c4d70b6e4f829f4c3ad27c715b4ca353e18ada59aa9e9c5af279d34be4b385a51a5d4e0e2d5942aa3eb0ce4af74a4b89be509cb928589276614dc298840507d116b604885c102ed0c966b281a318361c7c8fa8c89270616b447183251aa6358c58786bd25a64ca42cf85a50b56227c6a48d2b10f61de426c990f173e357c11793d1020a114cb864325983647d4644938318da292c192889f26510c963fd83251ac62c3c66a996102be4ab29dcc77b24094e0e8fa93a4a58f1de496351f5821216b66b281a30b5a4ee49c188e31aa6306c6b18d39161e1c7c35e97ba8b5b068c2d693d30b5a32249dc8c1b1a723354b3885412652351444f97790ff647d22d6cc89277234c46a98d630d7a238c60d8d390e3e1cdc9ef889f0b5a357a9dcd3a5277235929e9d6710a7613542e58a46a773068c644938306720cdc489cd531836358c69c8cd5173e255438f8d2b0e6e643c44f877910ce244c6af53a599120cec58750298396235481484d4a7075c0469c53519aa662ac6b153298e721c7c60d4c6da6523004994989f18d94ca66448347183540ae8158f2d0262425a993d48304894c4e9cd88a2a5b71b14ae552bfac1e4f0a955c1f125854a762d292d2a537046460c52959fd204d4767528789ae3d8a932c70f2851498e9bc9904990f1dc41364b0789f604145834c1583561442583cf990e21292ec1c8c871aa233345838a4b3106305257fcaff0b5616946904aff960a168c57f43639e2e0d8c765418f831e04b2838c0b30186073a75cc1dd1d7241c409a8fd69d73077475c5257adf22e4a69ecd511496153c69e508583c24212914c347036a498cc7651f5828264f28f8c22f0f1d2da6133938304d523de47b8c6d067a2da28f1c70b0e1e65920dbc02f036d46c638e92d290df0204b6747df83e24f0c151886f0fbe478a006c00d330545c60069978a1ff0034cbb4e2f801a38ba878c00d2f2143a60069294852f003414b5041801a6422814c00d2869408e0069884a03f0034c495017801a5fc2801c00d2b0d3e6600690409ec70034b774f5b801a4d42344c00d0d113d4e00696ec9e87003494e4f23801a4afa781c00d2b793b7e00697469db300349f44ecd801a3b32764c00d30353a8600696649d370034bd34e1f801a387a74cc00d2f0d39fe00697389ceb0034bbb4d03801a340a719c00d2e69353e006973294930034ac44a17801a59124e6c00d2c9d271e00690e8938b00349fa49c1801a53124dfc00d29a51eae00687aa93770034a3249b9801a512a4aec00d12b926de00693e2935b003499349ab801a48a24d3c00d2651031e00680c6933b00348fa402b801a00aa26ec00d09b9266e00691f090e721ec4394913a9ae0eb448949978556264e19f81ab06dd2636047826a930b0cfca754983a43a05324bcc5a90b4e2bfa4b3c5a90b422c124adc2f72ff5040608085988b5b1814b0284ed31650da6161993d068e1e34932836901d6057c0a287c50b59255634187690772251c37986f527a6507a4a7c6cd285924f62d383b9127a1bcc37a93d31d31251eaef953e91fb156c47e493b8d8a1adc5cc49338ab63e72496c2c105b9243648695309253))) (q (ReplayFast.packedGroup 6 0x156cbfb82a90e750a56ceb8d850d2a005c3369577339a0a546b759cdafce005cb3199ccaae7675c6c28695002e19b454c8a6b26ea1d6c2d4957314ee0a5686295ad052a62841044d858d2a19b4ced8ad11b09676eabb8eb11b390aa6154889e9b231a2c6c859d98d163782cebc68b1c2d639e2e598e6b3ab1cb420098ceb22715e4a0d942109b2644cb2783c708c5674e3458a8cb3a31a2c6e14acb95962d2455b8af91f762b8ace7c01f0cda570ace6ce751f41672e3458df4b0cf1a2c70755c39a5a0ff47194b458d222d129bac67f152927762d389dc9b5b137c2e595c29adf4dd46d6855b14ed2f4626f8bd0962f35bc59185a7162d35be2d485ab1add5f9ec3397e6b39356b498b90c4968b19fc5a259c5802e6712ce3c0170d163162be8cc3d0a9e28525e8c4010e5a2f44be84db9b38e2c942d28db8b38f16842d48b3c98871c7438f8c42b38b19fc62f5445a88a031ace1cc4f1a120da4659581b93ca16ac52c57e79ae216ac5925701a7ba59cc1ae5665a3a64f740a497e7018d051e075814698f331e419e833716e5360ec0d9700963f341c2d08cec962b2c5458f4c3f8e3630fa500ca010ac22f2a410c8212cca360ace0d5a907f21142cdfcdc70ab62a426b5cdcd0ab62a5a58fcd6b163d66f66fb98eb8ac22a42b88d71131d62bca559d9bd15660cec5b959bd86820ce456f59bb8eb653ec2a98e00b0bb2d1c27f8dcc85b3055416c56efb0ba5bbacdcc34116f566de0138015021966d626f94270b2a4eeccd9d5a90a6d66c639684010ade66be26b98ceb35b297c6c09905192966ae61485a71871669e6738347192966962d38c02b343668461085a71859313662685a1186566862d185a11839586668585a119ed053eb2a84df029e5862cc3c4e12d1140ee387903aaed3314c2a98c38ae930b740838e3296ab5d24bb48b9096a72d5419e833716a52d565f6833916a92b0656085a50b563082cc1d9831652169c58d59838b5216ac6ba55bfab7e16a42d38aeab2f3283c2d489d4b2ef2afc2d48c04962b16a42d38b14b2eb0cfccba51c186820ce4573512b8ece646439d889f238220f48958b29310e32927b0cf61027165d619e8abab2e71aec7094b1d8ab62c72cb2c72d080254ac3334ac19582168c5635649ac3e2ceaa01c3b919cd2b0ea018c1d0b562b0aa01c5a90b4e2b02862c72d218936ceb2494031b65655e1ed8e7e987f1c7438f8c3eb28f172c9f0549b8da2526a344c60b0e5a135c2b68931328e0f3c3444b9b97360d04585594d961e16ac6954b9791c63524587946b173d24ee49d8b970d763532c9ac6cd26c964261e79901859a5312c7dc41b1e5563ae1a08b8698fb31f419b833d16ed31f65c6833918f9635e364925eb1ab2d8c19c8bfcb157401c696589f96c60d045655893811a37fc6848c4f179e5fc46594cbf8eba1d6c65f5885b10a356c35d8b9ab10b1ad43608b98b0cf16a42d38b18b03f16a42d08b40ae1b16bcb86581b866e0cf45b857f1845e4792bf2cf990cc55f3e0789862af970f34be057ad84d6099c06d95b4af33521cbd65787ae360432b9bc67f1b955a36c9a86bf32ad361633f8d851c361ae46cc562b89c65ce2950c6c92e6d3a66a6e860f1d3144fe117913e9b6b4ec4ad494ca9b2f2a6435d8a049b0b1ad435f8d969adb35b46c285a71b69475e3ad8e1ca25b44b46dc85a31ae144b62d0968c9ceb1d6c7134d55a3ae36e42b08a6a802f534c3369787225a39d400b8d5507aa15e482184db2542566625e929e802f534cbc3912d1cea182c00f866d0592510426d810b2b32081400b962a9ceb16dca69801f2c7e135c2b689311aaa50a430583cf1ce94c562e1981ea25b5ea4164978729a619b43979315225a005c102860b003e5a448b853158cda5e6234ac6910d2a358a896c72f0cda10048969509096a4c5297ed3b13226118a00bc60b0e5e542433183ff002d15062a0855b25f94a4eb3c843d2a5e1dc43b696790bfe10bc94957bf8d9609b2bddc01f0cda18bcb9ac60d2e695e1ebc397a8af5b082c1438266af531a4433f8e20af4f039415c4d57816203142624d558d2a1cd46ab867f1aa94bf63488a76802f1cbc97e930b002e4752b15c60b0e5e007c336967907ba0f3cb159598af33182c397862d2cf21b24b8f57878cda534cbcc860b2f0e55dc262943f225a10bc3175799893e128c8965791840e1b82bc3c66d330e12fabbbd43f31ad5d36bc494c4ae9719b475857478eba3292b9cc7312f312bd657a81ab035e29fab9bc01f0cda18cc1e689c4ae6b183ca6257338c1a6532929d2532e355c4619e833f15611f2e2d38fa082d71f2c0b55701970e0ce463b4d6d8b42168c6b64c7997120ce463c56f98b4a1782b77ca7d0aa6299283dc6c320f554de87f859c954b2a94a9b833b06822d9ab76c7710b2935ae2d58d6aadc32f7c19c8cbcad9f135c29c566ba14a129cb2756658b4e36caa66c1c10b6a052ca66565589be5d2ab27c4d90b625916b8680f30b35583e9a69752abf72d0c5ed80811b29570619f8ad8ab7b1364388554b8c26552aaccc4dd1dbd563e19f977aab130a3cc6a5587833663aaab4c3512ad10b46168815306a60cc2ab4c353018d559627284e708c65f942cc49bb802a26eaaa8c0f923a5552e30894c582165312aa0c5d72a7f06642cd5537867e2a92934c33f24d1) (q (ReplayFast.packedGroup 6 0x5936378964ca02f008480b50918d6a42424e2d77d138956b634c95aca18b1a6486240198c260062be5c6bd3335491e34e9246a79316cc9e4537d81ce4df2ba8c0272ea15df630697ca9ef301c47bc573b8e2665fa194c32933253b266818ec890731d6c41c56bf8e2a5df292cc33f24b10d963b48364aafb1b0cabe56598b42622aab1c6b52ac54e0601b9380ac9b1d7cb5f50178026405aaf8c54b2e753f4e2d98fd2ab83169caf8501fa16e407a781d64d1e05178e39085e298af64ac35e86b518ad3da648a96592e2d2cde57989e5036a2cda570c04526b1258e39a861712c60c92555caab06763da2555cad706722aaa55acab506820ce457051c386762a8a55acb7506762ad25f9d1c32b822fca4b1c76912c61bd4af559f5867a0cdc4f859f3b3e6156c2ab8a2cb3e728c42b18cc6b3e367c45c0833918e167c619e833716d95556cba85630ed20cfc19b992d2aaa2b6acbad975067e0cdc4eb4aad955a67b42a799ef93b20d044f95721ae422bc2cf6cb8306822bba513c3370ed232c49648a2697db2fb419d8abeb2eb276419d8a1a98eb2bc419d8c7497e7470c6394b6f867e0cdc55e8ad913ae64b41b94b67835a0dca597cb23126e2cba029cbf30e6e22743f8889f16a62a943b4860502122dbc029833918e2590463940538e265cdc5c1805316cd2dbe5528bf302121cdc44e87f1113e2d4c3b4833d066e5cdc5b79641899a46fa63dd1c517160ce463d51c5867a0cdc5ba4a338ac628ca556c33d067e274c2a78aac99c365d457e834117212fce38e871f2c820cdc5f94c6f95aa251c8e24aeb99c20cdc6484ad595aa31bc19d8aea95ef67ac63d833b15ed677e650833719e5535619b8ca499af1cdc44f88670ed21d9cb0294d129aa677c19b8cd6b3d70cfc19b8ae095ab0cfc19b8ad4983b2d0c19f8d1093031b34047898104d9294e1db83b5183a294c08c8d66a35b46cc79884192359620e14a8a9b1696319468b9883198167a69d895a917f959aeb27846301865094b3559adb35a339acf3d61f2ead0a46148866487cf22c402283e6b3cb128c2614bd582162f52cf1c711116213f4bb359e1ab22410ab13d6273305677e1db83b519156776cee994c9467152c51959dd8ac6152c53d59db89ae24c40828f62b3b330a42d58aceb38b0dbcce28366b3af2bf42d58ce6b38b671497d59c38b4a16acce144ed8e261814a2e84ed0f09598eb3192d2b3a706acce8c3731bdd673e62785a118695fde51e8cf32fee2be2ce6ccf3186a373c5db97f119414b9697284df1ec5672e6db85a51645671e6e385a9168567160d593d6b30f38042d08dd0b27b371c2d08df6b1db401c7b14933852a24cc37897a98df61d6ca7d891315352ec65e485a117615d2e4878c48a9e7009c2029986985b5d141b34a0f985a283c60294f316b15cde5c08b6d175a64144fc56499ba213fc5a54933a7be1bd438f8a19187224cc567563994de13fc4f64c15965230545dd4dab9b560464534561f852a1d7437886fb0eb6327c4898a2694af169452b4a11aeae4b4c38e871f2c7215845084c3d852a0eb41e88c3d158257d438f945d1b0f587cb2485ab1b0d56461e394c4a6eb64649694c3d8e261ecc96988610de61c7438f861b187935bebf8993d068e56440af8aad31da274a5a2c5410a0d2b76200872d335d1a562de83d124ee5e6c2a0c4db29890a5634a829529a6150456e86cb0cda18cc1d683d50d226714b9b93750e3e156c9f94adda9a65d2c2a0d7a90d22005c34a94d3052a19b42a081092cc667246b79679075a4fcc6ea4ab799860ce45f445418d22005c34a94d3052a19b4c4f8b4533922b742a091ef113e20f4ce38ab733162f0ace3c29506822d3ac70c1cb0b7603cc0bb53f38ed24fca4afc33d12bd2c965928b31294a27a2b0dc579174f5ffcc704b1996320d045d34add964a0d045db4ab195622b741a08b7095630ce419d8ab098ef586c56e833f18ed66ce0b7826496272c4c3885867811a31f2aeec60107d657726c1c08d1b0559f6b3e8ae306722adab3ec33b06822ddab0dc33706762bca934c71324d25fda6ecd61b1bb129f653e85a513c953366ca85ab1685526e30883fd078a139440e4dad8ae636b29f3ca650b52279214ac6910529366605794cc9b234314b3e95ac9b0b37446528cf71f762eea154d3b333650a5614a8109055135f60a8941c997f28f4c708d009887009c0954bfd8b96053a3e5cd7d09ed0aa614a8695002e007c3368735055267440dd99c733a61f2cce585a1240e4f9c26584cd33b21cb42008d2d1eb61c423e5d9d30ab61a5425b98670eb6671c38f91ab0f963642154c2950d2a0aa4abb8d991aaa44b43368d851d62023465f8fa1197e1a5400b866d0e261bcc38f8c4318c62d8c5fe949b2b59366600b869505521cd4b4899cf1b322f8a73acda30b4e37526ccc66d0d2a0aa46cc99c91add366614a81cb0cda005c34a82a91cea3614b3195772cf24a4c1d6872d0e763e8444f883d1baa35f627985a7099a35f2154d73705521d6cce293750e3e156c34a866d1b0a3e842d38ad11b314e7e9cf93faafcf00a41d1899aaae710f426a4d998cfe366214ad9d7052a1a545a2c3d52f750aa633f8e1a852b675c6c28695002e598c14a89e9164a2d245a2855b0eb655dcbf38fa0852b005cb3199d71b0a55cc14a97370b52) (ReplayFast.packedGroup 6 0xaacce2431d8e3e1cdc44f886729ae0eb4302873506321c4c9188a3f27c61cd418c831d18e528fec5984cb208628fa4b1c735063248c418e8bf2928b013414a871f0e6e227c43394d7075a4f8ca9886b701da22a4406889d0fe21fec3ad87350632251491891ed121e258c0f88ad50d9a417cce98ae295ab35bc5bb49638b6e0eb414a873509b2410ca6d9645046a1aa479295a9294125169f1873506320c7468040ed81da32e470b80ed052a1c7c39b889f10f6219c44e875b0e6a0c6435b953129ae0424b6982dd058225144b18a1f2ade67d40f8890f09da27e250fc71f0e6e22a440682ab1d22287c4a38a1c92c7461c0f8956f1409251607682950d6e1cd418c81092da60b7416096bb0d6e1c7c39b889f10f61d6c0058fa118fa55bc58f400b8e3e1cdc44f886729ae1c4c3ad8605112e0e44a98803910f64f6444e87f109da3284c82800a81db03b46884231946e1cd418c823119f60c76b0d8119046a1aa4812805f301e3c92118c56d3362241a076c2950e3e1cdc44f86b7113a1d6c39a83190e26042416e82c101da21442768cf681db1c7c39b889f10ce54c439a831902125b4c16e82c1114a21dc0f880ed2d3a0b3438687090e1e535c1d686050d6e21ec1188f693336258ccf842318e3e1cdc44f889d0fe2219ca6b83ad10f6335c11a9995128a31c467780bb07fa0eac22995d927a21b4418e92710cd503b639b889f10ce535c1d686050d6e21ec6718f691719014e2659042809b0a5438f8737113e219c450875b0e6a0c643898053009a64a407682312a62279453e98de846348c4cba890f23de275c2d28a2081db1d6c4ec9943246265d2026c735052a0c6402981d3009a08c459b80ec84631cd418c875b0d6e48c411896bb23da36e448742318e6a0c6438f8737113e219ca9892310d6e22a440688a510ee1d6c274823105565a744c98ad523de64b41b74ad5866e2dbc56f9555336208d2118c71f0e6e22a4406889f0ff647b448791ef33862b8a026c29500a61c7c39b88a710be01346838b372df22bca026c735052a0c64029871f0eb61adc9188231009a5c1c4938aa518de6284366935900821df6135958d04d9013639a82950632014c38f87370eb61adc44f88672a6248c411881f303de21ec9ec94d70c0a1df40268a3f846a288e35494db1f551df639a831924621adc3ad871310a257dca539736809b104c27492310e3e1cdc453885f0f8222743f888a50f12227c3ad871318ea0b74160804d112e0e445118ad5077e4d5c4088bf309a61df2511c6e92e561b5c36a86ef03662076088821f027508c668491ed33262be2076d093211e11243544053852a08c4029992902122a4439a871f0e6e227c43d889d0eb6576c5f196d3058203b4ab789f933ea13b448740ed8e3e324a029c73506320a5408480530d526732029c735052a0424118871f0e6e227c4338319147e023451194d7075a2f8c38782c10e1a014c28480ed0b82430cba483fb103928fe14a810904621c7c39b912d147e32e635a96ba947f229c42f8dc31bea06d48cd8a3f0b86214c65c512d8e6a0a5438f8737113e21ec3ad86b72ade5b4c649d6bb225a5d5c58fc33733be251c6494231852a1cd418c82310d524674084858884630a5439a83190e3e1d6c084964b17ae666c58f8230b337042438f8737114a21dc44f88672a62576cccd8b8d120a5d24b4e949b1711592e68881090e3e1cdc44f887b2ade665467b4ce399e6251c67153f1a4622a925e4c05f17912dfe5c281ad2e565ccc5bf4d838ada2f26a6d8f2096e30cfc9f84a23852a1c7c39b88a9101a227c3fd808d1b06288c5e48b712c9632b2ce6c58923395cde9e4990117c547be8f788a9101a22743f8871f068e5ed4109836696db07c45534053a3de22743f8871f28c21adc3ad8053121e13b40f8973681db1c7cb0291ef113e1c4c3ad8605112e0e4444e86b716da251c27680ed121d2db68f7889f10f64f6438f960528c200e4302800b03e22db2ccdc1f11702251c5bf5995928e339acc9c5a52ead2e9e39a8319174d283e39e88a511521e244068a0f0b422d7462793a91895283e5078c34b2ff3da460144ff808234ba1b6c5a906da13fa929d2530219624e35d86b517195fc666197f117d1574e046875b0e3e0a54c4999cd2cb21aec6cb95d316ed51f65dd93a91b9947963ad8295171a624c35d965896d72e046798cef312e31c247cc709207508c614a8d8325a503b619b833d16d5002e8f7889d0fe2227c3fd871f0e260b0c47c91e5046262cc02680ed00152f26bf8834728fa2f22ca1d995146964ae36986e8b22f1c2481d83fb1c65288e4ff8fbb144555be35b956e9cff42dc3658e7ea7e7543c1d693f2af1f0464ba6556f8c0a58141d68f6893bb16a44ee42e18e3e1824369956f05c21902ba6d7ff207d39fe0838e7e94371d6c08489d910ce1adca6b83ad246265d450d87b331661694265904314690b1616382c50ef9574e1a3947c99b3574c3ad8b8315de67b4a35977b19f233642bc9420ae674ff4c159734967b2be40da8b3cab370414085901eaa7b42dc365978f2e992cde59b959b2a7a341a9c0c0cb2701544e3059732846b1cd411a54a98e0a544a914c3372451526619b94988cf352a433c4853a952214a49ec5531279260e2e08982b11715d4ca1577d8e3a645a46ec0cb11b9)))) (q (q (ReplayFast.packedGroup 6 0xa5438f8737113e1cd418c81632bbe48c4575416380161d9c026815fad76373a026cd170017002c50c800b052a01340b1815f0e7a22a440681a50546264c56741a59546265c5b14163809a002c3ad873506320a540af873d11522034b1882b702c604240d2833d05464b74b33975722ae454c157923103ca0e7463641e5889e15cc784813103c90abe39a8689141d06964818b632e920aacc5b8677002a2d8434c8b5700d2017c7844163852a1cf4454880d0212058cb3380ed068a2484c2b4163856e0a5439e88a9101a22943c4889f10ce1cd44808b6316be2d6415598b70ba2535ca9d94590cee454c354843916a61b5c0d2915082bf002c60740ed8d7625aa026c29501da0134005873d115220345678993055631a2076c04d00161d6c39a8319052a1c4c48f8abf181a1cf435a889f24620b745f697572ef6300c9e4990132ed0136005873506320a54026873d113e20f40768109216e543cba483ad079a057c3b284f72d19057ea8783ad24621cf444f99ab107a1d6c38984f729aa2142076c295009a002c62b810918ba1cf444f887b10ce1814a6b83ad1ed230a4aef96bb18690136005873506320a5448f873d009a227c605883d0212543cba48c05075a0f34cd284f6809b181435b873d113e219c43d810929ae30141d6996732fd002e3ad873506320a54389871f0e6e22a4450880d0016013415780ed056e29041b486b513da0cfcc6f82ab06de057c0b1905b1f3e03cc020809b2e6604321b4c2950e3e1cdc44f871313d228146cb938f28d60da2157c04d052a1c7c39b88a9101a1cd418c8875055e03b415593f106d91a2634c858886db48c4ce242e19c660b72157c8750d6a013400582950e3e1cdc44f87fb0e6a0c6407682af27e248c457e836d1b090abe38f8737114e1f0445288770e6a0c644a982e12d3a0abcb79890516fa1a2402f894517050b862db871f0e6e229443b857907aa58fc8ce97ff2852586c34c902109960b8467e49538d6a1c7c39b88a710be227c3ad871312a62dfca358d0a92a75bcc553494b835a2e1243ac875009a03b414a871f0e6e22a4406889f0ff61cd418c894b330a264a4a5d231159523de305983290eb0134076887500160a5438f8737114e1f043ad8af93126664c68497f70e6a0c6447b8cd300be360c6808945823204ea47bc5b70af258fcbff8cbe81db01340058735063203b43e5cae12a1d1bae0d58b3c81db42dca87990905b901360768cb9009a2902076ca9f009b013465c80ec873b017ca6d8f0881db013439a80ed2da65fc2118c2a317850796bff900c81db0134076810900160a5438f87371152203444f883d0ff61cd418c86cb216e543cba4923105ba417c1d683cd0e123284cf487ca809b03b4084800b052a1c7c39b88a510ee1cd418c804d056e346cb4e823103ca0abc1ce82a512a63354ba4805f002a01a4784439d8e5a1cd418c89052e9210145fe42af856e1a9c5c482a522ad07962b981e522a60a945c442318e6a08c4157858512890abe34c97ff22ae40941528119170508c667e894b17120464ba482a518864032026c00b052a1c7c39b88a5104a1cd418c90b72a1e5d241d683c9009903b6084800b052a1c7c39b88a9101a22943c488770e6a0c640768231056e0e7435a82ab2d3a62dc37591530da21b5c2c48583087256b4209844311ee45444de914f034b0abc0d2836e873b619cae942318e6a1c7c39b88a9101a227c3fd83190d9642dca8781032e9248c416e905f020e0e641ce83c90e1201a42c496891e422e9c02f8c8281db042400582950e3e1cdc45288770e6a0c6407682b704625a744b188f72a3a167c86197492416009c68a872d03ca279620289818b125a2247bc08d063231e40f28589179223da0f2c699218a36440f28be292c71cd418c8583128b2e9c8a9892d854a2e0a118ccf330ce4792076c71f0e6e227c41e875b0e6a0c6407686b5046242dca87974905ba0f241cc831d8e12162481d42318e3e1cd418c8583174e33a467c93f32cb103b66798d092a1e1684c74401ba1be006c48a404d99aa017c216400b852a1c7c39b88a10eb61cd418c871301da002c02682313252279451b93e731bd08c614a871f0e6e22a4406831d0e3e1d6c5798ced1a1e16a435a8927246231da026c00b01da013414a8a9104621c7c39b88a9101a0c7670b82ab13262d0a118c71f0e6e229443b82311a1e5a74686400b81da0a5438f8737113e219c3ad873506321adca98831d001624b49188945143e258c0f889f9271e274a4a2ca6b271e27a2496c6b70eb627645188a3d0b522604493400b863a0a5438f87370d6e03b4454880d0e6a0c644a292310016260451f400ba4621adc3ad91ed121e24b40054945863a0a5438f8737113e219ca9886b701da1cd418c894503e22604a8e95bf12c62db42d48b80930348c45528c6f12c726049ac4945863a0a5435b80ed0eb61cd418c8cf315f248c42d491ed2cc50c7614a871f0e6e1adc076804d0bb222a4406875b0e6a0c64274831d128a0da49189975147d0da638f87371152203444f87fb13d248c419f956b14520da448749458e3e1cdc44f88672a621814450873506321c4c4ec81f1246227cccba8a1b2ef61aa4517986d23390c7602682950e3e1cdc44f886729ae0eb49f180ed1152203439a8319128a0c749188963147f) (q (ReplayFast.packedGroup 6 0x304c35b99b11096493c625401d8eb60a5438f815f003a014c15781630d12282435d92d314de16a44f642af80a600740af871f00160a540b18739115220341b482af1412187c97d9666855f1c7c14a8739113e1fec39a8baf011a3eecbb241639482014e00e815f0016156c0b18053052a1c7c39c88a9101a30546ea41638016156c2b1801d1a720a54029800b02be00742ad871f0ac20abc0b1836917761aec3ad833d25a612dc65282cb2c4d0da600e839c82c7023464c40538016156c67b801d82be1d6c005853b052a014c0b18109003a1a241b484d7290a155c487859f0a0e634caf945578d761ae44fb43698e3e0a5439c889f0d1214ec38989010aae5deccb18874803b04240b1805302be1c7c3ad800b052a27cc4ec99ef0d7614ec1b49485003a28ba1b4c53b14660b04516416380a6057c38f800b0a760a540b18739113e219c1b484d702121a5448f87f68d2b1a2438f875b052a2e8c34a890e8d130cfc19e89d286d3014c38f800b052a1a2448283688d13002c0af805302122ab414a871f0eb614ec49d86bb121e1a54005853b24ee1c3c34446958d2a606a49dc71f0e72227c38989d32ef650844fb4369ab4229ca0b1c05302be27ccb748a3680a7057c00582950ac615840298163055e0da449d8945b1a64f8a49dc00b02be153c2b18163052a1c7c39c88a9101a24ec5c98109160606ac2888d409277002c02989018a760b021b4c71f052a1ce444f875b0a761c4c1b49485174224045ca8c851a420cf4046977b160924061ea963f31fe167c487833f067a2aba1b4c53b0582591a0b1c053001615842b1854f02be1c7c29d81630b6e0da4b1f8cd486d33324160c3d52835058e3ad8295170a058c35d859f0b7e5c849694053801614ec1b498e70016042438f829505821ce4454880d0ac6153c0af890100a608d2480cbbf165a06ac2888de080a71cd41b4871f052a014a1b4c00b02121c7c14a82c10e72227c2b085630a9e057c3898369120224ec5cb49018eb60a549ab8ba312025c44afa974a92031c7c39c889f0eb651741d6884b0b3e446c487833f155d0da63ad800b0a762ef4b238aad0d7630f4a0d42c1801615842b1854f02be1c7c14a87130e72227c43382c102120da49f183ad29ae34421b4ccd919910b066658cf926ae042466d97212ef62bc20afc71f052a1cd41b4815f0582254c36589010e72227c45487fb101a417c4b189450d6a5b4c5144963ada6275a4a9c2c102be0da448089ed128a1adc54849458e3e0a5439c889f0eb64e3c537490182be29021b6ca310aa628d2160c73512020db40af871f052a1ce444f886705824f8c48fc3ad29ae2a42160c15f0e3e002c14a873505822414539854b1a79241629d86948583057c548836d0e3e0a54160436d8e6a24040af83690e3e1d6c005853b052a290448284d706da247c19f8945121e1adcacb9930928b167cb048a7c923f278c2ae89da86db1c7c39c889f0eb61c4c9ab836d13da0cfc969977b14ad241629d8dd90d2b48b4a2e415f82be002c2ad85631a720a540058905055e057c34a855b06d2247c38f8739113e1c4c19f977b096e35d248fc7352da62b5a482c15f06ce002a0afc73502be240685b959b32122f8a0afc00b0ac608d438f829502be1ce444f88670d2a1c4c480833f2ef624149f19357075a535c6ca49058016153c6f282950d2a1c7c160c73500a7014c1608be292030a540af800b055e1a542a783690a76639c39a96d315b1057e005856302be240c66a415f8016158c11a82950e3e0da4005854f0d2a057c39c889f10ce1c4c482977b12024f8c9ab83ad29ae3372480c6950016153c38f829519f6014c1618900920b0a540af8739113e219c19d890127c60eb4a6b8c1c92031cd4b698c7282bf2bbc0af8af28d2b002c34a855b0ac236f234ac00b0ac2158c2a783690e3e14ec14a871312020abc39c889f0d2a5ccc4818d212b1e2c1234acd490e3e1d6c482869526ae56ec487859f2bea581c42546958e7222a4406889f0e26329c595977b1aee1b3434a823b20cd241639a833f2da62b6a480c00b0ac2158c2a783690e3e0a5467c89011995240e1ea959a92034d5cafb8cdb0d721d6c96981e518e921d652a854b1485155e4f0854b13b50db635b86b914b10da6005853b0e6a04241b48875073a29bc1b6855714a121d61b4871f052a1ce444f800b02121d6c3898a6f15221814a2e868909d663ba344c73517c50db685b836d17c50e7669d800a86d30da414a800b055e156c08481e519490da61b48a4086db041cc8b4369801604241b3c55b19ed0abe38f8739113a1fc419b82c3068e0bac09992ac82c733e4b1f8cca82bf4fa4a2e40538e72227c3ad87130c0a517444b804d875a014a005c00b18ca057c02681e5001667acc41415f852a1c7c39b88a9101a002c026815f03ca47140b141e58e6a5b4a0b1d7452cce5a7c1b3415f809a0a5438f87371152203444f883d0ff6002c39a831902be1b2c85b81092a1e5d24918905f075a0f3464f8c910b4e13da0afc00b009a1cd418c815f02c5069635e8e1282c70a5438f8737115220349188e27055630b20afc00b009a0a5438f87370ece04240b181a50e6a0c64005815f0ed21d9c453885f113e0a54a688235096e48c4513415f8ece057a0b1c00b0ece04240268163034b5aec70741638016) (ReplayFast.packedGroup 6 0x18fc29f48338e2e2754506883313dd18fe26687170eb61c941618a970c121b4c31f4a778cda0c5cbf797ff0ef229dc34b94db14de2b648fc82dd05962b5256cc3df158e30bc529805f1e392b5653797ff15aa325c6d48bad054a2b5e0f8890c95ab2b1c08c8c3894ef1a8c56a87cb246229bc6d8811914ed2b5636d9553204d2b16a5988450f8647347b04a25958a287460f482380be208c77481fd1af5178ea59884110ee178c6128a1d80be208a29fca1d0a7e2892560c5a91581275e38b86b50eb618141db95ed250a16a416189d6958f017c74a4a7798622fc45ac85e310e6625a517cd630ef237545178b3114ee16a402f8ac71bc21a345604ac7afde0c5c3bc98a10f9648c45e182450bea32a40e6822f00d63bf2560c3b72b6e5362517cb4f2fde375454f83172ffe16a4a5988450f8658440d096f107120a24c5094db0412630c517866d29721b6cc6c863900be45b462f4a2f862e5fbc54f84cd2ffe57ac02f8e950232316491887cb0be904f65228ac706220c5c560813d15aa28bc550813f16a12b065228d43161a34dc6a38a4f183206b4ae394b2945f2a1459f8ac1145e52ca09ed04f164e29b46dd81ad14da36ec6d7813d186d2b5653c8ddd027e2cca563cac7148a160451f908f15422b2e70381ad16a12b1e2c0877731712b06542811918a12afecb495750711295606292ae8c7f0fc431f48e991d20c020d2cd17034a2952556c0e709892a2e10f910490070f543f4c6992cf1069671481a50a7662ea0d2c3170eee52ac0d288032ffe408454d8c65023237aa0d2ce2716960c5cc7c8777295615fc2be81a50d3a218a0d2cdd10eee0c5c0d287e92de20e0c07281d1031a474c6f584cd151633023f4cdd1120a5fbc1a28e1d2d2a2ab470987e919812ab66208bfb099a2a2a3f4d9610fe61fa2545c5a90eba0ceca564833876620ca53ed991098d295668b8a7d1c5214ec18b8777244a52443aa96fb0e4e28cc35187550e0e295253ecd170bd638a253ad7ff29b63a8a411c5a9104529ce6ae86931c4929a63148a59a4ca0b7252bc9290d5117ae2f598ba94ab3a1425f45eb9abe5fbc2f588b5862e218e3bb8a1e8e8704647fd45eb916a1d0c43186a30bd622641658a4382162c1a2f5c3170eee17ac51f8389070a5b34a1b4a3fa47655d245ac3170eee218c93a97ff0bd61a5c9188929147e22d42cf93471b0d28fe35993651b3924a6281950e916b2ad42fa81a12dea48ec8188929081e398471f8e5f1c62144c02f8a7490c717ac18b97ef10c629a45918db71a6a06b402f96cd167222d475f48638bd61ddc18b88630f961c5c4829231156a17d40d089290d66497c6ce4929ae4e38d4700486390c6357a48dc6bd0e2e0d040f898e312523e72431c5eb0eee0c5cb4d866d148628fa09fc1ad00be246c431813e9487643c25f4a3f8e2e241416e8bd705962ad4b9385f5034228fc71a8df2947f1c5c3ff886b076e186c37e940a946b56dcbe545eb8bd662ea519c3170eee1d543938707244a16dca1498bd0ee517ae18b93eb0af65fbc2f58c631532373c5a48de91ab616a4266811909e228be42287c31437017c09d45eb862e1ddc2f58a1e8beb0e24c6283848bd7286c36d831727d65fbcbff8777145e17d42f54a2f87123aac6f58a9b31b244e402f8e9502323192513c777062e1a8c50fd7c30ea5286e18b93eb0af65fbcbff87772972286c5348c331a6a36ac02f8e951d5640c41c44a1b862e52e434b866d0af6286c58b91ab143e2a2c6c78d4d00be208a50fc31729721a5c2bd8a1b07be2c5c9f597ef2ffe1ddc2fd866d2bce50144448e5d07123aac78e951514ea1334bfa940a943716e418b8a1b0bd717ac0e282dd0e1e4ed42cb4a1b862e5fbc3bb8389070a48749db82dd015e0b2ca1b4a0fb1621ba24fbc66f0c06659a411c3b3085a208c27b453f87660fc429f49e38ae636d24f0c5b522a9265e6f2854f1521007626c801d0736166a4b5d4431f323b7a40ad3d128a60e3c24a881486db0db42b0855b19d5258e38e97b692a730e42d48ace92772d642d08b5c923f2e945da8bc12d062e62482d9cb0b4216a459d490183e22f9243ac739113e228443396be8ff7593496947e58eba243a3c1c867107a186c37e84f48d77154c48d46b98d7e1ba4b9597c50dde177413b818125191a5626b87f68d131a646c845578b5e172ccda85af2ef24ec42e581552b5217fc99f853685535de49d885cb05510e761da878284fb4f64aec93d104fa1f921b4c0b130e90b062d18c8a855f42dca8782dd07920f5c7194163879a38ca0afc6c92a46239a029c9c128c5007626c974f2149002e00e8a9b003a002c2ad8dd100a6002c2b08563003a38046af93e3075a16dc9ab99b12c7e367c70e95af1c25014e005854f1bd6007600e8a19003a002c2ad8c3902be002c2b085630a9e007429d829500a6058c16082af0b6e58fc60d42afa90a1d6c5638c131582308419f86b9055d0b062b1854f0a760b046084163980e300460485b72c7d014e0af800b0ac2158c2a7801d0a760a54607816300a6306c9f183ad0e264d5ccd8965b0e72517444f8ac92b1e308a029c75b18922b1c60980530d6e0cfc2cf82afa5a61c6c56e8c4a82c7158c2a7853b158a30440b185ab2842307a0b1c33f2fa21adc3ad937482bf002c2ad8109003a30e2029cc491876))) (q (ReplayFast.packedGroup 6 0x27ac7c48abd173d026602382950e6a291c14b831132321cdc4508e9d027e015c3bc86a70c166284389875b02ae36741228099075a18a43b9859f22561eca04ccd9d0e6a64642c2875b2a461dc456081a106f20264cc18735148e16147c482950e6e229c3e0889f107a2284554961113a6621c4f84ac18ef217fc50e982309423a241c34157a8c61b2c970979c827f011c74e87350d4e0a5c0ab98a1158204fc547c2cb2c1a0114697413f808e1cd45238297052a1cf456083ad1d3a1a9c0ab85850e261d6c547813f1b3a2c44562413f9d3a628412282950e7a227c41e8629075a0f6c08680f701e604fc563c76509ee463a09fc73d113e0eb4389875b158a1da42cf938b0b365044b1c8f8917762f4c09f8aba958b227c41e88a109ee2aaa561c2db16252aae55587b29583011c39a8e9d0913057c25f41578c16518c021c6cb02ae0d249c597bf04ce010ca0884891a5e474a244d8a1048e030406285d70201055e36588d13142055c022810d004e03cc92189cd09120dc4bdf4157af3a010c24497312822490c05798f502ae54da554c7130f662aa45558ad33316320a547c735148e0a5439e889f0e262a3a55ed16304322a7688e841922412a3ec428b96852f011c74e8735052e1a9a52ac0b1151d223652a96cd111a131a547c0c103a12a169d293de94f30a24c11835e94ef12fca0a89c4941b1ccc36d8a251f5e1b3c23a824f849e451c20c8a0c88072ea49e684030dc129b624f99688603039498081d0852f0b74384870f0c164d643e5800f002a01149a6940d02be1db450e838907060a5c1804a598c9e28969cd922f31452856327939a86ef0ddc2fa49eb9e023d443558f468cbf03440de45e3a7ea0e0a127cf4b1e0a1aac7aa40ad808e04f42f180ad049e197c41949d7a69a241e2f28e66906714eca0d465f86225ffc2db94db07ba4b84082865f03464a84349953d13d5197e29d83f513625dbc132824b140e15345e243f58ef20de41fa865b894217fa1eec5b710661aa2147ca550985093e29d85e30cb62964a6d982f07ba068ca8c8f24815b011c09e85e30ef202b418894db13ae241c46882db142a47e4c1195b9144a093c24f98a31d36197c4d8424f91a21de48fc95b92ea617ec2f3824f1d3612749f2424f84ca0e1c127828f14d34b043324a25944a64cc25180051435285648389d711a204142db810b20460b6c188877929b628543b986cf097612cc23a8a2514d24d34c5184db0cbe141cc21837128d24f74854973d1e0929a6ba985e727c928963bc840f2ea617ec5198005144928cec219559070d2346188889911a1241e4eb94db06224b84082812b120e0f64a9e8a1d13d6140c3498a2f9e9e616c8b94907a9b6068c2818906944b4efc50dd8db3075275ea6d83110d52275c082959b02be04ac8e689eb143a473450d4a1d81d24eb250dcda515422d446f88c6b17d6046415280811ebd2856bdd81a2941b476c8e886ab229127ae54e8b4d1bda2f9c6338da100be020408c8e6c93af16dc419c629279d02b62f185b70ef21dcc419934d093e60bc26d85070bf60e241c280e9051202b2419d4db0cb61de42db877310665d4c2fd8389070a03a414482b91252097cc3b81a3227a128c24e91990d564632419c65b25c20f740d1919d1f6617ec052909287bb0f3c1ee82dd279638ca32dc7790b6e1dcc35386a914d2015c31185fb05ba0e241c2870f0e12196ca9083008bc7178c36fc6df0abe151453c46df950a15346ee45e38b0e1b7c18894db0bc620cc3498907a1523d3a419c5870bc620cc354860b27fa12fa419d8db0db61a9c34991de8dbf161ca6d90a91e4118fe1ec84be8bc7380c54e8b4d1bda319c0d6811900be496c0c78ec6838b12049b2413d838a04f229fd1391ac507162bd8a32827b1ddc18b813d2de20e0c91d9968827b0c5c91883172fde1ddc52a8abe808f5bdc09e853f0b0a011c6a18b0d1a6e293ca5988450f86178c18881c51832046409d98a11fe6085410f900125aa40522f1c5852712293c6a197ff2ada3062023c13d0a7e16142f1863f0622011c5508dd7038a37c436f8119106507163bc812d2ff6030405780c3038a0e1c431d877057120cea6d925a8dbf015c41940478b0a1a4c35486df2ffe011a31fc5e3027a14fc2c2863f31421f2c91882452e7a44ea419c69310c5011e3498047207e241c08c8832920f2b345608c5a90c72b3450e8c2690672ccc5608de2808f27ac53c8a8f0b52011a36fc58514da36bcbc78c368c7f1a4c48345e3827a14fc2c28a9d169a37b46e994b3108a1f0c31f83110bc518fe5e48a9c8bc7319c08c8a1a8a7f0c5c431853f1a8a0c5c91887790a7e178c34b87271a721334336863f23f234acae08d528c7f1de418b87552fde18fa2f1c53f145e0c5cbf787790db644e48cf86a30f9648c431f453f862e218c18b9231062e5fbc517877914ee14fc39386970eaa178c33697ff0dbe37945608b348dbf536c35a87790eb6133441191f9158e046456196d517ee1b7c56448238ef218fe2fd85f48bc719b49188a7b099a178c50a99792bd9178e266872513ae2a4229fca2f0ef229dc33683172fde5ffc36d86a331421f2c10692310bea09140e681c500d6509402b853f0bc628944118b348bc718fc08c85e3157a2a8c988913e8c7f2b1498890268a7f1d6c4198a7b13ba) (q (ReplayFast.packedGroup 6 0xa6c39b93c1114a1f74411822880bb0324166805b0c26055c0f689b104be287202dc043283604f418b86a9015a010cb9980c900261a9cc30809b2a461db431a86230cda00a4188802502560b340ec853b0b0e5ec438c86510c9e1cdc0f688a5104a28742ec853b06c217ec2f395b1070e4a04196831b1ef2016c216842b071a048402e8ea71dea051c778405d9db6124402e8ea9028e3c5202ece71042609cc7398ea51dae3d3202dd889134a0e5402d805d00be10645048a7b1d5a0fbc1f68187037a1f543e88781104e03ac14e901082eb3f941bc90188193010c0858627008604f44688105019205d42a0831100560f2c97084bf0a0a0fd49e7864593625dbc32e46278086140c0644541808604f406488d10805069614a80ac82eb234418b84030d51032609e88d1062e0c440218105025603244428645019204f418b804311a2041444281a306220694106854102ea0b6c3fb810b02ae14ec2c386b30d9a02b461f8737113e219c4d8829b2c764f045068e1b17c24f0c7074175819204f418b804311a2041444281a3062206942a081750a76161c2db93cf0d66295c14d80ad187e1cdc9e0889f10ce38846d186271c2d295e10689b0910b042c81141a5808604f4468854101920c4418b81a50fee161c3bc82eb008604f44688311062e041409580c92cf219140d282db034615040858f990e221c643fb853b015a1cdc452882502ae1acca62829b08ea4f041d583eb0856208e02f8a9e8c8b068c55482351832350c08c8ff714ea087c10a901925aa40120d2c0c9027a234418881a525aa287415882b3110910a68729119042a3cc21e1cea305c63bda0bac0430a0e1dc40ba41a5827a010c468854103490bae2fd82c4834b032409e831700860c440ba876d0ee2141c0d282c5926626c20d2c5fb0b0d05d60218157285212fa0abc13d062e010c2c38501279d03260218105027a234418b83110cda1aa435395230c2e5cccc3086230d661db43b8810b05b6531426e8a5901360e2c28386450e220eac29d87190ca205d406483712c764f746b288e3329a2a12064cc1b0a0e161c29d812b134a18d42748d650e6e227445387f10f8217ec2f3849d0b2e0e1c26192c5068a03245288157034a3b3c09d81191725069601981a507863fa4175881112120b120abc4291dda39f479c8f3d1e6a3b0c0ab806f03024a92214d035034b04c4c444175827a0c5c353804311a21aa4a91877105b6188c08584dd0e22194438c85070b0e041452c973330c2026c3b6866d062204ac056853b0e6e229c3e08a1d0bf6179c2cb8387258a05d40d28ecf1412575409d41a588320e520bac737114a2094216817522ce086488f41758e6e2294412842d0852017c53d8fef0a2640441098ffc815b0d8405681a4827b536c021817527960b744119909027a16dc9e782cd298a0f2c3674823808604f416e870f285205d491897ef1045289e77f8fd50705239611a8d64827b010c16e82cd27965314472813d00860b7438787f7097d1b7e36f98ac92531fdcc1584dc88070f3ca62417580865fbc16e82cd02ea083420187790b6e455435190dc865361fc194838888070b7416693cb298a100ca0d88e5879612fa201c929144e161a0bac04302160b7416692312fde05d43bc85b723f24554472857b14ae646c201838931220992201c70d0e120ac496a84032c5105d6021810b05ba05d43b886cb0d9a04f44724329b1220ca413248e58e1e5fbcc5d85070d522394c55413d8b0e04f4021417585ba0b34384870f24625e740ba8267065261ac52a838082eb0b74166810b00ee531438697ef05620acc96a955d02ea100c9fe8ac5929e1aa236fd6470dbd2af688781351ff52aa611a8a4e8c772aa431c863b232d2aa68858637222922162619823110a128c3324a9d83462c02539c6511199256e4ad9550942b02c497849f1862e1ddc1c449eba1563d3c098903e92674b54a248386919b24cc4668edd04324342499d101333e42ea48fc0452f0d241602299b707c9223602283e484f31f6450a987082af09e41408f0681332a747794043a9b6010c04c96fb31765fbcc50888d1602010c04c98bb111a5fbc1b086a9034a055c48280571b3a2c5cb7d873d113e20f448f8b2f068224ca482d6fb0e7a227c41e86a9120a12220abc09931761aa4353860b28c6055c04c98bb0d521a9c305946300860d840d2888d2df61cf444f883d120b24141d684f71ba1249e1a08b4a911b0a5453945eb95321b045014297911a0e0209fc8e31612356c69f8b99310a305c6ae83410e4a249a04cc0430a7617ac2c24043a9b6010a023c7d92ea5010e09f98a1008e1cd452382950b0a0264bf782970086055e02b97a48087011c14a87350b0a291c04c813f31425fbc14b8ae100862a3c1228156852f59e4106978282af452c1fc977723ba1aac8ef413f82ae04fc1ef8481268104fe02387350b0a291c04c813f052e08d209fc311027d055e0238735148e0a542c280992fde08d4c8c8157052f5d4ccdb934c82af1cdc44f883d075a58146d997ff09ee30bc81f413f8132011c39a8a470b0a0a548ce4099808e3a7439a8585148e04fc02b82970d4e182cc50809905965e94c30960d01e6043400a804102ae0734a7a93ab0481055e39a95230ee21de435385ff143a4d34ad8858f070e23a432294710ca2) (ReplayFast.packedGroup 6 0x3240ba8317006a017408485890d521de40e58311058a00a41fad5b1276105d601a805d0212234418b8311097e072c2dd8779258e17fc0cf84a10d5205d41548527098602c406e835f31c20b2c0838f630a564e420bac05d03960c5c18881a3155208d46a88d37256e25b40ab405d80ba0fd4239817488ff1b6cc1d4473890211fa0bac3f500ba0decc6b83f502ea01741bd8379062e11cc8fc86cd03464d942c49671239642ac7a780d1009200cc1bc90ab06e246e40bf82b304921194c3b84853222123c7e288ab23bd11ce1fa805d006a11ccb1e8530890b121c242938a88e711d4239938a8a634ec4cb4442d8a065e92215c28729ed1086098900487eb0174074803507ea61dc25f849d27610fd650e805c87df14fcc1d43ed86820204ba1417587da234418b803505b60fbcc5083f500ae16240ba43f5806a0c5c02e83ed05b60fbcbd286a730c228721f7c8f70d4d0fb618b86a887bb268c10a892a85d71cb491f98ce85535d4c2f28421120d09ce50c81fd152d017602e827300ae09cc175805d062200d4154856d31425e94b3c8a5686b31cb4474853885d709cc18b86a70c1600d439682db057f137c38842a980ba00d418882a884e7017413985fb006a0174139856d31420c5c354877906220b12139c05d062e09cc1888035057e6284cdb82eb2512137c2e5853127610bae354877905890afe9a0803509024f8a139c03500ba09cc2b698a1062e1aa43bc831105d509ce18b805d0ef20c4401a827331420afc0e6928924361ff426142bf8d520b12139c2db062e1aa402e88d1062200d4082893127c64a1c0facf1114ad06fe79d90eb043e45a202ec8d1062e00d425f805d2e661624c5081758d92057c1e683db1c6600ac07895132ab6236202ec3170d52068c02e85892ce228ba02ec31700ba1aa41ba82db097e0c4401a84d702ea26c4bb7832f08e23f4a0bac03500ba041408582db11a24a1c26b83170d520dd43b784bf0622141c4d8976f041e5f84106933d065e0304062851f0052411ca129478815b009c1f2405d862e02b42c496710622628402e88cc815b28fc01a8317070e1aa426b810b020a0b6c4688f63015a26c20b0c5070ee218c20abd0a11e7604c481b40ad852606fa045d7ef24620d7a01ad4db008600d404580ad0212160418b93fb00a20a2446a97ef2e9248c40149761122a4bd492882b8815b5fbc0218107011612fc18b93fb00a2072c918971d057e4bd4a4f408b808602b401ad8bb0086055c2e08035011640a408181612fbe2712045c043011600d40ab88d102c21b24cab416180860424523808b006a405cbf78a9c82af010c04580c9006a39fcbf784bf039616ec45c8174806b022c02180352052055c2e086a9079a5f7cba440358086022c35486290212291c67a81570b824e2c188866d006a437c52388b908e25b34b96971309962334bb78f8913fa27e4b6e8a06806b010c31485c1271623441e680bb03b20c44bff87bd06fa185c0ac89a3210a00d424181bc806b00d4128932f02c207d20decf671d063dfa0abc0430d52022c3148cf5097d022e0458157008606f481493cb2e9208a60138a76837b022c0ab804311a2069631781878c1e183405d41578116010c0ab81cb0b761de481484d50622128402b9155098603740bac1770b76072c0a88ac082af12fc04586c92a4504f60b8848c8117010c084813d0ef254d4354876d0ede022cba988e50622068c6b0408b897e48ac24f848d0116131a09fc49f098d04f60218109148e04f42e09205027e072c46a84d50942121c25d86a9034605dc0cc8a2f26365e0a09fc13d0086042452386a932065fbc1929753093e65a40d18a2e827b010c0848a47097e135425084c30d52068c0748a2e824316fc2e083de819304241ef40ad82121612021d4db008501764998a550411016e1278be48087017409f805b008604f418880c9004a04ac16683170a0602b40d18aa9046a30646a181191fee29d4ba6821f026e05d2056c50309fa009409580132f120f64307809b0e221c640c380ad052a3592056c0ad183604845278b0d1a8634a45ce81191889048647187130e72227c450815724ae67740904187830e0a545278b0d1a8634a45ce808125363d9a0c3ca1d145d017609f80c9059a04f418b80430d521a9c314862509fa1414281805d0dbe1c449c58a72827f016c064813f027a0c44012812b0052004c46883172046068c1928aa9046a30646a88d4302323fdc53a821f03e240645ce83711e0504fe021941b01920b3409e83170d52183c35380432f62618402d87192e6619b409f41579a4e2c2c5cd977a827f14ec4718d650e261cdc4508b9f329a358c090d8e3161d02b6692813e80b7010c09e80c9062e016c2828503024202b478881a309024d049c586df145d02b602d81210086032428184fd059a5e241ec860f143a367405681a50e221c6451797050ac626841528358828f616c7a74121808604f402d83170d520f6425f805d862e0f7202dc0c900520094009813d11a20c5c02d9023034601744eb960e80bb04f418b80430b0e055c02e85e708ea4f9202ec05b027a0c5c02185870ef20c4402e85fb0bce608c5198a1d01d20ac47a193e480bb016c09e83170192004c46880252046068c02181570d6614ec16686132f621c6402e81f703c656e43678265015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd438e871f09e230aa58fc6991d612c5e42f972a9627529cac8941a961b5a4434c95c2961707c42f24873a99221ccb4e4b0991e25734b4e453d899a14f4ae04b07855662d23e5c3190f952c1675b820c96071b0c6b849258772249257dc1fd2f652be689490f32f06084c3fc917295e71b3c8ec4af1a0e63fdc0988ee095df0de452a8aab841e26c2551c4bd243d27be15294568a4f36745888f3f0e2630fc14a8737113e2294450883d10ee587c5558fa10a4e2acc55a86d30c1219040fe8677054a27bc5ad94b315451bde37b972a95d70aac9754a4b82164a1a0a7c72d0b6a053c2008a4a95b32b6457d833b18fd20e63ad92092d6a20e2572c23914912b8e70886b72a8923161d3848c87670ecc46248bb8e2a22ea570d66b074e593a56fce7f01192b763ec82a895b742dc76c4ad9867e0cdc5724ad585b6678a569c02b200603c42994acdb1ba030c2b34ac980820432560c10b1a3e531255fd4dd2b664ec255cce272f8e330a1b3c36714810e260da8388955f1bcc2f24aa9950a22943c4889f0ec22a94cd19648953b180c3204a93b03e64ea542cdd50b522d3a53ecb6b19e129e64729693177529d638f894694e716846564a6d996616846504a658b4e32621c4c1ab155d0c0618083888d071a0c7d048d999020cec57e47d18fa22e3c3e888d894b303041209672949f0ee4abf985094670fec7c54a2794be29bc49e8a8694231ce444f8a1125a528769d9941d03360cc2508d5ef141b1af45f44291aa720a42505c53b0ba1281e503813702663a5a503cec1026a3f7a4ffd9ad185127e66bf85a71b5d1a0e6ed8dd90d0628424f2c131205d275e28189048423031410849a1a69a0aa24c0cfaf0bce11d42ca49339be22a8408c8c6a837b06f44d1825121090dde1bb8be70d7a2f622dfd1ad0b7e3ca420f91a68b7f109420b8f2a89bb042c26e43db92660f6c2df496da9ae547c5494933a34e3ca420e91a886030c0435e89fe82eb05d42ff43db88461054795416387b6058a495d59f0919243e9cd922f2c69241e062930b2b9123de0629594860b116c18248e991ca1684b45998691571c1c38283aa8d571aac4558e14868f32dc685834718a523966ea95531ba1236619f8ab891571af43618da0904755c413343b390460ecc6e24891921e3172412c75d1c722b9c64a808116f50ece1d983b71b25208e1da83b71ae51ff63b787548fef1c5438b8a648f03074c3c047d186820cf457d47818e2a2cdc72346ab8d7e1af46c944dd89ba678232ed1b522821aac8dd464fb24e1afc3618a8c8c971c34387990902c1189e4488a2c8bcb1c54ad14305aa660c1450545e3a76648d419845bf9e5a10648d74563975e0d04caa4541a79216cc4be802a8a6304dc849452baebe165a242d96b154111ce5908341176510aebe28d94880b05241a743e98ede0dfc0bb43cd9e4a424c0989024869f0d3c8e94389860228121bbc6c10d8a3852194cabb17d22f6ccb08b7a86031b043628a8c852f14cc21c8538845349ec1c34035a9b600d20e6d86b04c901769cd8534806b5fbc0e6803500ba4fec0288779045247e49188a7884534e7c0284035839a017401a82290602042408186cb2a1e42dc905923105ba5d241cc8709130250b40b98296860308a40e683290eee0c02194c1cd00ba04242984301b04a12fa114c301039a08a43bb87bd097d08a69e581cd00ba0c04ba482292796073402e9749006a482c08486a7004e1cb44f2430180ba0b7416682cf0e121c3c9e581cd00ba00d418083770652260425f83e9080a02ea1bbc2cb08e6073402e86a90eee27c41c181c1038e29f2194c729296d0c0608481cc852f5bc491a8539033e0c020e6d7ef03990a3e5ea93e2839b0a5c3bc805d05ba07348fc828f07126244194826c851f073402e82970ef20a3c8aa87cb0a0a566a147c29700ba00d49f586a90909073602e82dd0e121c3c91882970ef200d49f5837707060e2451381cd079a015c14743cd8d5243721bbc05d24620a5c3bc837700ba0b74384870f085658f49e5870d052e1de401a93eb070a4a24072864b05720f3414593e32f0e0054205910300ae287214bc05d27120a5a180c52b13e10a5e02e82dd097e0a5c02e83010d9a0b2c1668541011e5e722a0c0350e521ddc38692752f0d0c063bb82dd05960c042f185f4852f5fbc14b431db0422de45724297863a12fc02e829707d30fa424f9211157e131c3b6876f01ba123214bc31d0a820a5a298c6a90a610a5e01a840700ba48c4aba82968a8329b418e45318346150218ec53100ba00d418e82dc8a831624b38919c8a6312fc02e923105ba04149e5810b059a4f240154301860217d2295d4372de1149e6c4967d27bd121616e90dd059a4b521e6c045200d051e1a0999281930b6c06c405d806a0174064814726820f342f384752e490f363bc81cb0b82172c2ff414791a2051c0648035062e01742e0815f079a0f6c7198103138a4b943534147819201740a3837b304a11ceb1e9968828f0c5c02e81a30d5204242c4967122e61aa40d181468567040c08382db1db21c42064c03500ba032425f8a1d056616ec261849d27790b162ff80e902eb128426140c980ba0c440648175097e04249638cf52cea512431489b082eb017406488d1062e00d4081810705b6408c76c86310d4e1dc497240c980ba) (q (ReplayFast.packedGroup 6 0x16cc25b93428bd717ac2ad918e8f1b156c9344557856e133e35389b083f300b416484cf113204140858ed903f21cbcade41f9805a5fbc267810b1132041476c81f9056e1cd44429231059211cc26c941b2b7a410c22782fd079f074cc05988883f3133c0858899020a3b64b998735005a48c4bf782c907aa0f3c27e977133c63b7c17e81f90a3f0adc4d844cf805a0b24267872f0c1656f2267c02d2fde07ecb998d9d2e4e338414a8713099e4f8cc0595f32eae4b4c4288a010e36201496e8d14899f00b4bf781fb02160414b9987351b3a5c9c67082952d92133c23992d3322657ca267c2c90e0a3b645af80b5263e539a239c6a70c5d07ee1e797332cd507e61ea86a68353339c0d58a5e805b1f940f280350e6a1fec16598a12c1a34bcb48820d007a178c918802d0d922a0456885b327164e8421a88cd2a5634ea016c7e503ca00d43fd880305966284b068d2f2d2266dc2f1802d0e160a54b2d8739114e217c4528789113e20f44508d9d33061cd438997a90cfe11cc49b81a925fa07ec26785630b8607e2267c7050e160a5c29c86332b525bb20fdcb1917d22d3cc278e0483f336740fc8b4721162d2a0fcc341141249ac5e941a9978e2cd4c718dee805b0a543f2873503ca00d43fd82cb3142200cb068d2f2d22596c39c889d0fe2227c41e8d9d33060834cdb86310eda1dc4bd4867f08e600b429d8d3b0aae158a016c7352cb600f49188ac309e21c1c3998701099e4bf4088802d313e30a4b528b6482231c1c9de85950a3e51ec466402d807a00b4165846329c6123cb1e923b065e62241a2878d05d207ec0fc81fd152e2d1c4de81a9022111ce239886f987237545848dd09007628454747fb8fca0b2c2f287352da6041408580351db20f5440186310ee258fc39995bc8fcb179439a829500865ccc00580352aee596c02b8739113e5c9c38987fb2c3a2144c2e964912a62c246dc46219776599c67b45e5a796002a194cc3911fa2862167c9470e6e47fc39d404380860ca416794d30ff62e8c31087e50bc91fee38c99b915cd1f96cc195f30ef2651a2f2c7e50eba4b4c379871f0bca07c45b247e597fe2dec38f81f10ff518865d18ab1299a32ec3f28c5c859f2e8ca69886f2be65334ceb99d933061c7c39c88a9101a22743f8889f10ce2a949f183ad0c420b3cce282132f6921be5528ab30eba2e8c96986f30e3e30a46078acf18ba21bc5b24ab397462a9465d8c8117fe2b9c64a8b7b0d1621bc38f86f925a51a26b4897868ca315cc2ab432980860ca400580350ca21d7438c998331421a24b2d8d9d0cfd1c6619c833b157519fe9698fa10cfe35aa328d983194a2ffc5738c9516f61c7c1a086c71456156c38c43298086135c0058035020a0f542b7810b1db20582167cc8114562b9ca788b7a80870b3c02182cd048a4734bff8ae0859f0b3c328832890e71cdc44f883d128e2c6c6c094b314bd1a0e9e18baa8ca3010c167800b006a5c9c38782cd33c264643414527a1ba49043d142cf80860b3c387800b006a2c34328852733063674b868453165e59f45968ab310e62ad2597c2952e4e4dd2328c70d059e0b3401a89c10c621db426e82db0bea026eb7a93af2149010e021865101e2004404d8025048a2b865a88da517d624ccb9e80811eb925969679221253e1fe405889648e7737345ba8dc68ca3010c32880f301ee2f8c1948035165e656434c8771300d1946082804396f2194439d91cd025604345bf969100862e0239dc65116f204345f180352d220ca238cc73b1f42227c41e871886532e8cc8c99831a761c4c39d889f107a0ca442887198eba1bec2788ca48ca347340958b7915c2194438c8b7e97030d5c18c82b717252dfe5a88da517d624cc5bf8b848e332de457086510e3204ac5f1803517061d745798683974657cca75868317021cea579c77915e52e0e5158cc316f65ab45c146518ca22e3a5c9cb272eb245325c7d679079e59aa328c6990ca2010ca6d8319056e54425c2c0811eb12e0e65d8a2b17fe32ac5bd8cb70232153c0f885791fe52e0644f83298ed247041944b7f9c3207c45f54b7daf0a435a5bcc73315c2043401e98a1048a083436d8b2f31b65cf487d90c7042a3c1a597cd9d2e4e646414a9983165e4b4a5bbd1332182084c87c4b75a7862eea597d67d165a2cbc55a4b73843a44022f5cd970d6a17aa5b7c0af2d6d2db6044958496d72f3c2d08bb691eb23d4bab4b63816a2d8605580b70172539490f89b086d71b041b54b5f83ce3b6405b820a96bb191ca9543698d9662841b497ad167f5d84142987486d36284bdf8b3f2b6a5d841b44a01a5a61c6c50048f591ea299a5adc6872a612d66364860b123e18c25abc0b12b692cfe13382650d9601049294af180f601dc05580b7327d2a8e95987f904c92a0e55194da95031b2459f862c94ff0a54cf344219aae4db21e1caf12a3610841e18f30884308542104a13950229fc5418b0914250e561ca8ee51ddd2c9ecc08d1933022c9a59fd54d0d4d2cee36089ee96570a545958b3b16122dccb528c8e96772dd4b528c909667299c9558bae96631584bb147e190a21fcc3f040bd855e1a9c05e4aefa5762bba510c55b14412cbe5848ab2963b617c2b08b1c965b663c19c91c296572fec5f7992b17f12c9e1528b8e9647240c353953c96431c4c3d993df107e) (ReplayFast.packedGroup 6 0x34bcbb6891e817b1cd401680450d9602f438687050c162b6c3078b2301e203cc005979906d20c3c088d3492ec24d7499e40bd8e6a00b475780bd0d3207ec3e587e52f4902f60168eaf0e6a011436590b715021a9c59180bd1046110c21884470f9662840868d2f05b6521c078800d1a762cfc466402d805a042439a8295022222641659231020e061c0e3862f0c621dc436481f90d3200d45f196ff0e6a00d439e88a50f12227c41e82b729b6040c16584730bd60aca239ccf71baa479c5dd41f9805a044444c8187038e023439a847303f210144ce84bd096a0d3476492c683f30a540168109022222640c38735038e18c436481f905962f8c16592310ff622640c38107021234ec2798e2e83f348c40fc83112cb61cdc44f883d011a13c42f28da3153e187c2d394a51bdd179639a83112cb61cdc44f883d011a187c3998ac33356169c6cd8b091b3d155e22484d489e321bc6e641f9a4620b2c39a8be30e7a22943c484f10e7a22943c4889f107a0acc2d38da303f22eaa159cac305f222fa0e3c02d022222640c382cb0212071c2ab82b30e5e22c405d96ff0d3217922abc111005a071c44c818702060b2c2ab869913820acc2f2c019040a241ca1a45578e6a00b408881c7075a0b2c0848295006a2f8c39794410e7a22c426588a711521e2c3e0880d0be9071e39a802d022222640c3810324620b2c08481c705665fbc3fd8557138213ce0f6822d07930f242ad8d6b1536424454f43c99ad637448488dd4856700b40818899020e079401a840507922704046899d097a12d411e8954838f0eb40168111246222640c38107052a0accbf7873d113e20f40e383c90bca13cc26590f1117d179601682950e7a22943c4810909e3374467b947d1ba9071e39a8111059648c415987fb2fde155a088c02d02120a54088860b038e0b24bf793890e5e041c08184f12cf218c434c86b30ee21b24b7f94db056e1cd439e889f107a179456185eb8b4e34ac5d58a5f19ce368c02f82a725ca161478944f1805a04242f584f107a65bfa278c5eb005a071c16481110e5e182c08484f133c517d61648d39131229bc310805f017604ec1a2820528a917ae1d6802d038e0b240848111052a5fbc39e889f107a2b1c2f2878b099651022f2cdd52d7633da0e3c111038e59e400586990069071e088802d02120a54005803532b21acc0e384f185d234ea0e3d577075a0ba40e385e509e237522f2c78b0b4e13346c044f1ad462eea174c6993391071eb9399190e6e227c41e84f716422eec19c8ca482231cd433f802d02120a5408882c92fde041c17481c71a7653743068e9885d317043648a812f36061a0e3c9ef2e4e071c2d38da30e7a2eac452878903f3339c6cd93a91b3d071e6ce873d114a1e24bab8c7b18f2422c63e4111805a042439a82950bca061c54081110bd6002a088c67f005a042414a86310eda04440fc8fa9038e002a0fccd9d2e4e5d5c55b965b2dc2280419c8b3b0da633020e3c1cb05b617d2088c67f0c621dc43b68d9d005a002c01a87352cb65c9c0848295020e259439b889f107a21ec0fc89fb0e6622bc0e38fa909e223d417486fd000a04442298a2f15722fa2174c00b070e0d14b2d8737113e36740fc889d0fe220f4b9384f111ea1c0451798d505d207f4b704a2facb61cdc452878916560ce450041c7838e4ebca1385d309892806b708be516122d924fdc02d0016042416e81072cb60a5439b889f107a36740fc8d990bca45c43888ac31f5227ec9639773000a54024fdd28106be0a4ca8048af8ee21db4344c5732b2519fe016867f0592040c08397ef02120adc45786891007537469d4689875a00b433f82c9052a5fbc9c4873d113e20f408489ef09e6132c344810702060adc457871105fa200a4f7c73d114a1e2444f887b14fa29e46ea48af8c4a2d8c76c48039006270405580b5253e2d8445788cc900707b412180b1253e28bc22189b08d1319fcbf782b7005a040c08387350d4e1a245b189c48d1300b408487350d4e19fc164829529b65fbc15b9767073e5a9c500467f801600b40848295056617ae2f5965b2ed227ec6aa8a6716762c2453088e48bd716d429d87792b2634ea159c00b052a1cd40168109006a0f4c2f283c92e92596c39b889f1b3a07e441e83ad09ee3ea427984cb05664bf439941f9acb623946ea89ef177500b62f5860b005a1cbc0fc8689005a5fbc2f582b70e6a182c0fc82c90cfe48c4a6d94dd0b0a291cb4c88cc8cff07e4b7f802d03f217ac33f87e58e5e2d6233fd7ef100517ae0fc802d2fde1cd453f85eb0cfe1b243f2467f8e6a34ec4f199bb13f62c741a0867e8bd717ac0fc802d24626284164960d1a5e00f43fd97ef14fe0adc4d88a858892233253fc02d059217ac91887fb2fde1cd42abd4db0aad1feea4396968bd71fec01697ef154a07e439a82952e4e29fc2f58d3b0cfe1cc45408ad10e1635ac38d92d30b3e2a4c2e58a8494ff07e401697ef052a29fa542d91f052d29feb938aa52c3a1cf453f889f1552617233fd9831b3a35ac38d867e8ff707e4b7f87350ff6057c01697ef03f2200e14a8802945f2334bb981ec940316145238a2e8ff75dc40fc802d2fde0a543fd4803ae4e2a94cc18d9d2ead1fee39a96ff2e4e2a942ab961d0e7a07dc53f889f114a5924c2e8877150a1b4c38d966c8fcb))) (q (ReplayFast.packedGroup 6 0x48c416593dd06e20caa22ac3af03de07cc47888a70f82227c43d93d128a6115436b93c1055a20720f2c1e50de61bd438f8a4f1851079639c889f107a1e0c49b83b90ca236020e3c1c703ca1c7c61c41c7b306071c6148da314be2c6c64a871f32a2156cc4341c7b3061b0c19483b91c961c7c0e344d580861de401a97ef005a1c4c62e8b43299a1c7c70b995111b6227c41e942b197613545a18dc7331619446f24701a4620b2c9ee833506e266ca114c8230eda0994ada989104511abe70585d68d071cd401691ab006a5fbccd8856f0d420b2cbf785e3246200d4a0d8b13075a08ec743896d29ea2a8c6fc856113d519fe918837b06e24f7412f91d88c432264116823b27a2531422983fd115513fe01a97ef005a1cd426b99b10ade1a8427f94d7075a141cadc8c8689ff37fc5a48a99035a158457790aa89ab56e4167432b84ca13fc19a42cf806a042c918889909ba00a411d8f0306e209920b5d64d155e4b4a021d7ef00861a2c021802d283d010e021802d059e0cac01a8105021266c4095991902d62e8ca758737113e183c310867f2be61a0c56784d513d91a0e1a081f1291119fe3898b3503e25934a35462198a62a1c6ef84d582321352307cbd316ca2aec5048b67178d13560f88ff731523fca0b5c02d02d50cae167802d17463ea426a832b144e07c43078dbd2d5a3752307c55b0c1a362c614920711a6227c37e91be8c1b24f44a3871f18a513560168bdb1b2a5bbc26a45f58e6a156c52e432b97a62eac49e8bba859f00b4579802d17460cac16781f10bea227c43391930c3a1bcc3068f851ba918361dc8a5f1b46156cb5145f58bea1cf42ad8c3911e237522faca1911e22a7a195cbdb337e5a8c70b42cf94122d945d58bbb0ab629d20a3c3b9076a34e2021c02d0e6a06ec1678043005a2e8c01a81090b6205ac19581f12c9a4aac6fe8a97168e15840a3432b94122aec5e98b6517562f7c0d695af06e60eb44258bc682d757cc5d18df717b62a445a195fb0ac206b41a0816a859f010c2db802d0d9e4f3a021c02d065600b45d180430e6a0b3c59996ee89ab5a9470b4043859e14ec69d80430b961352021d3cb006a00b439a80433142083425e84b50d424a7c4d893031d910b3e0168ba32cb60b3c70b96a317b50b3e39b889f10ce0b3c3418d9a8bd702cca1f91e28bcb5414c3185fe85670accbcc40bd808202f22efc5df0a9e152c52845dfaa0e29ea279c75b1bd513c6062927888e708141874443ac9e506c1cd966a85a70b4cc7843c98e5e4a0449782450486480c99381e9018a582c8ea852923c50dd60ce90a486d31a64949436783fa3732070c0e104d90ceec1e8c6d07e26162196c8e315fe5d5a088d0d7220e084c8a6402d805a42dc02b8e7f030e518c088843f00690a5e2a996ea822300b402b800b022242dc0c38109052d0acea43820116d10a5e1648802822300b40058057216e061ca318109052a0444123d0df122a07e6142936c82230b241d681111baa33dc6ba86bf2d75044639e889f107a13dc3c585a7099a53746c040bd904656d4058824680af00b405e94630e1a015c08897ef0bc6182cacd84f103f214ec69d85530ab6489c2e58a8683f300b405e959b28c6182c08897ef09e21c3430680570bc61cd436586332a46543c382870b052a4f4c0fc990f303e258c1ba829683f31cd401686cb022202f4a31870d0c16015cacd97ef09e2543cb2d82950e6e227c41e93d3114e217c30685e30c66548c382870b330624dc14b837104da099cada822d065a02cc231859d0b8607e419d91c7169e0acc702433b952e2d1c2648dfc83f307e45a542978d960cc49ee8f03045a0104bdf938b0b160a5c6f38deb238e37ba088c02d017a044439a86cb0c66548c25b81fb8ef6643a088c0bd005a566ca31860b3306015c300871303f604446b583670ab6297c4f68a9f15360cfc35f82ab0da620e2088c02d017a543c14a87352b36518c305998303f6258c307870d0f961b2cbcc86332a461c1438593ed0676602c088830f021e419452f972b150d0446c05834505ee044414b85c30bbe2d046858b71150d0cee01686cb017a566ca31860b03f60a5439a998312c6183c38687cb00ae5e6431995230e0a0cec69780f300825efc1358285057a51c4057830f13c604a219dc331068a278c088cd05166a54b43c34057805a02f4a3187352b361c34382860b0c1e0444365979d008234bc1b480572fde13c419d855b0aa6284a19dc02d017a566ca31860b0e6a1c34382860f0222543c365979d008234bc1b492b32f3218ccc87837b267a34bc59f8735150a548a159d26b153d07e654d84c91c01044636597990f9607e41b48111061e03c408680412f7e2cfc13541fb99ee37446e68dd5055619da0fcd3bb25be509205ec02d0d960a541d680bd006a5fbc4818b1f07ae0f4c411822d33060f24b2d8737113e20f427b84f0838f660c0f2855b14be27b451581c7153d0796cc18ca51aea2ca46ea81c78eba0cec9ad40bd8e6a0eb40168295008a02f4165923103ca07e4cdb810d1a5e071c07b83350c161894116948703f60f4ca6d82b30a765ce452342b38e7a227c41e82b309ee1e2c2d4981f099a5de459a42b38db62394c1d41fb8c161804cc183c90e7a227c41e887b09ee2394b4686af1ba107e685b8b23080613f4b0941c7808a) (q (ReplayFast.packedGroup 6 0x5172179ccf111fa28ea0d4c4ff02364e2416487350ece005c021802d29b606a40e982f309ae0414085832d11323d4c3fd86a5073a0ed45748ccf199628b40d6970b25850e767438d14865b65d4c1c8c7515ee15841da93c485e7010c27f811b03a61da43b38017005a1cd41ce83df33e61624725909d146233ac0d68aec835313fc3989389005a06a42b682f2835313fc08d87690ece005c021839d33e6392c67b4147877213d208dc4ff002e046c07781471636367c6c58a5f0eb61584cc94147828e13fc164811b00860cb444c8ce71636367c52f81a91b4642e415588070cee22846cd91f333b63602196c14709fe0b2408d804319ce2c6c4bb81a90216041426c844312d614ec6d195fd15d5051e08d8043325e2c6c6738d751b3e297c3ad878c8237051caf9804309fe046c0a381d305921b0c00b816b09aa602c1d683b50cfe48c444c81050216005c26c941b12d614ec3fd9757065a390410a8e2c8cff0eb400b972710665d5a0a3c4ff0236010c0a385ab09b218341d683b5208665320a3c6c3002e13541d683b527c6051c5a58b350eb646c2328c1f11575051e26c941b208614ec471956b19a9046e36184ff002e051c58884d502360ee43ad8b291b7a664c2b08a26828f13fc00b8043028e660c361871309aa0ee45948cf729f629bc4c296a124b1051ecc186c3002e13541dc8147194a2ca467b875d2ad64b4c29d871d0e3636c46e684012995183600b89451696517438e8b348beb0cfc19b8ae68b8b010c46c44ff8086002a26ac71310ea1bcc378949689a70ed4699445593ba65bc4ef43bd8cea63921ddc5b72f410e461ec8928803b16c400e4373859223e21acc0272c550b4e30982d28317136c0c54343a48e508a195c89927f10ca62a1948a859f1adcb6c42c786c22bd2150c75d11d90a7e2d3957c8453135ca2641efa9ae547c70e41e5801e2d8a0e3c1f102d5057615291fa8237380449e8dd081df1b0cc974043805a534c0f280352fde010c016873501de04247d4811b02ba289c0e38c2912ee362c6d18d750bea1c7c90388a50f12041c0819881292636042659655024e367c5848e7b1b361b447ad8f630802440c16682db06b25dbc96a9802829f053c2e19248838f042436188fd130e36f46ea8c39194a481c2b0871f0586229444e93c124921e243f882a1055a1ba424d8dd128ba51841d783bb03de084cbd5415d8236079407781091f525fbc0168c5d1b2a26bc4d98e171bee371c54896ef19761c7cca888f1058622949e092490f120a8415681150dd2126c0548855314e172208dc1e501de04247d497ef008600b41658899020e1c0408191ab045a08ec015811b144e05746148da31aea367cc408b091b024ca46cd415d859e261c6de8dd5187237442b0871f0c19046e62e8e171b8e5bbc70998a71612379470685b525c903be0f280352fde00b438995f3038e194439c889f01de046c6d18b1b192a6544a15411b81de00b40f281c72fde00d43288739114e217c14f88a50f12227c41888672be6010c38986c309aa046c2b0810b02ba4f6c377972b053606b41148b4b045a5174a988455159d05765a7942b1985046e5a0942b196d03be0e3810503ca5fbc165889901de30a46c58da314be2c6c6cf81ad16120dcc6cd8a4b1b0103be0f297ef006a071c3288739114e217c0778acf18a6258450c40ef805a010c8d581c703ca19fc44c923105965fbc01a86510e72229c42f829f113e219c08280ef023653ac2b099b10d0613fc5848dfc823707940e381052fde00d4328802d0e72229c42f829f0596226402191ab01de0c6c4528789113e20c443395f304920d8408d815d0dd24f6c37797c52e56126c0d381ad11f62d2ca8e834301aa235a0aec67f24622d3c27f81ad33a1046e44c82cb0e72229c3e0889d0fe2227c43389a91c023814a2e8b092a6237f422a8a4b045a377c9ee8119068a04ec10a82e681df1ce4453885f114a1e2444f88670e2623ac47789ed150e2a7c54d86ef0dd25174369977b2a620a8415686d5075e0eec54b81ef149653ac53d97c52e5617140ae928f058e134c08d80ee853f57cc5a18df712822a420e3c1e52be600d4bf78043049200b414f8a27038e0cac18d822d23560ca461489711b16368c6ba85f51636367c38f92070992244c4398e4b2122518444f85c3072213441de8d9b10f609f42298bd086530ca447e871f130e36f46ea8dd10ac21836a2e845528c10b3e361860d07723554bb48783113e23c214fc1e52fde00b462e8b431c2e37dc6e388f1114e217c35d81ad15210796bf7802d29a6079408482cf053e1c7c61c8a1911fa30a214fc043005a00d4a6981e50d125c9cbf78109059e1ce444e829f185235d464a8d9f058613b4c408d81115e4f4a14fc02d008600d4a6997ef03ca04241678739113a1fc444f88670d125c9c389878711fa374461c8ca50c0a0b0c44b84cb194a0b0c46a85bb27a622bcbfc988f1b623a6c14f478794de517c54d4689839616ec3bc97ef0e021dcc12f8261258e4b14a4f42cf806a00b4a6981e50b7604243bc8d95337e371c2d398a71bca187c34441e5806a010c0f295b9059e644a328d65b3362646226ac9ed270628aa0f2c04309aa1de401a97ef005a660c0e391ab03ca35d44c38a6f1baa374461c86050e3e4804a2e832b045a11543288d3a8657) (ReplayFast.packedGroup 6 0x1b6c29f8b9f1afa0d5c636916121ce09447da41f9a9b600d418c81f90e9e1d1c319862f0d961c2c15b97e1136107e601a83190c3607e4c6b84be8c371db43a5863283f35ffc16d803506321dd4cc687450ca2186cadc86cb2f7e07e4135461b8eea66343289823006a506cc508d4b29b60adc8e6861b0b5e60a4566862309421c44261858f0162594ca0e82410ced19fe1ab867787b6614cbe992fa8c371dd432886db0a7e186c5cf46518d9247da30dd8a1239a608c2d79829159a188c25087110986163c0589653283a0904636896f22850776c44805f026607747ed81e0837b06f4c448137026607740f082511cd90e561ca90cc84630aac118460fb24206b40d58cca8c1b0b5492a45f5a216125c88845c78d4a19f412545c58d2e1d4a276c4ed0709160e36595e48adb16cc4a7417db29205f2268c73109a1158e39587750ea51576360948d2d51151e0dd85468a97133414f45478d422c9c15b84fe8a57041452544ff8db6636c8bb44f58e2a41ea276c7a7070513563ae8b7a89a724ac25f44d185aa5e520f7c1bb03dd132670385a11bad0dd607c837506b50f3638a85a712490ef6915903909190ed630187150c364b5c43686fb2acd0ebe6d283b91bad0e7630b8d230772134a1adc5b106b50dfea41882286b71364295432d97a616845dd426980f601dc1344297a63e19247e6417d86b659720a7c00b01db1a2c0218735035203b40f98109029e05f479f414f829e05f60be982506fe437a13ec4492c4905f604885c1006a104c1b0815902ee041c03c93b3076a5d241e283fb2e2e12e42c8921f0a6e11240be414f83e604240a741b7852e59ba0a7c6cd0b8200d42098583029e11343b981b727260df4a63976f1cd106de048824902b20ed4bff8f211f62116c447414f876a4672076c035096e0cb444e889f035203b408481a9011a1cd45d79769073a1c7c16191f503520234b93827d09da661a076c1a9021206dc196889f0352023413e80ed075e053c5b243af90ce3f8c8fa8cc0829f1c7c39a81a904fa03b45e99641029e2f1a076c5a1330e03b45e9427d90ce2eec7f18dd0836f0cb444f8867036e2fa49e18e20836f0cb444f8867075e229443b81a9011a5c9c30b8bd704fa0f34a1c81b7077a5b821e6c5a111d2661cca98dfc836f5b8496186d3120105f68498f25079a40947d9817d036d110e9d98532865b1cf439c871f06590ed636685c12716437a1d8c76d070d0ebe30b873a873b2cc45108c9886db229c42f88a50f12227c41893db0d710cb662997690aba151c60d9357188d0b3e3628b0a835306a4005427d98c24f0c5b241a98c2e534c089803503521bd438f991926ae254c61c84b72ed25aaa0d4c11303521ce444f886710f609f4a2e953100720b3c179832c859f09f439c889f10f6044c0d4836d0b6625f417985b30d9a62843be808f26b243fc9c58fd3267a114cae8427d86da044c01a827d26ae38045a58c6515362d9c6f5427d8e72227c1b681a902262d2ccc38e2732c20bcc66041f3896e00d20d4c36d03520b3c01a811303e64d5caed860e83e71ce444f887b28ba1adc3029201007219443ad8735075e1da438c81f30ac60d041d89493122e2f4c26584d1141216cc13e9315099106a637986f10e3e2d946298acf03521b142d28b0a859f0db401a8113073a4d5ca7582cf17ca2d2c7008e2703e2171a1cec2cf06da0e741d787612f510ebe969981f16524a746de439d8ebe1d94508436d806a12dc089432d8d9a0eb42de979b09d200d4209846527922054c80822d05ba4e2c13342f391320b2c01a84b10972340cc24944485a3342c19f8b40859f249c5f241f396520d045dd41a9959e0d045b24113805a044c6ca81f303510a3e1518bda83e7010c0168113183906a60168113299a044c01694470086002c00b81f3236206a4089802d1bc907ce35f8113005a385a0d4c1a903e600b40898043051e511c14a8945183a66f4bab428f928a57d20f9c113005a2c540d48043288e0a5460e811a835300b4c4a411bb37e5d5a089c11b0086044c673833f1635044e08d876909fe005c02181a902260cfc0f98b35169627b438e854f28ba47cc1da88a7161e217c1478b4130161782147c579245a18320f9c11b065a044e0d4811b09fe005c02182f3051e0c6c1688ce10492345c5208d0b1a0a2bf44a694eb30165e7c167871d0992419444f81f328ba170c089887b075e4f94229827c85a30db41478899023613fc179810b008613740148ce11e060b441a8899c86db13fc17981a9002e010c01687350d520db466a83b52be234121b6d4db19fe334451d83b50a96017c79d85031e9d0a3e2e2811a8353046c27f82c90ece06a419f836d09ae041408585f5113225ac14782c7075a3a1c5a342c78ade506a147c04309fe005c08d873503520db42fa8899020a0b2408584d712d61cc43b3802d051e1a940e98bd5073a0ed474382c721410e7608d81a9067e2c3a1b6c11b03520cb619f84ff002e2d2c1968b28835313fc08d82c90ece010c0d4844306da15bc08284d51132292c916839c89ab010c27f811b0216135c3988017154a65d463a8af70ac21cf444f886729ae0eb442587711046520c05ec0bd0ef90db622184ff002e010c1b6873d113e577c67b44438352278c27f42f389fe005c02182f319ee0cb61dc829f0dea)))) (q (q (ReplayFast.packedGroup 6 0x2a521aad417241228f2118d37d2ac90776c5099b70c2906f60de90e522be087c79841bd83ba3c2c11190ca82430aac5204089846224b468040478efa099c06d935c801f00d418c800f05b6011c044874f0e4e536c09081bd29d24c5caaf41dd8442089476a41bd8e163d6c05b94f682eb0a1c9b64121806a04847ad949d1361048638897e72c510226023810929b60b6c01a8319001e1c9c04487510eda1dbc3ba952f2186291406c8f5b0e225f9cb1498c113420fba044c0350632003c023810929b65ffc16d87270d2e1d2c06c812102ea06f4bb78653011212fcc12920532060e42044c72729b6042406c976f006a5c740449825090e5dbcc60867e837b05d4084869729b60f6c084872701b2536c01a971d29d206f42598487304a0d54c6482450cfd06f639381dc82eb1a5c08494db006a06f4bb78175148a6304636835722ba438410f8f2c82eb0424b8e8089304a2e7c24396f71f11022636785bb04ca05c4044817487b7291446643558052184c0f693092a9d0b164b78b7683bb53a4b8e86cf0e4e00d45788f5b0e2219ac2f599e4837b536c46681092ded0486023803506321d2c15b8101304a213a023d4db2ffe003c01a8319008e008405580b5016e22640e7820902421d3cc8a89b08243008405b8209016a0d540558af1057a26c446686970242077446388c911c2248c461412180ee233c0de890a808f0b6c01a8319001e1c9c023874f0e9a0b1452181208653426c20f8ec2858b10b4b3c41218b0266dcc508035269a17cc7d7899b13020264a6d95b90c89026615b936d01d20fc2023c2db006a0c640078727008e0264007803506321c9c3a8876d2a5e1dd4a6d82db336e03644d08a4503a6536cbff8a5113d6268cca582212109011e01a8319001e0b6c3938047013304140858f992b79011e01a83190e96003ca6d97ff05b662840238099148a652c466976f28924f7204cc0350632003c16d97ff0e96011c39398a129b600d409085b903f20adc52c960d0ace163c04c4121a9b600d4c11941d0b5e2b349be858f058a026638886490241011e34b872701b266dca6d8035008e074c5228099269a16fc1ab83db25f64f5c0d68346820303149874099948a074c4718c6d307234c44b38357212e438419491a91e5a2cdc10f8100808f1a5c39380d9336e628433694db006a011c04c85b9243a1dcc15b8245269a0e46243867e81330364cdb98a129b600d41ab85af159a173420483db26fa130c97d983d30ae60fc16280b10a9a0edc10490850132086479b4047b142536c01a8c6d30720d5c19480470b7248743b982b7173e0914ba084872d8a4a545264047806a60e41948d3118da238cc508979008e1dcc35988952412210c1558b251a4e2614526432991c628b46668cd3198e2ba466486bd0651011e4bc8d3111c61dc48d580bd24120a8c5cf400f806a011ca4e81e5008e00d418c800f017202ac3a586a30f7a130a007c0350632011c007874f322a0792007c047006a00840079045016e02e405582bd03ca1a8c1c884c28b7f427485184191d8d147e1d395b085df281c1ee8f2c839b438c7978215222d0486b7b88cc8203186490440478202073402380350632048416d810901b20f7c3a0897e808f04040e6804685af5dd406092e883eb086c7894047806a0c64351810929b607d4023971d05b65ffc16b8add03f21d1c6a585fb0db60bbc10780b107e30314b2b42ef8d460f6431783570b7e4becc2c983d30ae055c1f88a5305dd011e5228581008d0b5e0fa83d929b60424351803506320b6cbff8add0e8e16046a585fb0a3e5dbcaac820d05ae16fc97d983f30ae0edc0ab451fa9b6147a0fac2db29b61a8c01a86db0a7e60ecbb780052ab20cbc63681f5237917debb7800504c907d6873822122c104060e681f5020107e63ba91f8815b004405641f5806a0c6448289d70a0a4b842fb81f503f2285425f936d090209b20fcc6a32ee21dd4c9a81f883eb1a8cbb889050a0a0adc0fa8a15155507d615b86a32ee2502424081f48bef074c83885f709024cc2311c32f05125c021ecc6930d021a347044101839a0f643118581006a0c643a686a305b6536ccdb98a1041a179c2f98faf0a3e47e4c1195b1020218be4d8898b26da0a24197451f8d4600d428f4623806a0c641ec857b0e8e1d340e686a329b613ec28097e10ee612fcbf189b087b30734a0d94db0d4666dc20682a9314208341ec43ef86ae31b48dc90e104463cb21ecc6a30db60fba0fcc2c5326507360fc8035063207341ec874d0e8e1ef40c38ad48c3753e4aba43d9839a04240fc80350632040c30d8e7f138a5dc4b7b83d88c37011416d87450e961ef49ca41cd83f200d418c81cd0e9a10b6281842d0ca216021ecc2b72cea08344664251a1ce458410f8f32839b07e401a831905b601141ec86cb0c366284697810d01ee0944a0787750e82285497096cd26da07341ae98752e01094602282508c3754f4282874b22a90f660fc9771006a0c6415b83d90eea1d2c53b802514ad0f661ec97a50d92545a1ecc035056e5dc41ec8505097e1dcc56698bd0942130c0588aaa84a31d14312978683f300d418c82db29b6186c0fc81090f7a040c0d281070e8a1d3c80f8d4b056e608ca0986231afa0d5c1ed985325f66164c1f983d07e215647de90ed04a245aa311d823056e) (q (ReplayFast.packedGroup 6 0x299a160c4c905820c8c01a86670d3a22d2333c317006a63e46b6864f15260cb412481031b3204a43b087631042606430193c333422c1443282c30e4607f43c286b90cce169c2668d768ccf1ae433387431b4d1ae62d085a326561d0c6b34323862e6064160859f285a1b24196803531f20c8c3758767189a1d343af866f854a07c495f4323806a63e4582859f285a1b2432797ff065a1d943b4822f0cde1aecce7860505861b6c47490272a520c8a337c32d0ada167ca1686c932790b06549832d0492167c37d942d058202343648a6d0e0219bc01a831730321cecc7c86b91fc62194400969d0e410b06b4a82c08df70cb41248a93011a1bea3b3cdf30b4237023afc6870dd51d366fc85a11b911cee3438a6c8e4332742d08cae8e032a4c1968249011a327c2d08cb08dd7373c2d08dfe8d732fc42d08bf48adb0a940f8868712190cb619697ef0dd50cb63758a931f520cb433f856d327a03b426446b788be02ea337ca73193515b62b687010d723ea4375877715261ef45d88b6b0d6e19bcc0c893a8cdf1b4c33787652d3a21a4b5747018dd61c0418b86ea8e330c5c380d8f9006915b67d4856d0dd51bee65185a119691bae19686eb1f511bd6b6392ca8dd7091c54946d19872168462942c18582299464642c18b420b02333d32b14c5198e3318667095a4c2235dcdc30b4237d235ccbcb0b422eca35bcbcd0b422ed2344c7270ea11a0ec1d980913610f761ee99248cef1a0c2d680790ced1a0e00d867f8cee01f405580b911aa5c5c1e984c68cef024436597bf122a061c318828507a600d49b646718d82516cb5a91fc8cd308ec0a6465d9ca24122327d8af0069191623896028c874c8c035462fa30245ec285917e8a5f14bc29b84e3267d188e3918c6a8c333e245f545eb8596188a2e2c38f08d2626cb6f80848b7f1284a7045b98e3659fc338458f835a5be22b3ced92f81153618892308a9765cc5ed4497833e26e2242c7272c6511ce36096a888d71c9c2e244558db635148c486a50cfa35646a98d650e72229443b94db0a7e2a740fb983a885b0d5c88343f18626003a147c28f07e1105e387870708e50fc668782a5170d0fbe0db8484839b00d418c41278e625252034c1cd0aee01ac03480af0022049a1eecb3d035a1bac68443db8eda0adc97b87ab04d50f3e292812a879b02341214395826604d476543298652105c2128ec486ab2c7c01a42ef8682157212dc7172b9d094638a86c710ce1fac428919308d6096a0eec0c3015e03049b6844910c507663da88190a26125cc238668839b04ac0968011015e487a0d8c1d9036227ca090c00f089a04820d8c2ab054628120a1c5490a8636f2090c1432ffe0b6c3a7874b0e8a003c34e869b062e63040ee82ef0206041c12899031aae5c041aa866d119a023453d823b0362243c09081cc86ab0944bc0835485df630417783ce86ab630411842ef856e643c21041dd82860b6c3a7874b062e07742dd97810bfe382c6be41dd862e0b6c0a198c1226a5ffc3a7874b001e12dc21a95b9097a0774177839506aa28244668a7b03b207321aac00f2ffe0d521cac265047251fa1aac31705b663043a784bd03ba08c4177c2b726be0af4162c23927b9077618a977e83b30a941518a3c83ab15544fb41cd872a143c7f599971d2506c60e68a9882870774bff82db0e9e1d2c3a2800f062e11341ab814325f606c41288a9f03b20752128c2b7304a10820d8d2fb06ae1a7434d866d2e3a07640d884b7087e094416281d594f604840ea42c594d6461c52d8a8d152a28f45148e63066e0f32128c2b704c6527c0a08a4114562a5ca4c8a18839b29ac52d854b151906c697d8357039a06c20ecd39b30e106c697d83570362282497d835714f62a7c15281d5a2b6403a0d8c1710bee23349be81b0839b5c74002980902025f8c4c5963526fa147c54d865d036307349228a7a82870d5c34e869b0cda07540d881d9048a6164c2b983d307e0d1c30187210a8650bc11889a3210a21040fb820f043e21dc06080c51d3e050c3214245940e40aa0ecc17129f258d455698252e320b120d8c66d0d361a740ea85bb048a17fc21a89a504625f842c686db06ae08c4128976f041a5f840ec858f05de268c842821f1d8e3cb47a88eb31e8e06c478042ef86ae281c2a1983c848b05c4122843526fa0b161ab82c5119a5dbc7c49853333a2f1a162c357058a150cc1f924520590b161ab8089307a403c09a8f0a84a31b6c1ab88e5307e0942122c5bb304a147c12241d586ae001415b8101304a51ec2dd851f048a0bbcc2c9857307a60fc301854332ce0f7461481d51de509160b6937d0b3108c6cd488cc83bb5ffc16d874f0e961d14007869d0d360c5c226904503ba0d5cc50820d0cda091421a8230848b074c9eb92fb307a60fc1a381ad0a860f74763423183a6628411883550ee60f6c90e97e3090e09141628a0887b7462c21081cd119a622492285db14e10d563b8859f266e16cccba878103a61084327826d311220945049925054a0d52118c1d305dd077633683573142083425b85af0ee61acc0ee8711046261649eb92fb30ae60f4c1f86030a8652cccb3883b0fe227fa1c8c2a505562e42118c4b7096a1b6cb93823128fe0bbc3fb845532ea1ffc43c835505360a641168a9b072251bc54b43918fee29ac52d8a8d124a) (ReplayFast.packedGroup 6 0xefc14140038cce000c238825c800701ac0c99077085e442c2208ee9087a443c2098007221a000c0ca81e902b205bc08e8f8d22220704250926e83d3065400392e11f1a0704284850b2e5a4442001c13d01e20114086866700d6007c0c99077209a05ec217910b221a12442208ee901a210f48878413000e056408e911109420674063826f24de000a08ec50b07265f5a004c8190f6a0fcc004811c827f142412040d384523ba2035c1e9027a0c941e790770b02142411991090cce01ac7748033027e442c069879110324d5490d85f481a7001c06941e98cce01ac0f443cf8cce01ac0f48007079e00d431389da879f0c943338b391dd203441e783e10f22203c90c84bf098e5064888849f221a442c232979287c308cc884832516723ba4019800703d201821e7c23322120c9459c8ee9006605640038f8d079e02143cf879503d2609a1e7c66708ca11a4b5e93691e8644320f4c2330cce07a21cdc6a90346444a192d10f027a59c4192866724310c9639a8667064a52443b6876f0eee09d42849111221e08cc88480070cce00cc211839720ee134cb6687ac872f176c81e986e864b443c09e8a4484670c9409e8233148a443a192c13d0b0208ce1cb8445097e0e5c2848233064a442c09e80071dd2120c23884811f1a44340e0841f2226162402287492a4d0e5e28483252216443c1cb8ee9077e0e6a1e6c1d71ff50efe003848308e23e340e2910c87370c94885841d027a001c3339767073644340e297d91f1a207cc4893c70fae41dc0ac97d7098244421cbc0450cce019a1c9d2972fb108ce192813d01ee03c41198393221e14d43949670872708cc09e80ad0b12199c394806b2e36189486e4233827a03c47fd8325221601141198581221d0e2e29f86db222908ce333850f1a8a10741194325827a0c94183d045008a0c1a192c13d008a0e641f088b70b825f7c1cc9748860f0e64170427580d63ba2120c50b0a1e4444be78ffa8453199c94f413d800e199c09e824122120c1c886838f04ea4d2c2608229167252fc5284229a222442c2748007221e105428585651a8a08a483b4275848209d4a0d4323886e3ba213ac30709f614042b7827527c90c1e09e82838cce097213fd8632221090609e86670482097624e84c4848309042208ee9082604f4333990b2216140c88784e9221a097488884a1098909d6a9f972c84bb0e4c003850b0aca071483b98911f19090609e84be8467019c77441c5883a07020c2c56b209904f60c2813d038a506a0e0d321304d061623284e9000e2ce42818ee9221200cc0c281c1221652fc1cb88170f32034ec1380611f1a034c9cc90fc838310cc24f9574830b442459c8ee90cce061483b413d88ca13a4333813d20ee0704887941b241e0f442388ee9221a08cc09f910a8467001c333841d0726159490c9110838313a43338b390a063ba4884818581a206140e081e9827e52fa0e0c0d1030a00cc00380610f221e4c3da8813072e0efc885838b0012127c20485090a4a220c7fd41858066001c209843300c2442c3c98813072d04f63b685bd08ca13a4003813d08260f449ab91092f3654147fd9421089611242198ee92226442c0198397102220640ec984b2222089488a8e1f21f904f62de813d08e2486c27e8594827b1db4aba849d027a48ea003c00720ee07a47748185157a064e9c49288830b07a40c28449308a444a0c2c00720ee17ec51f800720ee17ec0c98f8d03d23ba401780cb0cce05640c2861b098e12fc062848f093e127425184650b82442c8869115010a0e4c3cf879b2546203ca1e8459222652f41e6867f1589061621e91090866442c1c684492226104c00390770bf607a4774947521fa06140b6904c830b007c88581931f1a07a477480cb00de001c83b82d726d607048838f23030a445431d8283254907a600381d1a57641da0c9c00720ee05c400390770cce4acc774819303a217ec55e9891096e07a20c9d2b31dd201249709109000e41dc0bc818d032606448269111220e01c49cc989121fa119423b80d304ea44341c784930f52626a0f4c0352039001e333800701074a7c774400785ba0b240038f8d00b20684c6180d1060e48d49d980c1209a056c8269107059642d4041991d21ed001e386870900b2068409b910f064644440c098c301e20344024866700821ae40cd8195209a0b24bff83cf000e0254bc382cb27fa140c2b79581297e0c92003c5f52216142403891070182010403b8159000e07a4015838b04660fcc95192a704ea43f412e82408467104ca5f84833045001e885807121ee09fc94898650f5e002400392a30fce08cc1f98249117252fa35cc2c9060d148e0758ffa8a3310e4291851926251a4621c83a10812146444d466781d2038c87e8ee9043e42d22d0c045331113262c8904c865b01140154323a5e6630a183d2b731850b0653181af13bd08be1608323065a661c117830705461e3a191c32315260cb4124808d14d90c8e549832d049202341918307065a0b04153878f045e661a160c2c12c310c1e36882c1065a0924549808d2c32661c191832d05462a4c7d48249011a0b0415b822f060e1dec3de9937065a15b4c9e43078e560b24189830722610c8e65b85a119490b067d497ef058203b4191993d2aee00d2191d93711d20b04196869108e6222c450873d32b6))) (q (ReplayFast.packedGroup 6 0x105400185d9000e143c9aa881f109a044c2b44039805e443c01880070072442c9708f8d07f244349078ee9027e071201cc02f0062000cc17842f27d60c1c27e80391d0a0e6a01cc42f093e199c261402f806200e401791090a060c1a017c66700064a7c774804f1f1a00bc065806f009200e400385fb0bce127c83b9111030201648868493071e11a404f904d00f2029c415882d0f2a1e9404387b0814f115c8864087a5f2021c137829d2226031c0ee90fc813f056c2e240598006179c8888039093e027c02c8667253e3ba400383a1006a029c88a849b023a1094889869105960b2497d842c823b000c2f391110bf641dc0c0809f00b2199c94f8ee9009e3e3401780cb00de0124003806113ea28b43c882a3104e43f413782b8814f40cc9bb9624813f10cc01c40598cce000c01c849f0866595c7d7404f8cce000c018937130da56d201cc039221200c428180450006179c2f988df021900e6333929f1dd200e488580070832294201cd10b0cce000c94f8ee9000e17ec21e85e7089241dc88485f52226034485686350db618ea018c031221201647c6817120ee05bc826817b000605642ec80070cce00e4774803301a206e43ea879500c2104c21194bf221e127c26184871f5d00e602c8f8d0082199c9b980591f1a0104001866722164e740189109071a2ce4887804f00b23e340b8907702de41340bd8071008205640018667013e48dca399215216a43dc888803903b65f7440d877f264a148a04fc5d9000e199c87e80d503721f5495197dd22221284261844d0f4500c602c8f8d02e241dc0b7904d02f601040ac80030cce120c0a28031241e3ba2018d10b0bb2001c06881b90faa1e5485a8031043e107487e910f246e3eba02cc11d209a029c83b809f1dd201648848003027a443c281843d1f5e12041ef862921b904f603c80cb02b217640038667027a0514885841d304e1e4c3cb879d0fae06e4beb817f2222441c2509041134e43dc46e90fc828b10bca33413d805e032c2328481010a48543d091110fae5f5a08ec0a700fe000c2dd958a814f0564001816d209a04740538ffa823b001c0c185ef0bf644448878d8d0f6e1f1c138409f80b2483c884405980b2032c06681d11dd101660018059221e04747fd8b39006e0eb40ac85d9000e199c77485fb20ee027cc52411d80b2443c01b83ad000605642ec80070cce03c49779111264a3ba42fd9077030206e404fc7d50fa61e543ce982725f20214a5f911308ca01ae24f92cc80b3199c02c8ffb00d6027c075d04d000617640038423304e1e5c3eb92d920ee029ebbc950480d701647fd81590cce05b483b806b221610540538469221a4c94774989d0b224442053c037000e199c0c9809fa64a3ba2035c16d20ee01647fd803702b2000c2ec800700d6119404287a10fae06e40c0817f2222441c296958680d705b483b8079006e056400185d9000e199c03580850f361e8440787d70372029c0c0817f2222441c2558591208226ac88694bd30d101ae234809f2219016601b81590006176400380590a1e1434885911100d605b483b98a50fa61e7404284690b224432035c03702b241340c180eb00d6119408e406ba09a03ac0c1803702b201ac08ec0850f361f140a2406b88d256a48864059800614ec814803702b2001c035881f0f420164042910b08ca11a4886809f209a060c982409f893e0564333859102da444483b989d0646130a035c1590006176400387bb0fae15acc52904d02da41da02cc38d082a00dc2ec80072fba0fdc1f997d9222218d40538499221a17bc88a907726a609249bb90fd049a472487b4003800e199c03584130006442408e805902b204f423284771f1a00dc0c98ee9167210dc992910f22163fec287809f010a1e7c3cd87b903b215ac2649110813f01ac003841300b2056409e8465023a11dc7c68003221200dc0c98ee9086e442c59c910f0cce4c947fd850f013e0334a779077103e05b43dd81848327609c065937e827b0a0c08e4059823a199c02c84772b69016633380831f1a047424e8003221201ac2098059086a442c1c680cb000e199c85a84c508ca21fc0f883c080b3016486e411d80d6199c08e9325027a443c22490dc827b199c08e932521ba199c08e93251dd2000c884910d071e01ac2098007086a442c248813d1f1a609c2348791101e115a09ed10d00d610d4885849100064424333811d264a3ba4019804900ea104c03b813d02b205c40b79077209a0344c37989d02f61e4488888270942067413780c6827b010409e81d7023b44340358413000e199c7fd8193089210d4226910f22163ba4287811d03823e34ada84651051064e0ca910f032600f486e4195967243720c9cffb00d604f40c985090a1a143c888910b094210dc0ca853b336e3cfc9118410832b3ba429d910d0006442409e800702b24e047c6933702de3cfcb47875683273fec8868003221201ac209800721ba10dc88597d91036207c3ce87bb0ad641340c9815902da05bc83b8f8d006e03341724193800e01ac209843722165f6440f87bb0ad6413409e8d2e823b000c884803300d6104c003815927023e340b8816f20ee41344b9986e800701ac2098007087a1104217910f1dd2442c0018ffb0a1e047488681c12fb23e3440f92e10f7605bc0c2411d9dd2442c8878ffb0a1e) (q (ReplayFast.packedGroup 6 0x274c4f981af13f90ca61c4894b154d0b061608a3085d71ca416d831301b20ca417586a287830cf436287eb306e52221dfc72724d90ece36185a707721e0a1d0c0170e710e6e1558364823b1ad433d811c872f0cdc3f043298e0e135c1f8875484530ca411441478b4e051a1a5c5ab06950c8e19e832287030b7c0a742718c2651920c1c18304e10c161c08304872716a448d438f81e217921c6c03d15050e2ebcd8a4880bb138402e436d8cf6283a1b2c6bf0ddd0d2e363846e864b0bc43fd43238d821f3a183c5a7149d0b9644c966485b31d4c15dc3132db609febd1800e839b260c3de8d52838b1d6cad341bf84fe0b2c01a94db037e042408181072dc616d491882d917c60bd497282e4837f536c13f81c50022042c0228041039a0b84bdf811307661aa40d181be839b07140859231039a536c13f82cb2d320aec26f82e58b0a291c46642bb859648c40e6969905b2536c13f82e4838b65b415d81c50596226401a82d912d65b4a15dd96d2462073416c95ab24620734cb694db04fe0b2c78182f505760b96a2086a913610b8636690df159209b216cd231039a536c13f82cb0d4e1fec4d842bb84fe133a14ec6db31b613fc87a8213225d09fe918803504fe0732141c3df0766636c8e7427f82024bdc074936d0f5657e213ac101109d0976582817a84a71a5c758424d9e121d3c78b4241a90609aa119c72b05920362114d0a72142106476541e983d215f455041e9953e15e40f48a8683eb5fbc07641e98ade29ec14a853b0e3a1cdc452878903d20a5454d99a3152d07a629d82950e3a1cdc453885f114a1e2444f883103ea1afc2d186ef2f8a170c54d81e90eb64f94a5893df08a62824129846c83d3119414a853b15362a443ad84f5029e0d940f48a4083eb14ec14a871d0e6e228438981f532522a6c548875b029e5fbc0848a4131fa27b20fad57714bd07a62bc8a8714be2a7c29d80170e7a229c42f88a50f120d8435f972b0dde07a40d0829b06960c441c041e9802e1cf444f87130b4623ac515942b03b500fe34e803e83bb1a5c34441db8b460db20ecc02d1ac9075e0eb8427083a46ca0ebd8fb1e61074611e95f8838b009416c41c18c765fa20dcc9c507c906568b7912504323d120c9c21521b1062e07c85210a35037668e8e07035e2d42067c10b09ba00a4170403181ba00c2066c0cd019e421a0c2c239069a0cca0bfc141068a53fa0bdc1fd0005056e15d928b0f5505166348c610da6319209fd7b91e4d04f65828002823f3cc44f29098823b1b4c1558886821f500475d40f5af5e3d22075cfed1da604c4836403985d200e2053c9b12e5e034a01cc0a7007e00e2053c063014e1b6c06940a7814e018c15b963d242e61ecc1d40d381a603ac7aa821f21e903ae11282211dc5034e8bb8f1904464352053c03f00c61b2cbc48eaf0c165e64041c02d31b611fa030c71b0c4501261b38c38807f15dc3948049007e03c4bf9403fa6761db403086330c5a0f5c01f80ab1db1018602485772f464cec3b6806108a20f5c1e984a1098a02ac76c862c80c301242bb933b0eda55e431640599de607d47a7404f8aaa4bea024d33b0eda10bc3194039805a636a004c41d0a1e018400487908063121cb2b9412805f61bc95c9344800f012421180d124fe0162001c04f221600e40178003000e00c42db93e30a0e1c1c38784db241a61c486e403181063fec01c9109005e443c01890ef1dd2108c02c80a720ed001e027910b093e020c7fd8039221200bc8878031000617640038797109a034c07584090a124f8c8778ee9084615a40188003009e442c20493eb00ae0e6a075c04f221600e4017803100060e8ca1499b681a7013c8858435086e4372041c04f2216020c01380f501ee08a486e8087893e10d4451408380724424017910f0cce020c209842304e9020e043904d0106034c83b8039221200bc887803100061764003866700b21e5c3eb92d91f1a01dc02095b5021a062cc8082dc8107000c04185ef2221020e043904d005e443c00386671b1a1eec3cb8083014f00c400180070cce609c7c685fd26e247e4ada4087810e027e91893ae810f021c8888189005e443c286804f221600e488480030bb2001c3339077257a3ba40198059072e1e443cb87b50fae047c32f82df06c2002a043c0312462427a02cc03330dd013e01c9109005e443c00185d9000e105402784e900b23fec2879831109220643da81d92fb215ac88884c922190166001804f0b6e00e4017850701ee4f8c2749109071a443c20a80072a0a41dc2b2827e809f00c402c8f8d00820f340278003005e443c01c9109082a143c04384b71a89021e017810f009e199c01880591f1a4dc436683eb0006485429b4059809e00bc8878039221210541f58003096e01647fd850f1a8a172c29b4059809e000c25b8039005e443c88484150062001c87780591dd244340658491215a18d41c5404f805e443c01c9109082a00c400386672b6a3e34027910d08d2021c7fd90ef1dd2609c3c8880f23c1021e027910d0cce00c4ada8f8d00724424017910f082a001c28781c10105013e33380312b6a3e341f5802f221e000c2ec800700b23fec287804f0bea17bc83b84c932724b6202cc02f221e00e488484150062001c8778ee9304e1e4440c97dd22221644075404f806200bc88780392212) (ReplayFast.packedGroup 6 0x5447bc807100e601bc7b8823b0d6e07ac2da81772e3216d40a88bb90e52137cb6540098212002433b807500e608bc4a8893f1366270c19b94ec801300244d4402f82de02442da941916de4cca004c9751392270c03a806f08da20bc43892b10d7e01c403986b1127e254437f8326800305ec038807500e60004b8e800904c200bc0b79054805f1dd4c1295a92e3a09847e7807100e65d44017858d0b2260142e785cb02523f24829807300e241449bd96db0afe410c4de86db20ae416428788e50c6e263c4b4899509d60a7a017c02f03860c32017c5bb0eea17fc2bf937a80131dd4c12806f00e60024c0a997d2b523e542c985912b063e6c07c8f5d0a26267a004d71d04be00242bf85753032536c1f8976f2a2100260048f790eea16ecb11806f00ea0024b8e8f8704be3e9c3ba8f79033201bc03a85bb04263e3c2f7865b2fb6087c0718e8080135c7412f85bb00e201bc0048f7302ee3db4017953904263dba017c1c9038608e47a1400982a21dd4c1295a90b763f3ca9c85930b226434ac180f9275e17fc2bd849d2b5201bcb1b8463075256744de8009005e027428a8f6a813b01bc28685131f7a3edc7e0857f11ca14fc1db89b2805f25244c7893912d226644bd83b90b4e0a82004cf911f8e18f47df400182f600040048109020e5c743ba807500de01cc01783df07ca11e424589b31f2e260cc46402f8eea18a4bd183f1143d0026084971d0d660004a6d8009005e05bc04e80a3056e0282051c0a300be232c15188c0814701d403780731d0239dc24e90cf0985028603a806f1f463e9c73c84192b523e9204ec06f00e6238c4a1890912b2255c19e82a3305a096a017c5bb0002536c038806f00e600bc0bb8f711cde0724497815b1ede08647b9402f8012041ca0940098002536cb8e877500e201d4bf180090aea0fc4017809d08fa418a04ec5bb0bf605da017c16d02de03e4b73807500de3df47408fa71eca04c40d84009afc617640ac807500de121c004816d08ea3f0c0178fb908463a02004c07100de3dec7ba8e6f1ee6108c1fb4001896e1dd42bf92670b76566420981070bb20564a09800102da17fc2c8802e8003027400080a3014201c403781771ef23dec73792891eae56a409a80091eed00be00080a100ea01bc7e18f7d005e3a020bdc9cf0eee0c5c38c9819089626f40bd8934845707c414e41c7859663020b5c249029e071c0b586c5059207c49618b470e5e5fbc57e95bd0c0208ac4f642498212071e0fa8249038e2d540468ce0838f053c00b822f0d8a071a0b5c1f102b206a400b83410d8a05ac2d297ef058e227c454880d053a342a163c7390de6342c1158a86853b0f0496e42378632074c84980dd03522cda0c5cdfb03fa313a070c87128a638a205ec109058e0f1c2b793570022135c21f842f241e4b841b9811305ba0414cd896890bee1c14394831911a253140f682372582286a033c02b142e3f2a01cc0d101aa3c5a008c10900725fbc2b793570592135c08985b10a0e23cc0338af10021019ec0c935700ce1b6cc6d86a10376278c0e980dd215d00e603382c90e62135c01c86cd29be02f493980e10c2a22c49f184be81c300d41648af10a5502f601c86cd00ce0b2426b80bd2886543425f40bd80ce00e4c0c86cd0cfa1a7c08480350226026414e403982164b4439884d701c200e493994c48073038496894c500720b24a6f80e10077184c9c8403980761cc4164830f29be5ef40708039017a4f8c96880673032135c29a96cf0a02067c3b98349298a184ca41826b30020a24b0a818a81c30b24a6f803b007202f49f1806730321cc4308805d0a020384bde830f069204240c5d80b03a61a9485940e18592537c30880292f3102f696882c90e62135c2818535309a0e64bae801189ae00444b5403ba5a2019c164873109ae048c01d804511620f8c0159483122a4b84135403b82124f8cc0c873109ae038401d9935006a1dea01dc03b0179038696893890592048c39884d7250653fc19785b12836062ca4183a72989019e16494df0d964b44b9a403b80260dfa01cc03b01c2019a008c01102461cc416a97f30862138c3f180390c190b5621e8011804e0044082888c83272cdc34383dc81e727ac1ca845680230044271812305aa009c39880f321d21344c68987881e7138c16a80f328820d62079c31301e65de4983413f832604fa249c6030cea0b3a248c72d29e5123ebbe8df08907120c33a867b1519120e5448687152911fe7fa850b1fe111c6681833088df60ec00280d288d3083c0629432831f063cc0b85fe88b31a74a074267aede001413344579d4604dc7f24147b0a21bf40a34451a76663cc29b409381264cf404a40fba67e03ecaad444da56609b2108c40d081e00a4108444baab200141c1401d9a76177c29d941b07aa265c29d941b078e112c00e80f3075a011426c94a7089a0a540a794d71a9e25ac43588a52df9113654d854f1bd5112e69d853b2842177a21bcdb10b4e3602216c109045d0e264ec89d513d20e244f3427f86265fb413f44258c060c1a1fbcd63054a5ac21f9c7190d2e3ad21f5c5710afa0fc21f0c6872d850f5e3ae833732890f4e19f91eb1325043e0878fd8879f0cdc85c43898556657a194c32907110f361e683cf20ea088483e43cf842e084c84343cda0d641a410d90728713))))) (q (q (q (ReplayFast.packedGroup 6 0xca40b58b36801b0054164800d0e5e09c401088b1004a5dc401a80453312042428194c500f601dc05580b5056a073c12580f3118500964588eb101b25804a6286cd25a10086006872f27120c4c0d1952f0c161b2456a400d801a140c00693890626005416490170b0a1cc4012830f041602dc0104025a02e00d498f80218626161439885890592011480185390bd20364328971e801b4e241898015059200d4010931f05f20bd40129017001a291c0be80d8801b01140064025ab7a042401a931f0e160e7c0228105298a520c76c839f25c200d4bb8867d2c0212041359397037e03cca288056804300549c483130592048c18781270e0a05cc01080250052009c094810901620314018806c82e75dc40b98a4702fa19f4bc1417d805a388c36d98db0d02477a0b9c035021205cca4e81e482e75dc401a8403158219f40898aa101e641c49b389b082530084014802703da04240369789037e090a036d2e12ee200d433e960109024e5c9b2806d020203a41ed4123a7120b2417e81230416008401481e72b7a009a091d48727120bf4022801506260b2405b82870402003445880bb298a4b844468a47329e00b430c40adb0321a9a047c41d233900ee2818584806327142614019802e1a047114015815a00ec00a8399006a023c00c931f0659006600a8399006a0b248a28019007602b4094812308160c3c018865930660e642d0840a8253023c1cc914505920114512408f87324d3400c8399228a0b2401a808f0247031427884073081023e1cc97230816182c04740ad802a0e648a282c9015a5cfc09485292ea902b600a80ad01e204a2056c0150076048c05693870732102c30582c90e1661ccbb88035111a0044a6282b5136102b61cc8045245d00ee00a839900760094bb88399228a0b2405681290a521c42094d87d018604a2056c2c9015a140c9c4831301f353742c240ad80420e6416480ad01f2042401a907103a6102cced840881f300940098399228a59d41f280f905c20e64010801307ca59d436480270032628493e8173077a4e4420382d3250200c207cc2c926d6039418798a1040219dc15c40ad80260e648a282c9006a1c44cf184fd31420f940568677056d02b6056845b00260e648a282c90e2213f41f2802d0626678c012803502fa0b8459340ad815a004c00c8399228a0b2401a84f1061e0c2410280f882fb004c00c8399228a0b2401a80930e2202b406184f102fa105c07cc313081a2a84a6f802d07c902b6012802100260e648a282c908161024102928706160f94189802d1541024e0f08ebc811f04140564027804a004c0dc9674803360640df401580320e941d18015004e008c01482c91c5e25ac3ec403181f2102a00cd38906264514164849f269a4e4415080190062024c05b820723aa14a409196130caa00ac14c84c3053a023c7ee429d837e4c9a07cc2c92466194c29491d481270a8424f8093003e031a049d34d272200641648125053a4752018c035013200c496882b4806300d415b803500324e449a682a1059200c4baa852923aa081c15e4031806a02649c8934d093e0b24309865923aa048c092802b0f56263413a4019806a0a849ae93890542006424f8035263e55a49c8803101760b4c9f7978b0b8216ecb5e4031806a4c7c9c4803105ea4e44a6d934d228a0b2429597870c8e26c2018d389054200d417b82f529b60c4c08391e9006208c402bcaa11362015c354403185ea0b2407c98428033127c01a931f2ad20bd49c894db269a0b241638019008202ec9a895890125006624f93910626004c00c80312a450b1e9c8864d13610a8615094db27224d349c48313006a06fc07482c926924754294808713610a869c8934d05920a7632c94dc84f313841fd956084af3444a018cf6849b23dc9d1424988d61db4c0841eb8cf611ca0ebc24d1e2506662ad96ba832b1b040d7946b019905ee18b8719027905be0b78219044a44a20b7cb7322e5059ebff8577063105860fe8a1882b73abc02986a6826306d46de40f9893e146413c40ed91aa072c3bc8035080a12f425a8d031d920e1a071d4a709b204141ea904302163b64b99888531520582066c8050a21028e38b934e81430ce42ae409d8682124a03ac68707721e0c444839a80df29544d6406d81e65d6c0ca8a5103ae10741b19548807300e40668f808003270c04e806f00020a549ec887d11422184089873d29ae14ec00e83ad00da3a8403a406d80020a5403793d910fa01b41b0800b11421cf400e853b1b6a02760378001052a270c9ec887d1142218439e94d70a7600741d68695130e156c47740758002261c2a989a880df01bc00040738d6a5a02038c2f12d3101b64a8806d000203b4037c02d136501b6bf78950800305ec4a8800100da2462000c001067e01c40378073054601d404e82570eca059c3e6880b25b901d603a8000813b1fb440492dc8003000447f4075835623ba036c07500da26a203ac00111fe05ec4a8833f139e01d403987750b5e07e48aa89751366270c2d594ec80db05ec4a8800111fe0cfc9ea81af0f9a202c85c89c8805f1c54aa3400985920544a038107020608ec87f80672cc2575c89b4001939e05ec0008009011a0024037807316aa254448c802f100a1fac19189c8805f26a4151967711dd002601785b5001205440bb94f900da) (q (ReplayFast.packedGroup 6 0x2c7c029823b2c860c94133400d804a00d40068be2824b0edc01241238d3a1cacbf6410d835622cc0bf816481f307c4bb540d9802a003c1f580d927c503de16f800a81bb038c00a40d987e21d2c17540bb8b6a1b34048845f078a1232054caa1004a0054a6d805f2eb20d5c78d402581b22c3c01a8cd5015203746b180f71aa600943ba80bb0ee6167c52888e30031036601280bb2e3a02a2012c015006a335408680f91aa61c540128c1b06c2358c15586bd01b2412c1958c88821b10b401240d981f2354c6b182ab0e2a00941b088e3173e0adc19e81f101b20424117867081f3037407bc0bb302202a2012cd4906c2037405488e3161e06bc0128d5304a60fcc6b18b9f07ee06540e98e42804b06bc01285a511c6358c017d0b9101a00ba06ec0dd1ab1009619f802481bb005460d8d5f1ac600d408e8cd48177358c05d9231015203e406e8727006a02ec00a82cb07e21d3c50e8b5d057d037605480f90e4e00d466a80bb002a0b2cc60876d0d66238c06e80f70ea6354c1f582bb1a722944117801900ea2c3c0e68d2a81f300d466a80151836356408e8d5e81ef1d443ac872907e103763b681dd0e4e11ac305950930aa0fc205dcd63006a02ec1558cd4817702ec3658035002a31b46a987150d9a1acc0128d2b191241242d39431329902ee5cf80bb1aa600d41fb82b703e2036600a8c6d06ae432a05dc6c9097e02a46b18035056e0fdc00a8c6d06ae020c36d913922c102b600e85d0815335940ec80150469029e45888c4813353e4996408f816a02e42eb40838d2e1dd4bd183f108d501660b78058800f005c39e801d000e005408493570225001e0418007002e1cf46d696fe81070e8438d80171ad61cf203dcdf700ef05ac5e94007802e06dc39e40018002001a036c001236d016e00087b080af0004054404780024bb2020c103005500c64ce808c804f0e44cc24015801a4e24189801503b21aa2012c03519a9006635e871505560f4a00ac0150032536c0068035004a00c401382b3329e082c3668b568063009400a801930320034bc498a100221152012c00d002a0064c0c9715006a536c0848e7f1aa6009480b802703ee0acc366853f0db60a0c8e785b90739009e29f8682804b00d400a94db001a009438587050a7e1a0c7ff80a6804b006473f82c9020e003400a9819006a2bc47178454802b0b2400c94db30324e240068a51006a3ac457881a3002a04240838f5b004e38bc2c28a470049009e39782050cc60b4a012caf921e63d3c17d8207043e03cc9749172802b0064c0c8eb10346536c0068a51006a009400a81d30c1e1624b3890aa804b00d4006801930320b240df8d65022626ec578872f29b60094ced94c5040a184cb1440258d9a0b24c50877d0082043407880f7004a4cf44d8828d30d500963be965102024bdc98e8047061d0066c0c800d006a0adc1fb8d65002e00b48698d5303e22e7a00ac00d14a20b24c0c82dd006a004408485870dbe074c57c82fb01e5003600a800d27120c4c012803129b63ebc2fc80570032009c01a80990bce0b2402d811302121614398851f2e49016e36d86a731b6034a013c0350132121c23a865123f2009c0df805b047e26c202dc6db0b8e016a02bc035271200c40128faf013217e42f394db0626003400a80570966121c23a865123f2009c0df83c9034609c4125806d0c2201dc332824f05f652a448894c50b0901de32b89b080db1cbcbc697910cc1015e3979389006200947d78313002a0b240df80572f6203e202bc0350132184c308860b0d9e1aa48588291017656e4132403b83e23862018d4db271200341898015055200c402b9523006a1db43b8809900763c3202bc00d002a0aa49c48313006a548c3b687710132458c01dc6a9005a45545934031801a00549c4831300620aa401a80272a461aa413a86cb005a2c9c8b18f0e8063003400a82a927120c4c20c8415004e00d4a9186a904ea1b2c0168b271e25009600693890626122400a800d27120c4c01294db0d520aa2012d3890626003400a80350b0e1624084801103a6536c0128229097e009e0af86a8804b03740168020801b0b24012872f001a182c9c48313288222c401681bf33c613f448f867713a202ec1e482d2801b0094397800d059200d40138031008a03c406c84fd0e220a5c4b54031804e0c4c3544027804a00c400a82710e5e5dc400682c9034622c401d82fb0cca4b0405b802680631cbc16483130466488ca5384f92a961c42012d819004a1a8cbb883d9001a0054164803106060bec458803ba32a3c9477d808e806306fc01286a32ee2003401a803103360bdc97196248063003407880250d460f64bb88015059200c48ca8f25115a1074092803b32e100c600680250d465dc4164803505fe22c406c9601021212049b292e10ef612cc25d83db13610096bb8800d015a00949c482fb01050096189856301e229da006d38906260034353800d27120054164872f004a00c48ea82050c92015a013c8b1004d015e02282c9006a2bc48b84031862600d439782f5037e1aa4278860b261619aa013d4c501b1009600a9389001a009416481090e5e0c4c45880d9005a06fc4e880bb2c16480c1694025808a1cbc01a8025120a0434305971a804b011439782c9020a13f4012830f263e25aa012c72f05921924388402181ba) (ReplayFast.packedGroup 6 0x5c0448b42802f0a540048017003a511c004811a803b001c00499c6802f002c004854a8017001c14a8009168600ac6e3800b003a379438e8737113e20f4a598a908017001c015807b002e002c6d698a105922afa005c009000e005c0b2800b0ef2643c0bf402b800e06da00bc295002e00246fb8b43152206b42b0873d114e217c0048df700f60084b958d94802f0a540048df71b8e2d0c54885530e7a229c42f858e800f001c0048295005601444da8e131c2e37dc0198c5d11e2229c42f80431976041c00b867900ae170c21540438012317447880511bee26bc4da807b08260d840ac81091b8e08bc2a980571b2a010c0ed40578b6a1b340488173271609b2021c5530012317438f88f1113a1fc40ef82c3114e217c42388a50f122c246ca805706ca1ba4be28de5055a045408c80f500da17b2019d7ef000d00ae0048bdb1c2e0a945eb82950012385c08499bf2781001e003807b004200247098d111c2e66fc65c40078016001c452878900120a546ca8d110736385a00bc00902125bba004c033022604240a7802b0066010c00b81f50226021457880091929005ebf7875d0086001c44f80330e2603bc00b833710a2169c73a819914bd005e02180170066339c47e8a40810b001c44f883d10ce005c0a34043806635d4042804300564d849c280088087010cbf794d519ed010e042802b020e5d1c019816f000e227c43d8867002e185c38984f510a236f402197511ba2535c23393d12bb22bc411688e505a6512a042c033022501de3fc844c8083052457294c6806701ec25b814f2fde00ac39a81fa806357fc020402b83ea00ac0b58031005605ac2ec8032805702b401586170e2601ec26a80770bb2053c003889f09ea2eac010822f17ae214203bc07b0d162fa401386bd00660084b8193c0806700cc03b8109000e22943c4889f0d16021467b83b319cd021634580851b460ecc6ea4085810a479c5d54085815a00ac1d997471776009c09340778d1604240158077113e1cf439c97030de61bc404282ce80ef01dc39a831900561c4c15b808510a2009c7274085870266aa03bc6c5141900ce03b807b02ae01ec0d481b900662a9c0a584b72b7d00ce0dc80f700562aec0d480071152203445287dd113e1fac43380170d8a07c48c9966727864b7415180f92986593430e825104aa089c01980d1010a181c13d87db03fd06e60d480071152203444f8017037208ac0d481c50b522eea0e2c0ad09aa01ec003889f0056185c3898851096e2e8a0dcccf70b522e440a5c007113e02b48fa8c80815b02b40a78007114e217c44f816b00561c4c0a581c514062e2c5e685612591052e056808d036e08ba056c14b0c3e02b40a541b78226008403d41578042044a0a5c113006312dc03d402b96aa338444c81570592041c08181b7006200ac0e592b505f2052c505805c8297052c39a81b90ba1072e45f81568373257c3814031913201ec0e8803123a602340a4899c8063074444c807b06a600c20dbd38902af1cd418c923107022d4a0a5c10919c1011e3e3804680a31de44f08043871a052c9638157033e00d40e581b700a24ad40f988d500862a842f3899d052608c20abc035036e052c02892c7039655cc2ab877907764ad40f980431542386471583af0d0e055a0a5c035056216ec0e593cf04c605dc46a814b133906de2bf98ba83370b7c12e8e22832b00840df4181a6f249720bfd7790b960fd49d98a3282fb52cc2a195c6801316d40a8940712420cac4298239001217344db97092ad105ce01a80bb81765d2206ac26102ed015e284829518ba26bc6ca871f31d61cdc45288a70f12217c37483652f8a5cac36a86d70302035402b88550b91043619f810c822f222437740ff85561bd204dd6db1bcd01ee00a817280731c5496d4021b1ee008201bc7253199008601094210af200dcabb81091c3200e4b438bd700f62fac703809b0b4a2d4204dc7150f6621840f88e2b16b638a203dcb5106822faa010c0372aee00e45eb94210af2042429d8021052a053ca23807b0ed2026c5a1407b852a511c5eb807b33262d0a04dc89101130d045ed4039a84215e42de86cd26860bcc2de8021284215e408486cd268664d401b949b2aee07a4a5393570136022401c814f259e042c71982dd06f64cf4a9c98891bee06b45a14039a6ae50842bc8109013607a45658038811350941ad40398b7a50842bc86cd268664d401c837b04da16f4a1085790d9a4d0cc9a803906f6008499e92b32ede622201cc0372842008421984491a5a0b7201bd421089200dca10857909b216f49ab84b108ee55049f24037a84215e426c83d1294e00849ab8109021604143998567037608dc01b86cd05e609042a0403787a2042ca5381050ace4d5ca108109004212e42588579037608dc26c87332fc2529cc21930306b63b2407f402187a24d5c23284b9096e05f4bf782b702fe529ca1084d931ee2ce40f4843308920b24084810b020a0dd44b581d326e200844d281bb0a8e1b6c8538f810072421c8508fe5215e00dc147808904ee12640b5811682ff0f44cb1844911cd05f625b98192fde1decc9a4173805a053c0b2416f8d7a2c0a0b2c735006a009418c8a910346288a0afc7270eea0b62041d6db010504a62af8024824f07c41284053802a003a006c18702061b2c1659231001a))) (q (ReplayFast.packedGroup 6 0x72c00898190076005408484d700226064007802102d616c4baa884b0c020eb40a788ba80cf0034028802d00ce023404b8899020e02dc2a68173056e4e24038815123a6040c1a882f91db202e490f80c70b9a52bcad4930d0cd6059405240b9839250fc1b4949f02ca4acc05240b7801a023407696d2815f08a437740ab867a03d2053c07d0b35025e05781c30292533a033c051005a0034367402d8eda0034016405182a216d402880ab016a02dc05c936319ea3b32028c00d00a21c2c38687052901014603380510b6a1dcc04b94af0b3617c4387817706620cd424b80db01ae003449785b50ee617c42f485cb2b0e08c40ef40a5a96a435204bc06700a233d42da8773001a02942cb965f0be205dcc4c80d5066a029c50b80b108be025a06ad50324a2117c4dc89cc814b019c02885b5001a1c3c27283352c1a118c11e866924a226dc0f2817708f618c2028ccf50b6a003406185cd28ee165ca57870b0e1e117425284a906620cd4a0e960d2a060d14116960b02ee059402881a10c5a007407780f50cda0daa033c08d001b05440064051829a07940b280e110ca07440f7400d801a01449b185bb0596474c0838103066a019c11c84e50b36165c230819f136e5c244ae400d806203c40a885b5001a137c2cd85972d0a0b2cb60400d8b6a00343bd877302a202942cd8597094e4e8cb8c80d5066502960a584e509ce041c033400d8b6a054401880e901e202240a5800d03ca06146b499990086029405681130e1e136419a8471010a12fc11d83ff0a7a19b44cd41138b6a0614ccc80a51ad2166c2cb95a9261a5a1425380290c2257a435740a589be02942cb40f1822616d40a881d9001a079423280ef0086059407894bb08a6528c0e84113806203a2078c1e503b2180c07781650376558a053c3350666067ca1d40a58baa174c766406f82260aac08a403191320b2c36685c1012260940838103021200c4053806f096212e417280a5018e26e414494c6814b0524b3989bf0b5901be00a80353296071c121877b0e521cfc3a0812b148a536c30d8304808b011436593d2807700ec00e40458d4206ec0b286db234a0c441c6846e804b007436080ee803f19b407880250e4e492c1288109008a0094078842f004219b4393924b1aae007c960954b2abd011601280450ae20294250866d01e21c9c92596cd0bad011605284a1008a19b401280f10e4e492c00f87512d9a12fc322876f0bae0f2c99a84d700de5092052c0450cda009407887272496007c0528399305e15c426b8ad324265b34b0992b6814b0094ac0866d004a03c4393924b2d9a1364322972d04a901be0aa89c6804b01bc1ea8035002a09743368319004901be0f2868704ba03c400f866d034611042178261017a049c08492e100de08841119591019e09c418c97ff03be01ec08c8e6d1d2602941bc8e8a80df03c4220843d085e098408480bd024e007c336959104e25ffc0ef807b1d720464037847f1fe509860108113088207941d688b901ee07c4130810901f109861a58081106e1fbc1f682251ce5097607782510d0e079212ac5b10b29093e074806d01020072012c5030049090eb2988f7098d03c60788251049e090a128c3d50c7d093e11483d5049d03c607883d50486093e343867b1c19090e70b86751c41090633681bb2fda1cac1208c5f0d0e3152120c67b0cea3162078c66d01e25e8c1f8923c846b17bc0738315214903c612081d8804b483c012801f247a077c11a8f21049e464424f8399305e4aa491c893109ae094422d80f131d908d69078025003e48f40ef85b7046a090c78f849f073260bc954923909ae094422d852d07f21652128c4d7126217bc2fe93e12c262b4a012d23d03be483c7928503233a009429891950bde17f4c17801527c1009620e8024849f107c012424b88460092121c41b0049017e02f802484831a04012423f8d1a009211bc559004908d6213802484671514012422b8aa20092114c6930049089e342802482430c4c090404180f2010204cd5570131082e19b995e801b2264006406f8bde01ba103c6bd2c2d081624f938c84031a1c1c941ff8cf619ba0fdc01502b507d606e96d283d3085474a400f83f607fc0f481f5004200d400a800f015107a60fa894503d107fe0ca81f483f701b42d580e883eb01b42d4808483d302242d2806c83cf00640ef419b9326077a003c007033507960038e1883c3001c56540a9800e02a201dc0070075077e0038aa083b7001c24740e1800e03820ecc0071c45074600383ae839f001c2a341cd800e2b620e5c0070fa1071600386aa8373001c4fc41b7800e0dda0d4c00712650666003831c830f001cabd4173800e2c9a0b7c007328105ae003867282cb001cc6d415b800e5d620abc0072e79053e0039686829b001c571414b800e27420a3c0071395049e0038dec8237001c68c4115800e3392089c0071b4103e60038b4c81ef001c5f340f5800e3472077c0071c5503a60038da481a3001c66240ad800e37c2044c0071c0d02160038dd680f7001c633406d800e2d4202bc0071ba5010e0038e288067001c1d683b91c322c7c2c1818702b500b6003814d0f7a3862015c00718d500760038bea802f12dc9dc400b80162f741558b8880170a8c1528d12801303a43d54007805a01ec004800702ad002600580070012) (q (ReplayFast.packedGroup 6 0x22406885492fd5008e44c800c802f001c0088779006a15e42db818f0212076c07181e50042077c0a581a900561374aa582cd002e033c077838d2b721a1c9e78023001a010c0038011015a0344161802900661fcc01b81f7042a07b412f8e928067181438a886731660134a6b40298536084c10f82652a723a3a011ceb91d1a0de47f58265043208eca9c8fe6802f001c084806d006a008407480e3239a007401d8b84800f001c0778017006a00a400e8085054a008c33d868703b20794abb80e903be5fbc01582e903b602b40d494a50a86210441d88450fda1fc43e1813b044608741f682ed00da0b0c03380d08047021438b8017003a00a4003803501de015c0ef8023015a11cc444883d296601b403380508047015c0428717002e007401480ef0a12008c04a803280af015c003803500b6059417480ad0d3202143f481df2ffe06a42a1843d207d016e00b803b03ca00740148007006a016c033806d068201f202dc01703ca03bc00e82a501a22b5c0214057afde001a028c18700670284068402d81824982014c007045e07cc04285a701d1005e00397ef01de001c014835503ca1a1c00b808501d200b401986e907de1f22019c08501d2001c1aa81e501de1a1c01a8057006500b6042800706aa079400b8035005a014402bc4cd1b5a02b2028c0e900670a7c021402d802e03a4003835503ca18d40778089010a169c0a3807f03be0fbcaef885b11125f14b9585dd0dde06cc0d3827700b6215c42c86d90a7a1722014c007008a07649e581650056001c01a81df045e03bc33d8017010a03a404483ef0dd20db437b88890dfa078441e84ef020600ca00bc0170e2e021200bc00705e6034400b806d001e00d403f84b7011250ac42d81df07de163a00bc6cd000e00d4c1280910b82005c05d807907d209a200bc34906fa0dec014400781de0214003800f0e2e010c04e8073100a01b407a816f0335001e03f800701de005c07a808501d21c5c2d3802d003a053ca2d834500a222fc068405181ea00b400e85a70e2e02ac0218073100a14440d0814f04b621e405187ef054e3f44c4b81d90e5e007400a803b06d2077cae58088805b03d403880d1030e0cdc2d3871700ae550a00bc02d01de001c00a8051048e005c0e74051802a55dc0f28247008615b400e402d805a034200bc6c9002d00b60168050800f001c03080d0800f001c07a40578cda1a1c73f81e4800f00ac04b80a505860cdc18d822f02b6077c18c805700de001a02bc1df045e169c02b82ab000f02a400381811b5a06e2052c31b06ae056c03f83191cb605bc824409786360d5c0ad807f012e091c0b982b70cb9025e18d835702b608bc04b8677063212dc35481a32305025e0b9801d23e2010a04ac187004602b203fc0ef0d6a010a03dce4d23f500a61d8826c801b01c40068153069d0036038800d069a0b12006c071001a0b2cbf782dd03be010c01486cb06aa4f4c03b81d90db60594c658609011201ec179802b06da03a203dd7ef01f201ec0d681fd20fe42fc77c8379151500a603881e5029a029404b8071006a008407480712fde00442d880430c0a077c01a800d005201fc116823b28a6564443e8b450f7e14ec04a81a9027102562ec81e103bd01fe03885d9002200d401082cb0216136402182dd001a0cbc1b8826500fe0254c7a825508a61ab4440883508da03ba014c5d900e200d401082cb021604142d884d900220b7402181df2fde00340368165035a3e6438880b5065e53d41b882652566025405998f504aa118c0148209311102d611d9591168a188429d8b171101029603881df006a003400780a5016a21740368085035a15542f040b583ca077c007883f010a155427b83ad077203a436685b3071502960388097806a2674044407180e2003400781e501ea01b404b80ee813b01b419f80f4812f053c0f3407185960b7418c814f008607d4006800f03be03bc35a808500da03d438b810c8047008c030c067037d009626f85cb27ed008e008802303b20094bf780ef02ca0184007808500da0074015871703d619ec0fe888b05de21a437c8640804b025c38b814f004a01c204bc011010901c60b9800f03962144402806d033603d2011c2cb0046137cc684023801e00440f2973b036e010c0a7807103961ffc011886b003a1a1c7f140719132137c04b80710039025e39682cb1ec60554a404071859600440f2803508021cb4bf7814f002658342288573010a03bc03683ef0401008e07b96b3023500460118071002200d4b69835702b6077c18c94db00be3c6a043d2b7303901c62b7801109ae6754038407dab4a010a038c023017a00840ec80e303ca1a840dd8109239a01c4007801d013a01b2038c24f1c75008e2b880110e5266bc03880210046042c94c962d0ede10d4c83407180e215c40088729335e135c03e8399012e4aa203ec57100221ca4cd784d72c5a1dbc93a990705b64e6c04340718ae2004439499af09ae6754248840700e258b43b79275320e0b6c45140718ae2004439499af080e135ccea81050216008c28298ed00f201f405a948f0a664cd492580d927d5008e03883430e5215c400884d702160414cd7962f0e220b34325802329f9025e06192b72f2d01c6cae83430e5215c424281dd0d2e182c3b68ad50c55004606e98192fde079400881093032) (ReplayFast.packedGroup 6 0xb431a820f000600f401d8057301a01b412684ab0bae5c648c2917f22fa4b9c0bc9089050218e424a91790002460c21d8f1a80db001c31a805500b6015cc06806d025e16742cc87070ff901b602a805b00ae18d401e806d22fe406c286918080db001c016980d317623dc1ae8411032e0e8c2ce4057800e62ec0168635041e000c01e803b2f921b74126805680b700b431a820f00da016c037406d80aa00b431a803d00da1b8c06184af095a04b4be6918080db00b431a86e30186022c47b40558c6a0154030c02d0dc901560168635041e00f401d805531ea023c030806d0b7e4612036c0030c7201b4037c449038101b601e803b0a3a10e48c14061800e00b431a820f000600f401d98bb049a4614be48639086a460a02ac02d0c6a083c001803b00aa016c6ef806100da18e40378435234101be2ed8435233901b68cf85db2345018600398bb005a00f4036918500c24252036c007317600b431a820f000618e421a802d007a460c849806183220d7202dc635040901560168635041e000c01e803b038254946ef97c90892001c00198bb00aa176c1ae8191211a18f484a405780060154a92850d32f500b6003802d2026016c02598bb051227c402b827c80b70144016404b806a008c1ab402d818a02c401d84c7000e030401e803b005a1c9c38c869b2aae1d4c8c1805b0eda011c0018287229a06c4112844d1e35011e8c1821721ad00b6003803d007601840169181018204b480d8189009609bc06280b100da1ddc1c284ed00ae0e0c0ac82e51e360a2c8c2849b02e24ebc7d690610196011c0c1406d80760304aab805b00d9018600380612cd21a6c036c2730279019e52082ab153d0186003864f0076555c060805100b700f4031808680af001cc5d9031116901469188356809f07f40a2403d800e00f4022c0353176112445a403d807a010ec0c8006807b001c01e804329b60abc34e82b7008a2c143d14045800e11ac3b699588087001c91892fb007a010c02f82af0d3a0adcb1282491609010e01e80432a1e0abc16e90b702c60112021d231056e614c0218f08808b00ec25f403d808a042401e923125f6017ca6d803b068e4f5c0e981ad1d7d011601d9231068e00f4022983d0466536c97d858100be3c82022d231007a013c003923130ae00f4008983f024a00ec1a3822b29b608fc7928f211e3a1d241ef89d7304a0112027c05f25f500f6918803b068e014401e983d002260fc027800724621a6cc2c813d03fa247458285770076015cc04805507f65d243474057800e1a6c582857721b500f6003923100a21a6cc2c803b068e4bec2a4813d160a015c227803d2482436a02bc0070d365ca4a888439301204fa028c007246259a4c1e803b068e0d14028805702124becbff983f0a8650bc41d88450fe21f0c030805b181e06d48498bff013e0c8202dd23100b6615a030c1192012409409c813b036a0874640831f006d015e00392312cd200ec1a393d700ce01b4030805680db48c4c1e985700761a1c97d97ff03a60f74b684067a4624f5cc2b803b068e018402b805b8d0e31a202bc03b03a6424a028d23100760d1c1a2976f000601449eb805b2c4a4aec99c8067217a015a033d23100760d1c10d908100c306b497d405b8ff2437202bd76f2c4a4aec84981af181d0146bb781070a4d0136b7293c28077001c3ba803b0afe62e2022c2b72462615cc2981f12192010e15292fe8077001c9188775006a0054a6d803b0e4e11ac3aa857b008660fc97d985700be04947698f1d03e20f7c8fc985280870054918803506ae536c5be8175005500ee00394db002a00d491893eb00760cec97d805f1e3e084420781012a2100ee01a94db002a48c41ab992280573c6c86b821f2299008e9188053000e008cbd1802b006700d4ca5402ba9b6005401a8023038e26c2014ccf702620b02011c0070596008c3a782dc80470b2c01a8015143a001c165923100a61d1402e802309be5e5a011c0072462014c3a58b5d001b137c006401d800e15dc34d9964801f074cc0590b2801b001cc5c82db0e8a1c42003c0070022003c00690b701c6566cc84805305b90036003800f01c603740068173056e06fc18c8029317d005e03c80a6801f001c084801d002e008c006807100da00340e681c503ca1c5400781870ed620340ef800d035605bc1b74023801a03d200ec017003a00340f2871502e60adc03680e9007601ea00bc0170046007400680070042079407a80ef044e5b12011c0070042008c014c00d03f5008e0ca8006802f005c0f28007004208fa00bc017000e00843544017801a01c40038021002200540ad835700a6460a006d7ef006a005c9e5802b0046011400681df000e008407181e50e2a0714014402b8212001a011c007021201b4003803500424734015801101c6041409581e50e2a06a4074801d007603bc71b815c802f00d40118067002e001c01080e303ca053c0e280330086007400782cb0e2a0d043ff88950fda1f340b481f10282578412c404380ce01b2019c035002e008c033802b80da001c01a8021003a02040744023800e00d40108043002e038c084800f03ca1c540e2819909b24f2c0828605021659ac7cc83c707fa0eac229815727fd005e00380350042038c0e2801703ca1c540ef8023021200a60a7800f000e0044056806d03c2)))) (q (q (ReplayFast.packedGroup 6 0x164048921b010e02b404280430a5d021602c809100a9016602180590bf6049c21980cf028e5f5410486e10c26031202cc0ad017202d404f8059003604a202cc059015a02e405a810880fb395472b962080b3037c05280ad017202d406d815f028e5e9c021807d00f202b405c80b502ae033c04f82a5010a02742aa805901d64572042c2a500ff07c434390d280fb051cbd38157019e027c03f808500fa1554343805901c646e206fc0ad017202d406d822f0342037c5dd833d25ba20146e38dd5231e07c4343948881bf02b405c815d016a027c0af81472f4e010c0ab822f034204ac19e80de80b3043402c82e481bf055c067809f01e6282408682e50aaa016606f8058825702b405c80db02ca04ac38b802702c65882095c3010aaa2fa435e86e7025645ca0b2c71705460dbc402816310a257bc360816481b71db406d41659b3a55dc70b41639cae394c2aa892101c9057e05680b9016a010c0ab809f045e06846de871702be314c5e98e050d820f5c4908cb682bf02b405c80b500d9000e53480ad2582000a0aec043015a02e405a9575142a128c24f80030cc9033636081ab271e03320adc1b51c89056635a8070825f0454097415781a20082014c029165104960ab8c28816f02dc0004053815e014a091c0e1024a03aa084c109013d019e0da8555014900ae0158066801f00ac00740078246001a005c02b0015055e01599a682ab057c00340838106001a0a9c253000d05460eb8006829f00ac12b414d805652720a5c02b02cd052613c8006828f00acaab414387e6001a0a0c3bf000d04fe13f8006827b00ac1c44131805609d2097c02b289d00fe01f8006825700ac147412980565ae2093c02b0c35048601582d680d301a400341018056040208dc1f9000d045601592f6822700acbbf41118242001a086c02b038d042e01585ea820b00ac16840f980565dd200dc02b003503de015834681eb00acc1e40f380562d52078d67b000d03be01583dc81db00ac9eb40eb8056615a074c02b30b1039601592fa81c700acc2940e1805660fa06ec02b1315036ec08800681b300acc0540d780564df206ad7a3000d03460159652819f00aca7c40cbae3a001a063d6db000d0316aaf8006818700ac9b640c1a676001a05ec57f000d02ee2bb800681731d4400340b78e96001a05ac775000d02ce3a3800681631d1400340af8e52001a056c727000d02ae0158ce6815300ac64040a780563412052c02b19ed028e0158cde814300ac1ab409f8056074a04ec02b146d026e0158a40813300ac51c40978056344a04ac697000d024634d8006811f00ac606408b80560ada044c69d000d021e3a78006810b00ac5c3408180562e4203fc02b13e501f60158b8c80f700ac60740798056346a039c02b1a2101c60158d1680df00ac68a406d8056342a013c02b004d0186015819280af001cbd1809a807700ac01d400d800e00ac011869d0d364f7415b823b0c2a0032023c02b01ca0262010c02b274d007e0158043038d005e11b81291b79004608480610b62136402b850700b611042d884d900e2015c283805b004223cc00b92990021005e015806e802300ac2d884d900ae141c02d83c700420044c058043008e59aa008c00700b616c426c80570a0e004400b8775071e10fc00f80f32156429c7f2850f14f5005e01585b109b2015c283805b078e008400b94c500da4c64859842103c60992036c007005616c426c8017298a000402180210d361d14bf09483311217acb354061800e0044036806080e3001c008806d86860152030c02b021213642d8801100ae141c02d804300c2111c1c692bb253e1fe4967980b31ea0f342cb81c728490186015804300ae0044bff85b109b2141c01094c1004e0adc030806d012601be11a81d280db28240f88a9080c343447c18feb1da2604c09a89ec80b7004402a4057800e00442be805580a6000200ac02b000e3814000801529b6008c02583f1068e2a1c114805f00223cc46de874f00a308dc79640498d7e02ba023c00700561dd42d88343004222643b984dd0d9e08ecadc85eb04c900a60158007008630e467b80471b7a06bc014850903a629bc0a181192452329400081c712b63f647f082171fad011e0158007008630e4014850919ee0cfc000805314de5b6c0d581190092011c17387f5100e4b2c6ea40478056001c00080532db601244c48345307e474c0e3895b1fb24dbc0c6899c808b001c36587750002014c2bf845880774dbc97440298076371c0038db1007e0054003802b1b6200fc67b833f0046012cc1f8dd5055608a496588090f1200a404188e50dd900a6015802903a6652c841403b807636f46d8803d800e00acc45403b9baa00ac35e8cf7067e1a1c5834035824a28d2016cbff023232aa015c045000d000e003820f29ee1c2caaf4001a712001c001802b000200b4918835706be62ec327871902f622d4bff81911bce113c6308a97023207a40754003805a00d41078007000600f40888b7d008e3aacc5d9126806b001c015803d0d3600b48058047000500ae01a802d26da012ca6d803d00550006000804b29b600b431a820f007a2df2000c0070002193c02880070c6a00040309669005a083c001803d086a5f22000c0070c6a00b401e805500b662ec00086e311ee12bc256862e8003001c02d98bb00aa) (q (ReplayFast.packedGroup 6 0x10c165801f02a6178c00e802f0d7a1a1c0198dbd1bbe38042a184cd0eb652b414f81050062362a019c011000e00240018023018e054c02182cb003e178c00e802f0d0e016400d80a700f601c408c8fe501b200c4052853d015500be008822f18ba37946fb80731b8e04642a195c52949006e0da83e10ff242ca001c009000e010c001800129b6006c0a980110142017c1148f310192048c79d401b8022000c00080c5045e00cca6d804301420024003822900be3d3c79880e101d200d404380ea8007010c0048007000603540aa80450236006c00880d5014200bc01b87170a86029c02b80f51af239946238cab086e0e5a01bc0110142038436d88e5237900be00886870cf602fc2a18dbe8037000c003811b01aa011405e815500860284004801b23725ffc12098c7017d006e00880e101d203ac4fb81248007004402180a10012001c00d80a50e2e01b42aa807b01521d741618039005e00ec0568003014e1334a1781190e4a20ec3f888470f0a00dcaee85168077004400380090086028400d80a500da155401c802f00f603a40fe803b007e5ff400280d300ab1b4c038403f8022001c021801b014a01b42aa807b0012028401c802f01d207f401d89b12252048406f83c280774acc2fb912900d202ec05190048073010c03d803900de19ec0fe911901f64acc2fb4039808601640a980730d0e000c03197ff023d000e02180bb018210043b6807716025e0c1018002805f010c343867b01d63ac4074401b8086002400d8cb701ee0cdc0178c531bbe0aac931402f807e00b60088dbd0e2e08bc0218c532dae417200dc011045e00240da801b2e8e00b401f8ca51b8e0cdc017402d808600446d88ca5245230e200dc1b5008600242aa801b007250bc422880d0f860f3c0168138803700fc05d80c10ede00442aa8717036a08bc02180a10012001c01d8cbb0d0e39ac8dc90ab0032006c076403b855602843ae83372c4200bc37380eb237100e60088717045e010c0048c4719560aac82586b51bd5006e9d780cf00362db42624033802214ec00b80b5017100260198043003e018c4d88101022a002408540338086028407881270ff204540198079000e00e407c803b018a02f408d85bb0e0e035cce085948073010c07880a100aa00e406a80bd025a091202acec12132088c8374039836a3812019c04301e2028400094db018a00cc0de4007804e022c003804300aa008c01c80bd01aa01fa01cc07d0116001c02a80430072421c04680ee80ab010c03e812a807301640a392bb1555001e03e80071c2e01f402a8043011608fc33a812b0596007c2f1814b0072023c04b8119003a029a01cc011045e022c70281b517d2388401c80591c89015606a807d000e01540aa8241019a044203ec0070106010c045807d01aa02f4063802700fe090405f80cd823202f404580432ffe3fac066838d0125033695d82231d2502fe33d805680ff45ccbff9019026604d484392bb1e2d01f6003807d01160204039802700fd01f60458083000e009c008807d1b8e1c5405f407d802208bc0218717017e37dc5ed8c5d0aaa06d4360833d027e01f405d8de4817f004411780430d7a1a1c72c801900d6434c0f88b6517a62aec82581b516f60f840b681128147046405340838022028a003c011000e020c051c05501aa005c05140b1854a038a051d4db0116009c08640838022022c0218007007e02c405280a70a86009c0ac807b0232028ca5288450f8604e404180d9027e2b7c0794083810602f4037867b22e5028e00880a5007e167c11785a7016a12dc04180bd0146063c33d903e816304ec003803f0116010c01380b1017e2d945e380e324c62dea05fc03f0d82033401f8ad12e4e02fcbff8156817f004461c99ab0a8602fa0abc01101420464807812501c2169c09f40cd988e32ac8f88dea8163004401f801f113202c40a595d502ae36c427980cd166a26c490781a482af0044360801f007e02c40a581191872150c0ab8c610cf639648b980cd017a2b7c56741578022150c02c80c7045e314c0ad80be82973fe480c82171fd504ee008803f0116010c3b4833d1776009caea80f3178e150ca52801f016221147fc90190f86087409d413f823213342a194ad1cae037c71e40078086001c095801f01162b7c04f80ef079904ae05080f10116049e03181bc81e35c3c03c4007808631a400380d500aa004406a80bd0116007c0588111023203c42a18dd4822303546f740f1a07e405410d9000800f01e408880072e1e0444003808b014202f4078920f0379044606a8054821b017c1148150821302bc221859681f7446400281bc81cf017c11b8f3100ca3cb204ec0d10139021e04380c52a165e2473f8445041a003a028c05f00a1014e07280e10aaa03da000c05300010326064800081bf052c00040db88d20002062c13f000102ce08880008163256c000409da49a0002043c0b300010216058800080d70b6c0004065810e0002025c0430095016e7c98a0880b30164048805b0002039c02c80912436021c056806500d6010c297805480cb01640488085093e55d408d800100b251b40488065012a021c013809d0086008c025812322ba092c785409d804e000402c809100ca51b40428647012a021c056804300aa008c02580fb01923c34808916522b204d407240858002) (ReplayFast.packedGroup 6 0x474a00bc0010026002c2aa8075001a0014007853b015a3c2c01382ab00c1003600080050016176402180130a7602b4aac80d1004200340339888801b0004009853b015a010caac834500610016021812f0002004c29d80430016176400280110216474c00180dd0112162c05381490019001600080130a7602b40218005001e002c2ec8121140e00c2007c00b0bb2010c00993b3003a474ca478011001e011c76085db1e5e067495b400f801617640218013003a4ecc8e980111e160004007801d0016176402180132766474c008853b015a000c04280fd005e02641558a94801f007400585d90086004c9d991d30022523c2aa80671d82011c00d8f0a8017000402180130a7602b400b80af0076002c9d9801d23a603dc07e8eeb0316003c78582ab00d9003e021800e8017000402080130a76005c01d8a8700ee010c005808b025e048403f8a070146013a005c041002614ec01d8a87008601240508001002614ec056803b150e010c020804901ee00e41228027013e437c0054049803e023404f8230808300ec0948001002e010c009853b00762a1c03b80af00960124035805d008204bc503804f801a03da020c001002614ec056801700762a1c0258049008601041188133003e556407b8ec0809700ec5b740418002010c009853b00ee19b405780ad0462007caac97e11d2e132c0208082807700ec00b404980864ada01dc001096e00ea020c015008603a40758425024900ee000804302fd009e000803b0072010c009853b015a091476a82131dd6007c106808702e2448c013403b8002010c009853b015a04bc9df80051e66013c77540398086004c29d8f0b013a024a018ca97005f010c0b08eeb025e00ac77340298002010c009853b015a09cc7474017814e000a009c01300ca000a009c001015a004c9df802e802700040148ef300263d0400b80ad1ea218f4037402f919a00a60008017008602b400f95592ffa3cb47a880e900aa01e2009c001002a005c02180ad005e007c002820d01b65564789801300ee3cb403e80291e6e02c43668266805f000400b80ad00de3bcc00b80430071005e00080ad002e3cb40219559025e233200bc001015a005c02182cb003e178c7798e9f05c6008c1558f13277e05147a84023808631a200bc043000202b407880e905563c4c9df80051ea23bcc36981fd18c9005601880018086536c01180b5000619b403280150106039411b805f0002025400b80e9055604340178005009e3bca000c0010075005e00180950086005401180e9016a039402f8083046e000c03294db0db601c43698f508003536c0018043004600540728083046e017c3368001012a01040598052802b005c04d8023002e28ac05a82ab066e4b2c40487890092297c05a800300a21a8c011801714560cdc02587170eba010c04b813d0b52516c034801502362822034c04b0b5202d4011801714560cdc965880b10be08ac4c84051816a012c001866d012a014435e80b680a3008c00b8a2b066e02d4001866d01fd012e03480178096536c05a800300ca017c0288f2d00ea005c1558f0b0116046c09840b78096008ca6d804301d6039c54840b5808a012c01194db0086000c078806500a22a7a029cf3b00ca3cda008c01100a5019e0088066802f004400b40b380220322020c01102450036020800c816300440a740ad80820502054c011045d029e00880b2814b00441f340a3802266da04bc0410f79023e0208982811b0104c81408980821dca043c0113141020e00880e080ff0104c12407d802222f203bc041018101d600880a480d3004453740618022372a02dc0111b9901660088c3880af00446e8404580223752017c237005d010605b800280771a8c0014033835605f2018c089000500be02f802f277e60d47a8402fa2ea190c0a84029816203c2007c115256d000e0018043001e007cbb780e5014200a401792b304ca016a017c043001e000c00f80e5014206f4014c0110086007c00180e514565dbc14d8101022a022c002931d02aa050c135822f0fee1acc824809a801f000c0218029025e003c07293dd050a030a007c029001e010c097814d022a000c3fc8429090602b402c81552166018408381031e465f92007c08b1d5e39fc3fc8705018a003a014c0631361007602192348037004405282ab1ba900260088028800f00440528543014d000e00d801d000e000c004804300460b2c00f85e3005e035405e80451bca383462e867b006500be001801f0036001c0178df7006201ca017c6cb1cfe036401740318012001c001801d0036007c018867b008606d4155803b1cfe317401fc11d1c2500ee00f809f210e1fe4007403180de37f470681b50d9639fc017c09f00ee42ca00dc011003a000c00480070d7a00bc2ec822f0086008c165801f006201bc6e6801b00ea0484089809f0082366a018c003003e00bc2ec8009000e00ec0838031007e006c0909221136100fe00880a503aa02aa01dc0430bb21a1c06c809f20fa006c01cc1fd00f500be004801d0006001c021802f01aa37f401acc5300da0474700402f80860b2c2f1801f00461a1c01780bd023600d40538057188e00de08e8dea806b0044343803318c230e4614854313ed00ce0088119207e40142a18366805f37f46298afb1bbd007600880070006002401180c7045e))) (q (ReplayFast.packedGroup 4 0x1d403d81ff010201fc4fb80aa802f000c03286750556005c045804d00862d940fe820b2202007c5bd40178cea010c03f801700b230a4aef8889028a081a00bc01500fe0aac001808500ca07f408e820b00ae33046cf801f05960ee4052911c8027010c04d80119432047454d400f808604dc0088543001e311c01b80068023010c03a8059023a015a007c0430aaa00d400180650cea180c02185bb01960044183800f015601ec36681ff0101003e00780130d9a023c0794013808630a408e8d9e8023010c26585cb02110036000800b0086003403c804518d22a7c3ef85550a862fa47028def00fe05fa006ca9f00f2002c33a8603001a00040228e0532ce12dc6d1400d8cea180c0da95e3008a2fa403f99671b45002e0028e21002a01bc70686bd05561a1c0058117002a3834343800d00b6577c6cd807f011e2f7c70e856d1979002e00a8e0d001a01bc02d8a97001604dc2a18dfd1bce16ec0078337004a32f2007c68705561af4449400d802a016c0378e0d152e2d1c2d48e2123ae0062005c0010a7602b454b855500b500160068005001617640218013001e007c0088f0b002e00aa007c001002614ec056801b152e006c017800f003600a40028043005628641718ee680370034002800b0bb2010c00980673112027c00b801102da) (q (ReplayFast.packedGroup 3 0x1c33a860303fa2d3c00481ab02fa37bc0078555007a3812007c00300ca0024cb390791b46046c04f400780461f7c5f44005801600340038043010e083400880090086001400789f7000212dc0048013163600cc614400f8006019402180a901b2027c83c8e4903fa00645674005802a000c03286bd0012010c00281370aaa150c0078013013e314c0168cb703fa0b2c2f1810e8027000425b803d1b01003e00486750b4e0ee41da833f020a00f459a40078012010c04d8087041a003c2aa8007007a01b2007c04300f607fc04081fd0006019400489f70156046c06c809f20f100360058043000a0034009800f002e) (ReplayFast.packedGroup 1 0x63000200140488002800b002c002801500863174039803f1c2d00160028079000a2a7c002800b001a010c043820d18d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39643 : (runProg 6 (evenMask 217) (s39643,get4 s39643 0) p39643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6571 := (m.poolC false [30, 33] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h82 h84 h90 h94 h104 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39643 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7223,(R u1 Z4 1)⟩,⟨Z954,(R Z4779 u76 76),Z954,Z954⟩,⟨Z1799,Z5431,Z1799,Z1799⟩,⟨Z2507,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2507,Z2507⟩⟩,⟨⟨Z267,Z3808,(R Z7434 u28 28),Z267⟩,⟨(R u7 Z1148 7),(R (R Z4885 u76 76) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1962 104),(R (R Z5520 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u20 Z2676 20),Z6725,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u65 Z431 65),Z4195,Z7584,(R u65 Z431 65)⟩,⟨Z1378,Z4992,Z1378,Z1378⟩,⟨(R u74 Z2175 74),(R Z5622 u120 120),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u57 Z2947 57),Z6825,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4568,(R Z7738 u28 28),(R u7 Z714 7)⟩,⟨(R Z1653 u94 94),Z5237,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2290 u76 76),(R (R Z5724 u63 63) u127 127),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3321,Z6944,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7253 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z983 20),(R Z4819 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1832,Z5457,Z1832,Z1832⟩,⟨Z2586,(R (R (R Z5867 u63 63) u120 120) u127 127),Z2586,Z2586⟩⟩,⟨⟨(R u7 Z308 7),Z3860,Z7466,(R u7 Z308 7)⟩,⟨(R u20 Z1189 20),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5548 u120 120),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6761,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z519,Z4326,Z7614,Z519⟩,⟨Z1461,Z5016,Z1461,Z1461⟩,⟨Z2222,Z5656,Z2222,Z2222⟩,⟨(R u57 Z3032 57),(R Z6844 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z758,Z4652,(R Z7766 u28 28),Z758⟩,⟨(R u65 Z1698 65),Z5261,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2360 62),(R Z5750 u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,Z6983,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3712,Z7290,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1072 u117 117),(R (R (R Z4837 u63 63) u76 76) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1857 104),(R Z5477 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2635,Z6299,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z330 71),(R Z3983 u76 76),(R Z7503 u82 82),(R u71 Z330 71)⟩,⟨Z1235,Z4955,Z1235,Z1235⟩,⟨(R u104 Z2078 104),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u62 Z2787 62),Z6784,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z599,(R (R Z4420 u63 63) u127 127),Z7656,Z599⟩,⟨(R u62 Z1520 62),(R (R Z5041 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2245,(R Z5677 u120 120),Z2245,Z2245⟩,⟨Z3104,Z6865,Z3104,Z3104⟩⟩,⟨⟨Z787,(R (R (R Z4718 u63 63) u117 117) u127 127),Z7800,Z787⟩,⟨Z1735,(R Z5281 u117 117),Z1735,Z1735⟩,⟨(R u126 Z2394 126),(R Z5775 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3437,Z7021,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z163,Z3763,(R Z7353 u28 28),Z163⟩,⟨Z1112,(R Z4859 u76 76),Z1112,Z1112⟩,⟨(R u109 Z1908 109),(R (R Z5502 u63 63) u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2660,(R Z6557 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z366 71),(R Z4028 u76 76),(R Z7535 u82 82),(R u71 Z366 71)⟩,⟨Z1355,(R Z4975 u117 117),Z1355,Z1355⟩,⟨(R u121 Z2123 121),(R Z5604 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6804 u82 82),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z666,(R (R Z4512 u63 63) u127 127),Z7704,Z666⟩,⟨Z1606,Z5217,Z1606,Z1606⟩,⟨Z2261,(R Z5705 u120 120),Z2261,Z2261⟩,⟨(R u62 Z3182 62),(R Z6907 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4742 u76 76),Z7852,(R u1 Z827 1)⟩,⟨Z1760,(R (R Z5307 u117 117) u120 120),Z1760,Z1760⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5804 u120 120),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3517,Z7198,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R Z7228 u28 28),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1813,Z5436,Z1813,Z1813⟩,⟨(R u57 Z2518 57),(R Z5854 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z287,Z3827,(R Z7444 u28 28),Z287⟩,⟨(R u71 Z1163 71),(R Z4889 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1968,(R (R Z5531 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2680,Z6748,Z2680,Z2680⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4207,(R Z7589 u28 28),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1390,(R Z4998 u117 117),Z1390,Z1390⟩,⟨Z2189,(R Z5635 u120 120),Z2189,Z2189⟩,⟨(R u121 Z2957 121),(R Z6829 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4588 u63 63) u127 127),(R Z7744 u28 28),(R u7 Z723 7)⟩,⟨(R Z1658 u94 94),Z5242,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2294 u76 76),(R Z5735 u120 120),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3335,(R Z6955 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,Z7258,(R u65 Z33 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z4823 u76 76) u120 120),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1839 u40 40),(R (R Z5463 u63 63) u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2598,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2598,Z2598⟩⟩,⟨⟨(R u7 Z317 7),Z3864,Z7483,(R u7 Z317 7)⟩,⟨(R u20 Z1199 20),Z4925,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2019 71),(R Z5556 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6768,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R Z541 u76 76),Z4334,Z7628,(R Z541 u76 76)⟩,⟨Z1484,(R (R Z5020 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2230,Z5661,Z2230,Z2230⟩,⟨(R u121 Z3047 121),Z6848,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z769,(R (R Z4671 u63 63) u127 127),Z7772,Z769⟩,⟨(R u65 Z1704 65),Z5266,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2367 62),Z5755,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3384,Z6988,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3725,(R Z7313 u82 82),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z4842 u76 76),Z1076,Z1076⟩,⟨(R u104 Z1861 104),Z5488,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2643,Z6335,Z2643,Z2643⟩⟩,⟨⟨Z334,(R Z3996 u76 76),(R (R Z7512 u28 28) u82 82),Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4960,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5589,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u126 Z2815 126),Z6790,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z628,Z4435,Z7671,Z628⟩,⟨Z1564,(R (R Z5051 u117 117) u120 120),Z1564,Z1564⟩,⟨Z2249,(R (R Z5692 u63 63) u127 127),Z2249,Z2249⟩,⟨Z3114,Z6871,Z3114,Z3114⟩⟩,⟨⟨Z799,(R (R (R Z4727 u63 63) u120 120) u127 127),Z7812,Z799⟩,⟨Z1741,Z5292,Z1741,Z1741⟩,⟨(R (R Z2427 u45 45) u63 63),(R Z5779 u117 117),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3445,Z7176,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3778,(R Z7398 u82 82),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R (R Z4864 u76 76) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1931,(R (R (R Z5507 u63 63) u120 120) u127 127),Z1931,Z1931⟩,⟨Z2664,Z6619,Z2664,Z2664⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4042 u76 76),(R Z7539 u82 82),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1363 u28 28),Z4979,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,Z5608,Z2136,Z2136⟩,⟨(R (R Z2899 u40 40) u64 64),(R Z6808 u28 28),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R Z677 u10 10),Z4519,Z7710,(R Z677 u10 10)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5223,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2267,Z5710,Z2267,Z2267⟩,⟨(R u62 Z3193 62),Z6915,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4748 u76 76) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,(R (R (R Z5311 u63 63) u120 120) u127 127),Z1764,Z1764⟩,⟨Z2486,(R (R Z5811 u117 117) u120 120),Z2486,Z2486⟩,⟨Z3527,(R Z7203 u82 82),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7240,(R u65 Z21 65)⟩,⟨Z969,(R Z4804 u76 76),Z969,Z969⟩,⟨Z1817,Z5445,Z1817,Z1817⟩,⟨(R u121 Z2547 121),(R Z5858 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z293,Z3831,(R Z7450 u28 28),Z293⟩,⟨(R u71 Z1171 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z5538 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u20 Z2684 20),Z6752,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z496,(R Z4240 u117 117),(R Z7594 u28 28),Z496⟩,⟨(R u90 Z1421 90),Z5002,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2204,(R (R Z5642 u63 63) u127 127),Z2204,Z2204⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6833,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z739 71),Z4602,(R Z7750 u28 28),(R u71 Z739 71)⟩,⟨(R u1 Z1668 1),(R (R Z5246 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u109 Z2336 109),(R Z5740 u120 120),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3351,Z6968,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,Z7265,(R u1 Z38 1)⟩,⟨Z1041,(R Z4828 u76 76),Z1041,Z1041⟩,⟨Z1847,Z5468,Z1847,Z1847⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z5989 u28 28),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3874,(R Z7489 u82 82),(R u71 Z321 71)⟩,⟨Z1210,Z4931,Z1210,Z1210⟩,⟨(R u104 Z2057 104),(R Z5568 u117 117),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2744,Z6773,Z2744,Z2744⟩⟩,⟨⟨Z551,Z4362,(R Z7633 u28 28),Z551⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5026 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2237,Z5666,Z2237,Z2237⟩,⟨(R u121 Z3060 121),Z6854,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z775,(R (R Z4690 u63 63) u127 127),Z7779,Z775⟩,⟨Z1720,Z5271,Z1720,Z1720⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z5760 u63 63) u127 127),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3390,(R Z6997 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3742,Z7335,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R (R (R Z4848 u63 63) u76 76) u127 127),Z1088,Z1088⟩,⟨Z1868,Z5492,Z1868,Z1868⟩,⟨Z2648,Z6497,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z339 7),(R Z4008 u76 76),(R Z7518 u82 82),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),Z4966,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2093 57),(R Z5594 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2825,(R Z6795 u82 82),Z2825,Z2825⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4467 u63 63) u127 127),(R Z7690 u28 28),(R u109 Z635 109)⟩,⟨Z1590,(R (R Z5056 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2253,Z5696,Z2253,Z2253⟩,⟨(R Z3118 u122 122),Z6880,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4732 u63 63) u127 127),Z7821,(R Z806 u76 76)⟩,⟨Z1749,Z5296,Z1749,Z1749⟩,⟨Z2432,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2432,Z2432⟩,⟨Z3469,Z7181,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,(R Z7407 u82 82),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4869 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1951 104),Z5511,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2668,Z6716,Z2668,Z2668⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4054,(R Z7550 u82 82),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1369,Z4984,Z1369,Z1369⟩,⟨(R Z2159 u10 10),(R Z5613 u117 117),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u57 Z2938 57),Z6812,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4549 u63 63) u127 127),Z7727,(R u74 Z689 74)⟩,⟨Z1637,Z5229,Z1637,Z1637⟩,⟨Z2271,(R Z5714 u120 120),Z2271,Z2271⟩,⟨(R u126 Z3207 126),Z6920,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u20 Z877 20),(R Z4770 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1773,Z5421,Z1773,Z1773⟩,⟨Z2490,(R (R Z5816 u63 63) u127 127),Z2490,Z2490⟩,⟨Z3572,(R Z7208 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z7246,(R u65 Z25 65)⟩,⟨(R u20 Z976 20),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1822,Z5452,Z1822,Z1822⟩,⟨Z2579,(R (R Z5862 u63 63) u127 127),Z2579,Z2579⟩⟩,⟨⟨Z297,Z3839,Z7459,Z297⟩,⟨Z1177,(R (R (R Z4898 u76 76) u117 117) u120 120),Z1177,Z1177⟩,⟨(R u7 Z1996 7),Z5544,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2695,Z6756,Z2695,Z2695⟩⟩,⟨⟨Z503,(R (R Z4251 u63 63) u127 127),Z7603,Z503⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5009 u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2217,(R Z5650 u120 120),Z2217,Z2217⟩,⟨Z3018,Z6838,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z746 71),(R Z4611 u120 120),(R Z7757 u28 28),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5254 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5744 u120 120),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3359,Z6978,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,Z7275,(R u1 Z45 1)⟩,⟨Z1051,(R Z4833 u76 76),Z1051,Z1051⟩,⟨Z1852,(R (R Z5472 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2620,Z6067,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z326 71),Z3878,(R Z7494 u82 82),(R u71 Z326 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4935,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u104 Z2069 104),(R Z5574 u120 120),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u62 Z2780 62),(R Z6779 u82 82),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4387,(R Z7645 u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u62 Z1509 62),Z5037,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2241,(R (R Z5671 u63 63) u127 127),Z2241,Z2241⟩,⟨(R (R Z3093 u28 28) u64 64),Z6860,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z780,Z4702,Z7792,Z780⟩,⟨Z1729,Z5275,Z1729,Z1729⟩,⟨(R u126 Z2388 126),(R Z5771 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z7010,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z7342,Z141⟩,⟨Z1101,(R Z4853 u76 76),Z1101,Z1101⟩,⟨Z1894,(R Z5496 u120 120),Z1894,Z1894⟩,⟨Z2655,Z6527,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),(R Z4022 u76 76),(R (R Z7524 u28 28) u82 82),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z4970,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5599,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z2851 u63 63),(R Z6799 u82 82),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z652,Z4475,Z7697,Z652⟩,⟨(R Z1602 u127 127),Z5212,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2257,(R (R Z5701 u63 63) u127 127),Z2257,Z2257⟩,⟨(R Z3123 u122 122),(R Z6903 u82 82),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z811,(R Z4738 u76 76),Z7831,Z811⟩,⟨Z1755,Z5301,Z1755,Z1755⟩,⟨Z2454,Z5796,Z2454,Z2454⟩,⟨Z3495,Z7189,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,Z7419,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4874 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1956,Z5516,Z1956,Z1956⟩,⟨Z2672,Z6720,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z424 65),Z4086,Z7569,(R u65 Z424 65)⟩,⟨Z1374,(R Z4988 u120 120),Z1374,Z1374⟩,⟨Z2164,Z5618,Z2164,Z2164⟩,⟨(R u57 Z2942 57),Z6817,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z705,Z4554,(R Z7733 u28 28),Z705⟩,⟨Z1649,Z5233,Z1649,Z1649⟩,⟨Z2279,Z5719,Z2279,Z2279⟩,⟨(R u126 Z3306 126),Z6926,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u20 Z919 20),(R Z4774 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1791,Z5426,Z1791,Z1791⟩,⟨(R u104 Z2497 104),(R Z5843 u117 117),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3589,Z7216,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,Z7224,(R u1 Z7 1)⟩,⟨Z956,(R (R Z4780 u76 76) u117 117),Z956,Z956⟩,⟨Z1803,Z5432,Z1803,Z1803⟩,⟨(R u57 Z2509 57),(R Z5850 u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z268,Z3823,Z7435,Z268⟩,⟨(R u7 Z1149 7),(R (R Z4886 u76 76) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1963 104),Z5523,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2677,Z6727,Z2677,Z2677⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4196,Z7586,(R u90 (R u74 Z472 74) 90)⟩,⟨Z1387,Z4993,Z1387,Z1387⟩,⟨(R u74 Z2177 74),Z5623,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z2948 57),Z6826,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4582,(R Z7739 u28 28),(R u7 Z716 7)⟩,⟨(R Z1654 u94 94),Z5238,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2291 u76 76),Z5732,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3326,(R Z6948 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3653,(R Z7254 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z986 20),(R Z4820 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1833,Z5458,Z1833,Z1833⟩,⟨Z2587,(R (R Z5868 u63 63) u127 127),Z2587,Z2587⟩⟩,⟨⟨(R u7 Z310 7),Z3861,Z7470,(R u7 Z310 7)⟩,⟨(R u20 Z1193 20),Z4922,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5549,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6762,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z535,Z4328,Z7615,Z535⟩,⟨Z1469,(R Z5017 u117 117),Z1469,Z1469⟩,⟨Z2223,Z5658,Z2223,Z2223⟩,⟨(R u57 Z3033 57),(R Z6845 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z759,Z4654,(R Z7767 u28 28),Z759⟩,⟨(R u65 Z1700 65),Z5262,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2362 62),(R (R (R Z5751 u63 63) u120 120) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3378,Z6984,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R Z7308 u82 82),(R u65 Z68 65)⟩,⟨(R Z1073 u117 117),(R Z4838 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1858,(R Z5478 u120 120),Z1858,Z1858⟩,⟨Z2637,Z6305,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z331 71),(R Z3984 u76 76),(R Z7508 u82 82),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z4956,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u104 Z2079 104) u120 120),(R (R (R Z5585 u63 63) u120 120) u127 127),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u62 Z2789 62),Z6785,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z620,Z4423,Z7659,Z620⟩,⟨(R Z1521 u26 26),(R (R Z5046 u63 63) u127 127),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2246,Z5678,Z2246,Z2246⟩,⟨Z3105,Z6866,Z3105,Z3105⟩⟩,⟨⟨Z788,(R (R (R Z4719 u63 63) u117 117) u127 127),Z7801,Z788⟩,⟨Z1736,(R Z5282 u120 120),Z1736,Z1736⟩,⟨Z2401,(R Z5776 u120 120),Z2401,Z2401⟩,⟨Z3439,Z7023,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3764,(R Z7356 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1118,(R Z4861 u76 76),Z1118,Z1118⟩,⟨(R Z1920 u117 117),(R (R Z5503 u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2661,Z6571,Z2661,Z2661⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4030 u76 76),(R Z7536 u82 82),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1358,(R Z4976 u120 120),Z1358,Z1358⟩,⟨(R u121 Z2125 121),(R Z5605 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6805 u82 82),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z667,Z4514,Z7705,Z667⟩,⟨Z1614,(R Z5219 u120 120),Z1614,Z1614⟩,⟨Z2262,(R (R (R Z5706 u63 63) u120 120) u127 127),Z2262,Z2262⟩,⟨(R u62 Z3189 62),Z6910,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4744 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z5308 u117 117),Z1761,Z1761⟩,⟨Z2481,Z5805,Z2481,Z2481⟩,⟨Z3519,Z7199,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,Z7234,(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z4800 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1814,Z5437,Z1814,Z1814⟩,⟨(R u121 Z2535 121),Z5855,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z288,Z3828,(R Z7445 u28 28),Z288⟩,⟨(R u71 Z1165 71),(R (R Z4890 u76 76) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,Z5532,Z1969,Z1969⟩,⟨(R u20 Z2681 20),Z6749,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4208,(R Z7590 u28 28),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1391,(R Z4999 u120 120),Z1391,Z1391⟩,⟨Z2194,(R (R Z5637 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z6830,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4594,(R Z7745 u28 28),(R u7 Z725 7)⟩,⟨Z1659,(R Z5243 u117 117),Z1659,Z1659⟩,⟨(R u109 Z2325 109),(R (R Z5737 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R Z6957 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,Z7261,(R u65 Z34 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z4825 u63 63) u76 76) u127 127),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1843 u40 40),Z5464,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2607 u122 122),(R (R (R Z5872 u63 63) u120 120) u127 127),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3866,Z7484,(R u71 Z318 71)⟩,⟨(R u20 Z1200 20),Z4927,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2021 71),(R (R Z5558 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2735,(R Z6769 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R Z543 u76 76),Z4342,Z7630,(R Z543 u76 76)⟩,⟨Z1485,Z5022,Z1485,Z1485⟩,⟨Z2232,(R (R Z5662 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u121 Z3048 121),Z6849,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z770,(R Z4682 u120 120),Z7773,Z770⟩,⟨Z1706,(R (R Z5267 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u62 Z2368 62),(R Z5757 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3385,Z6990,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3727,(R Z7316 u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z4843 u76 76),Z1077,Z1077⟩,⟨(R u104 Z1862 104),Z5489,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2644,Z6343,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z335 7),(R Z3999 u76 76),(R Z7513 u82 82),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4963 u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2083,Z5591,Z2083,Z2083⟩,⟨(R u126 Z2816 126),Z6791,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u109 Z629 109),Z4452,Z7683,(R u109 Z629 109)⟩,⟨Z1580,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1580,Z1580⟩,⟨Z2250,Z5693,Z2250,Z2250⟩,⟨Z3115,Z6872,Z3115,Z3115⟩⟩,⟨⟨Z800,(R (R Z4729 u63 63) u127 127),Z7813,Z800⟩,⟨Z1743,Z5293,Z1743,Z1743⟩,⟨(R u109 Z2428 109),(R Z5780 u120 120),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3454,Z7177,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3780,(R Z7400 u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4865 u76 76) u120 120),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1942,(R (R Z5508 u63 63) u127 127),Z1942,Z1942⟩,⟨Z2665,Z6695,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4045 u63 63) u76 76) u127 127),(R Z7544 u82 82),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z4980,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2138,Z5610,Z2138,Z2138⟩,⟨(R Z2900 u64 64),Z6809,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z678 u10 10),Z4528,Z7714,(R Z678 u10 10)⟩,⟨(R Z1630 u64 64),Z5224,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2268,Z5711,Z2268,Z2268⟩,⟨(R (R u62 Z3194 62) u64 64),Z6916,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4749 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R (R Z5312 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2487,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2487,Z2487⟩,⟨Z3528,(R Z7204 u82 82),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7241,(R u65 Z22 65)⟩,⟨(R u20 Z971 20),(R Z4806 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1818,Z5447,Z1818,Z1818⟩,⟨(R u121 Z2548 121),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z294,Z3832,(R Z7451 u28 28),Z294⟩,⟨(R u71 Z1172 71),(R (R Z4894 u76 76) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R Z5539 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u20 Z2685 20),Z6753,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z497,(R Z4242 u120 120),(R Z7595 u28 28),Z497⟩,⟨(R u90 Z1424 90),Z5005,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2207,(R Z5644 u120 120),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6835,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4606 u117 117),(R Z7751 u28 28),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5249,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2339 109),Z5741,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3352,Z6973,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,Z7268,(R u1 Z39 1)⟩,⟨Z1044,(R Z4829 u76 76),Z1044,Z1044⟩,⟨(R u104 Z1849 104),(R Z5469 u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2612 u82 82) u122 122),Z6021,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R Z7490 u82 82),(R u71 Z322 71)⟩,⟨Z1222,Z4932,Z1222,Z1222⟩,⟨(R u104 Z2058 104),(R Z5569 u120 120),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2772,Z6775,Z2772,Z2772⟩⟩,⟨⟨Z553,(R (R Z4366 u63 63) u127 127),Z7634,Z553⟩,⟨(R (R Z1497 u94 94) u125 125),Z5027,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2238,Z5667,Z2238,Z2238⟩,⟨(R Z3069 u127 127),Z6855,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z776,(R (R Z4691 u63 63) u127 127),Z7780,Z776⟩,⟨Z1723,Z5272,Z1723,Z1723⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5768,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3403,(R Z6999 u28 28),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,Z7336,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1090,(R Z4849 u76 76),Z1090,Z1090⟩,⟨Z1871,(R (R Z5493 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2649,Z6499,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z340 7),(R Z4010 u76 76),(R Z7520 u82 82),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z4967,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2099 57),(R Z5595 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2826,(R (R Z6796 u28 28) u82 82),Z2826,Z2826⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4468 u63 63) u127 127),(R Z7693 u28 28),(R u109 Z641 109)⟩,⟨Z1591,Z5208,Z1591,Z1591⟩,⟨Z2254,(R (R Z5697 u63 63) u127 127),Z2254,Z2254⟩,⟨(R Z3119 u122 122),Z6881,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z807 u76 76),(R Z4734 u76 76),Z7827,(R Z807 u76 76)⟩,⟨Z1750,(R (R Z5297 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u109 Z2438 109),(R Z5786 u120 120),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3470,Z7184,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,(R Z7409 u82 82),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4870 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1952 104),Z5512,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2669,(R Z6717 u82 82),Z2669,Z2669⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4056,(R Z7562 u82 82),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1370,Z4985,Z1370,Z1370⟩,⟨(R Z2160 u10 10),(R Z5614 u120 120),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u57 Z2939 57),Z6814,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z691 74),(R (R Z4550 u63 63) u127 127),Z7728,(R u74 Z691 74)⟩,⟨Z1638,Z5230,Z1638,Z1638⟩,⟨Z2273,Z5715,Z2273,Z2273⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z6921,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u20 Z880 20),(R Z4771 u76 76),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1787,Z5422,Z1787,Z1787⟩,⟨(R u104 Z2491 104),(R Z5839 u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3574,(R Z7211 u82 82),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7248 u28 28),(R u65 Z26 65)⟩,⟨(R u20 Z977 20),(R Z4813 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1826,(R (R Z5453 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2581,(R (R Z5863 u117 117) u120 120),Z2581,Z2581⟩⟩,⟨⟨Z298,Z3854,Z7461,Z298⟩,⟨Z1182,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z5545,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2700,Z6757,Z2700,Z2700⟩⟩,⟨⟨Z509,(R (R Z4252 u63 63) u127 127),Z7605,Z509⟩,⟨Z1447,(R (R Z5011 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2219,(R (R (R Z5651 u63 63) u120 120) u127 127),Z2219,Z2219⟩,⟨(R u57 Z3020 57),(R Z6839 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4614,(R Z7763 u28 28),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5255 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5746 u63 63) u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3372,Z6979,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,Z7276,(R u65 Z62 65)⟩,⟨Z1054,(R (R Z4834 u76 76) u117 117),Z1054,Z1054⟩,⟨Z1854,Z5474,Z1854,Z1854⟩,⟨Z2623,Z6095,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z327 71),Z3879,(R Z7497 u82 82),(R u71 Z327 71)⟩,⟨(R Z1232 u120 120),(R (R Z4936 u63 63) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u104 Z2071 104),(R (R Z5576 u63 63) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u62 Z2781 62),Z6780,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4414,(R Z7648 u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u62 Z1510 62),(R Z5038 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2242,Z5673,Z2242,Z2242⟩,⟨(R (R Z3094 u28 28) u64 64),Z6861,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z782,(R (R Z4706 u63 63) u127 127),Z7793,Z782⟩,⟨Z1731,(R (R Z5276 u63 63) u127 127),Z1731,Z1731⟩,⟨(R u126 Z2390 126),Z5772,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,Z7012,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3759,(R Z7343 u28 28),(R u20 Z157 20)⟩,⟨Z1102,(R (R Z4856 u76 76) u120 120),Z1102,Z1102⟩,⟨(R Z1897 u45 45),Z5497,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2656,(R Z6533 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),(R Z4024 u76 76),(R (R Z7527 u28 28) u82 82),(R u71 Z363 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z4972,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 Z2117 121),Z5601,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6800 u82 82),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z654,Z4478,Z7698,Z654⟩,⟨(R Z1603 u127 127),Z5213,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2258,(R (R Z5702 u117 117) u120 120),Z2258,Z2258⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6904,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4739 u76 76),Z7832,(R u1 Z817 1)⟩,⟨Z1757,(R (R Z5302 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2461,(R Z5799 u120 120),Z2461,Z2461⟩,⟨Z3505,Z7191,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,Z7420,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,(R Z5517 u117 117),Z1957,Z1957⟩,⟨(R u20 Z2673 20),(R Z6721 u28 28),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4117 u63 63) u127 127),Z7577,(R u65 Z427 65)⟩,⟨Z1375,Z4989,Z1375,Z1375⟩,⟨(R u74 Z2166 74),Z5619,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u57 Z2943 57),Z6818,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4555,(R Z7734 u28 28),(R u7 Z707 7)⟩,⟨Z1650,(R (R Z5234 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2280,Z5720,Z2280,Z2280⟩,⟨(R (R Z3315 u120 120) u127 127),Z6928,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u20 Z922 20),(R Z4775 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1793,(R Z5427 u117 117),Z1793,Z1793⟩,⟨(R u104 Z2498 104),(R Z5844 u120 120),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3591,(R Z7217 u28 28),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3615,Z7225,(R u1 Z14 1)⟩,⟨Z958,(R (R Z4781 u76 76) u120 120),Z958,Z958⟩,⟨Z1805,Z5433,Z1805,Z1805⟩,⟨(R u57 Z2512 57),(R (R (R Z5851 u63 63) u120 120) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z269,Z3825,Z7440,Z269⟩,⟨(R u71 Z1158 71),(R Z4887 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1965 104),Z5525,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2678,Z6728,Z2678,Z2678⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4204,Z7587,(R u90 (R u74 Z476 74) 90)⟩,⟨Z1388,Z4995,Z1388,Z1388⟩,⟨(R u74 Z2180 74),(R (R Z5624 u63 63) u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u121 Z2955 121),Z6827,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4586 u63 63) u127 127),(R Z7740 u28 28),(R u7 Z719 7)⟩,⟨(R Z1655 u94 94),Z5240,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2292 u76 76),Z5733,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3327,(R Z6950 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7255 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z989 20),(R Z4821 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨Z2589,(R (R Z5869 u117 117) u120 120),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z314 7),Z3862,Z7471,(R u7 Z314 7)⟩,⟨(R u20 Z1195 20),Z4923,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u71 Z2016 71),(R (R Z5550 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2716 u84 84),(R Z6765 u82 82),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z538,Z4330,Z7616,Z538⟩,⟨Z1470,(R Z5018 u120 120),Z1470,Z1470⟩,⟨Z2224,(R Z5659 u117 117),Z2224,Z2224⟩,⟨(R u57 Z3034 57),(R Z6846 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z764,(R Z4662 u120 120),(R Z7768 u28 28),Z764⟩,⟨(R u65 Z1701 65),(R Z5264 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2364 62),(R (R Z5752 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3380,Z6985,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3715,(R Z7309 u82 82),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1074 u117 117),(R Z4839 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1859,Z5479,Z1859,Z1859⟩,⟨Z2640,Z6307,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z332 71),(R Z3990 u76 76),(R Z7510 u82 82),(R u71 Z332 71)⟩,⟨(R u57 Z1250 57),Z4957,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u104 Z2080 104) u120 120),(R (R Z5586 u63 63) u127 127),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u62 Z2790 62),Z6786,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z621 u45 45),Z4432,Z7663,(R Z621 u45 45)⟩,⟨Z1553,(R Z5048 u120 120),Z1553,Z1553⟩,⟨Z2247,(R (R Z5679 u63 63) u127 127),Z2247,Z2247⟩,⟨Z3106,Z6867,Z3106,Z3106⟩⟩,⟨⟨Z794,(R Z4722 u120 120),Z7804,Z794⟩,⟨Z1739,Z5283,Z1739,Z1739⟩,⟨Z2408,Z5777,Z2408,Z2408⟩,⟨Z3441,Z7032,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3775,(R Z7360 u28 28),(R Z189 u76 76)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z4862 u76 76),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1924,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1924,Z1924⟩,⟨Z2662,Z6595,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4037 u76 76) u120 120),(R Z7537 u82 82),(R u71 Z368 71)⟩,⟨Z1361,Z4977,Z1361,Z1361⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5606,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6806,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z675 u10 10),Z4516,Z7708,(R Z675 u10 10)⟩,⟨Z1620,(R (R Z5221 u63 63) u127 127),Z1620,Z1620⟩,⟨Z2264,(R (R Z5707 u63 63) u127 127),Z2264,Z2264⟩,⟨(R u62 Z3191 62),Z6911,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4745 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1762,Z1762⟩,⟨(R u104 Z2482 104),(R (R Z5806 u63 63) u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3521,Z7200,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7238 u28 28),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R Z4802 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1815,(R Z5440 u120 120),Z1815,Z1815⟩,⟨(R u121 Z2541 121),(R (R Z5856 u63 63) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z291,Z3829,(R Z7446 u28 28),Z291⟩,⟨(R u71 Z1167 71),(R (R Z4891 u76 76) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,Z5535,Z1975,Z1975⟩,⟨(R u20 Z2682 20),(R Z6750 u82 82),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4214,(R Z7591 u28 28),(R (R u74 Z488 74) u76 76)⟩,⟨Z1392,Z5000,Z1392,Z1392⟩,⟨Z2196,Z5638,Z2196,Z2196⟩,⟨(R u121 Z2962 121),Z6831,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4598,(R Z7747 u28 28),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5244 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2332 109),Z5738,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3339,(R Z6961 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z7262,Z35⟩,⟨Z1023,(R Z4826 u76 76),Z1023,Z1023⟩,⟨(R Z1844 u40 40),Z5466,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2608 u82 82) u122 122),Z5971,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3868,Z7486,(R u71 Z319 71)⟩,⟨(R u20 Z1201 20),Z4928,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u71 Z2022 71),Z5566,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2740,Z6771,Z2740,Z2740⟩⟩,⟨⟨(R Z544 u76 76),Z4344,Z7631,(R Z544 u76 76)⟩,⟨Z1487,Z5023,Z1487,Z1487⟩,⟨Z2233,Z5663,Z2233,Z2233⟩,⟨(R u121 Z3058 121),Z6852,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z771,Z4686,Z7774,Z771⟩,⟨Z1712,Z5268,Z1712,Z1712⟩,⟨(R Z2370 u45 45),(R Z5758 u120 120),(R Z2370 u45 45),(R Z2370 u45 45)⟩,⟨Z3386,(R Z6992 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3729,(R Z7322 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z4846 u76 76) u120 120),Z1079,Z1079⟩,⟨(R u104 Z1863 104),(R Z5490 u117 117),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2645,(R Z6359 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z336 7),(R Z4002 u76 76),(R Z7515 u82 82),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4964,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2086 57),Z5592,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2818 126),(R Z6793 u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z631,(R (R Z4465 u63 63) u127 127),(R Z7688 u28 28),Z631⟩,⟨Z1581,(R Z5054 u120 120),Z1581,Z1581⟩,⟨Z2251,(R Z5694 u117 117),Z2251,Z2251⟩,⟨Z3116,Z6878,Z3116,Z3116⟩⟩,⟨⟨Z804,(R (R Z4730 u63 63) u127 127),Z7815,Z804⟩,⟨Z1744,(R Z5294 u117 117),Z1744,Z1744⟩,⟨(R u109 Z2429 109),(R (R Z5782 u63 63) u127 127),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3456,(R Z7178 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3782,(R (R Z7401 u28 28) u82 82),Z194⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z4866 u76 76),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R Z1948 u40 40),Z5509,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2666,Z6714,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7548 u82 82),(R u1 Z405 1)⟩,⟨(R Z1365 u28 28),Z4981,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2141,Z5611,Z2141,Z2141⟩,⟨(R (R Z2903 u40 40) u64 64),Z6810,(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R u74 Z679 74),Z4530,Z7715,(R u74 Z679 74)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5225,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2269,Z5712,Z2269,Z2269⟩,⟨(R u126 Z3201 126),(R Z6918 u82 82),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z859 u82 82),(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1767,Z5418,Z1767,Z1767⟩,⟨(R u104 Z2488 104),(R Z5814 u120 120),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3531,(R (R Z7205 u28 28) u82 82),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7244,(R u65 Z23 65)⟩,⟨(R u20 Z973 20),(R Z4807 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1820,Z5448,Z1820,Z1820⟩,⟨(R Z2556 u117 117),(R Z5860 u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z295,Z3833,(R Z7452 u28 28),Z295⟩,⟨(R u71 Z1174 71),(R (R Z4895 u76 76) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R (R Z5541 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u20 Z2686 20),(R Z6754 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z499,Z4246,(R Z7596 u28 28),Z499⟩,⟨Z1427,Z5006,Z1427,Z1427⟩,⟨Z2212,(R (R Z5646 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6836,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4607 u117 117),(R Z7752 u28 28),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),Z5251,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z5742 u63 63) u127 127),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3353,Z6975,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,Z7269,(R u1 Z41 1)⟩,⟨Z1049,(R Z4831 u76 76),Z1049,Z1049⟩,⟨(R u104 Z1850 104),(R Z5470 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2613,Z6023,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),Z3876,(R (R Z7491 u28 28) u82 82),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R Z4933 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 Z2061 104),Z5570,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u62 Z2774 62),Z6777,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z555,(R (R Z4367 u63 63) u127 127),Z7639,Z555⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5028 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2239,(R Z5668 u117 117),Z2239,Z2239⟩,⟨Z3071,Z6856,Z3071,Z3071⟩⟩,⟨⟨Z777,(R (R Z4692 u63 63) u127 127),Z7783,Z777⟩,⟨Z1724,(R Z5273 u117 117),Z1724,Z1724⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5769,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3422,Z7008,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,Z7337,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1098,(R Z4850 u76 76),Z1098,Z1098⟩,⟨Z1874,Z5494,Z1874,Z1874⟩,⟨Z2651,Z6517,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),(R Z4012 u76 76),(R Z7521 u82 82),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z4968,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2105 u45 45),(R (R Z5597 u63 63) u127 127),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨Z2828,(R Z6797 u82 82),Z2828,Z2828⟩⟩,⟨⟨(R u109 Z644 109),Z4470,(R Z7694 u28 28),(R u109 Z644 109)⟩,⟨Z1600,Z5209,Z1600,Z1600⟩,⟨Z2255,(R Z5699 u120 120),Z2255,Z2255⟩,⟨(R Z3120 u122 122),Z6883,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4736 u76 76),Z7828,(R Z809 u76 76)⟩,⟨Z1752,(R Z5299 u117 117),Z1752,Z1752⟩,⟨(R u109 Z2440 109),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3471,Z7186,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,Z7412,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4872 u76 76) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1953 104),Z5514,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u20 Z2670 20),Z6718,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4062,(R Z7566 u82 82),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1372,Z4986,Z1372,Z1372⟩,⟨(R Z2161 u10 10),Z5615,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u57 Z2940 57),Z6815,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z4551 u63 63) u127 127),Z7729,(R u74 Z696 74)⟩,⟨Z1639,(R Z5231 u117 117),Z1639,Z1639⟩,⟨Z2274,(R (R Z5716 u63 63) u127 127),Z2274,Z2274⟩,⟨(R u126 Z3302 126),Z6924,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z889 u26 26),(R Z4772 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1788,Z5424,Z1788,Z1788⟩,⟨Z2493,(R Z5840 u120 120),Z2493,Z2493⟩,⟨Z3575,(R Z7212 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7249 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),(R Z4815 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1827,Z5454,Z1827,Z1827⟩,⟨Z2582,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2582,Z2582⟩⟩,⟨⟨(R u7 Z302 7),Z3858,Z7464,(R u7 Z302 7)⟩,⟨(R u20 Z1183 20),(R (R Z4901 u76 76) u120 120),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5546,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2706,Z6758,Z2706,Z2706⟩⟩,⟨⟨Z515,Z4316,Z7608,Z515⟩,⟨Z1449,Z5014,Z1449,Z1449⟩,⟨Z2220,(R (R Z5652 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u57 Z3021 57),(R Z6840 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4618 u63 63) u127 127),(R Z7764 u28 28),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5256,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z5747 u117 117) u120 120),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3373,Z6980,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3708,Z7277,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1060,(R (R Z4835 u76 76) u120 120),Z1060,Z1060⟩,⟨(R u104 Z1855 104),Z5475,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2632,Z6191,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),Z3881,(R Z7499 u82 82),(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4952,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u104 Z2074 104),(R (R Z5580 u63 63) u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u62 Z2783 62),Z6782,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4418 u63 63) u127 127),(R Z7650 u28 28),(R Z571 u28 28)⟩,⟨(R u62 Z1515 62),(R Z5039 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2243,Z5674,Z2243,Z2243⟩,⟨(R (R Z3097 u28 28) u64 64),Z6862,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z783,(R (R Z4707 u63 63) u127 127),Z7796,Z783⟩,⟨Z1732,Z5278,Z1732,Z1732⟩,⟨(R u126 Z2391 126),(R (R Z5773 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z7018,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3760,Z7346,(R u20 Z160 20)⟩,⟨Z1105,(R Z4857 u76 76),Z1105,Z1105⟩,⟨(R u109 Z1899 109),(R (R Z5498 u63 63) u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2657,(R Z6539 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4025 u76 76),(R (R Z7529 u28 28) u82 82),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z4973,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z5602,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6802 u82 82),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z655,Z4490,Z7701,Z655⟩,⟨(R Z1604 u127 127),Z5215,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2259,(R Z5703 u117 117),Z2259,Z2259⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6905,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4740 u76 76),Z7838,(R u1 Z823 1)⟩,⟨Z1758,(R Z5304 u120 120),Z1758,Z1758⟩,⟨(R (R Z2475 u40 40) u64 64),Z5800,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3512,(R Z7192 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,Z7421,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4883 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1960,(R Z5518 u120 120),Z1960,Z1960⟩,⟨Z2674,Z6723,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4118 u63 63) u127 127),(R Z7578 u28 28),(R u65 Z428 65)⟩,⟨Z1376,(R (R Z4990 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u74 Z2171 74),Z5620,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u57 Z2945 57),(R Z6819 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4564,(R Z7735 u28 28),(R u7 Z710 7)⟩,⟨Z1651,Z5235,Z1651,Z1651⟩,⟨Z2282,(R Z5722 u120 120),Z2282,Z2282⟩,⟨Z3317,Z6940,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z926 20),(R Z4777 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1794,(R Z5428 u120 120),Z1794,Z1794⟩,⟨(R u104 Z2500 104),(R (R Z5846 u63 63) u127 127),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3594,Z7219,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3616,Z7227,(R u1 Z15 1)⟩,⟨Z961,(R Z4782 u76 76),Z961,Z961⟩,⟨Z1808,Z5434,Z1808,Z1808⟩,⟨(R u57 Z2516 57),(R (R Z5852 u63 63) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z270,Z3826,Z7442,Z270⟩,⟨(R u71 Z1161 71),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z1966 104),Z5526,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u20 Z2679 20),Z6729,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4206,(R Z7588 u28 28),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1389,Z4996,Z1389,Z1389⟩,⟨(R Z2183 u122 122),Z5632,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2956 121),Z6828,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4587 u63 63) u127 127),(R Z7741 u28 28),(R u7 Z720 7)⟩,⟨(R Z1656 u94 94),Z5241,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2293 u76 76),(R Z5734 u117 117),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3333,(R Z6953 u82 82),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7256 u28 28),(R u65 Z32 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4822 u76 76) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1838,Z5462,Z1838,Z1838⟩,⟨Z2592,(R (R (R (R Z5870 u63 63) u117 117) u120 120) u127 127),Z2592,Z2592⟩⟩,⟨⟨(R u7 Z315 7),Z3863,Z7472,(R u7 Z315 7)⟩,⟨Z1197,Z4924,Z1197,Z1197⟩,⟨(R u71 Z2018 71),Z5552,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6766,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z540 u76 76),Z4332,Z7627,(R Z540 u76 76)⟩,⟨Z1472,Z5019,Z1472,Z1472⟩,⟨Z2226,(R Z5660 u120 120),Z2226,Z2226⟩,⟨(R u121 Z3046 121),(R Z6847 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z765,(R (R Z4670 u63 63) u127 127),Z7769,Z765⟩,⟨(R u65 Z1703 65),(R Z5265 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),Z5754,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,Z6986,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z7312 u82 82),Z88⟩,⟨(R Z1075 u117 117),(R Z4840 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1860,(R (R Z5480 u63 63) u127 127),Z1860,Z1860⟩,⟨Z2642,Z6313,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z333 71),(R Z3992 u76 76),(R Z7511 u82 82),(R u71 Z333 71)⟩,⟨(R u57 Z1251 57),Z4959,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u104 Z2081 104) u120 120),Z5588,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u62 Z2792 62),Z6789,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z625 u45 45),Z4434,Z7665,(R Z625 u45 45)⟩,⟨Z1554,(R (R Z5050 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2248,Z5691,Z2248,Z2248⟩,⟨Z3107,Z6870,Z3107,Z3107⟩⟩,⟨⟨Z798,(R (R (R Z4726 u63 63) u120 120) u127 127),Z7806,Z798⟩,⟨Z1740,(R (R Z5284 u63 63) u127 127),Z1740,Z1740⟩,⟨(R Z2423 u45 45),(R (R Z5778 u63 63) u127 127),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3443,Z7035,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3776,Z7393,(R Z190 u84 84)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z4863 u76 76),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1929,(R Z5506 u120 120),Z1929,Z1929⟩,⟨Z2663,Z6617,Z2663,Z2663⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4038 u76 76) u120 120),(R Z7538 u82 82),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1362 u28 28),(R (R Z4978 u63 63) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5607 u63 63) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2891,Z6807,Z2891,Z2891⟩⟩,⟨⟨Z676,Z4518,Z7709,Z676⟩,⟨(R (R Z1628 u28 28) u64 64),Z5222,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2265,Z5708,Z2265,Z2265⟩,⟨(R u62 Z3192 62),Z6913,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4746 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,(R Z5310 u120 120),Z1763,Z1763⟩,⟨(R u104 Z2485 104),(R (R Z5810 u63 63) u127 127),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3524,(R Z7202 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7239,(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R Z4803 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1816,(R (R Z5442 u63 63) u127 127),Z1816,Z1816⟩,⟨(R u121 Z2542 121),(R (R Z5857 u117 117) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z292,Z3830,(R Z7449 u28 28),Z292⟩,⟨(R u71 Z1169 71),(R Z4892 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,Z5537,Z1977,Z1977⟩,⟨Z2683,Z6751,Z2683,Z2683⟩⟩,⟨⟨Z493,Z4218,(R Z7593 u28 28),Z493⟩,⟨Z1393,(R (R Z5001 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2198,(R Z5640 u120 120),Z2198,Z2198⟩,⟨(R u121 Z2963 121),Z6832,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4599,(R Z7748 u28 28),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5245,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2334 109),(R Z5739 u117 117),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3341,Z6965,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,Z7263,(R u1 Z36 1)⟩,⟨Z1032,(R Z4827 u76 76),Z1032,Z1032⟩,⟨(R u104 Z1845 104),Z5467,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2610 u82 82) u122 122),Z5983,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3873,Z7488,(R u71 Z320 71)⟩,⟨Z1202,Z4930,Z1202,Z1202⟩,⟨(R u71 Z2023 71),Z5567,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2741,Z6772,Z2741,Z2741⟩⟩,⟨⟨Z545,Z4350,Z7632,Z545⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5025 u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2236,Z5665,Z2236,Z2236⟩,⟨(R u121 Z3059 121),Z6853,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z774,(R (R Z4689 u63 63) u127 127),Z7778,Z774⟩,⟨Z1718,Z5270,Z1718,Z1718⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5759,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3388,(R Z6994 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3732,Z7324,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z4847 u76 76),Z1082,Z1082⟩,⟨Z1864,(R Z5491 u120 120),Z1864,Z1864⟩,⟨Z2647,(R Z6495 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z337 7),(R Z4004 u76 76),(R Z7516 u82 82),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4965 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2091 57),Z5593,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6794 u82 82),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4466 u63 63) u127 127),(R Z7689 u28 28),(R u109 Z632 109)⟩,⟨Z1582,(R (R (R Z5055 u63 63) u120 120) u127 127),Z1582,Z1582⟩,⟨Z2252,(R Z5695 u120 120),Z2252,Z2252⟩,⟨Z3117,Z6879,Z3117,Z3117⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4731 u63 63) u127 127),Z7817,(R Z805 u76 76)⟩,⟨Z1746,(R Z5295 u120 120),Z1746,Z1746⟩,⟨(R u109 Z2431 109),(R (R Z5783 u117 117) u120 120),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3458,Z7179,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,(R Z7402 u82 82),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R (R Z4867 u63 63) u76 76) u127 127),Z1129,Z1129⟩,⟨(R Z1950 u40 40),Z5510,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2667,Z6715,Z2667,Z2667⟩⟩,⟨⟨(R Z410 u10 10),(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7549 u82 82),(R Z410 u10 10)⟩,⟨(R Z1366 u28 28),Z4982,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2157,Z5612,Z2157,Z2157⟩,⟨(R (R Z2904 u40 40) u64 64),Z6811,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4540 u117 117),Z7716,(R u74 Z683 74)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5226,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2270,(R Z5713 u117 117),Z2270,Z2270⟩,⟨(R u126 Z3202 126),Z6919,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u20 Z868 20),(R Z4769 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1770,Z5420,Z1770,Z1770⟩,⟨(R u104 Z2489 104),(R (R (R Z5815 u63 63) u120 120) u127 127),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3534,(R Z7207 u82 82),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,Z7245,(R u65 Z24 65)⟩,⟨(R u20 Z974 20),(R Z4811 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1821,(R Z5450 u117 117),Z1821,Z1821⟩,⟨Z2560,(R (R (R Z5861 u63 63) u120 120) u127 127),Z2560,Z2560⟩⟩,⟨⟨Z296,Z3835,Z7457,Z296⟩,⟨(R u71 Z1175 71),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z5542,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2694,Z6755,Z2694,Z2694⟩⟩,⟨⟨Z500,(R (R Z4249 u63 63) u127 127),Z7602,Z500⟩,⟨(R u90 Z1433 90),(R Z5008 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2213,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2213,Z2213⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6837,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4610 u120 120),(R Z7753 u28 28),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z5252,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5743 u117 117),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,Z7270,(R u1 Z42 1)⟩,⟨Z1050,(R Z4832 u76 76),Z1050,Z1050⟩,⟨(R u104 Z1851 104),Z5471,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2619,Z6035,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z325 71),Z3877,(R Z7492 u82 82),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4934 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u104 Z2067 104),(R (R Z5571 u63 63) u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u62 Z2777 62),Z6778,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z564,(R (R Z4368 u63 63) u127 127),Z7641,Z564⟩,⟨(R u62 Z1504 62),Z5036,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2240,Z5670,Z2240,Z2240⟩,⟨(R Z3092 u64 64),Z6859,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z779,(R Z4698 u120 120),Z7791,Z779⟩,⟨Z1726,(R Z5274 u120 120),Z1726,Z1726⟩,⟨(R u126 Z2386 126),(R Z5770 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,Z7009,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,Z7339,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1100,(R Z4852 u76 76),Z1100,Z1100⟩,⟨(R Z1893 u45 45),(R Z5495 u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2652,Z6519,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),(R Z4014 u76 76),(R (R Z7522 u28 28) u82 82),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z4969,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z5598,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2829,(R Z6798 u82 82),Z2829,Z2829⟩⟩,⟨⟨Z646,Z4471,(R Z7695 u28 28),Z646⟩,⟨(R Z1601 u127 127),Z5210,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2256,Z5700,Z2256,Z2256⟩,⟨(R Z3121 u122 122),Z6901,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4737 u76 76),Z7830,(R Z810 u76 76)⟩,⟨Z1754,(R Z5300 u120 120),Z1754,Z1754⟩,⟨(R Z2452 u127 127),(R (R Z5788 u63 63) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3472,(R Z7188 u82 82),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,(R Z7413 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4873 u76 76) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1954 104),Z5515,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2671,Z6719,Z2671,Z2671⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4074,(R Z7568 u28 28),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1373,(R Z4987 u117 117),Z1373,Z1373⟩,⟨(R Z2162 u10 10),(R (R Z5616 u63 63) u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u57 Z2941 57),Z6816,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4552 u63 63) u127 127),Z7732,(R Z702 u94 94)⟩,⟨Z1640,(R Z5232 u120 120),Z1640,Z1640⟩,⟨Z2276,Z5718,Z2276,Z2276⟩,⟨(R u126 Z3303 126),Z6925,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z917,(R Z4773 u76 76),Z917,Z917⟩,⟨Z1789,Z5425,Z1789,Z1789⟩,⟨(R u104 Z2495 104),(R (R Z5842 u63 63) u127 127),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3579,(R Z7213 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7250 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R Z4816 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1828,Z5455,Z1828,Z1828⟩,⟨Z2585,(R Z5866 u120 120),Z2585,Z2585⟩⟩,⟨⟨(R u7 Z306 7),Z3859,Z7465,(R u7 Z306 7)⟩,⟨(R u20 Z1187 20),(R (R (R (R Z4902 u63 63) u76 76) u120 120) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5547 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z2713 u120 120),Z6760,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z518,Z4320,Z7609,Z518⟩,⟨Z1458,Z5015,Z1458,Z1458⟩,⟨Z2221,Z5653,Z2221,Z2221⟩,⟨(R u57 Z3022 57),(R Z6841 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4619 u63 63) u127 127),(R Z7765 u28 28),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R (R Z5257 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2348,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2348,Z2348⟩,⟨Z3375,(R Z6982 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,Z7288,(R u65 Z65 65)⟩,⟨Z1070,(R Z4836 u76 76),Z1070,Z1070⟩,⟨(R u104 Z1856 104),Z5476,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2634,(R Z6193 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z329 71),(R Z3895 u76 76),(R Z7500 u82 82),(R u71 Z329 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4953,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R u104 Z2077 104) u120 120),(R (R Z5581 u117 117) u120 120),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u62 Z2786 62),(R Z6783 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4419 u63 63) u127 127),(R Z7651 u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u62 Z1516 62),Z5040,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2244,(R Z5676 u117 117),Z2244,Z2244⟩,⟨Z3103,Z6863,Z3103,Z3103⟩⟩,⟨⟨Z784,(R Z4714 u117 117),Z7799,Z784⟩,⟨Z1734,Z5279,Z1734,Z1734⟩,⟨(R u126 Z2393 126),Z5774,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3434,Z7019,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3762,Z7349,(R u20 Z161 20)⟩,⟨Z1106,(R (R (R Z4858 u63 63) u76 76) u127 127),Z1106,Z1106⟩,⟨(R u109 Z1902 109),(R Z5500 u120 120),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2659,(R Z6541 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z365 71),(R Z4026 u76 76),(R (R Z7530 u28 28) u82 82),(R u71 Z365 71)⟩,⟨Z1341,Z4974,Z1341,Z1341⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5603,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6803 u82 82),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z656,(R (R Z4510 u63 63) u127 127),Z7703,Z656⟩,⟨(R Z1605 u127 127),Z5216,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2260,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2260,Z2260⟩,⟨(R u62 Z3181 62),Z6906,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4741 u76 76),Z7851,(R u1 Z825 1)⟩,⟨Z1759,(R (R Z5306 u63 63) u127 127),Z1759,Z1759⟩,⟨(R Z2477 u64 64),(R (R Z5801 u63 63) u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3515,Z7193,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z247,Z3806,Z7422,Z247⟩,⟨(R u7 Z1146 7),(R Z4884 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1961 104),Z5519,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u20 Z2675 20),Z6724,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4119 u63 63) u127 127),Z7581,(R u65 Z430 65)⟩,⟨Z1377,Z4991,Z1377,Z1377⟩,⟨Z2173,(R Z5621 u117 117),Z2173,Z2173⟩,⟨(R u57 Z2946 57),Z6822,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4566,(R Z7737 u28 28),(R u7 Z713 7)⟩,⟨Z1652,Z5236,Z1652,Z1652⟩,⟨Z2285,Z5723,Z2285,Z2285⟩,⟨Z3319,Z6942,Z3319,Z3319⟩⟩,⟨⟨Z943,(R Z4778 u76 76),Z943,Z943⟩,⟨Z1797,(R (R Z5430 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2503,(R (R Z5847 u117 117) u120 120),Z2503,Z2503⟩,⟨Z3598,Z7220,Z3598,Z3598⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39643 ok39643)
