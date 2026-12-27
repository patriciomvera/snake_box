import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s26689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060401176) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 9150593952646429409308) (lf 123705863938193) (lf 123705863938193)) (node (lf 1679437) (lf 8191102041038283653128) (lf 1679437) (lf 1679437)) (lf 15906676941)) (node (node (lf 106507) (lf 100064618528822) (lf 106507) (lf 106507)) (node (lf 90673421238059478307602444) (lf 125358956118106) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916739) (lf 1044936278015803404) (lf 14295916739) (lf 14295916739)) (lf 892989)) (node (node (lf 11879587985) (lf 1035913683047514136) (lf 11879587985) (lf 11879587985)) (node (lf 101167016476820) (lf 100061330014262) (lf 101167016476820) (lf 101167016476820)) (node (lf 14832803997) (lf 891813891356016662) (lf 14832803997) (lf 14832803997)) (lf 3227941)) (node (node (lf 120407060603027) (lf 119857237147676) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 981896876469731404) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040484) (lf 891813892429758502) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3490139))) (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 116560447045686) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 6272559594774731063308) (lf 114912724033677) (lf 114912724033677)) (lf 62129856913489)) (node (node (lf 95118293049477) (lf 112155286831111) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 819749697698054188) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 828744804740546580) (lf 121510330671253) (lf 121510330671253)) (lf 3350935)) (node (node (lf 12013756563) (lf 94562295316504) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 1035930175722225722) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123160269275294) (lf 8781587010278994346006) (lf 123160269275294) (lf 123160269275294)) (lf 3260721)) (node (node (lf 51129505521677) (lf 774704905331245084) (lf 51129505521677) (lf 51129505521677)) (node (lf 15369543813) (lf 119854284357718) (lf 15369543813) (lf 15369543813)) (node (lf 128108608413863) (lf 1044942878038360132) (lf 128108608413863) (lf 128108608413863)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 14630469639) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 136351925076026) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 7674521151578461880332) (lf 6375989319) (lf 6375989319)) (lf 2023635)) (node (node (lf 1187975) (lf 1026932874555457612) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 7822338316140471222316) (lf 35737416622125) (lf 35737416622125)) (node (lf 12765570287955625000986) (lf 8560081965106489327636) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211535)) (node (node (lf 954848892909928580) (lf 126450682822680) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575917) (lf 8412697184591615311930) (lf 4362575917) (lf 4362575917)) (node (lf 15101304993) (lf 936849887898239002) (lf 15101304993) (lf 15101304993)) (lf 3162439)) (node (node (lf 990879889489035404) (lf 837755300114546716) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1035941177349128326) (lf 1071933684980760588) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 66527500755045) (lf 3449251))) (node (node (node (lf 1105927) (lf 918828887084204043) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 13691125836) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 8781370831999322030092) (lf 62128917192721) (lf 62128917192721)) (lf 16712130791)) (node (node (lf 2214731789) (lf 136348502523990) (lf 2214731789) (lf 2214731789)) (node (lf 11289668611578869858322) (lf 981879284283686956) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6241869901) (lf 8781370837496880168982) (lf 6241869901) (lf 6241869901)) (lf 3162395)) (node (node (lf 18143619768329) (lf 1026940568519524376) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738221944865) (lf 7516897344) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504007363) (lf 8191147090228696973344) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 14966579355) (lf 918820093407363100) (lf 14966579355) (lf 14966579355)) (node (lf 1712265) (lf 7674521149379438624776) (lf 1712265) (lf 1712265)) (lf 15235375275) (lf 3441023)))) (node (node (node (node (lf 548869) (lf 7516389387) (lf 548869) (lf 548869)) (node (lf 1008894837821505680) (lf 112161729380396) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 42336231399437) (lf 936849886690279432) (lf 42336231399437) (lf 42336231399437)) (lf 7584211047)) (node (node (lf 1155211) (lf 1035927978913873974) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 125359358771296) (lf 130303739125925) (lf 130303739125925)) (node (lf 981901281160872082) (lf 8781541968785162420236) (lf 981901281160872082) (lf 981901281160872082)) (lf 2105565)) (node (node (lf 1204243) (lf 12214255640) (lf 1204243) (lf 1204243)) (node (lf 3691307031) (lf 1116992771199598646) (lf 3691307031) (lf 3691307031)) (node (lf 6510338139) (lf 1044936278686892054) (lf 6510338139) (lf 6510338139)) (lf 3260711)) (node (node (lf 6862900449933387776138) (lf 10469900316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11953940561512599404548) (lf 9150593979034708475980) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 1044936279760633894) (lf 1892455) (lf 1892455)) (lf 3408225))) (node (node (node (lf 1204363) (lf 12482723847) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 125356540198966) (lf 12013887651) (lf 12013887651)) (node (lf 8707800064226900869260) (lf 7305577262904345001996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129722695729)) (node (node (lf 6346382602072256233604) (lf 9060401216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 385067) (lf 8486340038001930223660) (lf 385067) (lf 385067)) (node (lf 52232641372183) (lf 6125039689778361270292) (lf 52232641372183) (lf 52232641372183)) (lf 3211529)) (node (node (lf 46730922074131) (lf 94565516541976) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094124059) (lf 918836584336949306) (lf 4094124059) (lf 4094124059)) (node (lf 53332689952801) (lf 7305658335394219212826) (lf 53332689952801) (lf 53332689952801)) (lf 3277119)) (node (node (lf 88521223397525) (lf 7527091322972686172188) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 123152819290198) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 999913478834339920) (lf 135805726941383) (lf 135805726941383)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 15033171979) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 14630469696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448519) (lf 6125012663782550487052) (lf 14027448519) (lf 14027448519)) (lf 1728691)) (node (node (lf 1302667) (lf 116554004594699) (lf 1302667) (lf 1302667)) (node (lf 62126769446929) (lf 8412634126500250615852) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610245066955) (lf 6125012669280108625942) (lf 122610245066955) (lf 122610245066955)) (lf 3326223)) (node (node (lf 47832447000599) (lf 981896874993221656) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362559535) (lf 1026922977138868282) (lf 4362559535) (lf 4362559535)) (node (lf 17248821409) (lf 8781587012478017601562) (lf 17248821409) (lf 17248821409)) (lf 3293511)) (node (node (lf 270367) (lf 981870486714056732) (lf 270367) (lf 270367)) (node (lf 13356277897) (lf 7453115184498247565320) (lf 13356277897) (lf 13356277897)) (lf 1621357445551800420) (lf 3187075))) (node (node (node (lf 581639) (lf 981879282806915083) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 123159530176596) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078755344) (lf 7453232280287582666764) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2039929)) (node (node (lf 3288473609) (lf 119856096477274) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 9150611975841031946284) (lf 1466515) (lf 1466515)) (node (lf 6510321693) (lf 6494001593950499291158) (lf 6510321693) (lf 6510321693)) (lf 3326235)) (node (node (lf 1261025489527685128) (lf 1035951066443415576) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 5033730115) (lf 1035951066443415616) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 936849888300892192) (lf 1876069) (lf 1876069)) (lf 3375445)) (node (node (lf 35736342749209) (lf 8265096193911231774748) (lf 35736342749209) (lf 35736342749209)) (node (lf 1663051) (lf 6125039683181291503624) (lf 1663051) (lf 1663051)) (lf 129757540335786) (lf 196615)))) (node (node (node (node (lf 286739) (lf 10469212171) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 123156845821996) (lf 2617548835) (lf 2617548835)) (node (lf 51132727140365) (lf 7453367386077380771848) (lf 51132727140365) (lf 51132727140365)) (lf 7449927759)) (node (node (lf 1155085) (lf 102258876825611) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 15301738596) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308434414017740820) (lf 8191291194421656813580) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 210014640652382)) (node (node (lf 1812127763) (lf 14227767320) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 1026920778115612726) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338079) (lf 8191237156723686408214) (lf 6510338079) (lf 6510338079)) (lf 3195179)) (node (node (lf 8043618172539877081226) (lf 774704902110019612) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369543875) (lf 1035940071998275660) (lf 15369543875) (lf 15369543875)) (node (lf 56631493189671) (lf 8191246172719034187814) (lf 56631493189671) (lf 56631493189671)) (lf 3539297))) (node (node (node (lf 1597587) (lf 1105984) (lf 1597587) (lf 1597587)) (node (lf 1315075282931302404) (lf 112162668904506) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1695823) (lf 8559955859918876213260) (lf 1695823) (lf 1695823)) (lf 13577312605488510795824)) (node (node (lf 647185) (lf 125351036977163) (lf 647185) (lf 647185)) (node (lf 909359) (lf 954857684640202796) (lf 909359) (lf 909359)) (node (lf 1843413) (lf 7453205263087864905748) (lf 1843413) (lf 1843413)) (lf 3326217)) (node (node (lf 10182981046450943836164) (lf 918836583665713176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550815914) (lf 918836586081779770) (lf 12550815914) (lf 12550815914)) (node (lf 1585320401323032608) (lf 7674611231267590848538) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3440961)) (node (node (lf 121506572230805) (lf 819740901605031964) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687948871) (lf 8486511200076538052698) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 8781587036667273412678) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 15436177510) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360931) (lf 917568) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966972619) (lf 7453178237092054122508) (lf 14966972619) (lf 14966972619)) (lf 958549)) (node (node (lf 1433735) (lf 116557293158484) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678096) (lf 954857684774584364) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 999920078253867210) (lf 8191048005539336503318) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211543)) (node (node (lf 84023517546408279781031942) (lf 1117004865827602456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532511) (lf 981896874993221696) (lf 532511) (lf 532511)) (node (lf 6778806339) (lf 6494001599448057430048) (lf 6778806339) (lf 6778806339)) (lf 3244363)) (node (node (lf 6375596059) (lf 85769423683612) (lf 6375596059) (lf 6375596059)) (node (lf 1908935) (lf 828743704423596040) (lf 1908935) (lf 1908935)) (lf 16712016101) (lf 3416479))) (node (node (node (lf 1630343) (lf 1026915282369413164) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 136353669906516) (lf 12550758563) (lf 12550758563)) (node (lf 1008921229322190992) (lf 7453250294686092181516) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249018103)) (node (node (lf 5436219409) (lf 1117018060974129252) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 7822257256844736544822) (lf 12550824099) (lf 12550824099)) (node (lf 15101305051) (lf 7674593214670058078230) (lf 15101305051) (lf 15101305051)) (lf 3473693)) (node (node (lf 85231410240267290920763402) (lf 125351842578456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 136347495825472) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 8560226086891635212320) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539285)) (node (node (lf 53330676293661) (lf 1008892084881113116) (lf 53330676293661) (lf 53330676293661)) (node (lf 120410416455883) (lf 7674566185375712411656) (lf 120410416455883) (lf 120410416455883)) (lf 7584194637) (lf 94560952975371)))) (node (node (node (node (lf 1106053) (lf 837755296490422283) (lf 1106053) (lf 1106053)) (node (lf 6644097059) (lf 136350985551916) (lf 6644097059) (lf 6644097059)) (node (lf 114912724082829) (lf 5682263784414951669772) (lf 114912724082829) (lf 114912724082829)) (lf 16040911023)) (node (node (lf 81000834017446539126980612) (lf 981886979388424203) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 16643981424) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916693) (lf 8781695091172493295628) (lf 14295916693) (lf 14295916693)) (lf 3187075)) (node (node (lf 14161191059) (lf 15301640216) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 102260353269818) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123160269373646) (lf 7674755344256643710998) (lf 123160269373646) (lf 123160269373646)) (lf 3457325)) (node (node (lf 33537319477275) (lf 8043555121041219354652) (lf 33537319477275) (lf 33537319477275)) (node (lf 15369609413) (lf 8486484175180238897236) (lf 15369609413) (lf 15369609413)) (node (lf 128108608643271) (lf 8560289140584953397286) (lf 128108608643271) (lf 128108608643271)) (lf 3506533))) (node (node (node (lf 872488965) (lf 13691314252) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 828744804203675660) (lf 7449747535) (lf 7449747535)) (lf 974931)) (node (node (lf 647199) (lf 981896878281670732) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1026915279751872556) (lf 11745452199) (lf 11745452199)) (node (lf 16644833492) (lf 7305658332095684329492) (lf 16644833492) (lf 16644833492)) (lf 3260685)) (node (node (lf 10537312389) (lf 102262098051096) (lf 10537312389) (lf 10537312389)) (node (lf 102816283967642) (lf 1008908577555529786) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321377) (lf 828759098794573850) (lf 15101321377) (lf 15101321377)) (lf 3178821)) (node (node (lf 121506840682637) (lf 837755298369716252) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 1035947768579670106) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 8781695136252470034526) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 16644104312) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 119860458373196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 8781343810401557757964) (lf 16040845519) (lf 16040845519)) (lf 8121147447)) (node (node (lf 1695919) (lf 123151745466379) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 981879282807259180) (lf 97318457409680) (lf 97318457409680)) (node (lf 999919527894007962) (lf 7305631311597431685142) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326231)) (node (node (lf 100066162565254) (lf 126450683002904) (lf 100066162565254) (lf 100066162565254)) (node (lf 11732417493144888000542) (lf 116554004594752) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1876195) (lf 7674593220167616217120) (lf 1876195) (lf 1876195)) (lf 3457357)) (node (node (lf 10805829787) (lf 8043699236229295472668) (lf 10805829787) (lf 10805829787)) (node (lf 1908933) (lf 6493929528659879837704) (lf 1908933) (lf 1908933)) (lf 15906463915) (lf 3539325))) (node (node (node (lf 1188959098322862084) (lf 100064618348598) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 15435874390) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 8191147079233580695564) (lf 6107619411) (lf 6107619411)) (lf 17249018041)) (node (node (lf 14026940557) (lf 837755296490422296) (lf 14026940557) (lf 14026940557)) (node (lf 12013838485) (lf 837769593765707830) (lf 12013838485) (lf 12013838485)) (node (lf 15101305045) (lf 8781415873493153955862) (lf 15101305045) (lf 15101305045)) (lf 3244321)) (node (node (lf 87421711769747) (lf 10469507100) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235342531) (lf 8486457149184428113996) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304034852) (lf 8191147092427720228900) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359067)) (node (node (lf 87046200935750735069642768) (lf 9150566931048665137180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893198019) (lf 6494001586253917896712) (lf 13893198019) (lf 13893198019)) (lf 7315497005) (lf 112155286503435))))) (node (node (node (node (node (lf 90117) (lf 5771558923) (lf 90117) (lf 90117)) (node (lf 88521290514576) (lf 100067101294636) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535388921925) (lf 8560036922513145774088) (lf 44535388921925) (lf 44535388921925)) (lf 15906676909)) (node (node (lf 221195) (lf 981884783385329718) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 126458467762266) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 7453367388276404027404) (lf 14295916691) (lf 14295916691)) (lf 761917)) (node (node (lf 14027071633) (lf 85769423388696) (lf 14027071633) (lf 14027071633)) (node (lf 11946721428) (lf 981884780365217846) (lf 11946721428) (lf 11946721428)) (node (lf 14832738461) (lf 909828289865531414) (lf 14832738461) (lf 14832738461)) (lf 3162407)) (node (node (lf 120409073885339) (lf 123155772080156) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042086981) (lf 9150566957436944203852) (lf 55531042086981) (lf 55531042086981)) (node (lf 1044961022799544484) (lf 909828290939273254) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539291))) (node (node (node (lf 1204359) (lf 12214919222) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 12214517814) (lf 11476983971) (lf 11476983971)) (node (lf 130305886822541) (lf 6493920523659648335884) (lf 130305886822541) (lf 130305886822541)) (lf 62129856913457)) (node (node (lf 112710479093893) (lf 112155286831115) (lf 112710479093893) (lf 112710479093893)) (node (lf 401455) (lf 837764092986343468) (lf 401455) (lf 401455)) (node (lf 990909030104334484) (lf 7305586274501646270484) (lf 990909030104334484) (lf 990909030104334484)) (lf 3482023)) (node (node (lf 14161240211) (lf 918828887084204056) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 102262098100282) (lf 16711622839) (lf 16711622839)) (node (lf 122610177917086) (lf 6125039693076896153626) (lf 122610177917086) (lf 122610177917086)) (lf 3309873)) (node (node (lf 85837127663781805736280084) (lf 9150359765465805717532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377247941) (lf 1117012562409111638) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 999907981276201030) (lf 131407143526599) (lf 131407143526599)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 14630838362) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 13690830912) (lf 15369281669) (lf 15369281669)) (node (lf 7449731143) (lf 8191029985643268849676) (lf 7449731143) (lf 7449731143)) (lf 2023603)) (node (node (lf 1302673) (lf 112159246647372) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 918828887755554860) (lf 62126769446959) (lf 62126769446959)) (node (lf 12765570287955624935450) (lf 7453367392674450538516) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244303)) (node (node (lf 1237015) (lf 7516717080) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 981886980865081402) (lf 4362575901) (lf 4362575901)) (node (lf 123709890896033) (lf 7674755346455666966554) (lf 123709890896033) (lf 123709890896033)) (lf 3211591)) (node (node (lf 1302559) (lf 918820090991345692) (lf 1302559) (lf 1302559)) (node (lf 14027382981) (lf 101166210785318) (lf 14027382981) (lf 14027382981)) (lf 66528037642343) (lf 3473785))) (node (node (node (lf 73735) (lf 918828891312324652) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 136353133035596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502292496) (lf 7453223273088327909388) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16712130743)) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 3288473613) (lf 3288473613)) (node (lf 1499315) (lf 8412724198492798189612) (lf 1499315) (lf 1499315)) (node (lf 6241869853) (lf 6125057705276382412822) (lf 6241869853) (lf 6241869853)) (lf 3195163)) (node (node (lf 18143619751945) (lf 1035947767908483096) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187618913386528) (lf 1008926169741606976) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15504007331) (lf 8560081971703559094304) (lf 15504007331) (lf 15504007331)) (lf 3260753)) (node (node (lf 14966579351) (lf 9150503880653881835548) (lf 14966579351) (lf 14966579351)) (node (lf 15638077577) (lf 8191029983444245594120) (lf 15638077577) (lf 15638077577)) (lf 130857723248842) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 9329049624) (lf 155659) (lf 155659)) (node (lf 123156108132496) (lf 116559775957036) (lf 123156108132496) (lf 123156108132496)) (node (lf 51132727140421) (lf 999900281473581064) (lf 51132727140421) (lf 51132727140421)) (lf 62129856897071)) (node (node (lf 1269899) (lf 100064618741814) (lf 1269899) (lf 1269899)) (node (lf 130303739125901) (lf 15033303136) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 8191264172823892541452) (lf 1744981) (lf 1744981)) (lf 1941725)) (node (node (lf 1543675923) (lf 12482723864) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 7822338321638029361206) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690001999) (lf 1071957876451164182) (lf 53332690001999) (lf 53332690001999)) (lf 3309863)) (node (node (lf 8043492070650799079562) (lf 136349911810076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953940565911115702276) (lf 8486529206778466173004) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61029942616135) (lf 1071957877524906022) (lf 61029942616135) (lf 61029942616135)) (lf 3440993))) (node (node (node (lf 1335435) (lf 12482723851) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 126456051843126) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898132620) (lf 7453151215494289850380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129454063665)) (node (node (lf 7526974222789667537028) (lf 5771886603) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 837764096207568940) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248672326) (lf 6493974571253223391252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227913)) (node (node (lf 46731190542357) (lf 918834384642424856) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840811) (lf 8043699252721969889338) (lf 3959840811) (lf 3959840811)) (node (lf 1585320401457348688) (lf 8191102050933888303130) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309887)) (node (node (lf 88521223397517) (lf 7822239228152575868956) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172895966150788) (lf 1117015860944044118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 1044949475108126800) (lf 135805726941351) (lf 135805726941351)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 15301959780) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 15033172032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966989007) (lf 6272586616372495335436) (lf 14966989007) (lf 14966989007)) (lf 135255098540210)) (node (node (lf 1433739) (lf 981901273039798283) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 8486421102795223040044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066907) (lf 7305604289999667413014) (lf 122610245066907) (lf 122610245066907)) (lf 3195157)) (node (node (lf 84022336846697872777953286) (lf 1026932871938015256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532539) (lf 1116994970223247418) (lf 532539) (lf 532539)) (node (lf 141302345375905) (lf 8781650062872800903194) (lf 141302345375905) (lf 141302345375905)) (lf 3342663)) (node (node (lf 6375612447) (lf 1008892084880932892) (lf 6375612447) (lf 6375612447)) (node (lf 1712327) (lf 7674476113383164837896) (lf 1712327) (lf 1712327)) (lf 136904835916005) (lf 3219847))) (node (node (node (lf 1122439) (lf 981879286095626284) (lf 1122439) (lf 1122439)) (node (lf 11611234467) (lf 125358553464916) (lf 11611234467) (lf 11611234467)) (node (lf 15101206735) (lf 8191102043237306908684) (lf 15101206735) (lf 15101206735)) (lf 1693419988264583272)) (node (node (lf 5435957257) (lf 1026943867054456843) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 1116987273641852972) (lf 12550856883) (lf 12550856883)) (node (lf 6241820749) (lf 828753600967917590) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 1261025489527668744) (lf 123152819290136) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 5033746499) (lf 123152819290176) (lf 5033746499) (lf 5033746499)) (node (lf 59930430971973) (lf 999900283084193824) (lf 59930430971973) (lf 59930430971973)) (lf 3391829)) (node (node (lf 53330676293663) (lf 8486457122796149047324) (lf 53330676293663) (lf 53330676293663)) (node (lf 99739700883462732043010058) (lf 6493974564656153624584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130857051963562) (lf 1105944)))) (node (node (node (node (lf 548883) (lf 10470121500) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114947084) (lf 7674728314962298044424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449927727)) (node (node (lf 42334217805837) (lf 918836583665713163) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 136354743648356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726246480931749908) (lf 8781587004781436207116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17249018081)) (node (node (lf 10134659219) (lf 704536) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1116992771199991862) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087639) (lf 7674737329858134196246) (lf 6376087639) (lf 6376087639)) (lf 3244331)) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 1117004865827897420) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 8191264187117543702566) (lf 61029808136231) (lf 61029808136231)) (lf 3391845))) (node (node (node (lf 1597603) (lf 524299) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 116560715481146) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465227) (lf 8781316788803793485836) (lf 5436465227) (lf 5436465227)) (lf 13577312604388730732592)) (node (node (lf 385035) (lf 7516717067) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 94563771875372) (lf 11879702699) (lf 11879702699)) (node (lf 16711950549) (lf 8191075026037589147668) (lf 16711950549) (lf 16711950549)) (lf 3178765)) (node (node (lf 10537312403) (lf 102260353220632) (lf 10537312403) (lf 10537312403)) (node (lf 12550815898) (lf 9150503897146556252218) (lf 12550815898) (lf 12550815898)) (node (lf 123710025212113) (lf 8191120065332397817882) (lf 123710025212113) (lf 123710025212113)) (lf 3506497)) (node (node (lf 121506572230797) (lf 837755296893321244) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 1008926170815397978) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266394278) (lf 8560289158177139441734) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 917511) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 16643981376) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 7674539165976971395084) (lf 16040714443) (lf 16040714443)) (lf 991351)) (node (node (lf 1695879) (lf 116555749425163) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 8043735273822407524396) (lf 97318457409680) (lf 97318457409680)) (node (lf 999920078253867162) (lf 6125039690877872898070) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227927)) (node (node (lf 100615985488019) (lf 119852807929880) (lf 100615985488019) (lf 100615985488019)) (node (lf 483383) (lf 1008918473160097856) (lf 483383) (lf 483383)) (node (lf 6778806307) (lf 828753601639006240) (lf 6778806307) (lf 6778806307)) (lf 3342667)) (node (node (lf 253975) (lf 1116978477548437532) (lf 253975) (lf 253975)) (node (lf 1630345) (lf 7453151213295266594824) (lf 1630345) (lf 1630345)) (lf 136355080093924) (lf 3441021))) (node (node (node (lf 1122313) (lf 94565516541959) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 14630469718) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 8191120057635816423436) (lf 1728595) (lf 1728595)) (lf 16712130745)) (node (node (lf 9731940489) (lf 136348502524016) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 837769592020877366) (lf 12550824083) (lf 12550824083)) (node (lf 14832853205) (lf 8191102048734865047574) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 85232590831888008332066826) (lf 94568469331996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 8043735291414593568844) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280612) (lf 8781587015776552484896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359063)) (node (node (lf 35736342700049) (lf 1026906483659030556) (lf 35736342700049) (lf 35736342700049)) (node (lf 13893214411) (lf 8191075019440519381000) (lf 13893214411) (lf 13893214411)) (lf 7584194605) (lf 100064618266648)))) (node (node (node (node (lf 1138821) (lf 837755301926486044) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849541) (lf 5903624713299868942348) (lf 121509793849541) (lf 121509793849541)) (lf 131407076245678)) (node (node (lf 81000834017453136398098442) (lf 1026922976333217803) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693858444) (lf 819749694476828716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 5903633724897170210836) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 10403111059) (lf 15435874328) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675685277846) (lf 981886979388473402) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1008928926708908190) (lf 8191264178321450680342) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178801)) (node (node (lf 15944730714125) (lf 8264916049926136627228) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931077) (lf 981901274516242516) (lf 13758931077) (lf 13758931077)) (node (lf 128108608643239) (lf 8781650069469870669862) (lf 128108608643239) (lf 128108608643239)) (lf 3359079))) (node (node (node (lf 1409359877) (lf 14227767303) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 125356808634426) (lf 15369281699) (lf 15369281699)) (node (lf 5302214727) (lf 7231799293808627335180) (lf 5302214727) (lf 5302214727)) (lf 811091)) (node (node (lf 647215) (lf 1008918473160097803) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 1035922479140831276) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 8191102047635353419796) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 117108525670533) (lf 112155286831128) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575931) (lf 102262098280506) (lf 4362575931) (lf 4362575931)) (node (lf 141302345490641) (lf 7674638252865355120666) (lf 141302345490641) (lf 141302345490641)) (lf 3195205)) (node (node (lf 990879889489084564) (lf 8043618171436002656284) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13893165251) (lf 1035953266137808996) (lf 13893165251) (lf 13893165251)) (lf 9076870067985174806694) (lf 3375481))) (node (node (node (lf 13221666949) (lf 16643981323) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 123158993305676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 6272613637970259607564) (lf 1712209) (lf 1712209)) (lf 974951)) (node (node (lf 7600842271574581133446) (lf 126452897726550) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879694480) (lf 94565516886060) (lf 11879694480) (lf 11879694480)) (node (lf 1810525) (lf 7674566193072293806102) (lf 1810525) (lf 1810525)) (lf 3408153)) (node (node (lf 819742003734659206) (lf 7516897304) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575921) (lf 981901273039798336) (lf 4362575921) (lf 4362575921)) (node (lf 15369789635) (lf 8191102054232423186464) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 10805829783) (lf 8265060165114212745244) (lf 10805829783) (lf 10805829783)) (node (lf 1613961) (lf 828744803935240200) (lf 1613961) (lf 1613961)) (lf 16040878283) (lf 3359103))) (node (node (node (lf 1188963496839159814) (lf 100059853537291) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 26941055082509) (lf 917590) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 8781442889593360089100) (lf 5839151123) (lf 5839151123)) (lf 16712016057)) (node (node (lf 10805715081) (lf 85766202163224) (lf 10805715081) (lf 10805715081)) (node (lf 12416491669) (lf 9150422830154240180278) (lf 12416491669) (lf 12416491669)) (node (lf 15101305037) (lf 828759098526138390) (lf 15101305037) (lf 15101305037)) (lf 3277089)) (node (node (lf 102815008792731) (lf 112160655638556) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 954875278705459276) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 828755801064947750) (lf 125909316706469) (lf 125909316706469)) (lf 3391835)) (node (node (lf 87046201075363972919820304) (lf 8412724189696705167388) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14698537163) (lf 828753600028393480) (lf 14698537163) (lf 14698537163)) (lf 1941733) (lf 116557292929048))))) (node (node (node (node (node (lf 155653) (lf 123151744958475) (lf 155653) (lf 155653)) (node (lf 1008894837821505680) (lf 102266124582956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 59928820162635) (lf 7305676339897124077576) (lf 59928820162635) (lf 59928820162635)) (lf 15906480301)) (node (node (lf 352267) (lf 981884780365135883) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 14630649946) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 7453376395475658784780) (lf 14698569923) (lf 14698569923)) (lf 1711431637323710524)) (node (node (lf 14027202705) (lf 1116978477548142616) (lf 14027202705) (lf 14027202705)) (node (lf 12349374612) (lf 1008906378532094006) (lf 12349374612) (lf 12349374612)) (node (lf 1826911) (lf 936849887629803542) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 120409073901723) (lf 125354795368476) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042021381) (lf 8412724216084984234060) (lf 55531042021381) (lf 55531042021381)) (node (lf 1062975421309026468) (lf 936849888703545382) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3318163))) (node (node (node (lf 1335431) (lf 12214255627) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 119858981978166) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132676) (lf 828743704692031500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856716849)) (node (node (lf 112711552835717) (lf 116557292929088) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 7527109346167288709164) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470535) (lf 7453160227091591118868) (lf 52232641470535) (lf 52232641470535)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 1008900880973791256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 1116994970222854202) (lf 16644513974) (lf 16644513974)) (node (lf 1843297) (lf 6272613645666841002010) (lf 1843297) (lf 1843297)) (lf 3195187)) (node (node (lf 85837127663781805736280076) (lf 6863008536317934354460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747289221) (lf 1026943867054456918) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 1044943977549987910) (lf 131407143526567) (lf 131407143526567)) (lf 3162479))) (node (node (node (lf 4630618117) (lf 14630469643) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 14227767360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 8559964867118130970636) (lf 7449862223) (lf 7449862223)) (lf 1859795)) (node (node (lf 1433745) (lf 1117004866834595916) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 8043699245025388494892) (lf 62126769446957) (lf 62126769446957)) (node (lf 12765561280206010400794) (lf 7674728321559367811092) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260687)) (node (node (lf 47830433718291) (lf 136347495432216) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094009373) (lf 1008908578629353530) (lf 4094009373) (lf 4094009373)) (node (lf 17248821457) (lf 8191291202118238208026) (lf 17248821457) (lf 17248821457)) (lf 3227975)) (node (node (lf 2214846491) (lf 954848888547180572) (lf 2214846491) (lf 2214846491)) (node (lf 1630405) (lf 5460866824533992112136) (lf 1630405) (lf 1630405)) (lf 66528037642341) (lf 3506553))) (node (node (node (lf 188423) (lf 954857684640038923) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 14227783764) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396716465226540220432) (lf 828753600296828940) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16577781943)) (node (node (lf 5435957261) (lf 1008926172627337306) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 1008900882047959084) (lf 1532083) (lf 1532083)) (node (lf 6510321749) (lf 6493992586751244533782) (lf 6510321749) (lf 6510321749)) (lf 3244315)) (node (node (lf 1261025489527685140) (lf 119854284357656) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1597507) (lf 1026940568519524416) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 8781442900588476366880) (lf 1859779) (lf 1859779)) (lf 3293521)) (node (node (lf 999887088878043286) (lf 954848888681562140) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1908873) (lf 8559964864919107715080) (lf 1908873) (lf 1908873)) (lf 130857723248810) (lf 1105931)))) (node (node (node (node (lf 286731) (lf 10469212167) (lf 286731) (lf 286731)) (node (lf 123156108116112) (lf 11543429164) (lf 123156108116112) (lf 123156108116112)) (node (lf 59928820162629) (lf 1044936277747367944) (lf 59928820162629) (lf 59928820162629)) (lf 7584211023)) (node (node (lf 1400971) (lf 100063074762763) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 136354475212896) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308438262509879364) (lf 8560199054298754662412) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17181802716)) (node (node (lf 1812111379) (lf 524312) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 1026920777310191670) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 7453367393773962166294) (lf 6510338135) (lf 6510338135)) (lf 3326247)) (node (node (lf 8043618172539944263818) (lf 6715389547731715719196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13758931139) (lf 1026932872743518284) (lf 13758931139) (lf 13758931139)) (node (lf 61029942616103) (lf 7453376409769309945894) (lf 61029942616103) (lf 61029942616103)) (lf 3490145))) (node (node (node (lf 1597579) (lf 12483387450) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 12214730806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854107422429315212) (lf 7674512144379207122956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577312605488510992464)) (node (node (lf 7527046280383705464964) (lf 119852807749643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 385063) (lf 9150422824656682041388) (lf 385063) (lf 385063)) (node (lf 12618104422856248672278) (lf 828750302298767380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260681)) (node (node (lf 46730922074117) (lf 981884780365135896) (lf 46730922074117) (lf 46730922074117)) (node (lf 3959775259) (lf 8265060181606887161914) (lf 3959775259) (lf 3959775259)) (node (lf 1585320401457348640) (lf 6494019610548032061466) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3350935)) (node (node (lf 121506840682651) (lf 8264961085922410414108) (lf 121506840682651) (lf 121506840682651)) (node (lf 1630279) (lf 125351842578518) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1044957171689521246) (lf 131407143297191) (lf 131407143297191)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 15436144742) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 15301640256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040730831) (lf 6493947545257412608012) (lf 16040730831) (lf 16040730831)) (lf 991349)) (node (node (lf 1695883) (lf 1008922873824018516) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126800) (lf 918828889500385324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245001371) (lf 7453178242589612261398) (lf 122610245001371) (lf 122610245001371)) (lf 3227925)) (node (node (lf 84023517438318590189256710) (lf 1035940071326973976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 532535) (lf 954875276826345536) (lf 532535) (lf 532535)) (node (lf 1859683) (lf 6125057710773940551712) (lf 1859683) (lf 1859683)) (lf 3162443)) (node (node (lf 2080595991) (lf 1026906483658850332) (lf 2080595991) (lf 2080595991)) (node (lf 15638077639) (lf 8190984947447971807240) (lf 15638077639) (lf 15638077639)) (lf 15638257893) (lf 3375485))) (node (node (node (lf 1237127) (lf 1008900880973791243) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 126458065109076) (lf 12550774955) (lf 12550774955)) (node (lf 15101206733) (lf 828755799320117260) (lf 15101206733) (lf 15101206733)) (lf 1693419988264583272)) (node (node (lf 3288604689) (lf 1026943869671735392) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 837769590544482358) (lf 12282388643) (lf 12282388643)) (node (lf 6241820701) (lf 7231871356900223533078) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 1269787) (lf 1117015860944044056) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1117015860944044096) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1044936279357980704) (lf 57731139018789) (lf 57731139018789)) (lf 3424597)) (node (node (lf 35736342732825) (lf 954848890426392604) (lf 35736342732825) (lf 35736342732825)) (node (lf 12175202411205714526218) (lf 828750301493461000) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1941613) (lf 196619)))) (node (node (node (node (lf 548899) (lf 819740903148535836) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939107644646129676) (lf 7674755336560062316552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13503521126143398363182)) (node (node (lf 80999653353768227677749252) (lf 918836587893719098) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 15435956326) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308438262509764628) (lf 8560289126291302236172) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 17249009888)) (node (node (lf 10403094675) (lf 14630469656) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 918836583665762362) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054863) (lf 8191246163922941165590) (lf 6376054863) (lf 6376054863)) (lf 3309867)) (node (node (lf 18143888236565) (lf 7822194192156302082076) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 981901273039814740) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 8191291208715307974694) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 1138752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 12482953274) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436465223) (lf 6124994649384040972300) (lf 5436465223) (lf 5436465223)) (lf 974965)) (node (node (lf 647179) (lf 954875276826345483) (lf 647179) (lf 647179)) (node (lf 11879702695) (lf 981879282807078956) (lf 11879702695) (lf 11879702695)) (node (lf 2040021) (lf 8560009907512451268628) (lf 2040021) (lf 2040021)) (lf 3195149)) (node (node (lf 117108525670547) (lf 981886979388424216) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550750362) (lf 8486457139288823463994) (lf 12550750362) (lf 12550750362)) (node (lf 15101321425) (lf 8560054946807259938842) (lf 15101321425) (lf 15101321425)) (lf 3522881)) (node (node (lf 88521223348365) (lf 7527109337371195686940) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 9150593986731289870426) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 8781650087062056714310) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 917515) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 116561923440716) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972615) (lf 8191048000041778364428) (lf 14966972615) (lf 14966972615)) (lf 8121147495)) (node (node (lf 1433759) (lf 1117009264881107028) (lf 1433759) (lf 1433759)) (node (lf 11879694508) (lf 8412670155297269645356) (lf 11879694508) (lf 11879694508)) (node (lf 999920078253801626) (lf 6493974572352735019030) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277079)) (node (node (lf 86871553228934) (lf 123151745466392) (lf 86871553228934) (lf 86871553228934)) (node (lf 483359) (lf 1035940071326974016) (lf 483359) (lf 483359)) (node (lf 6913024067) (lf 7305658338692754096160) (lf 6913024067) (lf 6913024067)) (lf 3375437)) (node (node (lf 6375596055) (lf 7822338307344378200092) (lf 6375596055) (lf 6375596055)) (node (lf 1712325) (lf 8191020976244990836744) (lf 1712325) (lf 1712325)) (lf 16040960227) (lf 3473789))) (node (node (node (lf 9739988966106397196292) (lf 837769595309211702) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 15033172054) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 8781415867995595816972) (lf 5839167571) (lf 5839167571)) (lf 17249018089)) (node (node (lf 10805715085) (lf 10469212184) (lf 10805715085) (lf 10805715085)) (node (lf 12416606373) (lf 8043618185729653817398) (lf 12416606373) (lf 12416606373)) (node (lf 14832853197) (lf 8560036930209727168534) (lf 14832853197) (lf 14832853197)) (lf 3522845)) (node (node (lf 85232590957989897477251082) (lf 100066027552796) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 8265096220299510841420) (lf 13624729795) (lf 13624729795)) (node (lf 107598678058756990325784612) (lf 8781695102167609573408) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424599)) (node (node (lf 53330676293657) (lf 8265123215508996046876) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758980291) (lf 8560009900915381501960) (lf 13758980291) (lf 13758980291)) (lf 7315693645) (lf 100059182202891)))) (node (node (node (node (lf 1204357) (lf 85766202163211) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 12214337590) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 6051198665889813790732) (lf 112713566560397) (lf 112713566560397)) (lf 62129856946281)) (node (node (lf 95118293082253) (lf 102262098051083) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 7527091331768779194412) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 6124994653782087483412) (lf 14832803989) (lf 14832803989)) (lf 3252619)) (node (node (lf 12013723795) (lf 917528) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1008908577555349562) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373598) (lf 8191291199919214952470) (lf 123160269373598) (lf 123160269373598)) (lf 3211569)) (node (node (lf 18143888187405) (lf 8412490002516081475612) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674949) (lf 1026940568519524438) (lf 15369674949) (lf 15369674949)) (node (lf 131407277777095) (lf 1044936280431722544) (lf 131407277777095) (lf 131407277777095)) (lf 3457383))) (node (node (node (lf 2483101701) (lf 14228185172) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 126456320278586) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 7305586270103599759372) (lf 6375989323) (lf 6375989323)) (lf 13651122103079349665842)) (node (node (lf 81605370723245044590002182) (lf 1008918476045942860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 94565516705836) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 7453250299084138692628) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 14295474325) (lf 5771886616) (lf 14295474325) (lf 14295474325)) (node (lf 4094124077) (lf 1116994970223034426) (lf 4094124077) (lf 4094124077)) (node (lf 123710025113761) (lf 8191147086930162090010) (lf 123710025113761) (lf 123710025113761)) (lf 3227973)) (node (node (lf 990879889489084556) (lf 8412553052910864777244) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503777987) (lf 1117018059967430756) (lf 15503777987) (lf 15503777987)) (lf 1908841) (lf 3408249))) (node (node (node (lf 13221798021) (lf 16644137080) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 125358016593996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192783) (lf 7453205258689818394636) (lf 62128917192783) (lf 62128917192783)) (lf 974935)) (node (node (lf 1187857) (lf 9060614230) (lf 1187857) (lf 1187857)) (node (lf 11879678096) (lf 8265123224305089069100) (lf 11879678096) (lf 11879678096)) (node (lf 6510321755) (lf 8191075027137100775446) (lf 6510321755) (lf 6510321755)) (lf 3490073)) (node (node (lf 18143619768341) (lf 136347495612440) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575905) (lf 119852807929920) (lf 4362575905) (lf 4362575905)) (node (lf 15369789603) (lf 8781397864592202580000) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 14966595743) (lf 8412634117704157593628) (lf 14966595743) (lf 14966595743)) (node (lf 15637979273) (lf 7231799291609604079624) (lf 15637979273) (lf 15637979273)) (lf 16040878251) (lf 3383707))) (node (node (node (lf 79174032212100) (lf 918834388602028086) (lf 79174032212100) (lf 79174032212100)) (node (lf 90673421238059478307651620) (lf 16643981398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107586579) (lf 909828289194442764) (lf 6107586579) (lf 6107586579)) (lf 1153058410315186360)) (node (node (lf 11879456905) (lf 918820090991050776) (lf 11879456905) (lf 11879456905)) (node (lf 12349489316) (lf 918834384642506806) (lf 12349489316) (lf 12349489316)) (node (lf 15101304989) (lf 7674638250666331865110) (lf 15101304989) (lf 15101304989)) (lf 3326241)) (node (node (lf 120407194837147) (lf 116558702215196) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 8265123241897275113548) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 828759099599880230) (lf 128108474179749) (lf 128108474179749)) (lf 3440987)) (node (node (lf 87046201075363972919787536) (lf 8486511165991677591580) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14698504387) (lf 7305658325498614562824) (lf 14698504387) (lf 14698504387)) (lf 1941709) (lf 116553869885451))))) (node (node (node (node (node (lf 286725) (lf 125351036649483) (lf 286725) (lf 286725)) (node (lf 123156108132508) (lf 11543248940) (lf 123156108132508) (lf 123156108132508)) (node (lf 44535388921869) (lf 891813890416492552) (lf 44535388921869) (lf 44535388921869)) (lf 1957999)) (node (node (lf 614411) (lf 1008906381149601846) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 136354072559706) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 8191246158425383026700) (lf 14698569875) (lf 14698569875)) (lf 2105581)) (node (node (lf 7674638256168252833928) (lf 11543085080) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 100063074844726) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 999900282413105174) (lf 53332690034775) (lf 53332690034775)) (lf 3227943)) (node (node (lf 120409073868947) (lf 126454307012636) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953868503918561476612) (lf 1008918474234003532) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1062977070777794724) (lf 999900283486847014) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3375457))) (node (node (node (lf 1597575) (lf 12214951990) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 123157516910646) (lf 15235080355) (lf 15235080355)) (node (lf 8117504253868195217548) (lf 7231790286609372577804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129722695761)) (node (node (lf 112711552966797) (lf 116553870213131) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 8043618180232095678508) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 8191029990041315360788) (lf 47834326425623) (lf 47834326425623)) (lf 3178761)) (node (node (lf 1220629) (lf 1026915279751708696) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 7822338323837052616762) (lf 1531963) (lf 1531963)) (node (lf 53332690051105) (lf 828753601236353050) (lf 53332690051105) (lf 53332690051105)) (lf 3244351)) (node (node (lf 85837127663780156267462668) (lf 819740898383806492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907840311429) (lf 1035951066443415638) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 1071965575314260038) (lf 127008828350631) (lf 127008828350631)) (lf 3244399))) (node (node (node (lf 4630683653) (lf 15033491552) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 704576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448523) (lf 8781325796003048243212) (lf 14027448523) (lf 14027448523)) (lf 1859763)) (node (node (lf 1695889) (lf 116557292945492) (lf 1695889) (lf 1695889)) (node (lf 62125695672337) (lf 8265060173910305767468) (lf 62125695672337) (lf 62125695672337)) (node (lf 12765570287405265141786) (lf 7674755343157132083220) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293455)) (node (node (lf 47830836387863) (lf 112155958018072) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362559543) (lf 9150593969139103825978) (lf 4362559543) (lf 4362559543)) (node (lf 15101206689) (lf 8560226083593100328986) (lf 15101206689) (lf 15101206689)) (lf 3260743)) (node (node (lf 2214846487) (lf 85767678853148) (lf 2214846487) (lf 2214846487)) (node (lf 15637995717) (lf 7231754255613330292744) (lf 15637995717) (lf 15637995717)) (lf 13282196226605860044900) (lf 3539321))) (node (node (node (lf 319495) (lf 94563771711499) (lf 319495) (lf 319495)) (node (lf 10994520702000933650442) (lf 119860995244116) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12396716473473078771728) (lf 7305658327697637818380) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 136356019617974)) (node (node (lf 2214731785) (lf 1026940568519524363) (lf 2214731785) (lf 2214731785)) (node (lf 1466531) (lf 1026915280557473836) (lf 1466531) (lf 1466531)) (node (lf 6510321741) (lf 7305649325995941199894) (lf 6510321741) (lf 6510321741)) (lf 3277083)) (node (node (lf 1261021641035644936) (lf 1117012562409111576) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4765294659) (lf 119854284357696) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 891813892027105312) (lf 1859747) (lf 1859747)) (lf 3342673)) (node (node (lf 1318945) (lf 8043735265026314502172) (lf 1318945) (lf 1318945)) (node (lf 1044949476048404616) (lf 8781325793804024987656) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 130857723052202) (lf 136348502523915)))) (node (node (node (node (lf 548875) (lf 10470088732) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 119858310889516) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 1071957875511640072) (lf 44535388872717) (lf 44535388872717)) (lf 7584210991)) (node (node (lf 1663115) (lf 1116992772206690358) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 126459138850916) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262509879316) (lf 8781559983183671934988) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 909407)) (node (node (lf 3422724115) (lf 13690830872) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 8412724203990356328502) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690001951) (lf 7674728322658879438870) (lf 53332690001951) (lf 53332690001951)) (lf 3162411)) (node (node (lf 8043618171440365453450) (lf 6862963500321660567580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295802051) (lf 9150611993433217990732) (lf 14295802051) (lf 14295802051)) (node (lf 57731273252903) (lf 7674737338654227218470) (lf 57731273252903) (lf 57731273252903)) (lf 3514795))) (node (node (node (lf 1335443) (lf 524295) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 12482773050) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898083468) (lf 8191020978444014092300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577312605488510992432)) (node (node (lf 7527046286980775231620) (lf 123151745286155) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 918828887084367916) (lf 7449468967) (lf 7449468967)) (node (lf 12618104419007622332438) (lf 7305631310497920057364) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293449)) (node (node (lf 10182728842672787832836) (lf 102258876825624) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816351084699) (lf 8486421110491804434490) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457250336) (lf 828755800259641370) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408193)) (node (node (lf 86322065875085) (lf 8486322014807327686684) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687883331) (lf 8412724223781565628506) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 1071978769453793374) (lf 135805189808295) (lf 135805189808295)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 15435874315) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 15435874368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 828747003226963980) (lf 13893198023) (lf 13893198023)) (lf 958565)) (node (node (lf 1302663) (lf 1026937269984591883) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 9150503889449974857772) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 120410684874907) (lf 7674539171474529533974) (lf 120410684874907) (lf 120410684874907)) (lf 3162391)) (node (node (lf 84023517546408279848181766) (lf 112157702848536) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 532527) (lf 112155958018112) (lf 532527) (lf 532527)) (node (lf 6913040483) (lf 6493992592248802672672) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 253979) (lf 1035913683047809052) (lf 253979) (lf 253979)) (node (lf 14027382921) (lf 6493920521460625080328) (lf 14027382921) (lf 14027382921)) (lf 16712016103) (lf 3391869))) (node (node (node (lf 1368199) (lf 1008900883859898412) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 14227996756) (lf 12550791339) (lf 12550791339)) (node (lf 15101206673) (lf 7305676342096147333132) (lf 15101206673) (lf 15101206673)) (lf 206716307161204)) (node (node (lf 5436088337) (lf 123152819290123) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 7527109351664846848054) (lf 12282388627) (lf 12282388627)) (node (lf 6241755165) (lf 7305658333195195957270) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 50031738724379) (lf 1035953265466703896) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 125351842578496) (lf 13624713411) (lf 13624713411)) (node (lf 59930162274341) (lf 1071957877122252832) (lf 59930162274341) (lf 59930162274341)) (lf 3490133)) (node (node (lf 53328528777241) (lf 981870486714236956) (lf 53328528777241) (lf 53328528777241)) (node (lf 12175256455500754599946) (lf 7305631303900850290696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7584194661) (lf 1138712)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740897712504843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 11543642156) (lf 3422871587) (lf 3422871587)) (node (lf 130306155323595) (lf 5534689831825006821388) (lf 130306155323595) (lf 130306155323595)) (lf 16040911055)) (node (node (lf 81000833945388945089052676) (lf 102260353220619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 136354877866086) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916741) (lf 8781650055176219508748) (lf 14295916741) (lf 14295916741)) (lf 3162371)) (node (node (lf 12013707411) (lf 15033171992) (lf 12013707411) (lf 12013707411)) (node (lf 828762948696850582) (lf 954865381221597242) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6376054815) (lf 8560181045397803286550) (lf 6376054815) (lf 6376054815)) (lf 3391789)) (node (node (lf 18143888236557) (lf 774704903586414620) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295867589) (lf 116555749441620) (lf 14295867589) (lf 14295867589)) (node (lf 108203214782563847118798886) (lf 8781587019075087368230) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457381))) (node (node (node (lf 1089541) (lf 13690830855) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 119859250413626) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 6272568601973985820684) (lf 6376005711) (lf 6376005711)) (lf 974947)) (node (node (lf 385055) (lf 981896874993221643) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1008900880973955116) (lf 16040468655) (lf 16040468655)) (node (lf 2040033) (lf 828753600833699860) (lf 2040033) (lf 2040033)) (lf 3244301)) (node (node (lf 14295408787) (lf 1008908577555300376) (lf 14295408787) (lf 14295408787)) (node (lf 102816283967642) (lf 954865383100809274) (lf 102816283967642) (lf 102816283967642)) (node (lf 17248821471) (lf 8781415875692177211418) (lf 17248821471) (lf 17248821471)) (lf 3547567)) (node (node (lf 121506840682645) (lf 7822257242551085383708) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504854511622) (lf 1026940569324912730) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076843046387410583718) (lf 8781695128555888640080) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 1138800) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 13690912844) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 8559982881516640485388) (lf 16040714439) (lf 16040714439)) (lf 8121147479)) (node (node (lf 1695903) (lf 123154362794070) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 8486457131592242069548) (lf 97318457409680) (lf 97318457409680)) (node (lf 990912328639266970) (lf 828750302432985110) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293463)) (node (node (lf 100065692762246) (lf 125351037157400) (lf 100065692762246) (lf 100065692762246)) (node (lf 450607) (lf 112157702848576) (lf 450607) (lf 450607)) (node (lf 15504023779) (lf 7453232291282698944544) (lf 15504023779) (lf 15504023779)) (lf 3391821)) (node (node (lf 778271) (lf 918820091662532636) (lf 778271) (lf 778271)) (node (lf 15638077637) (lf 6124994647185017716744) (lf 15638077637) (lf 15638077637)) (lf 16040960203) (lf 3506557))) (node (node (node (lf 9739988966106397196292) (lf 837769590141796363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 15301640278) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 7453277316283856453644) (lf 6107603027) (lf 6107603027)) (lf 141303956185273)) (node (node (lf 11879456909) (lf 774704900767711256) (lf 11879456909) (lf 11879456909)) (node (lf 12416606357) (lf 8264979114614571089974) (lf 12416606357) (lf 12416606357)) (node (lf 14832853149) (lf 828755799991205910) (lf 14832853149) (lf 14832853149)) (lf 3178785)) (node (node (lf 85232590957989897410068490) (lf 102265050841116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 8412670172889455689804) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 828753601907441700) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490135)) (node (node (lf 87045020344130017658339344) (lf 981870488190664732) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14698520779) (lf 6493992579054663139336) (lf 14698520779) (lf 14698520779)) (lf 7315693613) (lf 4295163915)))) (node (node (node (node (lf 1335429) (lf 954848892238331932) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 112162400469046) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 6124985642184786214924) (lf 121509793849485) (lf 121509793849485)) (lf 62129856946257)) (node (node (lf 112710479126669) (lf 1116994971229945914) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 7822239236948668891180) (lf 3288719403) (lf 3288719403)) (node (lf 14295802005) (lf 6493929535256949604372) (lf 14295802005) (lf 14295802005)) (lf 3318163)) (node (node (lf 14161207443) (lf 16643981336) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 1026922976333267002) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1008928926708908190) (lf 8560226081394077073430) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244337)) (node (node (lf 33537319477261) (lf 8486276978811053899804) (lf 33537319477261) (lf 33537319477261)) (node (lf 14295801989) (lf 1035947767908483158) (lf 14295801989) (lf 14295801989)) (node (lf 131407277777063) (lf 8560289146082511536176) (lf 131407277777063) (lf 131407277777063)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 1106006) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 12483166266) (lf 15369347237) (lf 15369347237)) (node (lf 7449731147) (lf 7453160222693544607756) (lf 7449731147) (lf 7449731147)) (lf 2023651)) (node (node (lf 1187979) (lf 1026932871938015243) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 1116987273641459756) (lf 1450033) (lf 1450033)) (node (lf 12765570287955625001034) (lf 7453277320681902964756) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162383)) (node (node (lf 14295408773) (lf 119852807749656) (lf 14295408773) (lf 14295408773)) (node (lf 4094124061) (lf 8265123232001670463546) (lf 4094124061) (lf 4094124061)) (node (lf 15101305041) (lf 909828290133966874) (lf 15101305041) (lf 15101305041)) (lf 3342661)) (node (node (lf 990878240020267148) (lf 8486340029205837201436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843527) (lf 666609718516678668) (lf 15503843527) (lf 15503843527)) (lf 62129454243941) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 819749699241558060) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 126457528238156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192781) (lf 8191075021639542636556) (lf 62128917192781) (lf 62128917192781)) (lf 7986667575)) (node (node (lf 1140957193) (lf 7516897291) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8412697176895033917484) (lf 1466419) (lf 1466419)) (node (lf 6241869909) (lf 8560009908611962896406) (lf 6241869909) (lf 6241869909)) (lf 3522841)) (node (node (lf 13745439023113) (lf 1008926169741606936) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362477601) (lf 123151745466432) (lf 4362477601) (lf 4362477601)) (node (lf 1892579) (lf 7674638256163890004000) (lf 1892579) (lf 1892579)) (lf 3211601)) (node (node (lf 10671579287) (lf 8486421093999130017820) (lf 10671579287) (lf 10671579287)) (node (lf 1908945) (lf 7305586267904576503816) (lf 1908945) (lf 1908945)) (lf 16040681643) (lf 3408255))) (node (node (node (lf 1138699) (lf 954863185621057590) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 123159932829786) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698586323) (lf 936849886958714892) (lf 14698586323) (lf 14698586323)) (lf 893021)) (node (node (lf 14026940553) (lf 981870486713761816) (lf 14026940553) (lf 14026940553)) (node (lf 12349489300) (lf 954863182198341686) (lf 12349489300) (lf 12349489300)) (node (lf 14832804045) (lf 8560081966206000955414) (lf 14832804045) (lf 14832804045)) (lf 3195173)) (node (node (lf 102814874558611) (lf 10469687324) (lf 102814874558611) (lf 102814874558611)) (node (lf 8338874188302428700867) (lf 8486484170782192386124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062977070778040516) (lf 882806693175001126) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473755)) (node (node (lf 123705863954589) (lf 1008892085954936860) (lf 123705863954589) (lf 123705863954589)) (node (lf 8043708269824413548682) (lf 7674593206973476683784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1941677) (lf 5771558919))))))
set_option maxRecDepth 524288 in
private def p26689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e143954707855a019c0e78eb31c661c1c3dc87269def2bd41a58b029deb143456c47538e5a1d4a370c7c90dc13bce04080e304f6010c04a4ef1811607847754eef83b6036a388c21b04891afe3888266817b02f431286bf0f921c6c1684e758a8e0812362c6c50179012e025806b1ce937c60278df09c13013c7044eed820a112406d4eeb820a01f622580da804b009400f807c8d431a8404c4eb9934a0d344d946d3856e0b6a361c063017a018c36187b90da63ae40a54ee98c4a1192773c7410d4d1a7e03180870d3e3b22360c0bd0e9e1b02772c36b07dd395672a80bc9dc70a9c7194ee18e861d3e3e5874e9dbf023415980da9dbb018c05e86bf0f921a9c03c80071c691d1605e86bf0d861f243dc86a70e8a01dc00483b29db702f435f86c30f921ee435387450766002403c4ed980de0ad406d4ed5839e020c76a4ed78fbe1a42385c3090e153b560888ed38612395a768c0c705b53b3e2b482449d9b00e404c4ecb81d210ec34e4ec98866018c1b583b49d8f018c1da4ec581d211042c7869c9d7f3afc05e4ec38eba1192760c6a101293afe36186ab00f11b2636480bc829b018c0b0814c9d7b030c75dc0d505ad3ae618382569d3f14a474f4eb78d561d8234ec0630d393a560b08e949d6b1afc05e4e359c6a09223dbc7d10f6e18f250dc34b14352bce1a68af29d5f018c7574eb3865a0d6238fc6ab0e3d3ac6073807b80c601ea757c03d00e93ab60b080e705421c2a755c063007e01da754c35f05a138fe29484668e17018c73087850e16091c00880071c7d398603186af0dae398272ace5504991ca63d487289c8302f472081fc9d4f030c06a82da9d4b0d4c4484e45802e02f4722869a8e2b1e1438a4ea380da078c0aa473d8f721cf23a5c72d0e951a8635080bc9d431b0405e4e47865a02f472381708a9702f42a584629d3f02f4233854b8a961afa398c73106c53a7673b81f69d371aac35b4263865a098a74cc4dd08f2141c26047b180de1ec274bc08504c53a263268e889d2b018c07381c703ee052c72c86f89d271d9c39686bc9d230ad416d428d81ee0a341694e6f811203dc1468e6e8e631efc3984e8f845e0c0a746c2b504ad19b633686850f7a1f443e7466f8c9a19ba352c6a50edd1ec615a87b09d171e2c2964e898ca619b2743c7df0ef71f443bd47bf8f821efa363c6c701793a163bb878f0fc5380e32686530cdf19bc23b84df0f7a123c3b5c7d10ed51c3e3878e0305953a0e2e08dd89c5b03d47164e81889a036a73fc4590a3d1c4605e8e450e2139f63e4870e9cf708542c9824e9cf31ee43834e778df21aae3dc86aa9ceb03cc03e4e7382c207da72bc065017a395c0a84e718206151c105471d8e221c7416646b58f961ad2718ce31059939be02a80a89ccf1f2c3884e559caa1c1a727c0671ccd1c0e0e28197017a025c350c6bf0f921aca34fc74b017a1a8436446998e061c2c34c869f0d4e1d247274e6d8d8602f234ec0bd0d7e1b0c34c869d0d4e1d14727ce4f00f139ae3dc87449cd31c2c3c287489ccf08541244e6586d612a41dc4e638222394a730c075000a052a728ce5101791c763e5871c9cbf013403e4e5d811e396e22380da9ca7394c05e4e598f721b4a72bc6d31cab1ee43614e538d8a37f40a54e518d8e0b3c391c69f0e45393e00483b49c5b02240da8e2c8d9f1f243674e4d80ca00f407381611c5f01d405e8e2f0d4d1b9e3d486e69c7738ec3814e4b839a052a724c7c90e051b8e3e586e28e831f243a04e478dc639163e586c09c8703b40fb80bd1c8338bc37b418d8116063236ac6d50f521c2271fc14b00ea38f63678e3b8f921a9a365c7cb0d9538e634f870a9c6f03dc16b4e358e1602f434f86c68323022c0c84e33842a091a0c8c11b032138c605e871b1c5f1f2435f4e2d80a602a23d8c21b04ad1a8e35187b09c57022c0c84e29844a089c32546a58d4a1f12713c4e903de14b2712c09f085d388e17182fe9c43087c01a4e1f843a01541224e1d8ed61f443c44e1b8c9a19ba377c6ef0edb1f043b647798ef21f7437546dd8d4a1b7270cc0590489385e3ee87788ee71f743b94e158cbe384e0a484ac85930b240f983629c2313fc30083a308491f6e2fe84f507ee10923d7c6910c5a1f6c3ee87ae9c1f19ac706c52b0f171efc3e0878a9c17194423a848c9c1301ac07e807c9c0f13ec103453b86ea14ea702c7031c071f2438d4e018186031c28f4dff8e8e37f63d486d49bf70b9417e4df9819a034c01a47958bde193c2bc82218d0a1e543e087d2843f087c110864a9bef04642444df589f610aa6f9c1dd0a3537c607d8def80d601f26f6c1130281083627d842e840f083406182069bd718143464de982020b6a6f3c7410a971f243ae4543856e186a29dc08f089e0ffa299c54b0a861a3228ec53b0a661a3228cc51d01ae14626f2c1dd0a7a112c28f4de3848608ec01a4de18a061a326efc4bf1bbb1a143bc87dd0f99376e11182729bb3193433685731baf1ef43c9c7d10f25375613e87198d0a1c643d987d49ba7181427d868c9ba316b46e0446f8232048c0dd446b88d611bc06d4dcf8f7637363ee87da9b97193432b866e9b930d0c1a28abc9b8f27441a089a09b8b120424180349b8717cc16286329b83088c15c825e9b7f13742838dbd88f212fa6ddc2c50be609f2335c64d0cd5) (q (ReplayFast.packedGroup 6 0x3f7623f84a29fb708fc1814fd985ca0c0a7ebc4f50ca615641fb84d10bc6181c28286909fab0e8c2c24fd385ca3f4613683369f9f14142694fcd8ab2178a7e5c4f507ee13427e3c4f71f8d3f263c4852a9f8f060c2694fc58a12130a7e1c76f1f831f1470d4fbf88ee1df47dec76d091d3eee3298e1a9f731cec3af4fb78f7a386a7dac1f50a613ece22f84138be2104a7d8c55d0ab600d27d1c4e91f453e6e23f84d08403137c7cd41ff840207fc06d4faf827a0c0a7d6c2c504fd3eae13685e49f5309b41984fa784da3e9617283309f47020c040834303e206927d0ce991f3f1df47cec7bf1c353e6e23b84c49f33019c3a48e6b1c7239b400682489f2f021c21f878e9f2b022407a80da9f2713d426b4f9180ae02aa668c1d3039e075c6684209820608227c7c6b50e853e361b58ee7876a3b9c03c407d83ba040c03e47cd80ca12a43e68dff02a13e2e151835f06b13e2601f8f8781d201e27c2c55f0bc53e0e151835f0d8e1cac1ac4f81807e0ed47bfcee700ed3df60ef811b03113dee302842c9ef318842c586149eef048417281889eeb04540ec81a903113dce12282e705fd3dc60728045081e026278fc5fb1e3d06360c4818d0246134238ec27704261c72726c2a7042a0cb41848e4c9edf076c1054f6d820a0b5a7b5c03d00f13c262b38f089ed314d47b3c44b0a413d96018811702320f047b1c5a30b52192a7b0c4bb0a453d7e04481be9ebb1404346437982263a8a1bbc37906ee192a299ce2d036a0a3c29946bf810a0aa435f86c9002a1d2c1d94e47810a0aa472346bf810a0aa419686be9c7738ec12445338a66081a7adc477097d39a671d8246849739a41254f5985c60bf27abc10505b53d5622a83c09ea7065c0fb4f51886e1e3a7a7c0f705b53d3601c80769e9700e420780771d36025a7a4c1e302b53d1e2fe85e89e8b17f46f04f43803a37ba7a0c5590afd3cfe26e869a9e7b0adc16b4eef80da3bba104c53d04113cee27f868c9e730cb415486e11cfa3cdc00882669e6f0cb40e781709e6b0bac19b4f33845e0a62798c61b1e5f157c2f44f2d86ce0eca795c5ff05313ca6396870c9e4f13ac3424f25849200541da4f2385421634790c6230c293c7e2ac85e89cd339a41db4f1d8abe16da78dc11302a939de73b81f89e33103c04b4f178cf60c9278ac21f04893c4e25481509d871e3c7614f118dee07ea787c36d07813c3617283369ddb16241e04ee5864e05c276ac6ab00f13b360278dee9d97163c763c36707693b162ff82949d6b115c06d471d853e1c741324ead8bde1e92754c75d08c539ee2fe868c9ccb08842bb470f810a09dc109870e86e70dcc1b8864a8523015414884230159397e0e8878e9c9701dc71e8e4a809b01346f74e558f9e1e342954e4d84ce1c4c73c8246863f05847254317862e190c18f4e3f849a39a41da46c380de1b0a387c29f0e1d1a8604086a09c6b019c71a4e0780ce3952381c0e10e0537260438eca9b8f0a84762469f88761a7a34cc0690d3136ee0e38e4c84c7021413147dd81d6118a3ecc4371c7d1f5e1518ea88fab021c77247d3855a3b523e8c0691cf51f3621e8e648f97140c70347c980e23bb20a6c1c702991f060e38eac8f7310d476347b381023b3203cc06300f101de03180768aeb193c2ba45778c9e15da0b8c08302e1091e03382468133020404c4265810a09920b9c08302e505de0418176876b01a41da4095810202521f6c08707d90ece03483b2877301a41dc43b780d20eda0bac08302e9092e033824a849f019c127424980ce0922126c067049905460328150829f01940a7414b80ca052a1f5c08707d5025e04080968137020404d44918ca2124224ac6510929124e3288492891f19442474267810a099a1f7c08707dd1236328848c8f5b37246e347ab868236ea2bcc64f0af115c632785708ae7193c2b947a980da397a3bac7c10ee91e963e887cc8eaf1f443ab47178fa21c5a376c7d10dd91e7e3dc879e8e031ee438046cd8f721b323c7c7c91d691a5e3e486968e9b1f243d247378f921d3239ac7370e691bd639b86f48dbf1cdc36f478d8f1e1e323c0c78f0f011dde3c787768edf1e3c3b7475b8f1e1d6a379c78f0de51e763d9879c8eb31ecc3ac47978f661e5a31ec7dd0c791e6e3ee879a8e5b1cb43d647a38e5a1e8a3b3c72d0ecd1cfe396873e8f0b1e143d547a18f0a1e8237dc7a90df50b863e582e0802f1f2c00b473b8f961cea37fc7cb0dfd1a163ec86848f9f1f5c34247cd8f9e1a123dac7cd0d091c963ea86848d371f4c342463d8f6a18f2170c72505c1005e34d80168d2f1a5c00b407581ce018c03a4ee380ce3b8a725c11100ca392a785c1c51e153a360378e8c87ff023c1ff40af811202ba056c089015937460378dd084af01bc12b425f80de097a12dc06f04b50966037825884bb01bc12e4273811a09ca6edc08d1bb5056e036815a8157022405540a9811202a20aac06d02a9062e045818a8313022c0c4418f8116063a6e0c06f1b813a7637c81f68e1f1c3c13240759d3a01d2785c083021a06540b84f098aca00d2783c11302af01b40ab4f058d2a1a320acc06d02b13c0e30282949e030a8c076835f05953bfe30284248a8315042a4868c9dfb077429c82049df714e410343c180e20f0277cc53903ba1482759c0c70a4138ce2ff82968e57) (ReplayFast.packedGroup 6 0x41d6244864a8e670d8c298878d0e653fde320864906413f0629c820a9f030b141a083629dcf195c25587771f81393e0ce80e1012d151632284a28a7f151429f868c8f830c243e04e1d84f602626dcc5570afd08d610882349b6b084412345958c1216526d9c4a9107d30561538e4e979730542048bca9ad7060c85c4d6789be4142691c66b1fee1eea10cc3070649085e10c82170c7932be2ab85808e07020c381470b8e9e1c122dcc2ad0e1516d62dc863f0b692fce0e38c1697c7071c69148d78d9e052a463c15f195d22a63298690910f0fdc2f14879899a147a411c605014e10ba3fdc36b07d5197e279868c882f1fac18e84170cf6208c41880cf0182082c32f81f5108d197e0368cd7029220fa20bc4b50cbe1fac3fd81491152057c0b0841708b601c403583e70702221c43c831d10fd21e623a84910ed61e2443c4887863a221a43cc4e50a591fee45487eb0cbe057c0b0841708b601c403588d7096a0f9c463838109ca14b470e84948cbf22a406780c10fd6082c20b845b00e201ac43c8be302c612d41f387fb0702359c32f847520fe12425f1c0d3019e01b45f14bed802a001c7734879819e03043f5820b01a601b443c8be38a423372454c8a900da01ac06780d30a422f8a454c7eb17e6052445488d71ad62fb25f9c0cf0182082c069806b1b6614845f94db38fd621e618e887897a301b40358bd09b5319e43f5431d8cc60c8c18e4d9b86ce3e02656c71f0599328639d838697db033c060806b03ea082c5f94bd199422fb45e8806d00d605745ed4bed80da32840358bec994332b40b08163194132b6656815f19ad054612786d502a135ae06980cf0a41346e27a8e7a9a2305846b5488980da01ac5f1888917e52f5606780c1041522260ae8bd48cf3211c0fa8830882f1fac06780d30a4236a40368d9b082e431478e888920ea236a20bc0cf01a614843f58da91b3612d403580c100e201b401180190cf236cc5f18d151a3a0f542388d11007e082c66e80e702c63e346538d1b0282105c6f04db3864635a26cdc0d301a201c403785890c3636666d98d991b22162c6cd4db39b7236cc2c68db49b73163c2c98db89b5319ec1ef8da89e3b01c403786611e394316037806d062d430e27b8183037521e644381f510f143068608e149acf235c0fa88a8919b034406082da85a70a0c16948a589ee1a323fdc7fb119a07d44524c0780e201b40358d01180e05846b34d698fd620fc0a48822863b01bc03682e306393026036806b1a0a30240b08d68a1831dcc3c350bf8d5a1d1c1d9800900ed42f62ef85e10b613e2e0e48f8a8d331a6412450bb8c8a192411650b985d60cca85bc1df02a942d610890b3855e0922858c4631dab3b543b050af8abe17aa856c5a1206142ae06b80c7041542a630b855f0b61429e20e90a586de0ffa851c1cd02220542850c06503aa1b1a84fc37d0c95427606080bf06de016c01a509b899a14ea84cc2a7049d425e08f815aa12b074c0a85059a0b21852849c06d02aa00a406d509180de096401580daa11f1ef43c985708ef31de40d2508d8caa19aa845c3f7085941e62ab90788eb71d6c3cc508985d204dc181508789ba142425f42978c0a029c14b508587220e8401a40af80ae02ba797c08f011a3cba841c2bf0c5d38ee71d8078a10319342749056a0ff1da483ec773095941ee276812b1fe541e62e6857ea0ef160432382fc987741dc6208403187541de20384091a1d41d60a48d06a0e7192417f5071a01e14b282fc4fb011e02242fe905ea0df1dbc246506d89d6415a835c503085541a606680cb011e02343438f30918317e446050678c3617aa832c7a520c71ef47445061811e023478f505f88da10aa438c08f011a17d478f8870a0970224046860320954176044808d1c65416e044808b0a0204f40df50598f0a1b1a82bcf9d0d35415606680c9011e022c29084d4a0a71a6c3df8fba9183023c04685f71181414623b848ea09f023c04584f308fe135a826c68b03793e3621d8f8ca09708fc14c5049819a032c047808d1e633cc42f346318e4a1a8c31848c19e3e2302823c5c510ad41162f887cea087142426050418d4a123a7decfbd0d353fa67f4848c8cdb1934336503f8572088c12c503d9d5640ee71e814aa0730ad4818503780ae02b2115c2290456192a81ac77b0f1214b2819c085053e1b1a818c21b04b140be08082d2a05b021c21e878ea0570ab40eb8e6ca053084411850278202077406d502585664092767c2751d9d40961419023843a09ca810c5ef1fe9375e2e285791bae19aa80fc4070806309a80ec62f20371a8c3e14f7f9efe0eca743ce87098140662f585fd07fd405e08180f51859405601c8407012d404e25e83eaa023073408881709d6f3adc232500f8f1a1f3a806c53b0bfa1792805c10b02223062804c1211c55401e00b86a8a00b017401a50038ac24006332864a84270a7c109827704c93ffe221858b07693ff631282d085bb077c08d815a851f0a3c07b80ac85ab0b7406282d49ff7140c05381c09ff311642a14ff79b9a1a424dbc9b706862c5a7fac54f0ae53fce23a848e9fe31e343f14fef822a06227efc5f51fbd3fb607c84709fd7191c2c24fe98ede1f3a7f3c6930d193f962848fe389ba14b2786c1831e193f863b587930ae218ec2464fdf87061052263c513098d))) (q (q (ReplayFast.packedGroup 6 0xa6414a809d0da53c36326906c874f09b478691ef0ab217fc13685e9011e17940538503074e0a5c1fa8299056e08e416d80c1020200d40bf81bca3df15642ff826d0bca17a422983ff06de08fc2c251ed8306135a709c5131c2547ae23a8a72a3d311dc23a8b5c9c2711e47094e858cba3a1434851e7864a0bf28f2c1270921478e3a7875e9d0f197428984791d0e1a428f0c0c70a45477e3158e30a1cb1584872516ba2d600d28eec4df08ee476e28991549d0b3a1425651558f7a1dec8aa84c0a3b303bc76151d782da3e828eac4e514cd41f683e87baa3a71c5c3974e939d26118a8e8c26104f9473e1928dfaa3930c8c8e451cd82da06ea8e5c35d0a59472609e82fea38f0d048cb51c5870215da8e1c5090a1a2e8277ac5091de94706284850d12a545f6284917ca37f0eec1bf4eb580e23ad28dec16d1d3146ee0c183328eeb11e428387751d3146e63b787c51f753e8632b8fa0a36f46cc13e50c1a18214aa8dac0d708e146ce1308fa4a2db45b46df51b182ba14b2318c2c5068218c27cec2c514911df627286531f3a1df4821816d21e546be1918e22a35b07d483851ab8272090c18151a98a1a44f28d3c057037d469623c85071c29468e842857ea3430b1431745838742160a8cfca11058a292a76bc7a51dad46768bb901b2119466e22d85050a5546662ab8582a32f07d41b14e0d9c1a386a8cac1bb037e03d405651938aae4002821c477208546462f9866ca247140c30080a322450fc622583f10849463e2288520a31b461c198518b82aa0c5a82bc64d20ad0cd61998335011a461a8c4c08b011a0cd28c3c2f105e600d27afc08b1ebd461670d86590cae2c028c1c20b037946060dd81bf01ea082a7e4c5071f9236fa731c0651cc545fe2869143115145f62868b5ca2f7144c4545179a03a3a228bbc6090b8618b28a0c601228145d62868d22a2e705b426251718f4a1cbc1b1516f8a1a389a3bac77d0eea38528b6c7750ef944662749118973b14245ce516b8cca158c32551698a2614245d55167a2ce2ed42718a00a2cf137427489f8874b13fc05183a5085d45968b28b5309c22d8a8b2c4dd09ce2d428b1c4dd130145864e484dd13952e962898ba4a2bf3a2c70d515d8702128a829c64d20a52e165c289e309ce28025c2c4ef09d22e224eecb8509ce13a44ee515b89de260a5c2cb8509de27ea8acc4f308fe017402c84a2a2af1df47e2915582da0cca5cccb9909c22de28a9ce0d1d1141be2fb87a48f3341bc3cc4e258a0638928a3d1470cd545461c18fe0a29f12a4617514d8f421d228a5c50d0d21452627587248f371e6c3dd4e838a9e195474150cb8702432a7f4c6511fd11d6e20a875b0aed427e1bd909e96eb11cc24749e9a2922dd44ea84e713d12dd627484ef16e9452627584e509da276a5a6cb4d09de2712847c5f5211d32662869070844308842b94c7b992631ec3158c98a28f1ef43bd8dbea28b36fc4b051439fe214aa5cec50d1739449632b90569f931dec7e447318e62386a6eecddd04013e7e3298f9f22711f862e1913d224a1f82846c5c3211945061cc9078a27f077c08d818aa277171431745cb8b96155c89d4fbf9f7e44e26dcc5cb1b7144f632d86090d2144ee33085b0a27311dc8434ba78a262e9a89bcdef07cd44d60788ec2a26704ac33751318a621e2e3c58e88a25f0d2c59d512d8a1a14b2895c5cf0b6544a61cc8584a24f0e6c21743a7874e09042c251258f7e3a22891c3a7085d44862c78d22a01f07c4807511f8bde1a1288ec2b305b5446e3de866aa23307c40d150b181d642c27ebc5fd1fad391e0e78e46a11f170484745958cb6165285fc0eb217d3ff60788ffca057019c81547cd83aa1f327bcc4431ef13d9622b8f648d3f03ac34f50db8bfe436a7b7c1011edd38760218e1ca11713d48455117807a40a278cc0e51e31131e23c84c69f8b13747e24f4b81ca3d2a131c2a904c51f6607787d88faf03b43eb5115887e0fba889c43b0fa91f4615587d0a20f13dc883510189e64402871c43321c521e60f08878a223078485c4bd58a922f52727c0411c9d208e2818822a21f0adc6f4510d83b6055285bc11b216d40862df90208413077410447b381be1eca7e6c5fb1f9943662cd90d890e317e44384ddb8572376a885c4dd09ce22da884c5930d31441e0c184d4a20b116415d80daa207117c29546a58d4a372a880c18321cd1c6610d825684ff1c6413f50ff856a09723a2c7450006003c7bf50fd8436096a87dc5ef0ae143e62ac85fb0b01406680c85e4a1ef05842dc50f581d21a62879c2e5066543c613b8f008d332fb434c5099842a42624dbc9b706760cfc4e250ef86760cfc4e350ed89be13b427589d8a1d719942ab85b0a1d3087412250e788fe134a7f7c1e11fdd43962b180349a47194c69150e386d2100c1f550e18246133c71550df809215b41c4487988a221e286ec5fd0aca0fd42f1437d811e01b418a83131c52192c1be8034a1b709b414a50d98c7e191471490d7856a096286ac0570151434e2fa8570a11f19542a7908f0cd51e1e2a787890f0e1e4c6e685710b161a42868c5f51bb142ce2c990b28e03140c0e042338d6e1c0411950cf89fe128a866c1ab0155432e239848ca193137c23b848c9b9f1a446e78e1aa01f403c29850c78a6a12ec28d50b9899a062a83fc5350a41) (ReplayFast.packedGroup 6 0x39c7394cc78a061092662d01f1989102695c8cc7081230b295cc40f080630aa95bc32d04cd4ad61518ebe9dab03ac76a9266a56705840a752b188ae47c42d680330781042e0858e52a55f01741d552678806499a956c2af1db9403e81f903905311cce1a184e90e653c361a1900e96f33c345bc52ab86960d3457b504789ca13a44be4f0d9e1a07d40f789789e1b292c0f6898296f3245c48681f111e9239627684ef16f122f632b8f0c9173117c2984827a0c2209a379c6011171068e3e786f3034522e627f83a32469212e42588bd09ba22e2425c4e109ce2392413c84b208e209a954c689230542be278868ca0d317fc797485d811e0234857482d8c86191c2d8482790ba209c33185bd064641a433e4827904e20d48c4834710593cd6046808b1e69403e274900ea54f30742b68c26a0cf148427884d6819b0334065808f011a419a952c19703f1471673583b4a2c311cc31d91c50f5d151627f83a30a8a3f52659ccb319ad3eae8b084e909c62d8a179c559006209b41798fab1e3e0cdc229818707fd436e13690db25470a6407b80aaa54337ec90b8059253144ee2f7913aa53f13346f94dd78bde375a194c32909813e463a08738884310847c84eab81d63aaa05ec0f101794a763328320a53717fc2af85e4a53309b413882449fdf36241848d089f273e4c7f784d09fc33f8488d52978c0608fc65745818c06160294ac12723f548e622c9238a20f0fdc883529388b211447c2529183c20cca81bd1f70846180c81b4bf181d203b40788bf0a51f14a40fd471f8e3e3aba946c5091151383e32b85071c1d367e2e992831b3d1ebe28084a28cb716fc304865b0f5d4a2e156824ca5130a842c792769c7f163c1568e3e9a6b02140418d34a213110c884528781be01e2942c1c901de1b22897c65109da1e925b0d12f16c14a0e9418a93153216fc54b501ba03618ca941d2831522170c54752838b82171454a4233808609ec1198e1c8e431bec39052818072025293fc11102e549f611582729c9b114426690a48e3f1c7c1654e418546390264fc36b08760ed25ecc1e302b12f3e64f8bd9179d312e0428083189502f615280bc8e1f308c60e870f184127f660b8c19183e393461042d1853e0b4235ec73f0d7924064fe890103ea273a93dc2230572095a0ddd18103b606ea93cc0fb041542d6227837507811e8e2c690b50e1a1e8c2e452779f320ed493ac00f002a38d2939c2b71da2150a938c5f30c2949be22284390a55439e2fd90e6a4db1a1c14a526b87ee3e4a934c2bd04b932b60748cad00f13f8e2838fe2a4cf10cc232526582561252931c64f0cda18dc1105261827a388a8e4c2e32391497e1fe84d0a4bb0cfc3d250658c9a0cfc2779064a4b71934277834320c9496602e92149fdb10647f646918f121f7c29586210d21490e9218fbaa1eb0a8487a4e5b83b2022c0818e5a9dd303c47745257835e062a75fc0631d7d4956714825aa1bf100c86f500d86ea40342af83c0a4a710ec1b583b2a4a3046c8884f1383aa3c4a64fc16302c2327a873c5590bc9337627990e6996719ec66f473d8e7a0e22653c55f1f552226036888919ba32cc0b08ca699bb057c0b18cdca49f38e41274d1189ce1e9223dc10b08f612b2605cd071a22302a926c3e90bc5440e2739102a49705bc74c52498c0e373a890c593224120062868800a48f1434440515f89ca457a80dd01b0cd52fd60af815d17e9401e8038078a08341043354fa985d63ea2922c4eb1c15490e3de876b1c153eae2ff8faaa3e316b49025119868644627fec2a51ff93dee0538f7aa3db13dc8f64fd58c023f5270ec0e31c39422e2fe908aa17f13dc8f84f838226443235fc1cf0d7d3dfe17883308f0f196c3c34e5380ca394a214c1c91f05109e214868b084d05360b090bf1bfa053400980051efd41be327906ea483193c3d2523f89c21a6a91ec22f0af148ee2e191eea4730adc813523783e213a42965183811602248c152358112023c21652338116023c26b52318c82190c0924bd982c605745ec522f8b56192a916c6650b6d480e1d49202a4570764715520185de38aa5dad16924022ed219ac03502fe0cd28aac50922a939562868e54a413090c9045229835243ca911c1c1037a04cc911522785c6400a188c3110c953f2626e8fc8a44b0e5424084a2a447022c01a52218116023419b5183817e03248c15215811e485290fcf6709a94876080820aa3e306048f8521b85660adc2f25219856609ca78cc0451e31485e17282fea42b0dbc01a521386f60ffa836c55920d93efe26e8fbea3c3030c8f052118c9a4192907c32d121548266f182e9241d2c2633292090c952bee57d8b08a41f04cc17f4b47968e143459e4a1ba40e286c50e520d823e192a905c13300690ba617382e90069480e1ca9202a4130bb4904506da0da1792904c2ef0069481e1a68353145d481615e82589b9f194c6e75203827a47fa584cb2506a62c22900c50d174547fe844830305ce00d26cec13d060930366b68c0d1a1236743e08d88a3fb141469151fb860a0c0c1718324a3f3029c8354af386962bca8e0d1c112be144c4aa474580d21d128fbc1b90d1947d658b835315fd2bee1a6834b15f5046627e8fe6822f045c08c864aa3e70bbc18c4f7b8a063dea836c5ff047e41b28f8c48709a547be2f8866ca0db)) (q (ReplayFast.packedGroup 6 0x1d1401e822718391d160b0874501ce070c6ff8077001640ea6ffce2900c6070c07382b11c5d053e06a82590b3e30c48f88c2904ae0c1c2c481c301863c047958c2f0882453460b84a91ba237fc0a74f2b83c6077460b81e518353c066188def07b6013c8cc92a71231398619c920e8e1f30c43878c229c5338a40b08c1703c64aea725c44308724b846144e299836077495d4dd189520eda3a2c3070e3f03542e382568e1f030c2cf8f3d207e3caa113c1e518622f1407380d5043642b48188c290b3e30cc158844325fa38a20f2c70f03ca30cc5e280e7038603540318227060e1ec460e803d24d2095c93d80770b5a083c61086a70d5630a415492d31cfa110461781e1256e3062113c1e518662f1407381c3044e307401e8e4b00ee306435386a903c21b3c39d8c2f2566052c2548013185216b41e290b50796309c61590df1859089e0f28c33178a039c3a28c29044e01ec61786a703c21b3c18f8c188e1f07946198bc501ce070c06b80d518460d7c38c83071cc21cac3918f8b1e020c9c13a8ddb0c3630842d6832d18521c3c60c822703c230ba38ccbc506be0a8c0738719183a00f438f8277184237446e08c290b12177c7c68c2a83cb2f1407381e51c5330640f092ba9b7749ec0428c208e8b03542d69030844f039c0e180c301aa12a4220874505460aa461182d31841079615881c3178a020c0f28c290b16110c34e41e583ce050c0b681e501060ac406b8607178a40f401982270436088c60e83c10b5e36ec714843f25e630aa81ec111056203545e292fd087230b497d81c301aa2f1438c8307207a0f0c61352fd8222020c0e180d50d854bee60e803d1c964be61838256a5ef0abc21884550892113c6178c2d185603ac3cf851108cd4bd60758ebea5e7132480c52f18b5a4b1e22b83c0a5870aac619829f18464b0c97350bd904e0a8c1588c23186604142268ed88e8749ec610431581fa0ad412c8def0cca305c0248c1b039230c401b804f00a24a9c1f08c27186230b40248c1b01de019407e83d3185210d41b392c70e8639ac39d92d30712308485e840884bb436421a82b501d6097495f803d25e1097603486a70d561d041da8589207e096412e8c21005e089418a864b25a6070c0eb81cf185e30642658f7f1c554bc660e8c25061a1ec2977c1011ddd4bb6219836907d94a2e95d8c329be31a3c61947a3983a4a9c3d1404987ca30c41f08df1185a0f4c60e8c2900924a2a975c58920b230b415e8c3325d3036406a868f20fe30ba82cc2b91842021415a8c23057a30cc032829d01e210e431290588023074c032830902a239b472b8e790022093a0a8c00b001a0542851c24f0daa428a89ac62522694b0e04285ad185201a42cf8c3101ba031c06180c5017e4ba45e280ff01f64b6c6168c1b184610d4315829f04ee4b0c71852e981ba00f403c86a71cfa4ba41098c22a5d3041461692e9086a10e461485ad18654ba60808c1b01ba021415492e8a41b047490652e980c607243c752e7820a30b49738101183603f45e28161038e018c06e8eaf0d564b4a973c433086a4b9661590b518514b8e2548fb89d3f10dc74f52e1879630b2833c5df20ce148a96fc3e518614b762c4861aa5b701ac07e80daa5b314d461652d7864e064c0c452d583920a8c3c752d3810a0aa473652d1a02e1e9e21a843718521e9c61752cf984a0c3460f500586e64012966c1d325973094964c30d182d4b1e1da8fff0b12163c6198c1f004a4812962c11b02a94b0e0e381c5182e4b0685b8c18a57b0314063861aa4e3308c07882a50c4a40fc16682771841453e01e92be9f73056c60b45c784360894181404986ce10d441385c7257a15b461180f10c5644242c78c1f057a01241d9914f08a630ac9338fb921bd453e07d806b1dde036c60b81dd229d01262b6804906ce1d0c39d90df18561d2c35887490f424afc5e285c7257a114c611862b24e2172295fc0eb00f149c62c58c330b1e307c15e806f0e961ac47358827086a01a40788f8924e22f1407d80db03860a8c7365109a2120ed295ec5c7056e03ec16d45c787b6309c1b38c33001e162c7ff862118461d2470487a1254e171c33491faa55b03c43158466a5170f6c6135271810e30ac0428c21001e177c619514d861a3092396c72d0f7144268a685c8a12f0dac1b48c290792309a838c0670d9238d43a9801507dd3da60e181cb1ed230ba7fec00f18623ca47bcc3e517893ca607882af22111856311858d05423ca400686149e530a8403390589c7716345df92ac8b4730b42c482a1177e3b7421a8439086e30a46198c2f0f4e306c3e08c1703c6168a5dfc003001a38ea3cfc08708663b722d1c3bd104e168c2c480710f3e0c1c9458e490d4e01e401b8155023e2c223d3c4551df11e7e0ad9097023a3d8a30ac6150e9b3ca4124472d86ce309c00783d9186107ae81f8c20801f4af47fe858b054a10d400783b50e921e147bc400f854a03c42c5843500d2003c0f583b71cd60d4473641eb801e189415280f1257a0b341a0858b086a01a45df872d0ec21e9c7368ee908ce49c40f5472d801e189415280f1257a0b341a0858b086a01a45df879f0b9217dc7bc872d0e9a1b243ae8ee908ce07ae27381eb0a1e41c295ec2a50e361d347bc52bb8d1e30ba95cc05902812c761a58a32960b2c141a98b1c9ce7) (ReplayFast.packedGroup 6 0x53c7fc811b1832020c2e386c70e463b745e2804918361f5c311862518620f8c6164edd9ff2046c60c80830b8e047c06c803100223b7461485931c0e0c1c0ac4edd8782162476e4ff98236073c60c4bd99ce2306a3eac3c5184d16be218845708b2114c6148c2f0faa30aa08fc5af183e019c08d8c190106171c0e78bd91d96047c218845708b2114c3648c29185e30ac3a987d5897a1f5208fcbd91d96046c60c81cf0b5e307c041811f023a171c0088ff90b123d8c614903d1842419c2ef8c2f1856110425e9070a07b171c10a832d182a40be382900b9cce099a7fcc61b17b13b2e01180290022037402880db089a30b25ecc023005200446198bd901ba014406d8c2d08964aea5eccc331d964aec7cb80311eaa30a45ec85af183e164c08d8c190106171c0e783071c0d3e5e221843f25c93b2e0088ecb0cca0562765c11f023a157c32545afa29a3b2a2d3c5a70b5e192a36cc01102b1171e14e802f0b8e1b6412b4f01985a405c07f8c1b178a058403d46d9856230cc7808c290b8e02ec0848011060e0bbc7cb85890c2e3a0408f8487182e148c6178f130db21d2c6e84f978b8e0a747b5c02f04b13cae01892f09e03171c01882b125e230ca765c02f04ad3a7e3e68c169d230964740c5a5245d39861e28c288557055460b424980660f0485a92c708aa30ac61980870492307c1118c210556086c60e8c2f00a20f4c5e2803d03ae1b42124c08708aa30bc028820f00ce0abc1e88c310c4209245e2804918361c360e58e9e8493163415782490e1a1d9c97b4e3f855e12a42c990a2828710e4221843f185a30a4615808f0f91004e0e986ab00ca01449698c210d4e1d040a1800b00261e3c15682a3183e308c71f8bc5207e16242d687b9185138fe111903f24f6167c18a41eb83a6019402881611c7638fc35386ab0e821b3c0a5800b002638bc61992b1185210d43dc92d30b1207aa71fc05100ed38ee0e9806500a2000c0048005007a052c60e86d91cb240e43a585890f7230a42d68c331c5f10e41588e6c9c53074c60b81cf2581366e008815486fb110c2c983b483c716240f1425d985209742c592de84bb30a41b38435076a39ac3b087d90c424b7a02fcc2718520d9c21a8069011e014400884511c5230cc7178c1b00be01ac07e8ed91dbe307c610859303924714969405f811e11447148c331c5e306c6148c2708b600445e283e704ba16242c98c1f20720ad476c90d9183a017c81f90ff04b23084017803325ce4bcc1be8c1684bb0d9c21a806900a2366c1da81610e96305c12e90b7183e30641578083250938be00881011f8138a66148c27056e38a46f48c1a9c53004422882b725b62f1401f843500a2177c610808503920aa475f431185de047c1884dff856e3a023a2c1d700a2110c03482ab010a1e3c3538dff1c52164c60f90390e8938a604282ab0886014434e4dff80d201443638e390d921d2c00885890f72374400a8c1702b20c1c12792ce8e8b3dac60e424b84961c7e7488c1e849716242c98ff91865078e2c9903f183d0096008829d054a4b6c6114011849630b40288025086e30bc00881e317890046008822787a630a2012c24b185a0094028c0eb01de0142012c011185200941e98bc4804b089c01285c7855a307a113c0111852009460f81c307a20f146188c27079200fc6198ebf029b02140438227184100460128c1f0022305c156824b185a076c60d80ef029a2f1421a86990b2630cc06b80d525b905361258c2d086a004460b81df1832020c0e18025183e019c0ed8c1b01de0ab47368e6b029900461258c2d086a009460f80670386171c60d80ef002212a461781e11832402c1568309010639b47298e6b02c22f140a6c3e507b630c47658c268023092c61685c7183610d4077814d178a009460f82ad0022163c96f45c7849630b421a8025183e01240ec81dd178a306461780eb09521f4a125c24b07c22f12125c24b05270f7c618424b804a307c14985c701ce306c0ed8c1703ba30bc0f283090b1e12a471f80150495171e1498025183e070c1e58c290b1e0ab493b43c9855e38ea19cc55f0bbe16ca149c0b103c6098e617844103cb0f2c61441e3804a307c0e181e303ba079460b42278bbe30aa0f2d0f71835053e07680e900a3306c0248bc4804b00948a6871e804b07941f2871f029e30cc0618c31044e30a42c5802500a1089e618871f029e30cc60b806501aa171c12c83150cca169c6118623184a30cc1528049183603b40e180d706160ddc32587d70e363e5c615868f185e4bcc26483cf0bb2146429d83c9041900960618024844b168412c41e5829e30cc60b8bc51c520794113414f982e030c06a822504b2095c0a791f10b12167c1838c2900a22f140b08c1b03b2077460c900b185e098c7894051986237bc18a804f00a2308c61392a707c20d9c616862b086a4422112c0c3003e37bc11281e5182d089610d8223184208940618c1b03b2306419c832d0da60a4a368c4371d7d0a4e6108c1d18460a4c13b8a0484c71b4436c8e670e961d14107821b04463074610826304ea09dc8178c228e8b09648f8858918521c3e2208dd0844f306c0ee8c2f044e053c6f842279836076460c82250446398461041e5978a039c0b082271866053c10d8223183a308401e80770d5e1c8c0f290f10e1d089e5e281611c96)))) (q (q (ReplayFast.packedGroup 6 0x30a425481091cae0c1c78b41779f3249d41dc412582ee0f8c6198125183e019c60b81cd010602c461485c70212008c0148011056e3b2c2d280db25b604040828bc5183630b40b084350612394a2d2c3e31866019c60b81cd010602c461480650b8e10c422984590d9230ac617874b06d612a41d9417780ce305c0928c1f0612308c0bb814f07c630cc0928c1f00ce305c0e68083016230a403285c7004600a400885a51d421f4c2d3874f0952308461785af01b6177c615836b07de12ec8f045a5816230a40338c17004600a40088431086a036c61680ff202e2f143e08c1a82ef053c1f18c33024a307c0338c17039a02c461485c70212004415d8c2106120cb42e485a702ee110421a84bb185e30b429a8e7e87c7049460f8067182e0f8c611814f0b490f8e36c80d9016230a40928c1f00ce305c0e6810900220acc6108215065a0c2471f87d107c630bc38280510dc630b486381768db302c46148125183e164c0338c170db20c241e446d980ce305c0928c1f0b4b0c241f1c0b11852110c0338c17039a171c0418125183e164c70343c9816230a40338c170212008c014801101ba014406d8c2d0896111c61787cd1855049601783c9024a053c86b8c22824b05b41e48125005e0f8c15c82b51842308c76e85a687c70f247b54125816230a40338023005200bc0088431088611046198c2f057a097c06d82ef024a121c8f043c9879201440a78c2d18460ad47ab43c98b120f24618859b0b3e0f8c0588c291866110c0338c17039a020c03285c70212008c01480110d92395c3a584a9185e169436c8c231dd60f946168bc51d9230ac1ec805e8db3019c60b8589079230c42cf8c330b360f8c0588c29088607342e380830212395c2d284a9185e00bc2d38c210db20c9c13982750bfe4a4c0588c290886019c60b81cd010601942e380110696394431292d90a411b660588c2900ce305c04181cd0212171c72b84a9185e019475086e3085205c460d81931df5169e0588c2900ce305c04181cd0212171c72b84a9185e019475086e31e6e0cb40c984291df6306a2d2c1cd20b24ba461643e3816230a4619844300ce305c0e6808300ca171c0848031005e0c1c3898c23029e095c93d8ea101b23084371832d02ee12ec80c43c982da02c46148067182e008c01480110b7a0f2415e8ecb07c610c421a80db185a405c780810501fe306c3538c23178a1b3c18f8161060e1c621f1c067016205b42de83c9057a3b2c2d28c17039a020c61480650b8e0424018801d004600a401780110d8a37f436c8f13185e116429184871612095a1e4d231105a16c4322812485a3112461640b18162019c60b87a70b4e0f24058830700ce305c032802f0b5a1684746927b186630c46118c210c46053c0e983e320660d1c39182d08b4f02c40338c17079630b42d387a693fb019c60b80290022041476c87a78612307a1e4c031078202c41838067182e00bc06c843108aa112422b825f185e30b46198c1f03aa01441e4478582c2306a1e4c3d3178a0f240a1c3d1186102c60338c1700ca171c058843108aa113c2248457185e30ac6168c3303aa021c02886c90ece0f141e88c271862188493340b18f0a37f435683d3178a02c460f814318460f147c48c268b4f10e47958c32828700bc00885a7056a050a058c3d3178a1e146fe86ad0dae38e42e387a30f4e308c05885a68f4f171c3d0c7a100f11e8e7c387a1800e091a3c2c067182e171c08481d302960f4c5e28161078a0f2c1e88c1b184e30b461887a7007e01442d38c230c56215475f4727977e381a2d3c067182e01942e380310b4e0ad41598c1f1842074c04287851cda014497046d58daa42622d3c067182e171c08480230052004406d92db01ba04045e28c1b02c2071c0a58e531bfa000c356807687c702140338c170b8e0424014802f0022074c1f18c230b4e307c15a87a11db24b6c0808bc5183605843898e530287050c61985ad04b11c4e15a86d9805e4be22d3c7a10e250f8e0338c1703a6021403285c700621b6460c83e31856169c60f83090f421e143938e6d1f1610cc21e8c1b185a30bc10481811bc9169e2d387a188aa115c94545a78db2306409081230b4e1e821f1c6d91832048c0908031089e1e8c1f18c1e8f47113c389c067182e171c018821506121e1438982668f0b39e477690988db3019c60b81d304c204240b686d902ee12ec3d1878513f91e8e22a844f185e12f461547858b8e019c60b81d300ca09843d190330f0a00c47678c330f4216242d08f2118613b76183825a8f4700c421887a31d9f16b41e047a3886230cc21f900d18551b660338c1703a6021403285c70dce1b142e48c1f086200c41e085ad186610e497045c98dca39e410a811f8612091a033c11f00ce30cc15e8c1f0b920aec6108ee3060e1b622e4c11f00ce30cc15e8c1f0236306415d8c21065a08542e3902e80cf047c0338c2305660ad46108c1f0b921c143d1858918291e8e2e48705023e019c61182b5183e0acc61082150f4642cc61447a3823e03643d0c0310781172608d8c19023e019c61182b318420cb415a8c1f042a171c80543e38b4e0f02033c067183e309418686d880cf053c2e3801d005e019c21c84431f2e30b4614858907860f3c1e68c27178a30c43118f890f461abc39187a1059a3b3c2e4406780ce) (q (ReplayFast.packedGroup 6 0x1d841b591c480930f9461880fd184603fc616862b07a630a421a804918360db49568765076b1c8c3eb436d81fe30b406380491836004429285290a4230ba113c3d318520f9461880491836089c60f858f06da037407e80ff184630b42d782a1086a16945f9927686db0f4c61483e51862089c60f858f004a30cc4138049183601ac008836d079e308c05882b70b4e30b406d8c2b086a11641b58c2f076a379c3ec43cf983e0f4c0128c3307ca30c4413806b00220f3c06d844d062a30b21e7c3e518620f4c614858f004a30cc0248c1b0576308460a8e050fad0db61e98c2907ca30c41138c1f0b1e09dc611862b05a509de1e98c29004a30cc1f28c31104e012460d806b002202c415b85a7185a036c6158051086a11641b58c2f076a14a4735876108c60f6c80f4227804a30cc0248c1b057a40fc90290310392308400f8c1d1bde02141e98c2900d20f9461880dd01fa03fc6118c2d053e09dc21a91de817b00d41b68375017a309a012c3e5186200942c58226804b0094169c3e11859097615982d280bf0a947364025804a30a41f28c31001e308c31080510092306c1ed8c270b4609747358c2f0ec2017c05ed267185500960128449185a0f946188621077e2a52012c3e51862209c0088025183e02f461180fd1db102f60248c1b03920d7c1e78c2d08720f946188623185a215442980bc804b4aec0248c1b03920f9461880251846053c7258614804b0f946188827004a01ac00880fd1dbe30841f783090b350fbe60a87090e521c143a783ef182a1c14733821506963a5c13a82d487df019c008870706b230641938e2b09761334615843f212e0fba186c30d031116be15084350b1e4ab43b08e6b1cf23c922d3c453056e4b6a2d2c0491836019c2948ea3185d168e21a8ec68767012460d843508b230bc1f28529255a30c218acc29183e0a8403480510862019c0088ffd1866114c22c8c2b185e021c1b581d724ee1b1c3c78e6d0b1e38e43538e6b18620ecc97183070629166e0f18c168a4730cc2298c2b08b230bc043806900a210c410d8223183a308414f81d70d8e1c5410943c9984618ac0a782590436088c60e871d18410aae81c8c1d007a0aac22b844f186630ac1248c310c423b543ea424984920892155c2ab002242421e0c455078a309c1e090b507a200fc0168c2b18620ee4611862b1da90ee600882ab1db10c361938f8a855743fc0808c1b020a30b40f5cc25060e0c340f58c1684c7116c150814f00c616245df878f0b4610e4618859d1865097e2ac858484b701f4617424d82ee2f120f1c0671b3505de0738c1b00a230b40088e7082a317fc14d414d86d610fc3a083b50b26307c2c480690e6e39f404380670022053461091130976054461182b504b2083c1338327065a38ac60c415180ce00440a7878f03a60aaa0a6c36b087e1d040f183b4824b072c816410980fa098a058c1051bfd01f6218801120fd019e01880b11852049460c80670862110421d8435185e30ac61684cd07fe11b443c40678212307c0a88c2f016230a4008806700a2053c0bb8c2d1846036429a89fd056e0acc28d8c331842164c84c870b04b5019e0588c2900ce305c0848c1f02a230bc0118029029a071c60d80490a7216945e28c33049a01f46168f29184642ac813424d81b23be20a6c0b11852019c60b8109183e01942e38309049a30cc0a68e6d0d5639e412f858f18620c563d08f7884bf171c0848e07183d09361268109183e02c461485c70b26381c0a88c2f024a306401180290022021c6158451099a478406d424d82a230bc0928c1900220364126808718561334291424d8212307c0338c1700ca171c7368e79049a30cc15d8ee3184109360588c290b8e164c126410982a230bc08482b9184202142e382b51846053c0338c1700ca074c364875304b60364008852284b7049460c80b1185212ec26691131855042612d80b11852019c60b8109005e3dac2c483b70e8e37f412b83072129096e12d8151185e049460c80b11852019c60b85c7005e097c0a383c918660c545e28161183614e41f18c2b07721a7a1e4c1251832048c090802f1d21097e12d8151185e05dc0928c19024604840338c170b8e042401783c9178a012460d81c7062a30cc740814d04be0c1c7294315824a306409180b11852019c018801d004600a4017825704b22c242cd8c31062a003c61143c980ce305c12d8151185e05dc2e38109005e0f240e986c28b4b116477c43e388a24a7a1e4c151185e049460c80310022021c0018c2b00ee114426683ff0d62146c20087670a4a118a12dc151185e05dc0928c1900ce305c2e38109004600a40178011185a01f42258c1b01b6071c07f8bc502c214d428d84cd1856021c3614177804600a400880dd00a2036c2258c2c82a3054460f802f02ee096c0a78c23056a0f241dcc58904b1096e0588c290212019c60b817703aa12a42e38e57029a37c20bbc151183e0c1c0338c1703aa00bc12d92eb04ad05460338c17061205dc61180b118520ee4619859307c6019c60b81d50952171c08483c902a2395a1f1c0b11852019c60b81090566308418486d51e250ee60a6817718460adc7658067182e07540588c290952171c0848ed282ef053c0338c1703aa02c461484a90b8e05dc2c9858f186630c40a68067182e171c0ea8c250162) (ReplayFast.packedGroup 6 0xf1461480b1000600347348f86809300fc0a68ebf0d4e00347248246806f0a0c16a400f801e00440f18c1703aa071c6178fc11835003e05e8c2d00fa01240078c1f054200945e2814f00ce00440288c27007e053475f86a7001a392401b405183ca3084046807d00a230a40388049001e307c1508025178a053c031801102ee39b40438c2b089e036c15d8c3303d616245df41eb80a230a40078c1f078e213c2c68c3083cb01f4024800f183e0a840128bc5029e018c0428e6d02ef00945e280bd185a1aac0a68c2700a239820a6c03f257d02f602881e480fb0144614807d185e10dc970407d80a230a41e28c27017a01f461640bd804a2f1401f80b900a230a4024800f183e10cc95f8c2b0d4e098c85a405180a230b405e806700223da460d8155182e0754617844b1df102f60288c2d0092003c60f82a1004a2f140a780bd0b121a64220825a817b01446168049001e307c0128bc50526163c42790f51b8e096a028c3ad0092003c60f82a1004a2f140a780111e520c5421a8c3300a2308404682bb01b601b460b81d30fca02c6031878f1cda3afc76d86a71cf2001c03d8149048d01460078c1f042a021421a8025178a0124150814f00c6019c0088e291cda39e401bc227048d003e02882bd186601240a68c2d0c4a10e415c8c21010a0a74065806f029e00945e28067002207ac60e821b001e30a401b8c2f0782162412a815b182e074c82c4037804a2f14031806703ae1b443c780370eba02f2007c439029e00945e2800f186205dc2c490fd016200945e2803f07b2309a0bbc00f02ee30c20a6c05100920ae46108085057a30cc14e814f004a2f14104862318620f341eb8c29184e110c01f80791d7e1a9c0eb81cf039205346178c19183630ac29e83e284130a7415e8c330572308406c80110412084438d87d717b10846042814f004a2f1403180111cfa1cdc3c792d503ae073c60d8355185e306429e851f04ce21e425d8015222a30aa104c2bd18660ae46108025178a110c21f8445185230ac61783c3184e3e2435386af0e461f5c60d853d0412064c79c8879183107ae01e80790d4e39f410940b1a59a3afa028c06f002201446168e5d185607ac0588c2883d70144616806f0022112406d8827079a30c2058c051185a01bc00880b1185e112c06d8827052502c60288c2d00de0a4c0248025178a004441380db089a30cc2c582a503ae3722028c06f00920afc00880511862209c06d83c9186202c41df8c28816301240078617186501460248051185202c42c4859f18660a940bbc62502ee053c0128bc5257e00dc004803f007a1ee46138c1d0e9215f410d8723048a09d41664177804a2f1435387410e5902c60288c2900920afc0128bc5002240c460e803d257e1abc391927104b2148c84840518b420922024c025178a308c0248c3102ee07ac6168051183e0ad42d082aa80a307ac6168051184605dc03880b10022097476f824d086211542278457183a30bc6158c330422021c15781d71c6909760f58c2d00a2308c0bb8071016201246188025178a018c0088c21010a0a9c60a8e791c7209dc12e80db0862115436381d7185d0976047825d10a109de610808500a200945e28063056e30cc7148e2e84bb16642ce85ea849b0974611424b807e3b520f5cc23009230c41e6817780920a4c0bb824b03d63082125c24b185630a4616871f016200945e282a71c521a7a125cc29185a10d40128bc500a205dc03180670022023c76c8c1f03d630843698c331c524b4c73c87d1044f0c1c1848fb883d700444668ede828707ac60d40b18162307c3698c330b26050c614417781b20b6a0a1c049028502c60248c3101620f7c61640b18b1240fc6108011016230cc15a9091044e30a40128bc50e8a092c61740b19e7a17fc8074049804a2f140338011104e01242c48177183e0ee481c80b1183a00f41138c290b1630cc03c845308b21a9c6158c2f0e82494c61284a925924b8a113c2b5004a2f1415582d082ef012441380110b1a163c6198c29056e3ad2024c04900da305c0688025178a089c3f54049809230cc0128bc502ee307c157824d03c6305c0e983091c961c9a0bbc2770092209c2de80111db210c41df8c29105a0b4c6168447089642f46158c2f004a2f1404381d702ee1a72169c025178a209c033805105a630743d8821b0cca401461385a3007e1d2c35892be84ef209c0128bc5002209dc60f83b9056a40e460e80b105a630a43e482ab18590b4e0128bc5007a10c403380111f1a01e461586a708a21d0461783b71ba24b2c9714277809230cc0128bc500220abc13b8edf1842093460a8e490d4e0b4c61484430d310b4e0128bc500f200fc7878c2684ef0abc4138025178a004406c843101621a6461487c908aa113c6168c2f1856075c3cf40b1804a0932024c827004a2f1400880b1056e30b406d80510862115c2298459185230ac6178ec9010e39ac0248f8d007a307481c902b183d01260088827016230b40128bc508a630ac22b8c291d921d2c3588e6b010e1164617843100a240ac60f85ab00924afa113cde90f0901260128bc500ce001401f803d184e30743d8821b200a0c1c1898e9e804b089c2c48049004a09dc611402585a60124113858907a630a40128c3307ca30c4413806b002210d431583cf057a036c22983b31856))) (q (q (ReplayFast.packedGroup 6 0x10ec3fd47a188064bb23cfc4351e591e2e1438e1e8f0b076c738476581be3d323adc039250d1d4e2238fec8e9713cc7cd43eb836a0faa1f7c1a907dd1d1e2fd8f4083bf0204625419183be0642210c0f908411d1632a923a8e87194489246bf80d21afa399c64d0d0918c62f986308e5b17d43ad47298cc244aa393c65d1c251c7e2738fb287e313d41f8471d89be410a38dc0f521991c6602c8e2081c303849524713887a100c29490e323c61f72385c27925011c2627d860108da0e6421247079d1e15e2374c4e707063f8236cc78b1c4d1b5e29584bf08b60fa4663436186c244c2317c2c30c1618ba36ac1f10e651b4627388b88d9b3a2c6e5447b8c0e43aa0ccce9903323f8a097c4750cae139470d915f0f7a1eec3e2876b0ee61e347f98e0b095a11ec2958047038e057409780ef0d9a3a7218fc5f1063d1b3e3288fbc8d9341f433546c3a03a19aa35ec47720a2130409391cc8d3b13ac8a842778ca209da34cc12b208118b61a1869a8c2b13b409586a51fe517ae27592428b93024c0d245c788fe456478a45b99ade342c0b08c0e8b5f13dc0c191948b5717a42f185a78576186a2d2c50d1c291686138822c8b3f354c675816117f5166e93d8fa48b330c8c7ac449b8cee1a3212fc5fb0c9212042418de304be126c18145838cea1a322bec5fb04bd14f602283870d7a025a291c1c703f1147e23f83f71f26128a054c5590176180412f908b00aa0a1c05444a18942264419d898e89430d0419e89b2831f0d141a18ab6831306240c781e109a1115660984071821112e61d8d0c805f007c0178140889310f4809444580b201540df444385c6489c8b544319f6208fc1114429822a062a1f7c11503b2062a1f5c0f50157014c0554225847e1a2c1128feb06050f8e24384851bc50f5e5798b00879f1374284903509810f262f4829908a6429a1e1c5ff05b10f062fe8886877300cc13982bb21b90ede2b380ba876700bc00e824486db0cfc82b43558bfe09b414c431f88be18b218ac1391fb10c4e1748302861b0e0c86942d38aae17342c142d1847a0b3609c8302857b13bc34242b98c7213b47de42ab88da208a149c4ef0be21a6a141c343067626ea13bc4ed02563ef2133c46d0419098e5c085f5176d09765cf850d1761096e8e18bb284af1824743424d85d64802124d2050bc9089e06a825880fb01bc03e4225872a0ea425091fe8447180c2c242118c0e439a104c47923b507ae2fe85e283cb190c320813d0f5e0c0c0f1c381247905de2ff929b052a181c841414f87aa1eba0a6c475070613ac246414b9f8e47b4948918e82870d048374109803a04cc8ca40bd8bfe09b42f440bb87ee3d1a05cc23d027e0c0a054c0a901f21f6a058c6890d0e109421680f90151022630291f880cf10dc0eb878e80bf045492b405181da017a004c43701ca101c25e81730dd21b9c3a986b907d6002404b404981de3d4201bc0572429009630d84530bd1004e04480a3066900461f9800f8bfa3e12005c013060e00dc60f81e3182e002c00780110f6230749618742802300446114013801601240078105185a00dc60f81e3182e00945e280511836058400580bb016e03741588e3b186601dc353801311ad00de0f18c17004a2f140288c1b02c2003c06e8037183a3abc35486ff00160a8461182d504ea445a01bc00b0542308c153803718410146005800f020201261518c2280230a8c005c00f00164b4400580250022003c08481068023002c05c81e3182e003c06e8025178a04140808c2d183600440b08048802300446148025178a10dc21c8c2f186616b41e04011886a110412d8c2c8017078c60b800f01ba00945e281d30022308c0808c1b02c2002c024c5b9183d004600780dd004a2f1403181e3182e074c0088e6d1cf21e3c353800b183e0c243d1400b801600945e28049007a307410d800f018a095a024c1e3182e074c0128bc500c6003c06e80110f1e1a9c0a140118016078c60b8011183e0c2441240119b76002e0f18c1703a6003c06e80c1004a2f1403383070092307c0588085010e002c6108c2b044600446139259183a014480b8c1b02c202f2028c0871856003c0418c190016000c18381e3182e009422d8051020e050c35386cf078a30a47898c2f0a720f8a0a1c025178a003c06e8078817b052c71e8eae802302c40058003060e078c60b81d3001e03740128bc50022308c0808c1b02c240ec03b40118162020c60c808718560214610800b060e078c60b81d3001e00945e28067002202f480b8c1b02c20d7c0a58e950dae064c395830c817b0afc00780dd018e009422d8107017a1d04612830b061e053435786b10e461d9c0a18c310c564ab423282cd0a4a100413a82071bb646ec2f092130c95050e111800f018a40fc1128142829b00940a68bc4817b00945e286a71f1102c618381e3182e074c00780dd004a2f14031878f1cda1a9c37b8e59017a02c40a68c26828730a42c485a2817b078c60b81d3001e03740128bc500c6019c0088c2d202e041460d8c23063e0d7c2148c1925ae39ca058c1e3182e074c0128bc5001e037406080bf00ce3094185830f00fa307401e8ebe80fb086c8024051801e00945e28101028501260f18c1703a6003c06e8025178a16e418381e3182e074c00780dd004a2f140b08c1b202e04046118049184e) (ReplayFast.packedGroup 6 0x1847368e790432091a098c83100f21a9c72482ad1d7e00341a68246821f19e441886551c361f1c39a87c50dba1f0c35180230326033c060807100da018400c816502d200ec0878cd9041639c429c85251a2634540758437257e42c435386a90d62100435a876708ce170c7c085f1012a18bc61e8c110e36332a087c6791062195470d87c50dba05940b4803b0f8e1cd40118193019e0304038806d00d6009c00c85930b22163c098863d041639c45ea8525021e347c1f380eb086a4afc85886a90d62100435a87670756119c81b8f81012a3112087c0cf018219e432a8e1b0f8a1b740b481650076164c2c8863d041614e473887bb0f7a1934011806d00c20f6410a8d1d1a1e34842208367221e33f41508f8701d21a9c3a08c111e5a333c25281ab042e1edc620810f01021a5a10ac0cf018219e441886551c361f1436e816902ca00ec2c9858f0c7a082c292853917aa39c43e387350f861a8c011819300da00640758435257e42c435386a90d62100473e86b50ece119c7c085f1012a18bc10a844b0e36203c36592f4901f021c0418ccc8d9701b46684215842a01b43658c47181e33e2365c06d0bae177c8fb8c368c7b1fcc06980d100da186c67041318076049c33c8e1b0f7619340118193019e0304036848b0962082c66f83df07b2336c3d792bf08e61aa431e86cb021e04c233cc7f3109a216425b84b51b52033c060820b054e01c4037806d09720c8c6b48cd319b2163c6594023901e008c00c86790282033c0608203102a211c25b87eb107e216430a883c902b0a9c418806d0a4a07c425c83231ad21fac41e812b193519e62588847096a1fac41f867910b2203c274850d0d99200632484a28fe701bc03888010fe620c478e855f245a0d3444748018cd2357c15347f38b9e21623f3c5ff0d191ba6053860505351b6e2fa86e88d4b1a942768e0a854f0a9c418806f00da0c5c1a687f28d7b137c35e45b98a72430a153c83110020a9c862834d10fd0a9e36d82a70046200400c8bd10282049c418806f00da0c5c701834b069a21d4441834785ca46ea18ec4eb1fe50a9e400831d09721b6c5e8831d100223543f3802300320504036806b0a4a13f4470834709be13ac462846d181223cc1538c0b0a6e39ea153cc07086a01b4037806b0b3e0184254851717b6335c07384630ebe1d743a7878f0f46183c1538d030b72177c67b4347863a01b403586db11c20d1c40088d50ca22f440938c07106203440608ff30ee21db436f885f0a6e302c254881511e208fc16d8c1d19f5205647985ef1029217e40086db17a2008c00c814109fa1a342f6831d1002235436d8bd1024e23847f987710dbe1db43288831102b2f44093806d00d601bc2cf8317111e0c240b2835d0d350d1e18e88311eb237ec4478347113d1b6e18e881511c20c74400881511aa033c06082031ae606d4093806f00da1b6c0a48317111d1b6e06780c1041614940f3807100da01ac6808bdb02ca30e473886db007234143b584351fe613ac8584815902a033c06082031ae606d4093820b03ce2004418806f00da0c5c628888110fe386c23a87bd0f8e1dac39a8ff3092213ac1c0887d13c6217c7c0888a9ae720c490b8e23102a0d2c43a4815869a20c2400c0cf01822004258820a90030c7441880d3019e01b40358bd1180e12c409e884703ea335c40088e109521484605480180da211c0fa8cd700d6301c037859f06120c5c6288e1b0f8a1e3444088150952389a20bc13d20e61eba18ec31d1062033c060806f00da01ac25b8847082e491c400820b03ea167c1848cd69adf4a647d24d6589c649726afc06f00da0c94171929c9a33153c2df85709a1b09c419b4d0b80b6469a637c64b065e49f2628c6570cb22202625c05d1ee530ee2f185e9057649f2619c4070f6530c63a392988b47103c02283670b463e441c4424d899a0932617c081010e3142616c0831cc5114626484512425093612683311c5504962948124985717ec83c4c29858a25ca613c5c514a1309633484b8984711e45ad4c218c96307e243848500690dee1bd9226889730ec2258c3f081e34624f1c60504cd27564ea89e313ae43b43a14c1d953228641628a52983710e43128466936717444d948878ab2221c2d5474589d61d1260cc4e722b5085610a82a704c92f8e5f181c5039a334a5f1cbe31991305e2ff856704d617925c3c26d1c65214642889e109d22e1a60ac79f1f1e3dc2609c08d220930460418e5e981f17648fb4125886603bc0928ea897e71f6c8cd8fca97b310e489a4bc5810a0a7c7364bbf810a02046374bb38f463b8492941a38686068a5d8c42b21aa1092574cbb1171e17e45744bb18bee17d45674b9f8bee17d45044b018be21ed2116c26b0ace08b254ac64f0bde4972316c5ef0c5927f622f863293670e643a3498f88a60ffa46bcb310bea2d2245cc9b309c62c6a443c6191f091c864438eb8859703b4165872103f9221e1a58353134d214627384ef13fd20b64168d5f0c4635ca416c62b0c4235923fdc64705de468a3eaca5d0bde29823e9c94b0bde253a3e8c5e10c950aa615682a91af51f364b5894303e2240a3e4c16d1f9d06260c484d6895711e428984aa81c3071407047c18be6468234ec5f50d39047e156811e8f6319748a5465b8bde196a03dc0e900f51e9e21c8ee88f47)) (q (ReplayFast.packedGroup 6 0x1bfe25e8bb280db01b45e58403081e2f22069c0d3037d1b6e26e8e0e8da70a547a78298837742dc0dd46cb805e0c0a003c00718251b0e0038c208d2f001c60f4679800e1c6231ec0070ff5097e003825e844b001c1124313800e0c4a1f1c00707c510c600384308c5f001c8724443800e110a009c007002500de00380368b83001c80245b9800e49622c8c007161115560038fb08a5f001c8c6451b800e396a265c00724710cd60038334894b001c90a446b800e488a234c00724110ba600382e888ab001c9014411800e461a1e1c00721090ec60038f9483ff001c0ff43af800e3bc21d5c0071bc5036e00380da8657001c2354035800e00d218ec0071b890b861a181ed06c50b7e85b831a8587141c36642ad82da3f420c6c18d09a90a9e00380a71ff6208c7bd8e5b037d091e7f4863920ad08d627583830db618dc31c879921a508c634e911a8433029c7bd81bf07d245ca10bc605014e0a6210ac0a7037d08460938e2283e71a7483141a383da068a0f4c05300aa3f620b4d21b1c6d053e22c8520828f04f42dc4145845e049c7ec412d800e307c92f80348253192c08fc0071e11043e130821081a748ac0e040d183b206a410140cf89523052060c0070272482a038c101223901be906815480db11545e3406b86ce0e1a030c4750d9d011e2fa923e807b100c25f402790020c0a011c13d1f5e19243d740198bfe179200bc4f31fb9001e3f5883f004e12c441e8007002e05743f98679004e00f43de876b08ea359c7f9849109d60e04421883908da1f6a00bc027096220f4003883f028a052433c865700da1fcc4188027007a1f1c39a87c50dba1ef43b587bb004613f400c864d00e201ac0308475008e057c096884d042e047c38280c10fca005c1d78bef17aa1a34037832701a201c403582df06560c0c60285ff2045030608f870505c2018408f87050f6e15543f2801680df15543db40478cae011c0b5406d907e19e43f98007004e12c44268655024e20c401e87c50dba05ac3e387350f7a1dac3dd8019029220f4023c64d1fe611d41568683042e12441238363007e39243538f86807b386c6e5865511b5009e0238831108e07d406780c10416001c33c86690046034c25c8027029e20fc036847f0079011e418884703ea033c060820b000e19e43348023004e20fc6e587c50f1a01b425480470a5d01b6038806b118e2fba023c679108e20c40fa80230cd2009c41f8dcb0f8e1cd40038147019e12e428091810182082c00c80d300d610d425486cd11121a0c28d84cb06c6128c5f883d925122fd465a403d8a3612a44444019800e19e433480231062033c060806f00d60064423820b03ea2fa40af8ca9004f04f425c4019800e19e43f980cf00e201bc00c83df1ce214d401381611aaa043c6ad402780e201bc0358bfd1806300425488db0b86237200cc00700320584037806b106223341af8bf88033001c00c802309fa149433c82a7106201bc036810f0252057c0138d591952356c07582fb0a6e1a346a685ed007a4afc35386b10e821d9c23381691aae494c0a3804682d30344060806f0bae35741e186251aa1011e0438c9f1d7e19542e182c30c161b0a013c5250326034c03780270a72365465d81a9036a34ac63581cd022200e43ad90b10d4e100420386e1008e364a098c4bb07fd04a6037806b17d214e4600410f9b66001a036c5250326034c038806f00d6009c6c78bfd1aaa057c29c8cb91b2206a40da81d51a52319c08880390eb6002485886a71b1a1004370804787fe12ec0b9401980e201bc0358019008e10d421b8bfd1b22058429c8d54808f01c4037806b17fe363c0b084411ab214e46ca4019819e01c40378e710a6a00640b08d550882356a00cc07100de01ac600844117f9001e418807100de01b40038cef003207d44238047088210d4679853519e1011e037806d00d6001c5eb82a7106200640f981f5108e058c64e82fb19c600f403c86b10ece1aa437f86a70e8207a433c80470caa386c3e186a30f7a1dac0878cf108ce118c2e185f10c5e233475f8ce9001a0b14118410f896201c4037806d19de0f7c1ea846d19ea33b42e18f2d11a20c7446140198cf220c402386551c361f1c39a87c50dba1f0c351806f00da01ac0038bd700e233bc0118193019e0304030801919a605941058e710a7200ec2928cf119e64afc07584350d4e1aa435890b10d6a1d9c20084670b863e042f880950c5e30d4608871b1991011e3f9884c800f1fcc426867900e201b403586551c361f1436e810f000e2f7c0b385930b1e2f9c5f283df07b22f845ee8435008e0d9c093883103ea211c25881e903e619e470d87bb0c9a0304036806b00c21f9441f883d0da604a423a8bcf042e0a8472240079062043c0fa81e903e60a9c038806d02c6001c098803d02d2328c17d8ce682d30ec441f41318cf220c432a8e1b0f7a008c0c980790d521ac435a86ff0ece086410a8131046a05a4153807100da328c17d902919cd08d642386791062195470d87c30d460304038806d003209d4056840108da05a468984390f8211a210ac095042a025a10cc679054e01c403685c10b1e328c17d823519cd08562fc83410c9a01c403681691a2e1e941ef84111a2505a62209120826301c40368c3d0b1e10d462283df1881001e0988003000e0ab433c8669054e) (ReplayFast.packedGroup 6 0x2e9611f839d04452e7633491ce969b105c5a641e383c636725cacdfb1f4a08bc8e84ab783de2ada5bac1ed086101c63748071042d2d660768f10882f105c82d839508d1129641184a501112d366ce813d1896105a552c4e92421274619d834115492696557833d162926361a183411329217e1a1833b13491bce1a18341131915167ea86f310be1512218c9d103ea27fa111d0890862088c32380b8828f051c8804b2381e2306a255c65d09551c2e06f870a955303bc554445588aa222e82d888a91c3416c4704b218bde346258fc083185d1b5e26e86d687930f242f2463580c6401a1b0c68306c10ae631a82b8961b0a945ec451f89ea147a076c0ed25a901260e58048801307440044b0b8bfe436a584c4f51f252aa60e5928e925f17fc836425fa0c2097a112d04b044910c682584308a5f4624297446988d20c1240ad0ef102a2aa247cc92f06860cec47c48fb91f60d144904a9b934e0d1454d49cb831e272a559cab3068a271a55dcaed067e269a497c8fb067e24ba554d0ef1631115682d8454938b2ac41a289c493872aa44e18345155d2aa61a083431325296e52d8b15067e270a52dc343067626d22dbc37f0c8216da0f1c1e3082d23764b284dd12d5008e82d802311ba3eba4f5c22f05f645742bc49e593ca138c5ca49d589c619b24e7cc2316b126f683d8a0c84330e0410c48c5918a26f41a18b1e939b359c7f28f0b0e3923965ba864a918b0cec19f89cc911704f401187af04862312169c24305a520f6876883d09de138c5b948559116239442a483d8d0643b441e89d4937326142778a5c93570b0c51646598cae19645864969872e10ba423cb9d108d0d3e1a78cac830b06144b484d50c924a424b4c18509ad214e429834106762aa212ec25d0a122e9a445c8e513d5216642c888b139923ce2788979068225ca478c8f1133e0d044e748f186860d1455d48e1827a105c17f88dd873e0e3c174430585fa0c1409c82e891b7030418148d581820ba417f48d1969a13b427589c2919b306452d84e912f51b2e17e82ff07664ae2173c2e70d9515de31d85769187230c58584ef1355230e27684eb1351227e46184ed113d187630e904714d1231e4c384ef14bd231611d831c91170d1455c487590ea0cec1a08aaa90eb2af419e8b228c3b13b4272898289e30d141a18a06831313c40c44587847e161a2bdc57b10e9096681f82588bd7045c0a041c180aa01640e0457f89d2187223dcb570bf22af2161c88b096211ec16185bd118a1d1c1c083990afe170c53c85eb14bd15fe53d85eb14c111ee23d85fb058511ee16185570cca0b8c41385bd195e08ec12186c30afe2994533851308f23b9c6e783ad08f515fe16185bd195e090c11d91410cca0b8c41385570d8615fc1c091b9219229cc9228a58918b29b42e18a6e91872954277897c913f13ac4bd485f8ab6217a15ac5bd21f1096612c82b50529223e06280d908e1222e16185bd184a0e743a3488994660cf4505488389c613bc5bf48818e36128a124d03f049120fe41f84e509ce295241fc83f14d121fe8918e251bdd21f648081ed03e225a243ac4970c95217e2ae871a87e30fc4290485986820d0c4ce485589d6277a429cabb067a2c82287c5f51a211286250850f067e0d14551402180660084122484d8a1a3832423cba5175d210e23f84f30312045426b483f89ca13ac52d483d89c2279a41cc0c31d65054e3328319063609540a99092906312c425184f30a3120561a189b8901f11fc32547fb863a1642398c50524911c6e09f87fa8d9b14842e4c1e109ad14c64dc851313750b7e17582df0665143e1a184a08907194c26e85091c190b0e24185c50586143c2588a6e8a1f120c2e28a5105c629ec48e8dcb0c2a26241a58a3f1ad64774542450b8e220c62161c6692506120c2e2871b151629ec48e8c2703de195c274885510a618541a18dcb14de1ef43e286cd05861cc4376878d0a0a143c2858a850a62337407882a302da38c42e48ec28e37120c2e289890e3629ea097c50d025d1c6e24185c5151624744138a511b9607d43e2878d1fc62a1438d8a6f027a203a38dc4830b8a2a2c48e8a5103ea372c3e2878d1fc62a143de876b09ca05342988e0b14c2116c1c082e32376208c51f871b142d10961c684248ff704dc01a427788ea09da241ca770ff6120c4c289190c2a20523fdca77090629346e587fb102b12c453547fb869628ec175834723ba2a02190c2eb06420cca241c48315110c8685b83208fd7094c91644838fd6120c5d687fb16920d2c5b7480f88fe1ebc1cf838f1003157c2c847fb85d60ccc0b681831f422eda3f5c4830fd62932348c4e50a1a3fcc3b586908fd70d2c3f58a3b068e2a023f9c13500691876286864d0c391fae26e86530a12373c3108e0c89072a242418a908c530a8c0334483930a293431484828c4f1a5c221461d8d221e94313861d22fd120e2418a4c8fcb04540a040b187ea02c23dbc1ef0da10a9e28182a68f331a547a2477988fe4404172814702951cce1a2906e8e370cf483746198d2a378210cc5030431036e30b861901b51c6630b90a9089e3e12382c4e90cd91b5628286cc898b1de426246298c52189c36a448389d207c432683430e663c3439a862b06c5009e25180270906120411e82370069033e6d28c811b5a36ac68480cf1b41))))) (q (q (q (ReplayFast.packedGroup 6 0x1682112c01f044918f62fd863c8e1b13745e3457f8aca2b32177c65d0afd054e1778152898b138c262445581de1c32096c455025907360e68c2c8c7b036444342ed85da18f24d8c5ef11ad14869488520862700c40998312926f3a243de864d10a248444ff893724ba0d4c4d84937968614244e04727967e27c457b8727126d27864f0925d16611b4e1c1857888ab022c04784d484b3115412c45bd8be617c455745ab8c0e493218bc5f9170109468f98ea3062d0096128802487430e841c883348b032d0c8648b368abb0fdc1e084f5017a16ac22c80d703190f2613683c885970a8c1af82ca86ab2c2c02b8354882b13bc20a449187ee0f042d592bd089a2ec222ad03f04a21b4a15ac57d0ab20ad41ec8580856b0ad42be43719412297c5c68a42856b0ad42de866908aa46241b88fd905ca479c33283730182094c2d044558b7a0ad47ec813323120dc41728b9d0b420f0a15ac2b50af90dc6323855b0aba236a15ac399070216f41b882e30606049c22a82b51d121ef43b58c13092a1244275847514ad0dc62de8669064a0dc2609cb1d14892e7681f83308b7b15f41d08c09173a0b8c2de8c131fb116f6604855917fe16f2609c7e50665097e171825e973b2e7450d46d98a121b622dec89f094243e42de8c0f97ca4842605d0e71f9a09cc06c90a498130e742be4c07818646d220bcfaf082e171a602c3b315e72eec069805515e51b2632b86c8819702fc06582db20b9300e2ff811f011a0a52600d061075615f2016c029005a12225ffc60122512ff648e845f121d2fe65d68fd897df42d496385e6977711148ca410989ee06040844b45a0b604f4013839f071e089401a457b968a293220bc455082e222c17a857a968b290c525823514891f565f787d5152127065a289c10db224e25c8cb910bea2eea5fac33b068625da3eac5f10fa92ce62e6929693ff2d1419f89fe93e32ce419f89f097e317cc2f78a12967711dc8f54b2b8bea2dea4ddc6450bc524ce1cc857c8f6f06644998b290f6e2cea49ac935165626ec3db8b4297df17d43ea4be597ca285c2fc8a6097972f2c27184ed14cd2fae5b68fab0cd92fa62de874697cb17cc2f88a08885b427c2164bcf8c9e3992421c84300692ef6135829495f7422409f8afa975b2c2c029835497332f3c6558beb02be3352578c37320e90dc62ac85fb20c211a417e836f06e2190c61d48438d2e2bc21dcc11f077200d238dc8430e352e4e06a918a925307d44944b8f8586484257dd04f15f52dfe5cc84df09d62dfa5c6c6090f8127b64f684ed09be27da4cac99509da138c56946998b8a08c44da8699126126564ca84df13312dde8c4813f0e3617f45c6492983da266a493c92712512db65b685f30bee2dba5b6cabd0bde2ae2582c5f50d0928069558b04928b2db44a281f514012c662fa85f7155d274e5d689d3157d2bee08f880e93a72eb45bb4945928a2db44e9496da25e1cba225c4eb0945102616e833284ff13bc049827e85b3041416c406d881201b40af844a8d4b1c8443883d70d4a2bea461c8c311a122e639084e31dee0d341a988b8920b25b448245dd93a217722dbc5670b6d0b6690d82d895df137c27689ee924f2f942f789268947128c1a9834d1629128e577834b15f9033606684a2934317bc2fb89a08b6f047c2db808d17b12bce06980ad018638aa573c38d0bfa0fd42368cc693a30cf41a08b24938b060c27b848507fa135a2eecaad06762afa2eacb8f138a2ef21dcc3b9159916de08f85dd0baa032c57345618ac216da4d2c9d113490f5e1eb835315e62c625bbc3431345230646085f50bee2b02578c3fd06fd2b561ba83bb0b5527162f785f517250a56951829491832b542fc8b76831300c40c44871a3ea0d2c1a68af090c723044388862931b26344e24be788da08362fe820c975b0d141a089d296db07bc0f68b6c971f17c42f78b8e819b1914066831c92db25b40f889448fa71f4c2f885f512e1230e1a688c296fb13a45be42218c9e088247dcbad11f52e361c980b181623cea4a0c87d1281210e1fe884283130ff40c44ae78aca2f646fc861a959b0fd47a34ac9959a17cc2f885ef15912b365668ae70bf22e32566c5f50bee2b32494c92917cb17cc2fb897097c30c1411b823d11a92f7e1fe82e897bb3f6c11f86470b0110262048cc519852d262fe8f3a96230d14908496796920d4c588425f84be464a4aec95d0a26259a5edd2f51d7e037c63f458b8b1616342c78da68b1736042c58d8a804b00942f242bb857609ca5ecc5e50bce023c08f436d8be60db2472cd070612361a17bc12705ee23925ebd18905ca1b0a5d4cebb040907f607381fc84b7470c5d4851304b52f5617e82ff00b237b24f6cb9b09c627b23cdc79b0cd5220e44189de93eb139c27084ef13e92f464ca84ef15812f2e4c084df12f92f1e27184e113b52ede4c184e314fd18be801862f0b212aee1cb801685730ae43364a9b8cae19b242fc85f15751bce3798a9a97671e4c3b585710c76124a18fc45f0be20c7c36891030c6649bc15281cb1c8508666b390c9024e08624e7c4ed139d2ebe3408bae907b19fc41e484ba09e212a5d7c45f175d1f2691b87c922312ebe1b0901a939f137c4e443a9a3d2273a112c2370625088e112904b047e088c7ed922507520ba25d6c343068223da5d3c3411335) (q (ReplayFast.packedGroup 6 0x210e1de88428c3f247448382c51219089e1718663044e388c09b88c31eb116f654d91750c3e454a23dc5bd08f523e633186930cf9235e54c85f314311b5e1c086d690a314342958ff12279208e33283188a1f193c28743cf88ee0f3a40dc39710463dec22d881a8603094c428422785c60c047118227046e3d62462c8c514d2137c53f48c589ba47520c6c4f503190c06171850b005e0c041d988c3863240c418d80d502a9142e1718f591c4604e4285402f805e089e18d8319044e3c6a09dc5010276342c3d743f987f20e3c8df48b98736028c845485f92aa13744a948518cc6192418c481b87d23f223dbd08b0f1602ea393c26b0da91c8633282e317aa0c6a2bfc0a50736278a2a0d29b0bd2185c909453f8bde2e421c9c5fd074a0e4c2d2438d8bfa0fd41c68cc6872717f41c983f5198d129628180a3224d0c161eb830500e215fc2fe85411ff6140c05381bd022a070411b853f09490c162bf85fd07ae0c142a48de0860b15fc82f8669064a0f5c281856915ce0c140e090e91f4a286a10bc26b042d1ba62fe8df50bc63d1c04f80068aff17f41eb86690c310b6e1fa803480e3029c2fe850300e2085c3748ffb037a09a41358f57022a0b6c835909d085d14be136857f0a5d1bce74d875a829f1a94322814e8db317f428192351ef60fd45f046d589ee42fc09645bb825e28d22d9c5bb07a216ca1dec3bd15a91a961fb91ec829f140c1fb83c1220e06140a745a58daa0cd20b7c16f0e390f5e4d583d68b430d3452843d78cd215a438692070db23a243dd8dcd0b4a157c334853107821684303847f0d4a0f5c1c087b10fb611b450045a58b4a3e9c50d46d98ca619ac3de86f310be1c841a586d88de7193c5818b0715da269c2f78d648b4b23cc29886690e4e1a5473d84db0b4a346c3298569069a2faa2d2c6f30b491c9e33485690e1a1edc1a684a10e4e22e42d247b78e4e19a4329856916da1c3425088b90cd91c9e29885fd09f612443228fcb0a9a194c33587bd0f261c9c1a686f30b4a19fc2b883810a6a1f6a393c5310bfa19a427d84910c8a49ac16e866724aa15a42e98a1d064a3fba386cfa5064a4a820f0c4b103c11b6657c8af50bde194c4ea46d584e214ba2a5c0f10a951a66052839b21150fc694685ab210d07861fb85fd08fe0e5c3a5926b03c20fc232fcbb709d2458a32cc65909ba138c4cd465995ba13a44cc45a59d121ef483792110bde2a822d0c3c11f96181c8fe45318ad214c452f865f050608bc36c86811d061a0c2b482370a6216843278e890f7a1f143c9877b0f1a15e47d383810cb241a438685a50e361b5492e87b68b4b193c2b485a10a621b6474487bd0cbe0a0c11786810ca637647d3870d0d06278431d85a524ba1a6459345a59d121eec3b9863b0b491c36341868113b6497459646d98ad20a0c32f8237045e14c42d086d924c61c344f4884b0ca621446eb83811f4e1c6c5be86d48db315a43ea465f8ad214c452f85690a62168432f45a591fa26a42d289d68cbf25ec4668a09173e2c42298c9ab0b4214c440d88c30bfe0a0c334822f0bea3a0c74487bd0f2615e47d383810d2a197c39388f920ca0d0c50086d91635230e2ff8669050608bc2fa926309b63c1240dc5a1050608bc2fa88cd24c61eb440d8e890f8a1e343298baf22061434559481b9396063c5d345318b4217d4141822f13d2498c29886530bea19ac3de87930af20e0c7d389b68f6f1edc49a47279d121f143c687bb0ee6194c1418237103641a438d8937118627d439391ee9187117c88184830a1a27ba393c9ad06a61c9a38dc71b002d221e2869102903726bc1a989be8b43168452f85a10506206c11e88870945206e141822f159216844e192630962230a36ac9a906a626d232cc9df24ba2cba2d0c9ab0b4212c4141823d0bea08bc74487bd0f2615e41c1889f24c6221c4db45a1896214c62fa8283045e3a243de87930af20e0c4c68b8c86e34a847d24283856a0a0c52e8295852a0ad414188c517f2216214ac2b5050626e41b88283056a26e415a8283052a196482b43718586484414ac2950be20a0c15a8b6f056a0dc47d48ac886e30ad41a588d6852b17c433491cf05060ad44b3428385062bdc1b8428385060dc450f82e306062cdc09f9089159a0d0c1a08f590d062eb447d89971b9608244cc84f315f60c3c2d084b1025a24a436a899a85070dc450f82e306062cdc56688151b961ef43dd877b1b9a0cec1a1881b102a128409f90890d0617fc601829504d61c6c141853122f616ac6de4b3786e2287c1618b3717f207cc4c64b3783e626da566cacd06e108c632b823093630e0c2494371967e2ec45fc89b1143e2cdc1618e8924221f0c351897b09c629647ec813f21124624171847f0c5e0dc45304bb1966e290c1a58a30967f287c4d882c3113e48424d8cb37056a26c45fc8ac893630ad459f834b13612cfe2f78b56966f2cfc4668b36967f12c459f4b8d913e27fa59fcb3f143d2cde59b8a1e967f227c59bc5f5171d2c2e277926295ef270c5fc8a5a943f287c3348af7239e2fd257bca1f159b25e419f84f117f228ba52fc5c514c1287e52f8a1f069a290a52fca5f13571714528834d1355297e33489ff09de25d48e7835312ed27fe2fa9210935b26b419f8af693e32f4427584ed132527060938bb2910f08fc6b745a18ace) (ReplayFast.packedGroup 6 0x31946be80931b0202bc1e880b781f2361406e8d890eb618ac75b40af8006024c6c080c3018a031c07c8d851b0e14a46a983b114023192049c0c3018a031c07c8d851b0e14a46a983b118ca03ec5fd8039020235f40578d83016e100422f840f01c635fc6c590a5054a32b46c2840f1afe35f413d8279012635dc6bd805d043a1b544c440b7815e360c06180c5018e03e46c285291aa60ec4632808101f62fec03181011afa02dc13c8d7b0bbe362c2888b0c816f030c06280c701f236142948d530762319407d89af17f502be07c8d850a52354c06180c5018e0ec463280fb17f610dc1b580f91b0a101c1f68ae30ea1000e6c380b71b02000c63283c71aa603ec0578aa11b0502be07d8bfb007202bc07c8d85086e42c4071c1011afa03ec5fd808100d203e46c2843701ba030c20785df1afe35ec14f80e31cce1c5475090a103a233ac9628d2681c709e414f806904ca084c1078d770b722b8c07181d103aa349c08d8cea878f020403480f91b0a10dc06e81cb078e11540248e6d0eba04942318bfb081e03f46bf8d7d0c560f746c443c7878e2fec07e82a31af90f1e05780f91b0a10dc06e81250ec2118c2038d830bbe0aa2092c07303ce030c35589e8815f362c0578d7d01fa2fec0808d5300d203e46c281250c1e1f643b08613018639ac355870f0eca20fc67541259aa6020407c8d850186012435389ee815f020403480f91b0a10dc06e82a516461d743c78c1103aa349c85b8cea800702dc6c080691b0e03e46c280f701ea35f46a980031b06021c0578d8b054a189422a40af9b0603d46a980f71afa03cc5fd806901f236146c383c71afe02bc20082a302490f1e21b803f080642c2057cd8301ea354c0e580f71afa03cc5fd80f91b0a02bc6bd829f078e1a7a057c0571b0603cc5fd80f91b0a02fc3dc8a9b050e087405790e90722235254dcbfb229e35da3dcc0f91b0a1a9c3a083c71d91000e07a8d53039603dc6be806901f2361421b80dd00064ab45918d891b16177c6bd8bc5153639ac3dc4a9b86ce0f646bf47b981f2361407b8d7d1646362c0798bfb0f720f1e2c492bc800703d46a980f317f601a407c8d85086e03743ae8a9b000502de6c38ad5078e360c05b8c65153703dc54d40b79b0e2b541e38d83016e2fec07e8a9b9afa0a9414f8a5f9b16177c6bd40b7816e03e46c2843701ba2a6c6be81011aa6297c65b8163033a39dc3b24a9b95361d84571c6ab0eb5297e07c8d85086e037446286b10ece297a462c07301862b8c3b243c781f2361421b80c3078e1d843af86ab0d6a0a8c6be80f7020203f46328d5317f6101c72788c50ec92b8e78d859e878f03e46c280dd08c6101c2018c651afe03dc1e38d7c95ab03e46c28d87086e29fc63280f301ee03d46be8a9b17f6018c6a980f91b0a10dc06e875d0007000c608859f159b42dc693400380c61d843ae86ab0092000c03b4a9b81f2361459192ad1b1636242ce92bc94ff03e46c28d87086e03740408a9b19d601940ea878f14fd2a6e07c8d851b0e10dc06e80c7018a02fc54d8d5301f64bbc5fd8d7d007201e485886b1081e1d9c6bf83c7a55a0f1c6c44aa197f600e407c8d85086e101c8584a9b810203e46c28d87086e2a6c024806307a62fea54dc0f91b0a037453fc75d14bf118c500c40f01fd14d60328cea820b32dc21d8d8281ff0f146bf40f981f203fc6328bfb140204143b2443b8326065c6938115217104160818d5303920f2c6c086ad0df6280407f8bfb00c6040c6a980f918ca04146be80dd14be10ec2208d830a6a21e4693835f1ea5297e353808101d9287e2ef8d82940303fc5fd81031aa6030c4a049f58b3e058c1bc8cb693df2fec6a989e98eca25062cf883f82c620fa462c59f107f3c6c65b461d9c9e32da1dcc83f0c3a0ee40a788c4877325041a983b89283250446284db0c3a20fc82a84870bfa1864180c66306460b8c7ac8e2300b20c0446149e187ee18f21dcca3909ca28ca1d7c0a72116121c1fb86050782305c2f386450c8e18fc134926b075e17040a843b7877208741db462f83063f4a180c32305c618bc1808626890f0604243926a928328842728a268e4f17fc14d8ec501421c9a3e6c6970b2110c621887cc90fb21f44a043af8a0602241d784d08f6317cc310d1b31ba9009e280813d004d16ae28491390b563b5a2becf2f01b50f2628691430f610e9e310846486ab12ec28c40bb8c0615641d3826d0afa0f2405d835493bf08fc15a49db85d62e7419048fd91fa29324ebc241047200d24eac64b043e04842dc490194a60d2c52042a1854236d243ec90110fa07bc5b44431886207bc5ba8b6a93972b8c0f88ab8937f0b0c93149b9888a43a2374c185029d124627a85fd0aba1242352cfd10c8e02f20c2c4f70bfa0fdc3529107030a191428e86e88c7b3c7c31e9022936b08bc8fd47e38a1a139423a87b11d0a1f7c3f1876b0f1a46c47f9488b8ca24522392c39d11150fc619d872484931ef43dd877b1b9a0fc2071c0e31789009681f8025049126be37987b2935b0f143a349a9807e01dc75580e71ab10a6613482989333283452382c514f5036606c8ed0932f1a4c6e94967a13e0ffa47ac8f509da24424aac0c31eed254e50e8149148d24de6148988926b113430d44419b0211046c348fd94260b14548482d905a35c46ba86251ac5))) (q (q (ReplayFast.packedGroup 6 0x354c02880c30326065c002409581f2361420780951afd010607c8d85006e361c0378d530a5210dc06e8041033a024c6bf80951d26025a04ac05101f236140638401080e42946c1406f806e361c00180c7018603141d8810118ca35f40378cb7012a1b9404c827504f204946bd8d2703a208a4139819b021a3b9204cc0950d6e030c06280c70762319407d8bfb0072014407c8d8501ba3dc461980991afe360c20090a4812b01bc65b80c3018a031c1d88c6501f62fec00186ab0eca057c071406f80a200dc6c3800307de349c0e882f90186031406383b118ca020407d8bfb007204046be80f91b0a00dc6c384371aee1d6c5ed827b0d520a9414f86b51b1635ec6198a1e80a300dc001864901f2361425d805100de349c269868b09ea025463281970336354c65b81011afa027c02c805b1aee0a6c6bf827b081e282204fc003097601440378d27012a31940cd8cb7006e33740c986470c8617aa04ac0370006192425d806f09b2349c02880bf01ea354c0ca8cb700a62f7a037c00300a2064c4aa405181f2361401b8d87000603740288c65010201bc6a980fb02022fec6be8063007203b404f8ceb01fa49fc6938125012a18a435940fd95c61b92076c03703ae361a071cceb013f04748864093881e3a4c78c406f806e361c0e580f91b0a14a40f3805118ca000c06e80c300de07e4554835f1afa03f403dc15b0b3d01be01b8d87039603e46c28529010210dc06e86f70dfa1d9c231868f080e362c6c185df055229fc3c780691b01014607c8d85006e361c21b80dd01e603dc07a8bfb1afa354c031805106be0a8c55486f718222b32028c0f91b0a00dc6c380f51aa614a407980dd19d6167c29186f90d56041201bc0f91b0a06846a981c9006e35fc0378bfb03aa26a401f86a90d6a014478c80e280a3478403d8c650342354c0498d27032a32dc0298003006e35fc03781d500a203e45fd89a90d4e1cdc6c280bf0976438c6c1837505d1024e01b8d7f01f2068403781d517f626a43538737013e000c6c280c30242062c888817480f700dc6bf80f9034201bc0ea8bfb13521a9c39b809f1aa6000c6c280c3032e01ec6938d830242062c25d90e280df027c0d08d530006030c0798c65012603e46c280f318ca00dc6bf8f190d721bec07e8d7d013e000c0d08d530392191c32180dd01860d7c4e381f700de09446758149134d027e01b8d7f0342354c07c8d85013e349c07680fd01e635f4632904d008a103c712835f05462284381843502e70f4c6c040ed832600dc6bf81a11aa6072407c8d8517f6075401f8f4b01c701d463280f706be35f2070c173022233aa04fc193006e35fc00181a11aa6072432386430c9203e46c280dd018a03845fd81d500c626a47a586ab18ca03dc028809d013e35f4637909b1af6360c2198bc481c3064c01b8d7f000606846a981c90c8e190c07c8d8501ba030c07e80f31afa3194022840f1e32049435c86bb0df61c8c1af82a303f60b3c22e806f0a6a1a8201bc03707b62fea049c1971eee349a03dc19d00f500de0d08d53041a33ac0e3807303aa018c00180f91b0a03741e28d81086a038407b8d7d01261aac5e28d7b0452038c04380831b06349c0908036812701cc00180f91b0a037403b8a9b0076024a071c0730342354c1e28d8101c203dc6be80f91b0a10d41068ceb038e0754031835f01da1bdc07181fc841b000c061815b823a0b8c0ad41d58342000c3238643018601bc2cf41a1818e3be20bac4bb02e9049600186470c861924062827504f204920bad0e31b0504966378d7a820b3ac45fd409385f232da03dc43b196d00162148d268007000c0498d8100f6319409281051afe03e46c2840f000904161ed8124800b03ec6a980f91b0a10d406e80c31072478429284bb08c61d7c371874f0d6a04143d18e4f000a360c65b84cd08760de46938be302e50496001807b018e024c6c080e11df2354a070cc6517f600e407c8d85086a03740f38125015e1adc37286f90ea21d843b286a7034235fc0ba846301c210042038d271c9a360a0bac08101f2361421a806901ba149470084bb020a101c6c184cd1a4e065c0e281f702ea0d243c7410581ba030c72780970f4604120d0c7650d521cec3538741007210d42078f4b1ee21e7c727846500d6067c0d085f300c101ee00180f301ee03d45fd8d7d015e01ec07a8d5301ee35f435787230fae000c04980f301ea02bc0288d7f01ee35f407c8d850c5602de1ec8d8880a303d46a980f71afa03cc5fd80f91b0a360421a806901ba00fc03b86a70d621aac39b876700a218946c581c925a61e8450f8d7a80a303e46c280f51aa603dc6be843500d2037493384671b06149443c8d27010607140288bc514bd02be6a989f517f5024e07c8d85078a35fc1e88d890126319407980f701ea2fec6be8d531f1218ac1da86ae8127031c1e88d89078a35fc07c8d8501ba103c0498d7d020203f45fd80b7020e362c0578542820f10e41d340af9afe03e46c2840f0122000c06e8f63015e360c219846301c7149441c40b79aa61d843af86ab0d6a231430e40af899211441068e008127000c1e28d7f01f236142078091018e0f446c482bf0c560f4c5fd8107016e14e46f9824b0872360c6c590b509923d8a001c0f91b0a031c06180c51b0e10dc00185291aa603ec1d8810117f6) (ReplayFast.packedGroup 6 0x1bec0fc85291b0e0de467584a7202249fc19d8dde802b12d424f8d7f0932122c001800107a60f445fd8d89007e3aac41386a70d521b8439d8015081e100c6328d8307d6014c055853b06ea42d46a98193035e04d425d88011a4e33747a481c501c100560018951071617144a7400999421aa2002c0090932127400280150e95002600480010035001600185190009006e2238470802b17247b340098802122c00183e1093e2fec6bf803f00120f2c6c0806b0e7e1ac43b2807718ca03a42998d7c801335fc1f08bfb1aa6039c01f8003079601dc6c086a90e7601aa002d1c11b0d000e0018d53000a36142a38207000a36141ea8d7f079636041b383df1b12064c0018d530a8e0024632801517f61d6c0048c65002a2fec01c80df000a361400086a70d521d0435a8fff012e362c200844d08e100260018d53001206d465b801517f6057c67580050f0a361200ac005006d00260028d850006354c0008e7500962fec03180051b0a10846bf80031aa6070c0ec81dd03b6349c6c38ceb0106057c65b853307d635f4200841901d20a8c6c18369087a1b042244005800200240018d53002a080c002804b0006354c0ed8ceb000a2fec0af8549196e0fac6e98e2c802b000c6a98207001300140018d53000206d465b801517f6057c67581db041600140018d53002a2fec07581ab1a4e06e40048d81086a01a400085390a92361c34681d1003635fc02b829108460a3c0568a9b1afa0a2c3558bc51af5006e00280031aa606ac69381b5196e00545fd85391b0e0744292815f19d6076c01d8009021a020c6c0836701d610d403c8ebf216218d4358829d08062fb43b383b11b06119c229860b1b150056025800480130014025800508b6000c6a983c5001232dc1f581b51c5a181400a841f0d1a152410340159c5a0fac3e58efe80132fec1e28d7f01d6000c6a9815f19d6443485b80311a4e0f446c480091eaa42d49638d871b06362c25e840321c6478c08340098006354c5fd815f19d6076c0ac910d00020efc0a94005802a35fc1e28c650006354c00481d91a4e07746c38d81003633ac25480411b06010c064800501ca007469385df0d7e35ea020c4070dfd00763478d8a801300546bf8043003633ac0328c6501ca000c6a9800107b62fec0af8cb7040648740688193036e14e42a48d270d1a361c08884370012391c6c185d91af5006e00e801b17f500760018d5303b6055400e8040803701240018d5318ca010c0ed8155005200140ac80151afe00041ec8d890586006c6c180450b1616d454b84b71edd006e203801a8093005407f4045856e114c77740438086064c63280151afe0f6c5fd80391afa01146bb8ef31d364afa022c0430326319400a8d7f07b62fec6be805d0092360c047836f0eb61aa435a870b008a35ea024c0031aa6012467581db18ca000400a8d7f07b62fec203843300350126021819318ca00546bf83db17f600e46be80e502be32dc02d83d91b12209c95f86a90d6a3bcc80a870b1aee360c6bd836f008b087446a4043802a35fc05b80151afe0f6c6be80151afe3194040845b0006354c0008bfb00724afc3588efd078a1d9c22092ad0a4a08140e182a317b5006e01c92bf0d521ad407280972162064c2928204802b3194207838108b6005400d804317f6011413a86f31ee101160018d53000a2fec03180e50102000402281931e321acc39b82d71d7a0a74159878f00ce074c0e78d870f4233ac6938d830236093416e40458006354c0028bfb00c6103c0728081000201143af875d0e9e0b5c14e878f00ce074c0e78d870f4233ac69392511b0501163ee85251751010e045808d011e46246938d7b084e0cb444a401b802a2fec6be8c6515c6103c35b87510ec21ecc3d382791b1635ec2ef92ed1b050056632840f008a010400d801d009e35dc1f28d890ada010c6be8e1d04661adc00a873c808705cc20780450006354c1d683670b460e242c5873909961d046c3879f095244346754005887210dc6c584cb1b0d000e000800317f60014675815d009a32da020c0011bdd001685b8004806f0f846c2400580062fec00080051e860f6c6bf8d27196e06547518d8707c20f4c6c2844101de14a4049804b18c900160018bfb00021ea2001c1e700e6058c2cf8cb7022602bc6c38003000a055c0aa90b71046035c6938f0f216a35fc6c183cb097a1c4c6c24005800601cc0f380af1b0e058c65b859f0882001401b804117aa127c6bf803f1a4e020c0e580e700c643cc17e80431cde3af48128c6504ea0aa40cb8ec0808700fc04181cb01ce4ad46be404181aa11046c381cb0226039c03182fd027a01040ab84b90cc60c62020c1931a4e020c0f3852509fa06f41468d7d06be2d6201bc07303ce2502002c07303ce42dc2cf400380e6079c0b18cb70b3e0b8c78340018186000c037800118ca03cc03d800118ca03cc5fd80f71afa00dc6c3806f1aa6072c07c8d850a5203740208d7b000a09d4165404180c6072c21b8bc50d563ac2002c00118ca03cc5fd806301ee35f401b8d8700de354c0e580f91b0a14a421b80030c8e190c32480dd018a31bc693808306be3902000c0371b0e01bc6a980f91b0a14a421b80dd01020254231875f0eba1d8c35a86fb000a2aa404b8001008600e40248d7717f638246be82c1013500160208cb700de)) (q (ReplayFast.packedGroup 6 0xbe017809a808b418402240db8bfe0a6206ac48107f1034627589b0805300a418940c98a022d12056c3410159031624281888187137c7ad40bf8ac61faa015c02b0449004630b80108177212c1dc40b78bfe1572058c65d0d2102be300887e815b17cc7d640ab89ce411204cc565077901e62af85b6805f2474528809900f2027c17580990cc60c8c71184b30e4200ba04cc099096e2a6204cca51015a29bc04c834d145a08447018a85012e1ef43b58a7b015e02ac53040af89d608447f940ad813229441a692611459026604c809b8b4228b204cc099096229bc1918a990136137c54280ab94a20d2c0c28a3e8137025c1718a5114f6026c04fc34b147d026e0c28209150902665288099142e0d042588a6f14c22f942758323171e2a6204cc3231532277c1918a99058612c45378a91013207cc530409994a201c411e834b0a5e28fa03cca9900f2026453740799532262403c8a9107ae025c3e2878d14f645bc2588a8a80f32a6403c8dcb14f501e64ef8a17056a08ec121864d1312215c3df805114c218041d180b100f102663298989025613b48998fbb150a1ef43e287c70ed61b7439a9265070202645488733070a29440f6834306c60d3c0b54099931213b44ef8be90f5a0ae40548be481273a243e186a30fc201d48bb87050125025e1618e88812b198c191850a8127075c21b82a30a95024633587bd0f861c5c351808b8f56043c3e0407b872241e203cc3a309fe0c744404045808a02ea03bc13d16ed01461a2805080eb18242e1917880df03940494057a2da469201dc00f096a247a007c00f00ae256c32b806f12e20e74032866b0f7a1f14376878d00ea240c01d8965002e240c0938499093a1f244a1403b8cae19ac3e2878d0f7a1dec01d86db1b7e06644a78405154901d6007806f0e4a25c2039c401052901be007895b0cae015c039866b0f8a1e34258806f120610c4274912c80df01bc03582eb001e256c02b91bb0666475c4b24073858601aa037c00f12b6195c037897100e63eda037c72500dd01ce007893900ae01d4287894f060a0b0c03940758676250a039c56900de003c02b84b10a1e253c03989272422078446e4073872e003c4ad805710363dec1fb896480df003c49c895b00ae240c19f806f12e20f5c1618e89154a1ef43e9877b072e147c925896480df003c49c890300ae256c32b880b073a019433587bd0ef6492c4b282b504761c6a035c3050a62019e25a832511c1018e1cb84ff0962008c09e8711219e06ec7fb4057801e12c44b5400f8962245c007839d0ca6019c33587bb1b9a018c3a385cd00ae15648ba91a90c0e25341e0803b12c5015e258894712b207848e087e0801f194c033866b0f8a1e3403184b100d617bc007894703c2470442f92110a5a0d7449e400f8ca6019c33587bb1b9a018c8d4800f03c225342af805700de24aa02bc6651276203c1a582eb1261003e32980670cd61eec6e691750c1e181c8d4850d00d617bc3de877b00c612c428c8073060a0c1c02b800f12c501ce8ba860f1292015c037c34d1275003e42e855f09fe003c86e85fd07d236fc18286650b66094c3fd806f07be0e944b488ff014a23ec552406f8cca36b42d8830b075a192c2398ee680d7194c033866b0f7637343de877b00c6252c4ab91752352181c4b7800f03c20fa48a2406780c6194c2e185c500ca252c4b785fd03c2157c4b08e1b049211e44ab4065873a2fa2031c6530962139c22f806300ca1714426895680cb117c27385f10ca619ac90891530f7a1f0c3e28505238214343ab86a30f1a1d2c40187ff13fa1b441f483610826067c18f40638be2117c8ce84e7073a2fa48a9850d1856256202ec39d1855016e15d8c0a80af1b6c74c850708f2117423081cd0d91014e2ad858480a313bc2fc869a809b036c65340498cba143423a86511932018472a87cf1dae0724077877708720ac408584ac808b156405e823904820bcc1fe803480870e045f4403f88ee092201dc65707462fa436d914708b60fa47084039896a4aba01bcbf10faa17bc53580370cfe3eec3de876b0ef600e401d803e80833dec1fa86d905f6085c060403b8f7a1dac053867f0076049c24a8381211500ee3de876b014e19fc84590cb0a063d7c1d787311f9500e623b8218806f00dc01d80390ca600fc2f79133130900fe2f78a80807717bc53540378bde00e401b8a6a807317bc48c40378cfe00e47dd87bd0ed6123c31c8036807317bc01c40379c361ef43b585ef0cfe00dc1c08495007304ac4c2403788ea11cc2f78037025627ca01bce1b0bde1f143c687bd0dda19fc2f686811f9649ac3ed908b17e614740b68091034e27ea00ec6550f36165a00dc37d0b26493c3a4401589f63f9a004cd970b1e36c2002c6cd0a31000e0a080591bf500060028d850916000424f84991afe00242008003009a2fea001c00301d600fc75586a90d621cec3b3806b070e0e2c6c0836506d20f446c18d89011e42d4083856d1b1635dc7b285a90cf10026004849f1afe00146c280030002251c2078c65027a02aa004c49f1afe00146c2848b000600546c08367003600745fd803f00123aaa00ec0010099006e24f8d7f002a3604000840b081e100c2068c6507d6014c0558d53032606bc693801b1bde2fea00dc1c501de000c5e1803f1d5601d435386ad0dc2) (ReplayFast.packedGroup 6 0x1ef43bd82e30dd22a0c8bd8607066243cc81f816d0642131c31f83e903d5028e051806b01ba0c1403191850f7a037c0698aaf01e62ac2069c77b060a0f5c08e8afd01a60d4c58a40d38c5e034c5a8411d8ef60f5c0798aff06a62c5c31780d316b5037e03580dd01460c145a980f314d1034e7d080d31b7d037652380a387ae019c18280a301ba295c182806314123e9c6e587bd0ed60c141dc864d01be0cec3d2856b1c16295206fc305146103761dc864d0bea037406f80f31b961ef43d28113867628ca06fca6501ba17d41dc8383146a0cec12340dd81ba0e0c7d380de81e7195c7e1814c81bf0ee40319243141903760318fa701bd028e1dc80a300c627fc18280dd1f4e038e18284a281bb0d3454e40a387720c14031833b0ca619ac3de87c50f1a037405180df1f4e21c206fc34d153d037619d80dd158e3e9c51c40dd867603747d380e3165103760718ac281a705b41f486a4814717d41c1823501be28e2031c1130bee09d433480dd01e6047416180970f7a1e4c09285010ad204f417181e523f6105c1d980d30146018a092c11d012e1ef43c982c3022603cc28080dd0bee09d42b48669027a0b8c0f291fb082e301208ec0f3022609d43348325169903ce06e80f312f203cc08dc34b12ed037608980f301ba0f5c04b87c70e6a25e401d898304ea24dc8e340dd84ea462408985010ca6122c07985f70ad219a408c8519027a0b947ec822f0766008434a8f5d16922eec0bd89ab0cd637643de87c30aa21e4c351857902aa00ec06e825b02361a3c3e0411ba2ca45f45af820916c503761c08fd91f4a16942ec878b009e0704738820b00da037429e800b1886057c5e6411988fe27140c1814b02761042089c11901e6044c1a089790cd2046408983410d2a0b0c2b48f450af5044e1618112823315a404d85c5060a04641a0857a82331714089c3b9022317dc90841058a0617f4663842f01460412079c19307ae17dc1a282c32422064c2748b791496025c3e387351f02026a039c073045e04441eb85f5058603cc08983451615044e0798111130601cc11785f51d060f5c16182e309ce08d44df898d09420d044788653012e199486885c70c7645544e440f380e608bc08883d7058617d474181131336267c329809709ce08d4332866d0f8a26343c685c701e63bd4296411387ae17d4039822f09de26fc0c78343012e1f143c6892122de2aca088c40110b22774088899d1572272c47e84010c9a0d8c3978ac90f4904462fc840113ba2164829410fa0c2180c4eb8bbd0069043634a87e6821700cc083c5ff0ace09ac0804105811e0b6a080c5e5131e17a207fc945120903f6186863b01a103ee0258ecd053503e657789e481ef4a84812401b855e006a07ac1151eea06a400140f381e623dc49081f1124903ce4948ab7132103ae274850d05de16f2013d05b004d02ae3278eac80ab17d43c984eb070627043834049847e1662007c90d01d6247c007859901e5003e075891f01f2012404d80f5122e02ac00789190bde03b402a864f045e17f448687cf04421e543c0854d0c6e0e043db89150b560d3407b40eb81f203ac04d40f981ea245c07680ab0772137409e8abb1229012607a809b001e24642e2891f009212d41dc40498136003c48c85c5123e243407a89170bde03b402a87ed12260d3402480f7921247244884049869a012207ac4b1122202ac04d80ed0bfa0464486891f01d6137c48a81850696242a055c90d121e03dc48b80550136003c48c864f01561dbc07980f501da003c48c91c91222053448940f7921e12dc07ac00f1232026c2f780ed00aa193c48f85c51d121ef43df87930f4a48fc26d84eb122a244409e847f03c627ac8fd40ed921a03b4079c34d121103b604d80ed122e003c48c85ef00aa00ec48888f50fda0c1c024891281db026c01d88f501d612dc48f40eb801e24642f780550b8a4842074c5ef0135015602a8fa712160cec48640e38d0614348e540df8f262ecc0a28578801f003c071891f13be015648383411219003e06f805501c6247c15a891301c6247c04d800f13be241c2f99053117a137c48789e11229003e48980e3123e037c04d800f121e17c445e805589622442007c91301c6247c32b80df0136386c3de877b0fde18041cc846d0e122fa413383e9121a0ad43ed83f5001e08bc02a8915122202442088201055a241a071c4b701bf037c2e880df1366026c48b8bfd01c60ee406f891310a20f2448d86070e8e0f142e540e5a3561552071c4b501bf244c48f89170fda1fa401d83b901be10048a0839912362fa432b866b0f8a1e343dd8dcd225a45d48d4850d0392184c30891d90a55037e48f803b0cae038c1c08fc301bd038e48f890f122e195c5f4866b0f8a1e34443809a81bf24441dc8e0a807b138423c85130cb644f43ef87930ef600f4590409f8646089a04dca51005e0d34516402f94a229ec06f8989005e2a1404d8a990cc60c8c17188570632027c070c2e3066243cc90b8dfb043a40fc0c380590c4d00be0178a8b03e23f8c3c4877b1d32492c0b690f3147d037e0178a8b01362a64331832305c6215c8e48f591c4629bc1dc891d024e04e409981f51fe60c64461876b04361e243138fe31509026e0178a8b14f6143404d80970f7a1f143bd878d14a20d2c91b8a3f13120d1c87991bd1509)))) (q (q (q (ReplayFast.packedGroup 6 0x427c244403d8102002c0258087010a329465e8cb117a609bc0b08e37007a32fa02fc009013a05ec02b800d2452017c0438081010a146442487ed03ea316c62f8c5d0bbe1a3c630409da1e6002202bc34700110036004800d068e22b2006c00d10f622bc04387f700ae22aa006c8af0012021c1918d6b115a485c8e481271f7e229a004c00d064600340048083010e020463e80b51a7d0026004800d801a0132004c09d001221e4331807f010602048d7813306460b8c2cc8c4f213e0eac3c5409d801221e40418085001a01341918d2e809b0274448400d869620aa004c009001a02cc02680a1016b06bc8d7404d8166013405040b3869a3a92050c87b069621da026c081010a0c8c6364009801a001c2ef8ddb0bc2002402680a10e52213c85a8d98814317640d98582809b001c2ef8009009a020464b8c91020e189416a8c78809b00242f085d90bbe1d4c0408c97000e376c08382d918f2188c64a80810e520f34079884e8013001c00485e10bbe376c394884f009a1824050403d8fe21fdc16288088063182404d4009801a0204003804d0bb2177c0048bc10062116c01e8c610a4e028428688670c6222aa01ec0070bb2013400480310bc2177c6ed851b111e0f043948191216a0502018c5df0102324c2948c61035a076434690e10cea19c4050822b243231ea004c007009a17842ec85df1bb606cc0d587530d1a05a405080310a5219d43388db70672213c85a8008806319d4416400d8062177c0188007010602042ec85e1001a31546a587531a8a05a469e8625020d003601880071bb600f400682b31ed9003606c8753001a02d405980830102312462c8c57189a3c8c2c6874c81b31d4c04180810cf6313a01ec0310bc217640038083010200f46298d49009a02840b48d3b0c46351c041867b1a8100f601885e1000e013401e80a18a1a237a01ec52908be028401e88a30a120f0445640a190c20f042848868807b020404280de806300c404280831a6e077c003875305aa34c408e8d2c8063020c0428d3303be001c2ed80310ea634c434381df010602140b48d2d0cea34d431581068063077c04180850bae47dc692804d0a521d4c6984007810e00c40408007007a0364647403d800e020404380311f4e2c7c085803d032230fc09a8c8b014212a464283c51906049409088470c0636e2092c081010e02142d38c7082430204043808518e2003405985890b5a16746348c8d061215b41278c631c9240943538c771f120f4c5e440d9826a0362085c03d1f4e001c01881350102021c58f8191187e322c085845702963212085c08701020482018c1351f4e00f400380810062035c229844f024a04e40c8900921c2178432586630cc2213c6e0814101e500c609a8fa7007a001c085812503be05140a682971d4e00c20a6c0850102077c0c88c3718e614ec5df814b89520282018ce2b006204546f48ffb07fd051615b8e32824b001c09a8124821704d47d3803d000e02042ef810b0cc6198442790b51b8204e407981910281042e7d3803d0bbe042c09c900921c21f42085c5df000e01fc60b810b0a0643740a280c1037d051686e8c17000e01fc0ec81790e0200d402c807082173e9c01e804d0216041a0a0c0a101021a3c64484a9188d04e609a80070106020462a868f18b104d601e8518824b02040428c750d1e31ca090cc8f01b31a3c645403d8c5e01fc01e8a1a814322ac1a5889680730bec5f04007800e029c01c80a101b20134085c087010203343aa810a81b3001c7e940a19166041c1a6888d05d63f4201cc0070072029c27b8121014222cc31780d8814318bc05080a7024a117c09a41258106021c0428d431a620a2c14285df114a34ec6a486231a8219dc6a341218ea6301c90f40a180fe224401e809d86a621ea01ed1af02660c0201cc62f0099001e0928687007200f40be8181013a028403c85e30bd209ac00386d4807b029c0438081007a01340668755020e042e38f8120820f22cc06cc34b1139033606688ad06962262066ce170106021c7e2404d820e22ba01ec039024a1a1c050817f00f202f201cc0d9024a21e40508039099e1b54338821e8073013409280d9050e24bc0d781b3013a02840538fa7007222c41a5889a8073042c29d82870ea61a1c01c884f0cc2157c2a089d50b9e44da01cc22f0b1200f4066836f007100f6885803d024304d4451403d810e02042a7872d0706234c464803d1195013606c8287125e0274053807f115e22ec47788eb0242238c1a58a3902f60134427803d11b104864578183020f0d2c51c40d980fe049443c8687013a028405380d90ea61a1c04c836f0cea44da06cc12124da041c36a80d907fd041e04e80a7020e305c0be83fb0afa150a090c1ab0366028413585e1006a11bc09086710c9504d61a58892824b06cc3f3411d8c4a026a079cc6b192e164c64340df815a474c7c040d381a62a5c331832305c62e7418c40d39f4e285452780d3056a08bc04b87bd0e2e0b8c19882610f5600ba06ec1f51fc9034e53c80970f7a1e4c16182e301a6037454182090cfe2dfc2708883171607944ed40dd81a63e9c54780dd0bea17dc56540dd812e1ef452782c301ba0d048378d6b118d0376565823124b62b5c3bc899e81a7025c17180d301ba2a0c248863f13b5037610484e3130d034e04b87bb1b9a) (ReplayFast.packedGroup 6 0xf4542400d801a08fc301805d044615148448053027e043a02ec09b001a08fc499805c800f001c543405d800e003411f807700ba299a03bc5f11706174487c405d801a2ce403b8007019a19443d2869b0fbe1db402e85d113f22a5c5d1913d04ee257202ec60317ba161c09383811676124a006c007150e26cc25a80cd001a27dc02e8b9b174209dc4b2400d896a0334006847b139229145ae8277127d003601e84b5019a003456289d916e617cc4b6809c801b00f406689810be212d4533800d0e6a02762e882e1069a0d8c0f8892d064623e44af4077a1da2dcc27789e6800f02740038076813b037c32f405d862e2b82003c09d01aa17bc0038b430696017204ec0d9019a2e3c04e80df89622f2a06ac9df000e035206cc9df01b102764ef809d01b30f5c540409d93be001c04e80d596820d2c5b2409d813a001c1a58a36813b033402e8fab171d01762f78b66800f3e9c00383d7012e1ef438b80cd1f4a098402e80770cfe027413e8f9d1509027632c84b1132901de00383d7012e1ef406680ab20de2b8202ec0071f4a09c41eb80970f7a1dac16180cd045e29241418fd9024e01dc5e59211028615bc24a8ad2800f026c54089df141e17cc4c088410ca61934066805d1506170c846809d000d0176066805d14ce2f2c3a18a72819b29241a1898080e701cc4e140c384e23dfa05fc30707ae0d3452640b984d2486c7194085854603c404240b788ee142436b90c8816b17c415e40b385e23432056c0c31b7a2e5a050ca45139e0ea4246409d8f7e0a4a043c373085901fe3f081d70be601d48bb82a3058e10dc03f8358803b18242df854f0bde0c1c04b801d0fc201d474187c305421e743518e790b2a45dc21a80f1010d014e1ca805280fb060c2d784f7088900b612f8c2513be0ad405085cd22820b4c11d82e30aae19948c9809d005a4184361402d85c619a4016883d171e12847d28333064230c4091807c814317348a082d304760b8c2ab86650bda218c83c807b0e321b0c01a8591214a048c879863c813b0b8c8c9805f05f64504169823b0aae199427e8bbb1ebe048c3618af1185502661718015004901fe395807e812721bc03188ec800f001c0494087800e40aa042c0071d85020e00386c48103001c3c7407f800e1b1a02fc05f0b9a155c05f86650bf641843a382ed0786045c17f405f8b9a26b202bc133118501366fd80f71f4901265e580aa808b29641c18a66807b3e74507402581720c7200ac23704a609ac85d4005851243a2000d061000a12640004005873a2e9439284b1002e2ed428c80ff040e307416a8d60800312c40008bb50002141427984d107fa0e7409b8c00800304dc1ce8c01026e000409f8555073a12c4279813f002a0ff41bf83bb0009005601984f3025900061ce813f0aaa300402e8c090962146417d82f90c962a5c33385fb01aa009404c80011b46164c6d78b930c3500363288f26800f001c00a87bd0019005600a871710660204042809b015a208200acfa710560d2c419400d9c36194c003400b821200264e283aa800f20cc0058009000e1fc40f6834310b6020c040800d10da12cc432886709da04ac23a848f0dde0692006c009000e1fc40058fa30dea1e448b78866800f001c1a68824800f002442d800700fe020c331809b058a0b5419182e31a720c6c18c8f7d01c244fa005c00710210026004803d0106021c00588e3001a1bac70b84c711b10036004800b007a015c47184e3115e0d0c0418081034a07b4402400b90b6002c00680491f4e0132006c057002a0034022885b0d261f9c27c88c8808b005427183430106021c0408651040211dc70b84c503da02745808fa7020d005601e88448017015c01e800b11ce00f445683430bfe216c34987e7002a13e445b805f1195002e42d869300ae002404180870102002c05088ab068601143f384f9119e11dc26281ed100d01161a184e30106020402f80450dea06943f381ed09f21ff2050c4e310b61a4c04180870102131c3bf87590fce13e400688b11fbe229a006c083010e11e40408343098a07b4007400b8016138c0418081068600343c186f5034a07b404ec5ff10b600543fc400d8106021c10085ff10b61a4c3f3801509f222d2004c007001220741a68817001a027442d400980120cfc1a18fa711210026274803d0106021c0408009115a3f143c186f5034a07bc3fb4009807a216c04180871f461bac70b80cd1f8a002404ec04906460dc201ec03d1065017e04380810bea0e0c4458759082901163278b04807b00f41a58fa7113900f601e80571f460d2c37887590dea13a41a18007010e020438f805f008a3e9c44d8559228202da022c893008a22fa02fc64f223d015e7d3800c807b17fc42d88490d2642ba006c00710320d2c40e400b90b6228c4cb88ae800f216c25b800680130d3444240078012001c331832305bd001e00482e500be0bfc25a86730012017c7ec809d02fe05ec172840900ae0034003807f010e0204005803d0356487410590ab24f23e9408182710b8204144b38c3f18ee2f240af861e807b3f6417282ff02fe102403f803d014206cc19882e504e21e2c2e085fb09361d1a050c087010230fc62e815d069a1fd201ec2e502fe427c7d285e120e9002e004805f013a05fc172840900ae001c03f8081001606ac0f48129007a)) (q (ReplayFast.packedGroup 6 0x26ac03b80970f861a8c00987c10135004e03b80970f8e1cd43e186a300da018c2928053080226ac0278013003e0d2c007809b1b86183c30682c908c60d443ae88290101013e0368063010a001c03e8077012e1ef43b5804f0026291c1718045148a11d423684871172417c3ed83b707024794181408580fa01dc00f8569008a026203ec06d00c61494029407780da018c292830500a501b6503834b0026281202ac501082e3ebc09e8c0480a7014c25880970f8e1cd43e186a30f7a26ac171806d148a0154521406d9356026c0368a090f82370c7c0843901de118c15881c90eba20dc040406d8026015458e4053935612c483180e9003e19343d28013089621c2027c4b1009e25e402780130235013e1eb80970f7a004c029804f028613b458e404f87ae013c2768a0a809f004c02980970f7e013a029c0970f7a004c52284ed00a62a8c54a8abc80a70b0c00f8110809f014c1a58aaa8027004c031804f077201b403b899b09de011456340778ad2004c0518063009e01b404983b90cfe025c3df801f0c9a0464003804500ed01b61dc84e709ba13a4003904f023201144c9404f8026028c04b87c70e6a1f143c6856900c6007c02785f50bde01b403e89a116da249c43991971c4e3ed421b81d7010901f6009804f0bde018c572406d809e17bc009806315ca013c2b48927009e01b4003801301463cd404b87c50f1a1ef43bd876b01ba2c6428184831fca142422d81e70d7a0e4c522406d802635ac051404f8026028c161801f2421004e4d5804f003e01f404b82eb0f7a35ac0038013015641bc0364013809e12c48c4807d1ad6001c04b87bd0ef60bac29284df09c202740098b97010e2b42009cae70bfa13f4879833102da05ec138826f098e0cac1f4801308550276560808716f502665b68073148901f602784b10ca60d1c33587bf0ad20c14564801f0c9a001c91f866d09be2952027c4b107ae025c3de807d013217dc0278a45113e050a04cc3d70586025c3de801f0ad227c404c869d1246264c30a8ac281332304908407d80fa0f5c04b87bd0ed602560768973137a282a03ec52508da0f5c017840107ae01f4043c0970f8e1cd43e186a3058629143e08dc31f020ac421c80ef08c607243ae883b010101f600f83d70bee01cc00383d7003a034c33280c30fb6157c1cd8bd680ef3cfc91f8ac680e7137c5c7406d84122b6a027c01f09160f5c04b87bd113e490200fc04f00da007c429801d10e9007e00f806d1112128402780970f7a0b8c1618055134a140c329876b0f261a0c332807306060b3409381330cde123c00384732466110a039c6810ad208bc1d980210ae615e42a683810c961edc244406d91e6013c04b87bd0f260b8c161801f0d0215a4334806d23f608bc1d980211d0615cc069854d0cca192c24486e900f901b600f804f024e025c3de876b05c61a0c8dd80071ace29141a0820915a1013e2b48669064a0dc44d58305003e26940f98888803f1a0c3408569008a12c405180630586025c3de87930ef601cc0118b4d027a0794280822f007627ac0dd85c722c2125c003801f076609145dd8af3038207a4027816d02f642ac73884c1242601b42848ac6803f007c3888ff680df15a42a6855f0a7e15ca02ec5f50da5016e1c8855920c217ec11d83ab021204041d0805a8067277c50a402b806600aa029c64f0c59011625a84ff09621a5473d403f941600fc5084041856a0f8c7eb40398bde2caa008c64900490036331867c800f29241a68a25000e00448d7813306460b8c2cc86631186017c540805d0022001c00680410b3208f433182e3235e04cc00380cb0bfe01e401c909f017a28da020c34d144a001c0088569012900360088569000e003404a805c801b001c00884b500ba198c171832314ce010400684b7077100360088045235e049c2cc822f0676193c1f8869b0f2e1db40068a58808b15a42f782628083140c30280a7096e021c8c18be0807b049c4da401180ee2a1c008803d13be2a0201ec011150e00f415a8a80807b004401e8041150e025c3e186a30f7a1c5c161822f008a29241a5834117ca09f41308fa51502022c5a14045845e004401e8041000e0b5454380970f861a8c3de8717058617f46f0861920922b9c2368a810ab208ec1cc83ab08d202bc06083110a922e6449f808b12c901061718a87012e1eec6e68007156a2b7c4358ae1069646ac553802d15b2034c8d4807515ba014c57385a480232a1c04b87bd0586001c008822f14920b8c01182cd0696299c02a8a590bfa412430c8ae7000e169451b40118ad22a1c04b87bd0f260b0c00380110a9e40847418575008a17b4131838105561862008c2e3000e2a1c04b87bd058601044748bb90cca157c32580450bfe0b4404c8015173601545c085030c32029c008808708d602e40ff404596ce1ef438b803d15c20d2c2fb8341236e2d0a020ca870ca6001c04b87c70e6a1f0c35187bd0e2e0b0c0c985ef1bae010401e913b0c661834507800f1492471c1a0806f0501010654380970f7a1e4c16185ef0ca6375c1c080070196009c02280a70bfa15cc2bc854d070202e402082a680a717cc2f88ac4801b0e0c2bb80d0800f01dc0298007001a0b8c19184b50d95014e0298077949201761a68a2480a7001c006809f000e46bc2cc823d0cc612d42af85ea807b) (ReplayFast.packedGroup 6 0x2832019c03313be006c29283b917ca414a019c65313be0ad400d8525077218041cc8be90cda3a2404d89e10be6156401f8006805b00b4012401d8026064c00e84a1067e277c51d401d803614941dc8013003a28ec4ef9053140a00b62f9809a803b026c00d801d01d6299200ec01b0a4a0ee400e801f806e414a00ec01b003a14941dc80250be2450400f4025a422010c123401d803614941dc8013003a2a3c019865306d9007600d80130caa170c38285f10be6007c00e8a6b13be282a00fc01314ba277c5f2401d8caa170c33587bd0ef600dc0c9801b073202a40b780068037004c00d8a89056a277c117801d0586026c508865300262a240488a4a803b006c525834d144d006e334801b003a0c9400f8025013500a61a68a20804b277c7dd87bd0e2e0d3450183410be60b145ca8a1a803f006c00e82b5048612c433483250ca628745228353145e485c87981270fca060c3378006803b006c04d89df0c9a025c3de87bb1b9a007400f8835140e28bc25885f3067a29143d2807309d6001c0208a42803f026c4ef801f005a0d2c51e401f812e1f0c35182c3069618243e08a04803b006c04d89df064e007401680d30d02025c3e186a3060e01d41ad882f00fe281a00ec01b0962025c3de82c30136277c00e8a07148a194c2f99191225e01cc2758979000e1ba4521401d856a08ec12191890962025c3e186a30f7a1dac38b82c3013608bc4ef85fb011600b45058033012a1d1450480630669006e7dd8013149a006c1a58a3a8037004c00c898505ca006c3418347000e082453b401b8f7e1ef404d801300322614326801b0faa297491f87a5000e13ac0a38a6a8037004c326804514d600dc3d284df0dd2001a00cc013149a003c0c9834303da02fc514809706961ef43e387bf14761cd47d28363057e00640228a6b013600dc89740198326004c326828314ba1e2c0288b871425005e1a29052802b011453540138026006400a80170c8a1924240847f00520a0c2ff8237003e040200bc01500d600742fa8015003215a433482c3012e1ef43c982e3004a0a0c11785731fea153425880172002081c43e85d31ad9005e00a801d0bea0b0c04b87bd0f26009400c8283045e15e41c084b1040e15cc2a885530a9a3fd417187bb0ee6373418382fb002e20c4003864b0cca0c3c43e8a7904ba356c8bd801b09550096280802313d6498200fc08d0049007600985ff003a17bc2e2801900520a0c117801f14b6498c26d80150d1a19a425886948053005425880150a02004c334810c803b007400c8b56803b0d2c00f8019166100560098fa7003a0054071401d80263e9c334801d1356194c33587bd0f260174117838309d617d494a8bb2803b21c400ac2c3005207cc00a8039003228c200ac6690052025c3de876b0f260b0c01e80130bfe412401480970f7637343e186a30586006400a867f09be001c1a588d116ae00745aa86650abe01240bb804704d622a43038f8507fa0b8c46d404985c608dc11e86c2808f141400980970f861a8c39382bf0d1e44ea00ac01906960c9c04b87bd0ef6004c5ab801d01562d5452d86650abe0b8c168864b08e6005434b8b4f000e144c194403d81fa00f402e40298052006452a4029805200e67d48012805300a40898a448053012400980970f7a19343df8047000e0b8c168801900721e4c16185ff0196012c2c4908f1fea0e0411783030052096408f822d10860302025c049012e19343df8047000e006453682e300260b44065804b0052189c00a844280970b8c04b87bd0f260b0c009822f046e01bc361866514d9012600c8039012e1ef43c987bf0586004c3268283045e15cc7fa854d003e08f411b8049008e143c3d2800714d213bc42a80c5103e1f32024c9b7003f3e9c0094019808a004c18280970f7a1e4c16186050cd2412400f806d00a6012400c826904da012c1c0839b009e0fa41f983f7083610746f5869500e207fc2354071800e011418280970f7a1dec3b587930586028486480710a9e0d2c59a40718ae243ec33f80ad0a262e5a027c0130c0a011418282e3012e1ef43b587930586178c322854d0aea43ec117830300e22c2403b404b8ad2174c025804f09f611b477f404b808a42d402540198c0a15a42e9806d008a2fbc00c85e70a9a01f4025c4b908da0f9c02589e280fb18141c0841d1e6615d2024c6050ad2174c03680450f2649cc96392bd01f601247818e33045e12e423683e7070210742ba854d1e8d01263029273257a03ec02285690ba601b4963876b04d209b42d385df126a035c22c808907ce06341c08007219226dc024809a80db011403184b880a708dc03882e6803f004c3029049008a0c1417180970f7a1dec3b586650abe192c2398015003e001c029823d014a15fc1cd83031eb2054406d83b91eae109c17b83e9210e29a2029c013060a0b8c30290490cca157c3258015003e011402984fb00c637dc01a81231fa20854009855f08da181482480630cd2011417186650c96005400f8df723f601b41f4822f000e025c3dd8dcd0f7a1dac3c982c300fa0e045f382870032181c04285ef22f6205407c8b8e810b001c04b87bd0ef627b4056851316c101f62bc85ef00ef02841a5858080db18147a382871be9018e23684fb07ea1092029c669009f011425c401f8d321b0a009c06d009e))) (q (q (ReplayFast.packedGroup 6 0x460009189078617443a3400b896e0002004c5130a1229d2003c1f5144d00060038091002a00b400580750026004400d801f0002002432780070962012c03687b501161dcc255805c8027007c03b4011803e01dc00c801300fa002432780650d0a1cd400880470042006a009c0190026002c03a8007006e12c4031801f0012193c51c801d002e395200cc019008612c40034019800e024c292810c8023007c0124001803200b401180010032008c003802d027a416c0158027002223841cf838f10020c92011c007005a002c00480850026014c01c8027096200ec02283811472021c00e803d03ea17d43c3852c8033008c00c8084804700b413a8001800e008c03383b30cca000200cc007005a04f400485f7001601cc13a854f008a008c258822f0766000432087af070200645e7402d805a005600d8fa7002900b600f802f004b006c037807d001201c4024864f069600b40128fa504c209fa017c01f00fa0024327804f0082011c05a8735007e00860388088803f0114003401d9472139c01e4019811e0092000c0070122011400080230192238417a8054802f28e422f803c800f006400b8049003601ac04190f302da005c03280070ca2068c00740178036000400ac34b0059004e1a5801a800f026c00385f10049001e2f7800900fe08fc4994001800217ec0054001802e007400d8013069a00cc7d38071000e000400c84df0ca2005c17291e7045e1ec2009c2eb0666001c000801909be19447d3800b002e05b400a8013072201ec2c2808500e208bc00f83410f6200ba00fc05104ae291a00ac17f05d64124072800a802705fc824800b00260eac5ff401382fe0bac0039049001646ac04b40018002002e00f800b002a004c00b80090bee193c7d382e5059a08bc038801d0c41007e172800b1ade3ebc25c401580161e62009c3b91f4e012c05d80148017003c00f800b0bfa004c28984790962005c00485f7004208bc7ec80250036006409384e106821b3a010c01305ca0ccc7d3807105aa1c34258817f00f235e46cf80210abe1994053864a80f3002c1728333216e13f47d382d500e205ec0098f610a72031c7d28079059a33946a78def02c22fda03cc1c10009002e003800b013a43cc050802502da05fc2708095059a01e42f186071d0e007a04acfa7014213f434685490129002e824846d00150286323809d21e60cbc2f4409da1e60fa40098017001217dc327816d0962006400e84df1bb9025e01a827117b217a42298130812b07048748330802713f47d38099012e02cc172922100260cda00ec3410035005604c80150276140404c809701661fcc8ca40179f4e0072003c099231202543468017000e19241994007812a14dc0034017812a005c05080a5014611644dd4017812a025c059809d082200d42908016813b111418a4097812e027405140a58132025405240a99456026c2df8a2880971374270804a814f12ec244400789a6001a052c4d5000d028e26b800681430fec003409d87fa001a04cc183000d025e2428006812b13dc003409389e6001a048c4b50001023e273804280d704ac007406580ca12c402484ed0031019603580650d2a346a046c34d1445022e8d6803a81130b84007400980122a4a000c0090001021e0048b46810b002454b40838012240203fc00911ad01f600489d280ef00242ea407580121772039c00913a101c60048c1c80df0024574406d801245a2035c00922cd01960048b8480c7002459e405d80122eaa029c009164901460048b70809f0024567404b80122e22024c0091315011e00489a280870024546404180122baa01fc009157d00f60048b3280730024556403780122d2a019c009162500b60048a40804b0024531401f801229f200ec0091431006e0048a52803300245384017a17e001a00ac47f000d004e4dc88da801717f4252838d0b49002600989df0026007400d8525002a00240058007029e204c00b8e890f763734020400b8016006c28484dd00120054009801d064e3eec2418dcf0f7a1f1422d84390c0e0ac43bd878d1fca03bc0e48fcd07d2023c25f84c308fa05c4373808310760e4c406400b80361df400e4009803a0c9c00d800b1f761ef43dd87c50ed61dec6e6878d0012001c86489cd0e3a3e7c241928d1fca1b9c0e7843f08060ac407788370105002600d800b09ca004c15a8015003a00244b9897b0bf200941a0812f12fd002608490610011002e00982b5003a462400c80070016004c00a897d11e600b200cc01d05ca0054009801b0a1200644be80651d12348c3df860722ae0fa47e640198026006c3928a550136117c241401580360054340809b0be603ac506401787322fa200ac01b0ca613c484040138036004c00a8a5d09ce00644c2801f14262b2400b401f9f4e007200cc01d00320d1c00340199f761f143c68013002a297400d85092206026a00ac01b00263eec3de87c50ed61dec3c68019130a17f400f8007016e005200fc0130032261400e801b0a4a053a00ec01f003a277c39284a1005b011400d85250e4a233403289df181d007e0098a3b0696293200ec01b002600740168a3b14d6026c00f833b025e29da00fc01b0a4a0ee400f402d803614941dc89df006628cc502802d0066006c51989df140a00741a085ba806700744ef801b00660cec19e8a0b025e) (ReplayFast.packedGroup 4 0xee400680110032194400b85ef002a0b141a09171069a001a00bc65111fa284c00283b90be60d041a6801722e10066002800d005100460088a07013600440068a1d000a17cc523865d148a11d40a4801900c23fcc1a287690ee21dcc36f84ad095e05940b3850d0a2a145c03480e703f61bdc1ab8080802300340468005013600542f98011001a0d3400c806114410066002800b07710056006834d1405004616a809b002a00441a083430016266a00ac3430a4a07d43a390f90032005402d8207185232aa008c74721f20e6402d40019436004401886071456157c000401783ea2c3a001c017000500760b683cf0131006e4cc850d233d00063948000803326cc00040178cf6000200ac2fb0005004e0068a1a8023166c006c0010646000a004c0990665001625a80008007000400580030cc60b8c18c831b000a002412985cf04aa12d400690b70d0e1a248d7859917aa01647c18f1b255223540de80d706f61e2c79840098002000c17186630636000404f800580020b8c331805f0ba212d4006868720ee46bc02b8bd48007286c000800b21e63e946fd921705ca462408a927b043a016401a8409096a000c07a8099035e06c41aa8011009a386400282750d1a19c433a83770b82427c2b08009015230341f080ce8013002c1aa800911c9)) (q (ReplayFast.packedGroup 2 0x3450e816d14961dd4523400780020014095800b001a286c1a682e5066625d451381f5003900160068004800300047d38012800b00140148a448003026c005800505aa00341dc8007148a00448cf8a47003611d43f180010c4a4302008c005148a003452580110162291a008ccc11e0e254c67f4007800a) (ReplayFast.packedGroup 0 0x6003c0038001000a04ac4bc801321e60b9400380090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26689 : (runProg 6 (evenMask 217) (s26689,get4 s26689 0) p26689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h63 h64 h76 h84 h90 h94 h96 h100 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4014 u76 76) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,Z5040,Z799,Z799⟩,⟨Z1924,Z6815,Z1924,Z1924⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1102,(R (R Z5166 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u121 Z2117 121),(R Z6999 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z368 71),(R Z4746 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5434 u96 96) u107 107),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u126 Z2393 126),(R Z7250 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3491⟩,⟨⟨Z632,(R (R Z4913 u20 20) u84 84),Z632,Z632⟩,⟨Z1712,(R Z5729 u120 120),Z1712,Z1712⟩,⟨(R Z2608 u122 122),(R Z7590 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4123 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z5092 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,Z6889,Z1963,Z1963⟩,Z2884⟩,⟨⟨Z290,(R Z4425 u96 96),Z290,Z290⟩,⟨(R u7 Z1135 7),(R Z5219 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,(R Z7043 u28 28),Z2180,Z2180⟩,Z3328⟩,⟨⟨(R u65 Z430 65),(R (R Z4771 u76 76) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1393 u95 95),(R Z5516 u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7286,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3548⟩,⟨⟨Z667,(R Z4934 u120 120),Z667,Z667⟩,⟨(R u100 Z1754 100),(R (R Z5793 u107 107) u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2649,(R Z7746 u28 28),Z2649,Z2649⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4157 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R (R Z5113 u20 20) u84 84),Z909,Z909⟩,⟨(R u7 Z1995 7),Z6912,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z319 71),Z4532,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,Z5258,Z1184,Z1184⟩,⟨(R Z2318 u61 61),Z7126,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3384⟩,⟨⟨(R Z488 u76 76),(R (R Z4833 u76 76) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1515 62),Z5560,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 Z2493 108),(R Z7357 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3642⟩,⟨⟨(R Z704 u94 94),(R Z4976 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1817 u107 107),Z6097,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2668,Z3861⟩⟩,⟨⟨⟨Z88,Z4211,Z88,Z88⟩,⟨Z1023,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1023,Z1023⟩,⟨Z2050,Z6945,Z2050,Z2050⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z336 7),(R Z4614 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1256 u26 26),(R Z5289 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u62 Z2356 62),Z7201,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3441⟩,⟨⟨Z551,(R Z4877 u76 76),Z551,Z551⟩,⟨Z1620,(R (R (R Z5622 u96 96) u107 107) u120 120),Z1620,Z1620⟩,⟨(R u121 Z2547 121),Z7441,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨(R u71 Z746 71),(R Z5009 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6759,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u117 Z2764 117),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4039 u76 76) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u96 96),(R (R Z5062 u20 20) u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1931,(R Z6843 u28 28),Z1931,Z1931⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4350,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,(R (R Z5172 u20 20) u84 84),Z1109,Z1109⟩,⟨(R Z2131 u107 107),Z7021,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3202 126)⟩,⟨⟨Z387,(R (R (R Z4753 u20 20) u76 76) u84 84),Z387,Z387⟩,⟨(R u31 Z1358 31),(R Z5441 u96 96),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u63 Z2404 63),(R Z7255 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3503⟩,⟨⟨Z646,(R (R (R Z4918 u20 20) u84 84) u120 120),Z646,Z646⟩,⟨(R Z1735 u36 36),Z5736,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2613,(R Z7595 u28 28),Z2613,Z2613⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4133 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z5096 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1973,Z6894,Z1973,Z1973⟩,Z2891⟩,⟨⟨Z294,(R (R Z4434 u96 96) u107 107),Z294,Z294⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5230,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2207,Z7069,Z2207,Z2207⟩,Z3352⟩,⟨⟨Z444,(R (R Z4781 u76 76) u120 120),Z444,Z444⟩,⟨(R u31 Z1450 31),(R Z5533 u107 107),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2463,Z7325,Z2463,Z2463⟩,Z3610⟩,⟨⟨Z679,Z4955,Z679,Z679⟩,⟨Z1758,(R (R Z5799 u107 107) u120 120),Z1758,Z1758⟩,⟨Z2656,(R Z7760 u28 28),Z2656,Z2656⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4163 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2010 71),Z6919,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z324 71),(R Z4555 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1202,Z5262,Z1202,Z1202⟩,⟨Z2332,Z7175,Z2332,Z2332⟩,Z3390⟩,⟨⟨Z503,(R Z4851 u76 76),Z503,Z503⟩,⟨(R u31 Z1555 31),(R Z5574 u120 120),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u108 Z2499 108),Z7391,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3649⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4983 u96 96),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u100 Z1848 100),Z6725,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2689 u20 20) u36 36),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4223,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5150 u20 20) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2056 u36 36),Z6965,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3071⟩,⟨⟨(R u7 Z340 7),(R Z4640 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5301,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2364 62),Z7216,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3449⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4884 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u1 Z1666 1),(R Z5633 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z7448 u28 28),Z2560,Z2560⟩,Z3707⟩,⟨⟨Z764,Z5014,Z764,Z764⟩,⟨Z1871,Z6780,Z1871,Z1871⟩,(R (R u117 Z2770 117) u125 125),(R (R (R Z3977 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4051 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R Z5066 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1939,Z6857,Z1939,Z1939⟩,(R u63 Z2842 63)⟩,⟨⟨Z247,(R Z4371 u96 96),Z247,Z247⟩,⟨Z1121,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1121,Z1121⟩,⟨(R Z2160 u44 44),Z7028,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,(R Z5496 u120 120),Z1377,Z1377⟩,⟨(R u63 Z2411 63),Z7269,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3519⟩,⟨⟨Z651,(R Z4924 u96 96),Z651,Z651⟩,⟨(R u100 Z1741 100),(R Z5744 u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2629,Z7615,Z2629,Z2629⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z5104 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1977,Z6899,Z1977,Z1977⟩,(R Z2902 u64 64)⟩,⟨⟨(R u7 Z306 7),(R Z4447 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5237 u96 96),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7076,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3359⟩,⟨⟨(R Z465 u26 26),(R Z4815 u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5539 u120 120),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7338,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3616⟩,⟨⟨Z685,(R Z4963 u120 120),Z685,Z685⟩,⟨Z1782,Z5818,Z1782,Z1782⟩,⟨Z2660,Z7826,Z2660,Z2660⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4172 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z954,(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),Z954,Z954⟩,⟨(R u71 Z2018 71),Z6926,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z328 71),(R Z4578 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),(R Z5268 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2342 u125 125),Z7185,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3424⟩,⟨⟨Z519,(R Z4857 u76 76),Z519,Z519⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5600 u96 96),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u57 Z2515 57),Z7412,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3665⟩,⟨⟨(R u7 Z720 7),(R (R Z4988 u96 96) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6738 u28 28),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u100 Z2706 100),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4232,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1067 117),(R (R Z5155 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2080 u120 120),Z6976,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u108 Z3103 108)⟩,⟨⟨(R u7 Z344 7),Z4686,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z5421,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2377 126),Z7222,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3455⟩,⟨⟨Z620,(R (R Z4891 u76 76) u120 120),Z620,Z620⟩,⟨(R u65 Z1694 65),(R (R Z5650 u96 96) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z7481,Z2581,Z2581⟩,Z3715⟩,⟨⟨Z774,(R Z5022 u107 107),Z774,Z774⟩,⟨Z1899,Z6788,Z1899,Z1899⟩,(R u62 Z2786 62),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R Z5071 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1954,Z6885,Z1954,Z1954⟩,(R u117 Z2864 117)⟩,⟨⟨Z270,Z4391,Z270,Z270⟩,⟨(R Z1127 u94 94),(R (R (R Z5190 u20 20) u84 84) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2166 108),Z7036,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3318⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u95 95),(R (R Z5512 u96 96) u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7278,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3531⟩,⟨⟨Z655,Z4929,Z655,Z655⟩,⟨(R u100 Z1750 100),Z5763,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2642,Z7630,Z2642,Z2642⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4146 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R (R Z5108 u20 20) u84 84),Z897,Z897⟩,⟨(R u7 Z1987 7),(R Z6907 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z315 7),Z4524,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5241 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7100,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3376⟩,⟨⟨(R u90 Z483 90),(R (R Z4823 u76 76) u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5552 u107 107),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u108 Z2487 108),(R Z7343 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3632⟩,⟨⟨Z693,(R Z4970 u107 107),Z693,Z693⟩,⟨Z1791,(R Z5829 u120 120),Z1791,Z1791⟩,⟨Z2664,Z7852,Z2664,Z2664⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4182 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R Z5140 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),Z6931,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z332 71),(R Z4595 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5277 u107 107),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2347 u125 125),Z7195,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3430⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4871 u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u31 Z1574 31),(R (R Z5608 u96 96) u107 107),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7418,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3675⟩,⟨⟨(R u71 Z733 71),Z5004,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6753,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u117 Z2755 117),Z3879⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4318 u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1079,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6989,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u71 Z364 71),(R Z4737 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1322 90),(R Z5428 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u126 Z2386 126),Z7237,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3471⟩,⟨⟨Z626,(R (R (R Z4908 u20 20) u84 84) u96 96),Z626,Z626⟩,⟨(R u65 Z1701 65),Z5712,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2586,Z7519,Z2586,Z2586⟩,Z3733⟩,⟨⟨Z780,Z5034,Z780,Z780⟩,⟨(R u117 Z1909 117),Z6807,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u62 Z2792 62),(R Z4007 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4015 u76 76) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z5058 u20 20) u84 84),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1925,Z6816,Z1925,Z1925⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4338,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z5167 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z7010,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z369 71),(R (R Z4748 u76 76) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5435 u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u126 Z2394 126),(R Z7251 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3498⟩,⟨⟨Z635,(R (R Z4914 u20 20) u84 84),Z635,Z635⟩,⟨Z1729,Z5730,Z1729,Z1729⟩,⟨(R Z2610 u122 122),(R Z7591 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4130 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1969,Z6890,Z1969,Z1969⟩,Z2885⟩,⟨⟨Z291,(R Z4427 u96 96),Z291,Z291⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5222 u96 96),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2187 u122 122),Z7046,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3335⟩,⟨⟨(R u65 Z431 65),(R Z4773 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),(R (R Z5518 u96 96) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7294,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3550⟩,⟨⟨Z675,Z4935,Z675,Z675⟩,⟨Z1755,(R Z5794 u107 107),Z1755,Z1755⟩,⟨Z2651,(R Z7751 u28 28),Z2651,Z2651⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4158 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z910 90),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1996 7),Z6914,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z320 71),(R Z4542 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1191,(R Z5259 u107 107),Z1191,Z1191⟩,⟨(R Z2319 u61 61),Z7146,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3385⟩,⟨⟨Z493,(R (R (R Z4835 u76 76) u96 96) u120 120),Z493,Z493⟩,⟨(R u62 Z1516 62),(R Z5563 u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2495,Z7383,Z2495,Z2495⟩,Z3644⟩,⟨⟨Z705,(R Z4980 u96 96),Z705,Z705⟩,⟨(R u100 Z1845 100),(R Z6409 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2671,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4212,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R Z5146 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z2052 u36 36),Z6953,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z337 7),Z4623,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5292,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2358 62),Z7202,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3443⟩,⟨⟨Z557,(R Z4878 u76 76),Z557,Z557⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5625 u96 96),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),Z7442,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3692⟩,⟨⟨(R u71 Z749 71),Z5010,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1863 100),Z6761,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R u117 Z2766 117) u125 125),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4040 u76 76) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R Z5063 u20 20) u84 84),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1935,(R Z6845 u28 28),Z1935,Z1935⟩,Z2832⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4358 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1112,Z1112⟩,⟨Z2136,Z7024,Z2136,Z2136⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,Z5454,Z1369,Z1369⟩,⟨Z2406,(R Z7256 u28 28),Z2406,Z2406⟩,Z3505⟩,⟨⟨Z647,(R (R Z4919 u20 20) u84 84),Z647,Z647⟩,⟨(R Z1738 u36 36),Z5738,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2619,(R Z7596 u28 28),Z2619,Z2619⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4135 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R Z5097 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1974,Z6895,Z1974,Z1974⟩,Z2897⟩,⟨⟨Z295,(R (R Z4435 u96 96) u107 107),Z295,Z295⟩,⟨(R u7 Z1145 7),(R Z5232 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2210 u44 44),Z7071,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3353⟩,⟨⟨Z453,(R Z4802 u76 76),Z453,Z453⟩,⟨(R u31 Z1458 31),Z5534,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7329,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3611⟩,⟨⟨Z680,Z4956,Z680,Z680⟩,⟨Z1763,(R Z5800 u107 107),Z1763,Z1763⟩,⟨Z2657,(R Z7761 u28 28),Z2657,Z2657⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4168 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2012 71),Z6920,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z325 71),Z4559,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),Z5263,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2334,Z7181,Z2334,Z2334⟩,Z3413⟩,⟨⟨Z514,(R Z4853 u76 76),Z514,Z514⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5584 u120 120),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2500,Z7396,Z2500,Z2500⟩,Z3651⟩,⟨⟨(R u7 Z714 7),(R Z4984 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6726,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2694,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4224,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5151 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z2061 100),Z6968,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4651,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),(R Z5310 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2365 62),(R Z7217 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3451⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4886 u76 76) u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1672 1),(R (R Z5635 u96 96) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2572,(R Z7450 u28 28),Z2572,Z2572⟩,Z3708⟩,⟨⟨Z768,Z5016,Z768,Z768⟩,⟨Z1893,Z6782,Z1893,Z1893⟩,(R (R u117 Z2771 117) u125 125),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4052 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z5067 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1948,Z6858,Z1948,Z1948⟩,(R u63 Z2843 63)⟩,⟨⟨Z267,Z4379,Z267,Z267⟩,⟨(R Z1123 u94 94),(R (R Z5181 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2161,Z7030,Z2161,Z2161⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R Z5506 u120 120),Z1381,Z1381⟩,⟨(R u63 Z2413 63),Z7273,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3521⟩,⟨⟨Z652,Z4926,Z652,Z652⟩,⟨Z1743,(R Z5750 u120 120),Z1743,Z1743⟩,⟨Z2632,Z7620,Z2632,Z2632⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R (R Z5105 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1981 7),Z6900,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u7 Z309 7),(R (R Z4459 u96 96) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R (R Z5238 u96 96) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2280 108),Z7079,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3372⟩,⟨⟨(R u90 Z472 90),(R (R Z4817 u76 76) u107 107),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5540,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2482,Z7340,Z2482,Z2482⟩,Z3618⟩,⟨⟨Z687,(R Z4966 u96 96),Z687,Z687⟩,⟨(R Z1787 u36 36),(R Z5820 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2661,Z7830,Z2661,Z2661⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R (R (R Z5125 u20 20) u84 84) u96 96),Z958,Z958⟩,⟨(R u71 Z2019 71),Z6927,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z329 71),(R Z4579 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5269,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2344 u125 125),Z7189,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3425⟩,⟨⟨Z531,(R (R Z4868 u76 76) u107 107),Z531,Z531⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5601 u96 96),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u57 Z2516 57),(R Z7413 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3670⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4989 u96 96),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6742,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R Z2714 u84 84) u120 120),Z3876⟩⟩,⟨⟨⟨Z141,(R Z4241 u120 120),Z141,Z141⟩,⟨Z1070,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1070,Z1070⟩,⟨Z2083,Z6979,Z2083,Z2083⟩,(R u108 Z3107 108)⟩,⟨⟨(R u71 Z361 71),(R Z4722 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R Z5422 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2380 126),Z7224,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3456⟩,⟨⟨Z621,(R (R Z4904 u20 20) u84 84),Z621,Z621⟩,⟨(R u65 Z1695 65),Z5709,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2582,Z7482,Z2582,Z2582⟩,Z3716⟩,⟨⟨Z775,(R Z5023 u107 107),Z775,Z775⟩,⟨(R u117 Z1900 117),Z6790,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 Z2787 62),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z5088 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1955,Z6886,Z1955,Z1955⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z271,Z4399,Z271,Z271⟩,⟨(R Z1128 u94 94),(R Z5209 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,Z7038,Z2171,Z2171⟩,Z3319⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u95 95),(R Z5513 u96 96),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2449 u107 107),Z7280,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3545⟩,⟨⟨Z657,Z4930,Z657,Z657⟩,⟨(R u100 Z1751 100),(R Z5765 u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2643,Z7631,Z2643,Z2643⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4149 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z899 90),(R (R Z5109 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1990 7),Z6909,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z316 7),Z4527,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5242 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z7104,Z2295,Z2295⟩,Z3378⟩,⟨⟨Z484,(R (R Z4827 u76 76) u96 96),Z484,Z484⟩,⟨(R u62 Z1504 62),(R (R Z5556 u107 107) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2488,Z7348,Z2488,Z2488⟩,Z3633⟩,⟨⟨(R Z701 u94 94),Z4971,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1792 100),(R Z5854 u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2665,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4183 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z5141 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2030,Z6934,Z2030,Z2030⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z333 71),(R Z4602 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5282 u107 107) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2348,Z7197,Z2348,Z2348⟩,Z3433⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4873 u76 76) u107 107) u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u31 Z1608 31),(R Z5609 u96 96),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u121 Z2541 121),Z7420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨(R u71 Z736 71),Z5005,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6754 u28 28),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u117 Z2757 117),Z3880⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4319 u96 96),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1088,(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),Z1088,Z1088⟩,⟨(R u57 Z2099 57),Z6991,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u71 Z365 71),(R (R Z4738 u76 76) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1328 90),Z5429,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 Z2388 126),(R Z7238 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3472⟩,⟨⟨Z628,(R (R Z4910 u20 20) u84 84),Z628,Z628⟩,⟨(R u65 Z1703 65),(R Z5714 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R Z7568 u28 28),Z2596,Z2596⟩,Z3735⟩,⟨⟨Z782,Z5036,Z782,Z782⟩,⟨(R u117 Z1911 117),(R Z6808 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R u117 Z2803 117) 126),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4023 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u76 76),(R (R Z5059 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1927,Z6822,Z1927,Z1927⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4339,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z7016,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4749 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5436 u96 96),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2401,(R Z7252 u28 28),Z2401,Z2401⟩,Z3500⟩,⟨⟨Z641,(R (R Z4915 u20 20) u84 84),Z641,Z641⟩,⟨Z1732,Z5732,Z1732,Z1732⟩,⟨(R Z2611 u122 122),(R Z7592 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4131 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z5094 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1971,(R Z6891 u28 28),Z1971,Z1971⟩,Z2888⟩,⟨⟨Z292,(R Z4430 u96 96),Z292,Z292⟩,⟨(R u7 Z1139 7),Z5224,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2200,Z7047,Z2200,Z2200⟩,Z3337⟩,⟨⟨Z436,(R Z4777 u76 76),Z436,Z436⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5519 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2454,Z7295,Z2454,Z2454⟩,Z3555⟩,⟨⟨Z676,Z4952,Z676,Z676⟩,⟨Z1756,(R Z5796 u107 107),Z1756,Z1756⟩,⟨Z2652,(R Z7752 u28 28),Z2652,Z2652⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4159 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5117 u20 20) u84 84) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),Z6915,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),Z4546,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,Z5260,Z1197,Z1197⟩,⟨(R Z2320 u61 61),Z7147,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3386⟩,⟨⟨Z497,(R (R Z4836 u76 76) u96 96),Z497,Z497⟩,⟨(R u62 Z1520 62),(R Z5569 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u108 Z2497 108),Z7389,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3645⟩,⟨⟨(R u7 Z707 7),(R Z4981 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6713,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2677,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4215,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2053 u36 36),(R Z6961 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z338 7),Z4624,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5295 u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u62 Z2360 62),Z7204,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3445⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4880 u76 76) u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1659,(R Z5626 u96 96),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7443,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3694⟩,⟨⟨(R Z754 u95 95),(R Z5012 u107 107),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6762,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R (R u117 Z2767 117) u125 125),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4049 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1936,(R Z6846 u28 28),Z1936,Z1936⟩,(R u63 Z2833 63)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4359 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R Z5176 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z2157 u44 44),Z7025,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R Z5475 u107 107),Z1375,Z1375⟩,⟨(R u63 Z2407 63),Z7266,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3506⟩,⟨⟨Z649,Z4922,Z649,Z649⟩,⟨(R u100 Z1739 100),(R Z5740 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2620,Z7612,Z2620,Z2620⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4136 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R (R (R Z5099 u20 20) u84 84) u120 120),Z859,Z859⟩,⟨Z1975,Z6896,Z1975,Z1975⟩,(R Z2899 u64 64)⟩,⟨⟨Z296,(R Z4439 u96 96),Z296,Z296⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5233,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2212 u44 44),(R Z7072 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3355⟩,⟨⟨Z455,(R Z4805 u76 76),Z455,Z455⟩,⟨(R u31 Z1461 31),Z5535,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7332,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3613⟩,⟨⟨Z682,Z4959,Z682,Z682⟩,⟨Z1765,(R (R Z5804 u107 107) u120 120),Z1765,Z1765⟩,⟨Z2658,(R Z7766 u28 28),Z2658,Z2658⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4170 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2013 71),Z6921,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z326 71),Z4562,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),(R Z5265 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2336,Z7182,Z2336,Z2336⟩,Z3415⟩,⟨⟨Z515,(R Z4854 u76 76),Z515,Z515⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5598 u96 96),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2507,Z7398,Z2507,Z2507⟩,Z3661⟩,⟨⟨(R u7 Z716 7),(R Z4985 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1850 100),Z6728,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u100 Z2695 100),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4227,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1058 117),(R (R Z5152 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z2067 100),(R Z6972 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4652,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z5418 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2367 62),Z7219,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3452⟩,⟨⟨Z599,(R Z4887 u76 76),Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5636 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z7451 u28 28),Z2576,Z2576⟩,Z3710⟩,⟨⟨Z770,(R Z5018 u120 120),Z770,Z770⟩,⟨(R Z1894 u53 53),(R Z6783 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2772,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4062,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z5068 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1949,Z6869,Z1949,Z1949⟩,(R Z2848 u53 53)⟩,⟨⟨Z268,Z4380,Z268,Z268⟩,⟨(R Z1124 u94 94),(R (R (R Z5184 u20 20) u84 84) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2162 u44 44),Z7034,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1387,(R Z5510 u96 96),Z1387,Z1387⟩,⟨(R u63 Z2418 63),Z7275,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3524⟩,⟨⟨Z653,Z4927,Z653,Z653⟩,⟨Z1746,(R Z5753 u107 107),Z1746,Z1746⟩,⟨Z2634,Z7624,Z2634,Z2634⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5106 u20 20) u84 84) u107 107),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u7 Z1984 7),Z6904,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u7 Z310 7),Z4515,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1161 71),(R Z5239 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z7080,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3373⟩,⟨⟨Z473,(R Z4818 u76 76),Z473,Z473⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5546,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u108 Z2485 108),Z7341,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3619⟩,⟨⟨Z689,Z4968,Z689,Z689⟩,⟨(R Z1788 u36 36),Z5821,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2662,Z7831,Z2662,Z2662⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R (R Z5138 u20 20) u84 84),Z961,Z961⟩,⟨(R u71 Z2021 71),Z6929,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z330 71),Z4582,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5271,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2345 u125 125),Z7191,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3427⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4869 u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5603 u96 96),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u57 Z2521 57),Z7416,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3671⟩,⟨⟨(R u7 Z723 7),Z5002,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6745,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u117 Z2746 117),Z3877⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4314,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6981,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1316 90),Z5423,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u126 Z2382 126),Z7225,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3458⟩,⟨⟨Z623,(R (R Z4906 u20 20) u84 84),Z623,Z623⟩,⟨(R u65 Z1698 65),Z5710,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2584,Z7488,Z2584,Z2584⟩,Z3719⟩,⟨⟨Z777,Z5029,Z777,Z777⟩,⟨(R u117 Z1903 117),Z6791,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 Z2789 62),(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4071 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6887,Z1957,Z1957⟩,Z2879⟩,⟨⟨Z287,(R Z4411 u120 120),Z287,Z287⟩,⟨Z1129,Z5211,Z1129,Z1129⟩,⟨(R u108 Z2175 108),Z7040,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3322⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5514 u96 96),Z1391,Z1391⟩,⟨(R (R Z2450 u107 107) u127 127),Z7284,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3546⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨(R u100 Z1752 100),(R Z5790 u107 107),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2645,(R Z7695 u28 28),Z2645,Z2645⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4150 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z907 90),(R (R Z5110 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1992 7),Z6910,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z317 7),Z4528,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R Z5244 u96 96) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z7112,Z2310,Z2310⟩,Z3380⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1509 62),(R Z5557 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2489,Z7350,Z2489,Z2489⟩,Z3635⟩,⟨⟨(R Z702 u94 94),Z4973,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1794 100),(R Z5860 u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2666,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4184 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z968 u84 84),(R (R Z5142 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2038,Z6940,Z2038,Z2038⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z334,(R (R Z4610 u107 107) u120 120),Z334,Z334⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5285,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u62 Z2351 62),Z7199,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3437⟩,⟨⟨Z547,(R (R Z4874 u76 76) u107 107),Z547,Z547⟩,⟨(R u31 Z1609 31),(R (R Z5617 u96 96) u107 107),(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R u121 Z2542 121),Z7422,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨(R u71 Z740 71),Z5006,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1860 100),Z6756,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u117 Z2758 117),Z3881⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4326,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1098,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1098,Z1098⟩,⟨(R u57 Z2102 57),(R Z6995 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z366 71),(R Z4740 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5432 u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),Z7243,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3475⟩,⟨⟨Z629,(R (R Z4911 u20 20) u84 84),Z629,Z629⟩,⟨(R u65 Z1704 65),Z5725,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,(R Z7578 u28 28),Z2602,Z2602⟩,Z3737⟩,⟨⟨Z783,Z5037,Z783,Z783⟩,⟨(R u117 Z1914 117),Z6811,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 (R u117 Z2806 117) 126),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4027 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R (R Z5060 u20 20) u84 84) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1928,(R Z6841 u28 28),Z1928,Z1928⟩,Z2825⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4342,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5170 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z7019,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3201 126)⟩,⟨⟨Z386,(R (R (R Z4751 u20 20) u76 76) u84 84),Z386,Z386⟩,⟨Z1341,(R (R Z5440 u96 96) u120 120),Z1341,Z1341⟩,⟨Z2402,(R Z7254 u28 28),Z2402,Z2402⟩,Z3501⟩,⟨⟨Z644,(R (R Z4916 u20 20) u84 84),Z644,Z644⟩,⟨(R Z1734 u36 36),(R Z5735 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2612 u122 122),(R Z7594 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4132 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R (R Z5095 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1972,Z6893,Z1972,Z1972⟩,Z2890⟩,⟨⟨Z293,(R Z4431 u96 96),Z293,Z293⟩,⟨(R u7 Z1141 7),Z5227,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,Z7050,Z2204,Z2204⟩,Z3351⟩,⟨⟨Z440,(R Z4778 u76 76),Z440,Z440⟩,⟨Z1447,Z5532,Z1447,Z1447⟩,⟨Z2458,(R Z7322 u28 28),Z2458,Z2458⟩,Z3609⟩,⟨⟨Z677,(R Z4953 u96 96),Z677,Z677⟩,⟨Z1757,(R Z5797 u107 107),Z1757,Z1757⟩,⟨Z2655,(R Z7753 u28 28),Z2655,Z2655⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4162 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),(R (R (R (R Z5118 u20 20) u84 84) u96 96) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2007 71),Z6916,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z322 71),(R Z4554 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1198,Z5261,Z1198,Z1198⟩,⟨(R Z2321 u61 61),Z7158,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3388⟩,⟨⟨Z500,(R (R Z4850 u76 76) u107 107),Z500,Z500⟩,⟨(R u31 Z1554 31),Z5570,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u108 Z2498 108),Z7390,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3647⟩,⟨⟨(R u7 Z710 7),(R (R Z4982 u96 96) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1847 100),Z6723,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R Z2687 u36 36),Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4219 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5149 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2055 u36 36),Z6964,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u7 Z339 7),Z4627,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5300 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2362 62),Z7208,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3446⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4881 u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u1 Z1663 1),(R (R Z5629 u96 96) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7446 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3696⟩,⟨⟨Z758,Z5013,Z758,Z758⟩,⟨(R u100 Z1867 100),Z6763,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R u117 Z2769 117) u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4050 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R Z5065 u20 20) u84 84),Z811,Z811⟩,⟨Z1937,(R Z6847 u28 28),Z1937,Z1937⟩,(R u63 Z2834 63)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4362,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R (R Z5178 u20 20) u84 84),Z1118,Z1118⟩,⟨(R Z2159 u44 44),Z7026,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1376,Z5488,Z1376,Z1376⟩,⟨Z2408,Z7267,Z2408,Z2408⟩,Z3517⟩,⟨⟨Z650,Z4923,Z650,Z650⟩,⟨(R u100 Z1740 100),Z5741,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2623,Z7613,Z2623,Z2623⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4137 u20 20) u84 84) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R (R (R Z5102 u20 20) u84 84) u96 96),Z864,Z864⟩,⟨Z1976,Z6898,Z1976,Z1976⟩,(R Z2900 u64 64)⟩,⟨⟨Z298,(R Z4443 u96 96),Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5236 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2213 u44 44),Z7075,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3357⟩,⟨⟨(R Z461 u26 26),(R (R Z4813 u76 76) u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1490,Z5537,Z1490,Z1490⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7333 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3615⟩,⟨⟨Z683,Z4961,Z683,Z683⟩,⟨Z1779,Z5817,Z1779,Z1779⟩,⟨Z2659,(R Z7767 u28 28),Z2659,Z2659⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4171 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,(R (R (R Z5122 u20 20) u84 84) u96 96),Z943,Z943⟩,⟨(R u71 Z2016 71),(R Z6922 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z327 71),Z4567,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1206,Z5266,Z1206,Z1206⟩,⟨Z2339,Z7183,Z2339,Z2339⟩,Z3422⟩,⟨⟨Z518,(R (R Z4856 u76 76) u120 120),Z518,Z518⟩,⟨(R u63 (R u31 Z1562 31) 63),(R (R Z5599 u96 96) u107 107),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u57 Z2509 57),Z7400,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4986 u96 96),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u100 Z1851 100),Z6737,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u100 Z2700 100),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4228,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1064 117),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 Z2074 100),Z6975,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z4663 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),Z5420,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2368 62),Z7220,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3454⟩,⟨⟨Z609,(R Z4889 u76 76),Z609,Z609⟩,⟨(R u65 Z1692 65),(R (R Z5640 u96 96) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2579,(R Z7452 u28 28),Z2579,Z2579⟩,Z3713⟩,⟨⟨Z771,(R Z5021 u107 107),Z771,Z771⟩,⟨(R Z1897 u53 53),Z6786,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 Z2783 62),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4063,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1953,Z6884,Z1953,Z1953⟩,(R u117 Z2863 117)⟩,⟨⟨Z269,(R Z4387 u107 107),Z269,Z269⟩,⟨(R Z1126 u94 94),(R (R Z5185 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 Z2164 108),Z7035,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3317⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1388 u95 95),(R Z5511 u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 Z2420 63),Z7276,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3528⟩,⟨⟨Z654,(R Z4928 u107 107),Z654,Z654⟩,⟨(R u100 Z1749 100),(R (R Z5758 u107 107) u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2635,Z7626,Z2635,Z2635⟩,Z3780⟩⟩,⟨⟨⟨Z35,(R (R Z4145 u20 20) u84 84),Z35,Z35⟩,⟨(R u90 Z895 90),(R (R Z5107 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1986 7),Z6905,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z314 7),Z4523,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5240 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7097 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3375⟩,⟨⟨(R u90 Z476 90),(R Z4819 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5548 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2486 108),Z7342,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3620⟩,⟨⟨Z691,Z4969,Z691,Z691⟩,⟨(R Z1790 u36 36),(R Z5825 u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2663,Z7848,Z2663,Z2663⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2022 71),Z6930,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z331 71),(R Z4594 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5272,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2346 u125 125),(R Z7192 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3428⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4870 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5605 u96 96) u120 120),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u121 Z2535 121),Z7417,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3672⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5003 u107 107),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u100 Z1856 100),Z6751,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u117 Z2748 117),Z3878⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4315,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1077,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6986,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3115⟩,⟨⟨(R u71 Z363 71),(R Z4734 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1317 90),Z5424,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u126 Z2384 126),(R Z7228 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3469⟩,⟨⟨Z625,(R (R Z4907 u20 20) u84 84),Z625,Z625⟩,⟨(R u65 Z1700 65),Z5711,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R Z7491 u28 28),Z2585,Z2585⟩,Z3722⟩,⟨⟨Z779,(R Z5033 u120 120),Z779,Z779⟩,⟨(R u117 Z1905 117),Z6795,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u62 Z2790 62),(R (R Z3999 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z5091 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z6888,Z1959,Z1959⟩,Z2881⟩,⟨⟨Z288,Z4414,Z288,Z288⟩,⟨(R u7 Z1132 7),Z5212,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2177 108),Z7042,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3326⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u95 95),(R Z5515 u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2451 u127 127),Z7285,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3547⟩,⟨⟨Z666,Z4932,Z666,Z666⟩,⟨(R u100 Z1753 100),(R Z5791 u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2646,Z7730,Z2646,Z2646⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z908 90),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1993 7),Z6911,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z318 71),Z4531,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5245 u96 96),Z1182,Z1182⟩,⟨(R Z2316 u61 61),Z7122,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3382⟩,⟨⟨(R u90 Z486 90),(R (R Z4830 u76 76) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1510 62),Z5559,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u108 Z2491 108),(R Z7356 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3641⟩,⟨⟨(R Z703 u94 94),Z4974,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1797 100),Z6029,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2667,Z3860⟩⟩,⟨⟨⟨Z87,Z4194,Z87,Z87⟩,⟨Z969,(R (R Z5143 u20 20) u84 84),Z969,Z969⟩,⟨Z2044,Z6943,Z2044,Z2044⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4611 u107 107) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5286,Z1235,Z1235⟩,⟨(R u62 Z2354 62),Z7200,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3439⟩,⟨⟨Z548,(R Z4876 u76 76),Z548,Z548⟩,⟨(R u31 Z1614 31),(R (R Z5618 u96 96) u107 107),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7439,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3690⟩,⟨⟨(R u71 Z742 71),Z5007,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6757,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u117 Z2761 117),Z3882⟩⟩,⟨⟨⟨Z194,Z4330,Z194,Z194⟩,⟨Z1100,(R (R Z5165 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u121 Z2115 121),(R Z6996 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z367 71),(R Z4743 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5433 u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u126 Z2391 126),Z7246,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3489⟩,⟨⟨Z631,(R (R (R Z4912 u20 20) u84 84) u107 107),Z631,Z631⟩,⟨Z1706,Z5727,Z1706,Z1706⟩,⟨(R Z2607 u122 122),(R Z7589 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3738⟩,⟨⟨Z788,(R Z5039 u120 120),Z788,Z788⟩,⟨Z1919,Z6813,Z1919,Z1919⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4013 u76 76) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26689 ok26689)
