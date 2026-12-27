import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40687 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 128653330300956) (lf 57727649128487) (lf 57727649128487)) (node (lf 127007486173379) (lf 117661435084876) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288199) (lf 7969849215037097885734) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647185) (lf 3359091) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 6862999537914772619308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 1103512759985618956) (lf 16040714439) (lf 16040714439)) (lf 7584211047)) (node (node (lf 10256777044239291965458) (lf 128654404042796) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 134152566636692) (lf 102266661453876) (lf 134152566636692) (lf 134152566636692)) (node (lf 65426780905495) (lf 8560181037701221892104) (lf 65426780905495) (lf 65426780905495)) (lf 974951)) (node (node (lf 105563922071696) (lf 136354877866086) (lf 105563922071696) (lf 105563922071696)) (node (lf 4362592315) (lf 7822338321638029361206) (lf 4362592315) (lf 4362592315)) (node (lf 53332690001951) (lf 7231916391796985692180) (lf 53332690001951) (lf 53332690001951)) (lf 3277079))) (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 9150593952646429409308) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980291) (lf 131956428636256) (lf 13758980291) (lf 13758980291)) (node (lf 1908841) (lf 8781532989073698357310) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3441021) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 8855256905078282829868) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 1103509463866605616) (lf 132505178579089) (lf 132505178579089)) (lf 62129856913489)) (node (node (lf 102265051635858) (lf 1490998) (lf 102265051635858) (lf 102265051635858)) (node (lf 1107989974220161174) (lf 9150449850652492824628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116066455) (lf 7231790286609372577804) (lf 135804116066455) (lf 135804116066455)) (lf 136905775456473)) (node (node (lf 12013887651) (lf 6862963500321660567580) (lf 12013887651) (lf 12013887651)) (node (lf 4362592289) (lf 7527136375461634375738) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401054597152) (lf 7969741119849947774998) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326241))) (node (node (node (lf 145136608681988) (lf 3408225) (lf 145136608681988) (lf 145136608681988)) (node (lf 10994520702001000833058) (lf 7527082322370501181480) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1495239061920055308) (lf 9150621000632472748108) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1117024664621465768)) (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 132503030800529) (lf 8855301941074556616748) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916691) (lf 8559955857719852957704) (lf 14295916691) (lf 14295916691)) (lf 132506789224625)) (node (node (lf 86322065875085) (lf 117660629778496) (lf 86322065875085) (lf 86322065875085)) (node (lf 1405189058732671016) (lf 8265096207105371308084) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 136904298930389) (lf 7674584201973245181964) (lf 136904298930389) (lf 136904298930389)) (lf 3162371)) (node (node (lf 99517145063557) (lf 8264952078723155656732) (lf 99517145063557) (lf 99517145063557)) (node (lf 13356277955) (lf 8634031091878768312378) (lf 13356277955) (lf 13356277955)) (node (lf 876643) (lf 7231862355198526914592) (lf 876643) (lf 876643)) (lf 3457325))) (node (node (node (lf 9887797121270329483268) (lf 3391851) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538124898341) (lf 116559507521576) (lf 33538124898341) (lf 33538124898341)) (node (lf 6376005711) (lf 8855491120846208843872) (lf 6376005711) (lf 6376005711)) (lf 129207851638955)) (node (node (lf 99516339626117) (lf 117659019165736) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 8634040091381441675308) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 6494001586253917896712) (lf 121510599237829) (lf 121510599237829)) (lf 2007219)) (node (node (lf 4228112411) (lf 131955086458956) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 8855491096656953032756) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060556288154) (lf 6125039689778361270292) (lf 122060556288154) (lf 122060556288154)) (lf 3260681)) (node (node (lf 100616656707747) (lf 8486340029205837201436) (lf 100616656707747) (lf 100616656707747)) (node (lf 117111747289221) (lf 136352327729216) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 7969759141945038684196) (lf 61029942616135) (lf 61029942616135)) (lf 3309881)))) (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 8633995046589074866204) (lf 3288670245) (lf 3288670245)) (node (lf 126457663250626) (lf 131955086458956) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407143526567) (lf 8560262118987189125158) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1216014783430770704) (lf 3252619) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1062946280693858444) (lf 7822230229749414133804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192783) (lf 1103478675661520916) (lf 62128917192783) (lf 62128917192783)) (lf 7449960495)) (node (node (lf 117659959222418) (lf 102266661453876) (lf 117659959222418) (lf 117659959222418)) (node (lf 3691307031) (lf 8264979113515059462196) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881991) (lf 8560262102494514708488) (lf 122610110881991) (lf 122610110881991)) (lf 16712130791)) (node (node (lf 123158188531856) (lf 6641584557038233780252) (lf 123158188531856) (lf 123158188531856)) (node (lf 4228341807) (lf 7896161326730020814902) (lf 4228341807) (lf 4228341807)) (node (lf 15101321431) (lf 8781505944386189901844) (lf 15101321431) (lf 15101321431)) (lf 3195163))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 9150666010240467468316) (lf 97318121808009) (lf 97318121808009)) (node (lf 129206509461699) (lf 136354877866086) (lf 129206509461699) (lf 129206509461699)) (node (lf 66528037642343) (lf 8781695118660283990078) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456909) (lf 3359103) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 7527109346167288709164) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823360118928) (lf 1103509466953613406) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1657386792662138960)) (node (node (lf 15944730714125) (lf 126456051843126) (lf 15944730714125) (lf 15944730714125)) (node (lf 3691421737) (lf 123157382692916) (lf 3691421737) (lf 3691421737)) (node (lf 9076770979996205891734) (lf 7969660049559096819724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1121531563521933528)) (node (node (lf 3557072931) (lf 7822194192156302082076) (lf 3557072931) (lf 3557072931)) (node (lf 11806208975238779502624) (lf 8633941019886220738618) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025113761) (lf 7010555464011580047382) (lf 123710025113761) (lf 123710025113761)) (lf 3211559))) (node (node (node (lf 92918464454789) (lf 3375461) (lf 92918464454789) (lf 92918464454789)) (node (lf 129204227498147) (lf 8633886966795087544360) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871693) (lf 8634085149367948017748) (lf 130305886871693) (lf 130305886871693)) (lf 136355549880488)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (node (lf 1080961228892078224) (lf 117659287601196) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728707) (lf 8559964864919107715080) (lf 1728707) (lf 1728707)) (lf 1085498367650955440)) (node (node (lf 121506840682637) (lf 131954281152576) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064422427) (lf 9150539922645040398388) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354006221012) (lf 7969759128750899150860) (lf 136354006221012) (lf 136354006221012)) (lf 3227907)) (node (node (lf 774711505958748292) (lf 9150395794262824747036) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624729795) (lf 8486511182484352008250) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 7453340377673756033056) (lf 15504007331) (lf 15504007331)) (lf 3244337))) (node (node (node (lf 112711552868493) (lf 3539307) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 128654135607336) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 9150666050922397696102) (lf 7449731147) (lf 7449731147)) (lf 1062978719843958954)) (node (node (lf 810733704834072708) (lf 131952670539816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 8855446056262632734764) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 7674593206973476683784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1859795)) (node (node (lf 6375858207) (lf 126458065109076) (lf 6375858207) (lf 6375858207)) (node (lf 102816283967642) (lf 9150422830154240180278) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810645) (lf 6493992585651732906004) (lf 1810645) (lf 1810645)) (lf 3195149)) (node (node (lf 100066833784994) (lf 105563585773596) (lf 100066833784994) (lf 100066833784994)) (node (lf 116561454579844) (lf 9150503900445091135552) (lf 116561454579844) (lf 116561454579844)) (node (lf 56631493189671) (lf 8560081973902582349860) (lf 56631493189671) (lf 56631493189671)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 8265096193911231774748) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 128657088397396) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 8781505956480817807402) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 8633886968994110799916) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540220432) (lf 1103500665894404116) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 132507192058063)) (node (node (lf 32437673631771) (lf 116560312827956) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642841239) (lf 9150422829054728552500) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441649815) (lf 5534689831825006821388) (lf 119311441649815) (lf 119311441649815)) (lf 16577781943)) (node (node (lf 2886000675) (lf 7527028272577902870556) (lf 2886000675) (lf 2886000675)) (node (lf 105565935583414) (lf 8634040096878999814198) (lf 105565935583414) (lf 105565935583414)) (node (lf 123160269340878) (lf 7674755343157132083220) (lf 123160269340878) (lf 123160269340878)) (lf 3375389))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 792726454291169416) (lf 7084324435803647606824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 8486457149184428113996) (lf 1679437) (lf 1679437)) (node (lf 8121032745) (lf 8781560015069509140550) (lf 8121032745) (lf 8121032745))) (node (node (lf 14026940553) (lf 3473791) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766697) (lf 8855274919476792344620) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 6124949611188743929864) (lf 1728595) (lf 1728595)) (lf 132507192107217)) (node (node (lf 33537319477261) (lf 105565599039546) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120623145) (lf 136351522422836) (lf 8120623145) (lf 8120623145)) (node (lf 53332287348821) (lf 6051207673089068548108) (lf 53332287348821) (lf 53332287348821)) (lf 1941725)) (node (node (lf 3557138469) (lf 8855211860285916020764) (lf 3557138469) (lf 3557138469)) (node (lf 12953567392) (lf 116560715481146) (lf 12953567392) (lf 12953567392)) (node (lf 123709622460577) (lf 8560262110191096102934) (lf 123709622460577) (lf 123709622460577)) (lf 3326247))) (node (node (node (lf 11275411588) (lf 3506533) (lf 11275411588) (lf 11275411588)) (node (lf 128654404575394) (lf 8264961092519480180776) (lf 128654404575394) (lf 128654404575394)) (node (lf 8117504253868195217548) (lf 9150639019429028773972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1630363545429098570)) (node (node (lf 14161240211) (lf 94569274638376) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 136350985551916) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522516036) (lf 6125057697579801018376) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 974899)) (node (node (lf 990879889489084556) (lf 1753174) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 32439015923739) (lf 9150548929844295155764) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832787659) (lf 8781505939988143390732) (lf 14832787659) (lf 14832787659)) (lf 3350935)) (node (node (lf 1368103) (lf 7822239228152575868956) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 8634112156672061128762) (lf 15235375299) (lf 15235375299)) (node (lf 7047241797) (lf 8781505950983259668512) (lf 7047241797) (lf 7047241797)) (lf 3375413))) (node (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316684945203691532) (lf 8633995053186144632872) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027448523) (lf 1103469878763061256) (lf 14027448523) (lf 14027448523)) (lf 15906726061)) (node (node (lf 7822230220957683957892) (lf 102266124582956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074901) (lf 9150666019036560490540) (lf 4094074901) (lf 4094074901)) (node (lf 9003002018649834291348) (lf 6494019600652427411464) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2040053)) (node (node (lf 10625612834976808796176) (lf 126458199326806) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4094124061) (lf 112162400469046) (lf 4094124061) (lf 4094124061)) (node (lf 15101305037) (lf 8781388850795878055956) (lf 15101305037) (lf 15101305037)) (lf 3211535)) (node (node (lf 126456052375714) (lf 8265006121918684200988) (lf 126456052375714) (lf 126456052375714)) (node (lf 56630687883331) (lf 8634040102376557953088) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 8781541981979301953572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309887)))) (node (node (node (node (lf 1597603) (lf 3457357) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 9150539909450900865052) (lf 57727649128457) (lf 57727649128457)) (node (lf 1486246156383641666) (lf 128657222615126) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 8781695141208057757862) (lf 8560262124484747264048) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 7527091331768779194412) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 1103472079396962336) (lf 132505178595533) (lf 132505178595533)) (lf 131957436268750)) (node (node (lf 102814874558611) (lf 128654940913716) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322647) (lf 8265006135112823734324) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 6124985642184786214924) (lf 118211661586583) (lf 118211661586583)) (lf 8121147497)) (node (node (lf 15235063971) (lf 8855193845887406506012) (lf 15235063971) (lf 15235063971)) (node (lf 12819316918) (lf 9150620988537844842550) (lf 12819316918) (lf 12819316918)) (node (lf 53332689952801) (lf 6272631657866327261206) (lf 53332689952801) (lf 53332689952801)) (lf 3211553))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957384) (lf 8855211866882985787432) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535388872717) (lf 8634085144969901506636) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 8781623070961850581072) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7674638256168252833928) (lf 98966515908636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607917) (lf 7822284272944942678060) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151123) (lf 7453115184498247565320) (lf 5839151123) (lf 5839151123)) (lf 132507191877809)) (node (node (lf 10478020865789331144716) (lf 131953878499386) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8120705065) (lf 8633995059783214399540) (lf 8120705065) (lf 8120705065)) (node (lf 1549304248956297302) (lf 7231817308207136849932) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 210014640652350)) (node (node (lf 99517145063587) (lf 98966515908636) (lf 99517145063587) (lf 99517145063587)) (node (lf 5033730115) (lf 131953878499386) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976446263456) (lf 8560262112390119358490) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3260715))) (node (node (node (lf 42333143932933) (lf 3457383) (lf 42333143932933) (lf 42333143932933)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 8855473100950141190230) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131407546245323)) (node (node (lf 46732801187861) (lf 105564391079976) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 7896161321232462676012) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 7674584199774221926408) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1666396739890462770)) (node (node (lf 2214846487) (lf 1966192) (lf 2214846487) (lf 2214846487)) (node (lf 11584825526706189451290) (lf 9150593965840568942644) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14966939803) (lf 8781695091172493295628) (lf 14966939803) (lf 14966939803)) (lf 3383707)) (node (node (lf 10847144907794660253730) (lf 7084387479601361141788) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5704884293) (lf 116561118134336) (lf 5704884293) (lf 5704884293)) (node (lf 195719646969892) (lf 8191102056431446442020) (lf 195719646969892) (lf 195719646969892)) (lf 3408183))) (node (node (node (lf 918828892453732493) (lf 3441009) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304007577771) (lf 8855446054063609479208) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 1103486371706159116) (lf 13893198023) (lf 13893198023)) (lf 1080994218401956012)) (node (node (lf 1252030385236402194) (lf 116559775957036) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 99517816152213) (lf 8264961099116549947444) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 8560081958509419560968) (lf 52232641470535) (lf 52232641470535)) (lf 991351)) (node (node (lf 106113677893777) (lf 128657893703776) (lf 106113677893777) (lf 106113677893777)) (node (lf 4094074925) (lf 126456051843126) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 6494019607249497178132) (lf 14832738461) (lf 14832738461)) (lf 3326223)) (node (node (lf 22542605918217) (lf 9150449837458353291292) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468229559387742274) (lf 9150620994035402981440) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 128108608643239) (lf 7969786164642314584102) (lf 128108608643239) (lf 128108608643239)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 2751782921) (lf 131951865233436) (lf 2751782921) (lf 2751782921)) (node (lf 127008023044291) (lf 123158993305676) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288167) (lf 8560181054193896308774) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 7084360466799689891884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 1103469879568367636) (lf 16040845519) (lf 16040845519)) (lf 7584211023)) (node (node (lf 118209782145171) (lf 131952938975276) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 7527109350565335220276) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 7674755336560062316552) (lf 122610110882003) (lf 122610110882003)) (lf 974935)) (node (node (lf 123156108116112) (lf 136355146301546) (lf 123156108116112) (lf 123156108116112)) (node (lf 4362592311) (lf 8486421108292781178934) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 7969786154746709934100) (lf 6510338127) (lf 6510338127)) (lf 3293463))) (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824393) (lf 8634112140179386712092) (lf 97318121824393) (lf 97318121824393)) (node (lf 129206375243971) (lf 136354475212896) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584161895) (lf 8781541996272953114686) (lf 7584161895) (lf 7584161895))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 9150404810258172526636) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 1103509464806129726) (lf 132506252353681) (lf 132506252353681)) (lf 62129856913457)) (node (node (lf 1286173) (lf 112162400469046) (lf 1286173) (lf 1286173)) (node (lf 1107986125593821334) (lf 112162266251316) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571270) (lf 7305577262904345001996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1121531563521933528)) (node (node (lf 15235113123) (lf 7084324429206577840156) (lf 15235113123) (lf 15235113123)) (node (lf 35738356162593) (lf 7822284280641524072506) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212065) (lf 8560036930209727168534) (lf 123710025212065) (lf 123710025212065)) (lf 3195173))) (node (node (node (lf 1188972292932182020) (lf 3473761) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 10994736874783114616866) (lf 7822230227550390878248) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 114912724082885) (lf 9150639015030982262860) (lf 114912724082885) (lf 114912724082885)) (lf 131957033582760)) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 9150449846254446313516) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761491) (lf 8781316786604770230280) (lf 1761491) (lf 1761491)) (lf 1085498367919587536)) (node (node (lf 121506572230805) (lf 123158187999296) (lf 121506572230805) (lf 121506572230805)) (node (lf 1405189058732654632) (lf 8486457135990288580660) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1117015867454570708) (lf 7969732107153134878732) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3187075)) (node (node (lf 99517413499013) (lf 8486313007608072929308) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624713411) (lf 9150539925943575281722) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 8560036935707285307424) (lf 7181492323) (lf 7181492323)) (lf 3522861))) (node (node (node (lf 112709673787525) (lf 3441003) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 117659019165736) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 9150639026026098540640) (lf 7449747535) (lf 7449747535)) (lf 1071986469458690250)) (node (node (lf 117108525670533) (lf 123156577386536) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 9150548925446248644652) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 7231871349203642138632) (lf 121510599237781) (lf 121510599237781)) (lf 2023651)) (node (node (lf 6375596059) (lf 136353133035596) (lf 6375596059) (lf 6375596059)) (node (lf 104466155454634) (lf 9150639001836842729524) (lf 104466155454634) (lf 104466155454634)) (node (lf 120960373571738) (lf 7231844334202947633172) (lf 120960373571738) (lf 120960373571738)) (lf 3293449)) (node (node (lf 127004935774371) (lf 8633913981795782049820) (lf 127004935774371) (lf 127004935774371)) (node (lf 116561924366530) (lf 7822338327135587500096) (lf 116561924366530) (lf 116561924366530)) (node (lf 61029942616103) (lf 7231916400593078714404) (lf 61029942616103) (lf 61029942616103)) (lf 3359035)))) (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 8855355975473992138780) (lf 26940786647049) (lf 26940786647049)) (node (lf 126458200121538) (lf 136353133035596) (lf 126458200121538) (lf 126458200121538)) (node (lf 127008828350631) (lf 8560289140584953397286) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 3375481) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 7896017206044386557996) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 1103486372243030036) (lf 62128917192781) (lf 62128917192781)) (lf 110620845065368920025317422)) (node (node (lf 14362787991) (lf 105565196386356) (lf 14362787991) (lf 14362787991)) (node (lf 34638307581975) (lf 8486340042399976734772) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 8781623031379431981064) (lf 135804653084887) (lf 135804653084887)) (lf 16712130775)) (node (node (lf 1335331) (lf 6862945485923151052828) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 8634031089679745056822) (lf 4228341791) (lf 4228341791)) (node (lf 15101321423) (lf 7674728321559367811092) (lf 15101321423) (lf 15101321423)) (lf 3244315))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289445) (lf 6641602578033813061672) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772278987) (lf 131957099724906) (lf 15772278987) (lf 15772278987)) (node (lf 66527500754985) (lf 7969930296323065118788) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 7822257251347178405932) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8855446076609906966672) (lf 1103512766159634536) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1657386792662138928)) (node (node (lf 33537051025421) (lf 128655075131446) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120623157) (lf 126455917625396) (lf 8120623157) (lf 8120623157)) (node (lf 9076798002144061472918) (lf 8191020978444014092300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905574121688)) (node (node (lf 29140078370853) (lf 7895981168451274506268) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691323553) (lf 8855301948771138011194) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890961617) (lf 7453340372176197894166) (lf 123709890961617) (lf 123709890961617)) (lf 3227943))) (node (node (node (lf 92368641532036) (lf 3391845) (lf 92368641532036) (lf 92368641532036)) (node (lf 129205167038635) (lf 8855247895680004816936) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 9150593983432754987092) (lf 130306155323589) (lf 130306155323589)) (lf 1925227)) (node (node (lf 12013723795) (lf 128653330300956) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564863632) (lf 126455380754476) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728659) (lf 6051252706886319079432) (lf 1728659) (lf 1728659)) (lf 1085497268139327664)) (node (node (lf 121506572181645) (lf 136352327729216) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576115755) (lf 8265105214304626065460) (lf 34638576115755) (lf 34638576115755)) (node (lf 136354476007638) (lf 7010555458514021908492) (lf 136354476007638) (lf 136354476007638)) (lf 3252619)) (node (node (lf 810740302977712260) (lf 7084369465202851627036) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14161600707) (lf 8634085135074296856634) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 7674701306558673305632) (lf 15772442819) (lf 15772442819)) (lf 3260721))) (node (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538124849165) (lf 131952670539816) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989319) (lf 9150666053121420951658) (lf 6375989319) (lf 6375989319)) (lf 1071985919098699946)) (node (node (lf 954848892909928580) (lf 136350717116456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187621) (lf 9150593961442522431532) (lf 3557187621) (lf 3557187621)) (node (lf 9003002018649834406036) (lf 7969741112153366380552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1859763)) (node (node (lf 1318945) (lf 128657088397396) (lf 1318945) (lf 1318945)) (node (lf 4362575931) (lf 105565330604086) (lf 4362575931) (lf 4362575931)) (node (lf 1810637) (lf 7231862348601457147924) (lf 1810637) (lf 1810637)) (lf 3244301)) (node (node (lf 126455112851618) (lf 7527136358968959959068) (lf 126455112851618) (lf 126455112851618)) (node (lf 954875284410613892) (lf 8486457142587358347328) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 65428391780423) (lf 8781505953182282924068) (lf 65428391780423) (lf 65428391780423)) (lf 3162431)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 8486457122796149047324) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486230763086635074) (lf 131955623329876) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 135805189808295) (lf 8560262121186212380714) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 3473785) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 8855247897879028072492) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 1103503964429336596) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 131407411994831)) (node (node (lf 32437539397651) (lf 117659824472116) (lf 32437539397651) (lf 32437539397651)) (node (lf 100617327796375) (lf 105565196386356) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 5682263784414951669772) (lf 135804250415255) (lf 135804250415255)) (lf 16577650871)) (node (node (lf 11208532131) (lf 7822176177757792567324) (lf 11208532131) (lf 11208532131)) (node (lf 105565935583414) (lf 8855401025763917086774) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843297) (lf 7969930269934786052116) (lf 1843297) (lf 1843297)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3277145) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881915957412) (lf 94569274638376) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388921925) (lf 8634031101774372962380) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 8560262136579375169606) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 97318390276241) (lf 9150422824656682041388) (lf 97318390276241) (lf 97318390276241)) (node (lf 5839167571) (lf 6272523563778688778248) (lf 5839167571) (lf 5839167571)) (lf 132507192107185)) (node (node (lf 33537050976269) (lf 1523770) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362510377) (lf 7822338320538517733428) (lf 4362510377) (lf 4362510377)) (node (lf 66526426882133) (lf 6272568601973985820684) (lf 66526426882133) (lf 66526426882133)) (lf 16376496348)) (node (node (lf 3557072901) (lf 9150359765465805717532) (lf 3557072901) (lf 3557072901)) (node (lf 12953452704) (lf 117660227125306) (lf 12953452704) (lf 12953452704)) (node (lf 1013431976714764496) (lf 8781695096670051434518) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162411))) (node (node (node (lf 11275468937) (lf 3359079) (lf 11275468937) (lf 11275468937)) (node (lf 128655344107691) (lf 102265856147496) (lf 128655344107691) (lf 128655344107691)) (node (lf 8707800064226900869260) (lf 9150666041026793046100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1630363545429098538)) (node (node (lf 7748434236364146507923) (lf 98967321215016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 8486421102795223040044) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 6272631650169745866760) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 811091)) (node (node (lf 990878240020267148) (lf 1835104) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11584834534455804051498) (lf 8486511179185817124916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832722075) (lf 7969876222341210996748) (lf 14832722075) (lf 14832722075)) (lf 3416479)) (node (node (lf 56628540153895) (lf 8486322014807327686684) (lf 56628540153895) (lf 56628540153895)) (node (lf 8338874188302428700867) (lf 9150620990736868098106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7046996005) (lf 8560262115688654241824) (lf 7046996005) (lf 7046996005)) (lf 3391797))) (node (node (node (lf 774704907479523460) (lf 3342703) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11068316686594672459788) (lf 8486457129393218813992) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448519) (lf 1103463281961631756) (lf 14027448519) (lf 14027448519)) (lf 16175177933)) (node (node (lf 954862087519248516) (lf 105564659515436) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3557072917) (lf 100067638165556) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 8560054936911655288840) (lf 1761367) (lf 1761367)) (lf 2007253)) (node (node (lf 10625756950164884652048) (lf 131955757547606) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362575925) (lf 116560447045686) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 7231871355800711905300) (lf 15101304989) (lf 15101304989)) (lf 3244303)) (node (node (lf 1384489) (lf 8486367050803601473564) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 8634085138372831739968) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 8560226089090658467876) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935)))) (node (node (node (node (lf 106663500726404) (lf 3490125) (lf 106663500726404) (lf 106663500726404)) (node (lf 7046766601) (lf 8265105201110486532124) (lf 7046766601) (lf 7046766601)) (node (lf 113813212455107) (lf 131955757547606) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076843046387410583718) (lf 8781623053369664536624) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473609) (lf 3375485) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 7822239236948668891180) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 1103478676466827296) (lf 132506252353743) (lf 132506252353743)) (lf 131957436235982)) (node (node (lf 10537361555) (lf 131953475846196) (lf 10537361555) (lf 10537361555)) (node (lf 135801968320663) (lf 8486367063997741006900) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 6272559594774731063308) (lf 135804653068487) (lf 135804653068487)) (lf 8121147481)) (node (node (lf 11476983971) (lf 9150341751067296202780) (lf 11476983971) (lf 11476983971)) (node (lf 1581121) (lf 9150639002936354357302) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 6493992586751244533782) (lf 53332287299617) (lf 53332287299617)) (lf 3244321))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 1044931881915941000) (lf 6862999535715749363752) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1495239061920104516) (lf 9150593979034708475980) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136904835915945) (lf 8781695128555888640080) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 7896071249239915102252) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430150867) (lf 7674476113383164837896) (lf 14430150867) (lf 14430150867)) (lf 132507057856721)) (node (node (lf 10478020867438799912972) (lf 136351925076026) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1405158271735988264) (lf 8855355988668131672116) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 123709622509781) (lf 6125039685380314759180) (lf 123709622509781) (lf 123709622509781)) (lf 210014640521278)) (node (node (lf 99517413499043) (lf 7527082315773431414812) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033746499) (lf 136351925076026) (lf 5033746499) (lf 5033746499)) (node (lf 1013430876934635680) (lf 8781695098869074690074) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309867))) (node (node (node (lf 42334217805837) (lf 3228009) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 7527136365566029725736) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 9150621006130030886998) (lf 1695823) (lf 1695823)) (lf 131407411962059)) (node (node (lf 99516339626131) (lf 1376296) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 8486457131592242069548) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 8191093033839028895752) (lf 119311307530437) (lf 119311307530437)) (lf 2023669)) (node (node (lf 4228128799) (lf 2031736) (lf 4228128799) (lf 4228128799)) (node (lf 11584834533905444192282) (lf 8634112153373526245428) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14161633435) (lf 6125012668180596998164) (lf 14161633435) (lf 14161633435)) (lf 3178761)) (node (node (lf 10847144912192706764834) (lf 7527109337371195686940) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5704818693) (lf 126456722931776) (lf 5704818693) (lf 5704818693)) (node (lf 195720049623076) (lf 8560036937906308562980) (lf 195720049623076) (lf 195720049623076)) (lf 3178809))) (node (node (node (lf 918828892453707908) (lf 3457393) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 9150638995239772962856) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1103496267310956556) (lf 14966972619) (lf 14966972619)) (lf 1957999)) (node (node (lf 1252047977422446610) (lf 117659287601196) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 134152566751396) (lf 8633895980591412068404) (lf 134152566751396) (lf 134152566751396)) (node (lf 47834326425623) (lf 7453367386077380771848) (lf 47834326425623) (lf 47834326425623)) (lf 8121147495)) (node (node (lf 123705863938193) (lf 131956428636256) (lf 123705863938193) (lf 123705863938193)) (node (lf 4094074909) (lf 128655075131446) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 7231889370199221420052) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 57727112241189) (lf 116558702215196) (lf 57727112241189) (lf 57727112241189)) (node (lf 1468229559387799623) (lf 9150639008433912496192) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 135805726957799) (lf 8560081975002093977638) (lf 135805726957799) (lf 135805726957799)) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 136349911810076) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 126457528238156) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 8560199068592405823526) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 98967589650476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297862) (lf 1103472078591655956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584210991)) (node (node (lf 12215050386) (lf 136350985551916) (lf 12215050386) (lf 12215050386)) (node (lf 4228309031) (lf 7822257255745224917044) (lf 4228309031) (lf 4228309031)) (node (lf 119311441748167) (lf 8560199052099731406856) (lf 119311441748167) (lf 119311441748167)) (lf 974903)) (node (node (lf 123158188531868) (lf 136355548954736) (lf 123158188531868) (lf 123158188531868)) (node (lf 4362592287) (lf 8633995060882726027318) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 8560081965106489327636) (lf 6510338079) (lf 6510338079)) (lf 3326231))) (node (node (node (lf 4630585349) (lf 3293521) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289447) (lf 9150620974244193681436) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772262603) (lf 128658296356966) (lf 15772262603) (lf 15772262603)) (node (lf 8121032807) (lf 8781587032269226901566) (lf 8121032807) (lf 8121032807))) (node (node (lf 9731940489) (lf 3506557) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 7084387488397454164012) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670284) (lf 1103509466014089296) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129856716849)) (node (node (lf 18143888236565) (lf 116560447045686) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974220062870) (lf 116560312827956) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8191327264458147414166) (lf 7453151215494289850380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905708437736)) (node (node (lf 8338730055520019054755) (lf 94568469331996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362575921) (lf 8265006138411358617658) (lf 4362575921) (lf 4362575921)) (node (lf 123710025179345) (lf 6494019608349008805910) (lf 123710025179345) (lf 123710025179345)) (lf 3227941))) (node (node (node (lf 145138219294724) (lf 3490145) (lf 145138219294724) (lf 145138219294724)) (node (lf 10994736881380318601250) (lf 8264952085320225423400) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 130306155323595) (lf 9150666036628746534988) (lf 130306155323595) (lf 130306155323595)) (lf 136355080093864)) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (node (lf 864788446778294416) (lf 112161729380396) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430134467) (lf 6124994647185017716744) (lf 14430134467) (lf 14430134467)) (lf 1085498367919587504)) (node (node (lf 88521223348365) (lf 126456722931776) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 8634031088580233429044) (lf 1531963) (lf 1531963)) (node (lf 123159866687700) (lf 8560027917512914272268) (lf 123159866687700) (lf 123159866687700)) (lf 3195139)) (node (node (lf 6641602578041397330052) (lf 8633886960198017777692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 8855401027962940342330) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 7010528447911373914144) (lf 15772475619) (lf 15772475619)) (lf 3178801))) (node (node (node (lf 95118293082253) (lf 3457387) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538124898317) (lf 123156577386536) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302214727) (lf 9150666047623862812768) (lf 5302214727) (lf 5302214727)) (lf 1071986469458690218)) (node (node (lf 117110136348821) (lf 126455112319016) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 8486511174787770613804) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 7305658325498614562824) (lf 119311307415701) (lf 119311307415701)) (lf 2023635)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (node (lf 104466155454618) (lf 9150666023434607001652) (lf 104466155454618) (lf 104466155454618)) (node (lf 122059885199514) (lf 7969714097152671875092) (lf 122059885199514) (lf 122059885199514)) (lf 3326217)) (node (node (lf 127005875314855) (lf 8855274910680699322396) (lf 127005875314855) (lf 127005875314855)) (node (lf 954875284410613892) (lf 8265060184905422045248) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 65427989127239) (lf 7674638258362913259556) (lf 65427989127239) (lf 65427989127239)) (lf 3391803)))) (node (node (node (node (lf 1161964990027153412) (lf 3195211) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 57727649128485) (lf 9150503880653881835548) (lf 57727649128485) (lf 57727649128485)) (node (lf 126458200178887) (lf 123159530176596) (lf 126458200178887) (lf 126458200178887)) (node (lf 135805726941383) (lf 8781695105466144456742) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1687696) (lf 3408249) (lf 1687696) (lf 1687696)) (node (lf 3288719399) (lf 8264952087519248678956) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192721) (lf 1103490770289606676) (lf 62128917192721) (lf 62128917192721)) (lf 132507192090855)) (node (node (lf 117659959222418) (lf 1474612) (lf 117659959222418) (lf 117659959222418)) (node (lf 93696104730988573316399126) (lf 8633913994989921583156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 8560289124092278980616) (lf 122610110881943) (lf 122610110881943)) (lf 16712130743)) (node (node (lf 2617548835) (lf 7084306414808068325404) (lf 2617548835) (lf 2617548835)) (node (lf 96111964126363120197550110) (lf 9150539923744552026166) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025162959) (lf 7969876226739257507860) (lf 123710025162959) (lf 123710025162959)) (lf 3277083))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 6715389554328785485864) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772246211) (lf 136355146301546) (lf 15772246211) (lf 15772246211)) (node (lf 8121098345) (lf 8560262135479863541828) (lf 8121098345) (lf 8121098345))) (node (node (lf 10805715081) (lf 3408255) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491159056) (lf 8486340038001930223660) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898670224) (lf 5460866824533992112136) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1657386792259289136)) (node (node (lf 18143888187405) (lf 131953610063926) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362526761) (lf 128654940913716) (lf 4362526761) (lf 4362526761)) (node (lf 9076798001593970114710) (lf 8559955859918876213260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3113020)) (node (node (lf 3020234789) (lf 8486276978811053899804) (lf 3020234789) (lf 3020234789)) (node (lf 106115624206496) (lf 9150449853951027707962) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709890961569) (lf 7969849206241004863510) (lf 123709890961569) (lf 123709890961569)) (lf 3260711))) (node (node (node (lf 9664798852) (lf 3424613) (lf 9664798852) (lf 9664798852)) (node (lf 129205167022243) (lf 9150395800859894513704) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886822541) (lf 8634112170965712289876) (lf 130305886822541) (lf 130305886822541)) (lf 61030076604459)) (node (node (lf 14161207443) (lf 131951865233436) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564830864) (lf 128654404042796) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 46734814781461) (lf 6125039683181291503624) (lf 46734814781461) (lf 46734814781461)) (lf 974947)) (node (node (lf 720662262378037388) (lf 1671244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576115739) (lf 8486466143189543338036) (lf 34638576115739) (lf 34638576115739)) (node (lf 136354476007636) (lf 7674638245168773726220) (lf 136354476007636) (lf 136354476007636)) (lf 3293443)) (node (node (lf 810742502000967812) (lf 100066027552796) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235342531) (lf 8855446063959214129210) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 7969849211738563002400) (lf 15772442787) (lf 15772442787)) (lf 3309873))) (node (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068316686594672508964) (lf 136350717116456) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7449731143) (lf 1103458883646619656) (lf 7449731143) (lf 7449731143)) (lf 16175177963)) (node (node (lf 954862087519248530) (lf 98967589650476) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 33538661834789) (lf 9150620983040286703660) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 8560036922513145774088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1728691)) (node (node (lf 53330676293663) (lf 131955623329876) (lf 53330676293663) (lf 53330676293663)) (node (lf 4094124085) (lf 8633941017687197483062) (lf 4094124085) (lf 4094124085)) (node (lf 1810589) (lf 7305649324896429572116) (lf 1810589) (lf 1810589)) (lf 3293453)) (node (node (lf 1035927981128999074) (lf 7822284264148849655836) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 116561924366468) (lf 8634031095177303195712) (lf 116561924366468) (lf 116561924366468)) (node (lf 61029808136231) (lf 7674728330355460833316) (lf 61029808136231) (lf 61029808136231)) (lf 3244351)))) (node (node (node (node (lf 1335443) (lf 3391821) (lf 1335443) (lf 1335443)) (node (lf 3288670217) (lf 8634031075386093895708) (lf 3288670217) (lf 3288670217)) (node (lf 12175328513094859710530) (lf 136353669906516) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 9076870068535266394310) (lf 8781695107665167712298) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473613) (lf 3506553) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 9150395803058917769260) (lf 4228243499) (lf 4228243499)) (node (lf 12396716473473078771728) (lf 1103509461987557396) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 131957436268774)) (node (node (lf 10404224882845128286226) (lf 123157382692916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015642742935) (lf 7822284277342989189172) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 5903624713299868942348) (lf 122609976631495) (lf 122609976631495)) (lf 1117028512710705334)) (node (node (lf 11476967587) (lf 8264898035527627112476) (lf 11476967587) (lf 11476967587)) (node (lf 12886466746) (lf 8634085132875273601078) (lf 12886466746) (lf 12886466746)) (node (lf 53332690018385) (lf 8560262109091584475156) (lf 53332690018385) (lf 53332690018385)) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3162463) (lf 13221601413) (lf 13221601413)) (node (lf 8560081976655523119240) (lf 8264916056523206393896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605860044840) (lf 8781695123058330501190) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 14027071633) (lf 92369446043676) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833321) (lf 105564659515436) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704933443) (lf 6493884492663606050824) (lf 5704933443) (lf 5704933443)) (lf 132507192074449)) (node (node (lf 10478020867438799962132) (lf 116560715481146) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8120705077) (lf 8265060178308352278580) (lf 8120705077) (lf 8120705077)) (node (lf 66526963769431) (lf 6493929530858903093260) (lf 66526963769431) (lf 66526963769431)) (lf 7449862207)) (node (node (lf 88253503491431971867082756) (lf 6862999529118679597084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 123157785346106) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764448) (lf 6125039693076896153626) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195179))) (node (node (node (lf 92368641532036) (lf 3408231) (lf 92368641532036) (lf 92368641532036)) (node (lf 1053944578930204834) (lf 8633913988392851816488) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898132620) (lf 8634085150467459645526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1630363545428901930)) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 8633995055385167888428) (lf 3959873587) (lf 3959873587)) (node (lf 12544182333624451366932) (lf 6493992579054663139336) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 811059)) (node (node (lf 990879889489035404) (lf 1884262) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11584834534455804051482) (lf 8634085131775761973300) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967005387) (lf 8781541968785162420236) (lf 14967005387) (lf 14967005387)) (lf 3482023)) (node (node (lf 56628540203047) (lf 8633895967397272535068) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 9150639005135377612858) (lf 1613893) (lf 1613893)) (node (lf 195720049868868) (lf 6494001601647080685604) (lf 195720049868868) (lf 195720049868868)) (lf 3424565))) (node (node (node (lf 918820095555379332) (lf 3375473) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390292645) (lf 9150539916047970631720) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 1103469879031496716) (lf 14966989007) (lf 14966989007)) (lf 16175177901)) (node (node (lf 1237015) (lf 1409068) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 7822239241346715402292) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 8781415865796572561416) (lf 52232775721031) (lf 52232775721031)) (lf 2007221)) (node (node (lf 87046201075363972919820304) (lf 136353804124246) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362575917) (lf 117659958689846) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 7969741118750436147220) (lf 14832804045) (lf 14832804045)) (lf 3260687)) (node (node (lf 26940786663461) (lf 8633941003393546321948) (lf 26940786663461) (lf 26940786663461)) (node (lf 1468220762757849154) (lf 9150593972437638709312) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 131407277777123) (lf 8781587017975575740452) (lf 131407277777123) (lf 131407277777123)) (lf 3408193)))) (node (node (node (node (lf 1089541) (lf 3539277) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 8634040082585348653084) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893214411) (lf 136353804124246) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 8781695110963702595632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 8486322023603420708908) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 1103489671583268896) (lf 132506252353741) (lf 132506252353741)) (lf 131407344877774)) (node (node (lf 12550643867) (lf 136351522422836) (lf 12550643867) (lf 12550643867)) (node (lf 855784546461073558) (lf 8633941016587685855284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976533143) (lf 6493920523659648335884) (lf 122609976533143) (lf 122609976533143)) (lf 8121032793)) (node (node (lf 12013854883) (lf 6641602571436743295004) (lf 12013854883) (lf 12013854883)) (node (lf 4362592317) (lf 9150666024534118629430) (lf 4362592317) (lf 4362592317)) (node (lf 1585320401457315920) (lf 7231862349700968775702) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277089))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 7084360464600666636328) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 8634112166567665778764) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905372803241) (lf 8781695132953935151192) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1543675923) (lf 102265050841116) (lf 1543675923) (lf 1543675923)) (node (lf 106114751733905) (lf 8486367059599694495788) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745107) (lf 8559919828922833928200) (lf 1745107) (lf 1745107)) (lf 132507057856689)) (node (node (lf 88521223397525) (lf 1572928) (lf 88521223397525) (lf 88521223397525)) (node (lf 11511308769138041061416) (lf 9150503893848021368884) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 136903762043093) (lf 7231844329804901122060) (lf 136903762043093) (lf 136903762043093)) (lf 210014103650366)) (node (node (lf 99517413531813) (lf 7822230220953321111580) (lf 99517413531813) (lf 99517413531813)) (node (lf 5570617411) (lf 8486421110491804434490) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 6125057710773940551712) (lf 1859683) (lf 1859683)) (lf 3326251))) (node (node (node (lf 9887652997286160605188) (lf 3309929) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538393350187) (lf 8633941009990616088616) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465227) (lf 9150639020528540401750) (lf 5436465227) (lf 5436465227)) (lf 131407411962027)) (node (node (lf 117108525670547) (lf 112161460944936) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 8634031084182186917932) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 8560027915313891016712) (lf 119311307530389) (lf 119311307530389)) (lf 2007267)) (node (node (lf 6375612447) (lf 116561923440716) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276715) (lf 8855473082258443518004) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060556353738) (lf 7231817312605183361044) (lf 122060556353738) (lf 122060556353738)) (lf 3211529)) (node (node (lf 10847144912193109426215) (lf 7822257242551085383708) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 11953868503918561476612) (lf 128655746220096) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892455) (lf 7231889378995314442276) (lf 1892455) (lf 1892455)) (lf 3227961))) (node (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 130304007577765) (lf 9150666016837537234984) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1103503963892465676) (lf 16040714443) (lf 16040714443)) (lf 62129856929895)) (node (node (lf 1252047979033059346) (lf 123156845821996) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 134152566751380) (lf 8855256909476329340980) (lf 134152566751380) (lf 134152566751380)) (node (lf 65427317907527) (lf 7674728314962298044424) (lf 65427317907527) (lf 65427317907527)) (lf 8121147479)) (node (node (lf 123708011454621) (lf 136354475212896) (lf 123708011454621) (lf 123708011454621)) (node (lf 4094009373) (lf 131953610063926) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001999) (lf 7969759133148945661972) (lf 53332690001999) (lf 53332690001999)) (lf 3211543)) (node (node (lf 3288670247) (lf 117658213859356) (lf 3288670247) (lf 3288670247)) (node (lf 12027736550504854511682) (lf 9150666030031676768320) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407277777095) (lf 8781442903887011250214) (lf 131407277777095) (lf 131407277777095)) (lf 3293509))))) (node (node (node (node (node (lf 286739) (lf 3293511) (lf 286739) (lf 286739)) (node (lf 57727112241161) (lf 8486421093999130017820) (lf 57727112241161) (lf 57727112241161)) (node (lf 117661570228418) (lf 128656551526476) (lf 117661570228418) (lf 117661570228418)) (node (lf 131407143526599) (lf 8560226090190170095654) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 3473779) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 7527082324569524437036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 1103473178103300116) (lf 1712209) (lf 1712209)) (lf 7449960551)) (node (node (lf 14362534034) (lf 100067638165556) (lf 14362534034) (lf 14362534034)) (node (lf 4228309015) (lf 7896044232040197341236) (lf 4228309015) (lf 4228309015)) (node (lf 119311441748119) (lf 7969930263337716285448) (lf 119311441748119) (lf 119311441748119)) (lf 7986667575)) (node (node (lf 1008911880453062800) (lf 6346436651858344083484) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4228341815) (lf 9150503894947532996662) (lf 4228341815) (lf 4228341815)) (node (lf 12913153249393488019486) (lf 8781442893991406600212) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162395))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 9150638988642703196188) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893198019) (lf 131956831289446) (lf 13893198019) (lf 13893198019)) (node (lf 7047274537) (lf 8781623061066245931070) (lf 7047274537) (lf 7047274537))) (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 102266124582956) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322190992) (lf 1103509466550960216) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 62129454063665)) (node (node (lf 18143888236557) (lf 123157516910646) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362526773) (lf 117659824472116) (lf 4362526773) (lf 4362526773)) (node (lf 9076798002144061571222) (lf 7674512144379207122956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905708437720)) (node (node (lf 1351717) (lf 7527046286976412385308) (lf 1351717) (lf 1351717)) (node (lf 4362477601) (lf 8486367067296275890234) (lf 4362477601) (lf 4362477601)) (node (lf 123710025179297) (lf 7010528442413815775254) (lf 123710025179297) (lf 123710025179297)) (lf 3162407))) (node (node (node (lf 145138219352073) (lf 3514795) (lf 145138219352073) (lf 145138219352073)) (node (lf 102815948431523) (lf 8486313014205142695976) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871749) (lf 9150548947436481200212) (lf 130305886871749) (lf 130305886871749)) (lf 1117024664621465768)) (node (node (lf 14161191059) (lf 123155772080156) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564863656) (lf 116559775957036) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134419) (lf 7969669054559328321544) (lf 14430134419) (lf 14430134419)) (lf 1085498367919390896)) (node (node (lf 121506840682645) (lf 128655746220096) (lf 121506840682645) (lf 121506840682645)) (node (lf 34638710399003) (lf 8855392017465150701620) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570708) (lf 8560036924712169029644) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3219847)) (node (node (lf 810742502202319010) (lf 8855247889082935050268) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15235326147) (lf 9150548933142830039098) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 7010555469509138186272) (lf 15504007363) (lf 15504007363)) (lf 3211569))) (node (node (node (lf 112710479126669) (lf 3506539) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538393350181) (lf 126455112319016) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989323) (lf 9150639029324633423974) (lf 6375989323) (lf 6375989323)) (lf 1071986469458493610)) (node (node (lf 117110136283269) (lf 128654135607336) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 8634085127377715462188) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 7453232278088559411208) (lf 121510330671253) (lf 121510330671253)) (lf 2023603)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (node (lf 104466155389082) (lf 102266795671606) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843421) (lf 6272631656766815633428) (lf 1843421) (lf 1843421)) (lf 3178765)) (node (node (lf 127005875298467) (lf 9150422815860589019164) (lf 127005875298467) (lf 127005875298467)) (node (lf 112163408068740) (lf 8633995066380284166208) (lf 112163408068740) (lf 112163408068740)) (node (lf 57731273252903) (lf 7969786163542802956324) (lf 57731273252903) (lf 57731273252903)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 2751766537) (lf 7896161312436369653788) (lf 2751766537) (lf 2751766537)) (node (lf 1035945575865442498) (lf 126458065109076) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 135805726941351) (lf 7969786166841337839658) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 8486313016404165951532) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 1103496267847827476) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 132507192090831)) (node (node (lf 1269787) (lf 112162266251316) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 8855274923874838855732) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415303) (lf 8781695088973470040072) (lf 135804250415303) (lf 135804250415303)) (lf 16577781975)) (node (node (lf 2885984291) (lf 92369446043676) (lf 2885984291) (lf 2885984291)) (node (lf 106115691405495) (lf 8486466144289054965814) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967038159) (lf 8560172037099036901396) (lf 14967038159) (lf 14967038159)) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289417) (lf 6862963506918730334248) (lf 128104984289417) (lf 128104984289417)) (node (lf 1053955576194228418) (lf 136355548954736) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7584161833) (lf 8781695121958818873412) (lf 7584161833) (lf 7584161833))) (node (node (lf 11879456905) (lf 3441023) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645356941328) (lf 8633913990591875072044) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1080987069898653840) (lf 6051162634893771505672) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 132507192107241)) (node (node (lf 33537319477269) (lf 136351656640566) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120705079) (lf 131953475846196) (lf 8120705079) (lf 8120705079)) (node (lf 1777753) (lf 8781316788803793485836) (lf 1777753) (lf 1777753)) (lf 2007277)) (node (node (lf 3557105701) (lf 8633850931400998748188) (lf 3557105701) (lf 3557105701)) (node (lf 12953567408) (lf 112162668904506) (lf 12953567408) (lf 12953567408)) (node (lf 123709890896033) (lf 8781505945485701529622) (lf 123709890896033) (lf 123709890896033)) (lf 3309863))) (node (node (node (lf 92368641532036) (lf 3457381) (lf 92368641532036) (lf 92368641532036)) (node (lf 102266125508770) (lf 100066832859176) (lf 102266125508770) (lf 102266125508770)) (node (lf 8707854109071898132676) (lf 9150621005030519259220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 58830516477995)) (node (node (lf 12013756563) (lf 136349911810076) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 131952938975276) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 8560009900915381501960) (lf 48933972254741) (lf 48933972254741)) (lf 974931)) (node (node (lf 990879889489084564) (lf 1736788) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638576050203) (lf 8634040095779488186420) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967087307) (lf 7969786150348663422988) (lf 14967087307) (lf 14967087307)) (lf 3318163)) (node (node (lf 810742502202318980) (lf 7527091322972686172188) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14161633475) (lf 9150593969139103825978) (lf 14161633475) (lf 14161633475)) (node (lf 1053968771877191842) (lf 8560145022098342395936) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3326257))) (node (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068316686594672508940) (lf 8265060171711282511912) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7449862223) (lf 1103463281693196296) (lf 7449862223) (lf 7449862223)) (lf 15906726093)) (node (node (lf 954862087049461892) (lf 100067101294636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074917) (lf 9150638997438796218412) (lf 4094074917) (lf 4094074917)) (node (lf 9003002017000365523092) (lf 8781397851398063046664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1108019663920054450)) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094124077) (lf 9150449851752004452406) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 7674584206371291693076) (lf 15101305045) (lf 15101305045)) (lf 3162383)) (node (node (lf 126456052383911) (lf 7896071240443822080028) (lf 126456052383911) (lf 126456052383911)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 65427854647335) (lf 7674737337554715590692) (lf 65427854647335) (lf 65427854647335)) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3440973) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 8855392004271011168284) (lf 7046832169) (lf 7046832169)) (node (lf 1486246156383649867) (lf 123159664394326) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 9076870068535266394278) (lf 7969930285327948841008) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 1103512760522489876) (lf 123709085573325) (lf 123709085573325)) (lf 1080995317913796814)) (node (node (lf 1270046982769172498) (lf 126455917625396) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 135802505322663) (lf 7896071253637961613364) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 6051198665889813790732) (lf 122609976631447) (lf 122609976631447)) (lf 2039929)) (node (node (lf 12013838499) (lf 8633832917002489233436) (lf 12013838499) (lf 12013838499)) (node (lf 12886466742) (lf 8634112154473037873206) (lf 12886466742) (lf 12886466742)) (node (lf 53332690018337) (lf 7010483406417541988374) (lf 53332690018337) (lf 53332690018337)) (lf 3178785))) (node (node (node (lf 11074183301) (lf 3244383) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 8633850937998068514856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 8634040108973627719756) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 8560262142076933308496) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14027202705) (lf 94568469331996) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 7527136367765052981292) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 7231754255613330292744) (lf 5704933395) (lf 5704933395)) (lf 132507192074417)) (node (node (lf 10478020867438799962124) (lf 117660227125306) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8120606761) (lf 8486421107193269551156) (lf 8120606761) (lf 8120606761)) (node (lf 66526963769429) (lf 6125012663782550487052) (lf 66526963769429) (lf 66526963769429)) (lf 210014640652382)) (node (node (lf 95119098552483) (lf 7084360458003596869660) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294659) (lf 128655343566906) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 7231844337501482516506) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244331))) (node (node (node (lf 1155085) (lf 3424615) (lf 1155085) (lf 1155085)) (node (lf 128655344099490) (lf 8855274917277769089064) (lf 128655344099490) (lf 128655344099490)) (node (lf 8707854107422429315212) (lf 8634112172065223917654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1630361895557480490)) (node (node (lf 29139004465157) (lf 102265856147496) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282405043) (lf 9150503889449974857772) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 7231862342004387381256) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 679987)) (node (node (lf 2214846491) (lf 1917034) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455803985946) (lf 8855446060660679245876) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14967005339) (lf 8560262104693537964044) (lf 14967005339) (lf 14967005339)) (lf 3514795)) (node (node (lf 10846928735012546469922) (lf 9150404801462079504412) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5704818755) (lf 9150666026733141884986) (lf 5704818755) (lf 5704818755)) (node (lf 195720049868836) (lf 7674593222366639472676) (lf 195720049868836) (lf 195720049868836)) (lf 3522869))) (node (node (node (lf 918828891648401540) (lf 3408241) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292621) (lf 8855401018067335692328) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1103478675124649996) (lf 16040730831) (lf 16040730831)) (lf 15906480301)) (node (node (lf 47830836371475) (lf 112161729380396) (lf 47830836371475) (lf 47830836371475)) (node (lf 11363464594523139899412) (lf 7896026217641687826484) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 48934106488855) (lf 7969786148149640167432) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 10625756967207516225552) (lf 126458870415456) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362575901) (lf 123157516910646) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 8560036929110215540756) (lf 14832803997) (lf 14832803997)) (lf 3293455)) (node (node (lf 2751782949) (lf 8855301932278463594524) (lf 2751782949) (lf 2751782949)) (node (lf 1468229558850871362) (lf 8634112159970596012096) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 128108608643271) (lf 8560054953404329705510) (lf 128108608643271) (lf 128108608643271)) (lf 3522881)))) (node (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 8634085118581622439964) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206509478091) (lf 128657893703776) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870067985174806694) (lf 7674728344649111994430) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 8633895976193365557292) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1103509462792863776) (lf 123709085556881) (lf 123709085556881)) (lf 1974385)) (node (node (lf 12550627475) (lf 105565330604086) (lf 12550627475) (lf 12550627475)) (node (lf 1107989974220161190) (lf 8855301945472603127860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068439) (lf 7010429357724455305228) (lf 135804653068439) (lf 135804653068439)) (lf 1693419988264484952)) (node (node (lf 15235080355) (lf 6715389547731715719196) (lf 15235080355) (lf 15235080355)) (node (lf 4362592305) (lf 105565599039546) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457315872) (lf 7453232285785140805654) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293473))) (node (node (node (lf 1188972292932182020) (lf 3375457) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 58827831877675) (lf 98967321215016) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 8855473095452583051340) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136355549880550) (lf 8781695136252470034526) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1812127763) (lf 1277980) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607913) (lf 8633941012189639344172) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916739) (lf 7231790284410349322248) (lf 14295916739) (lf 14295916739)) (lf 132507057660081)) (node (node (lf 88521223397517) (lf 116561118134336) (lf 88521223397517) (lf 88521223397517)) (node (lf 1405189058061565992) (lf 7896161325630509187124) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 136904298930391) (lf 7231862344203410636812) (lf 136904298930391) (lf 136904298930391)) (lf 1720439936224313406)) (node (node (lf 95119098552453) (lf 7896017197248293535772) (lf 95119098552453) (lf 95119098552453)) (node (lf 6644359235) (lf 9150503897146556252218) (lf 6644359235) (lf 6644359235)) (node (lf 843875) (lf 7010501426313609642016) (lf 843875) (lf 843875)) (lf 3375405))) (node (node (node (lf 9887797112474236461060) (lf 3359083) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 26941055131661) (lf 112161460944936) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 8855473106447699329120) (lf 5436465223) (lf 5436465223)) (lf 131407411765419)) (node (node (lf 117110136283283) (lf 116559507521576) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 9150539918246993887276) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 6272640657369000624136) (lf 117112149942421) (lf 117112149942421)) (lf 2007251)) (node (node (lf 2080595991) (lf 128656551526476) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276699) (lf 9150620987438333214772) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060556353690) (lf 8191048004439824875540) (lf 122060556353690) (lf 122060556353690)) (lf 3227913)) (node (node (lf 10847144912193109418018) (lf 8264979100320919928860) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117111747289283) (lf 131954281152576) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273482311) (lf 7674611236765148987428) (lf 57731273482311) (lf 57731273482311)) (lf 3277113))) (node (node (node (lf 385041) (lf 3506545) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 6715425585324827770924) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1103509461450686476) (lf 14966972615) (lf 14966972615)) (lf 7584211051)) (node (node (lf 1252047979033116695) (lf 126455380754476) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1098977826827436180) (lf 9150404814656219037748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641372183) (lf 7969885227341442498568) (lf 52232641372183) (lf 52232641372183)) (lf 8121147447)) (node (node (lf 123708011454609) (lf 128658296356966) (lf 123708011454609) (lf 123708011454609)) (node (lf 1564735) (lf 136351656640566) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 8560054943508725055508) (lf 6510338135) (lf 6510338135)) (lf 3227927)) (node (node (lf 26940786663433) (lf 123155772080156) (lf 26940786663433) (lf 26940786663433)) (node (lf 118211393151171) (lf 116561923440716) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777063) (lf 7453340380972290916390) (lf 131407277777063) (lf 131407277777063)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p40687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7fc1468fd89fc700940204fe187460ab27efc4ff07e93f762ee83f69fb7166424a4fd99eca20ec3d781d7000e000c78a4f658ec61e0c7b24f539ea607723f7c86f0fdd3f5e36082c89e3b022478e81769fab3d643c547bb90761eea7e9c5110c3d3f46286810690131fcc40447678ece0222738c089092a39c43b74fcf9f4605c27e6c09100ba01047e5c75f0ed53f261a782409f8f095c14347e5913e1f927e2cf590f353f0e057804e9007200c1fb4fc180ba1db63dd883b0ed93efe302840c9f2302a413d8f908ea31d444134fbd92323eee4b580d911953ee60b583b09d4b1eec006874d90761d323abc7571061223e448888e8eef1ddc044482b913e20aa3d9c7b31d4a0a9a7dbc7030afe1cea7dac7e307653bee16a838706a91f8e0538efa8eb31d643f148a9915622a47744fb3805a01427d8c0ad01193ebe0568fad805a01327d5c0b51f5311dc0464f4582ce3d127a6c02b00a11ed60528f4c8ee302243b887b49f4f225c3d94ead805a3ab27d2c1910bda077a3d5c8890f553e8e3cd875f91121d7a7d0c0891eaa04023a7c7af0e9e201c1fb4f9f814602227cec8ab0fc53d7e3da8f5f05511da644c87689cbb3bfc15448818db21cb472e88809f373e5c39d4f999dd23e5e3968e5d11513e5672588489e231b6478888489f273a5c2eb48a191421cb27c8c03300e53e3e18181dc9f0700a47c14f8d83223dd412187a91f1722643da4f8988e602327a9cf530f553e1e0be83b28e971d2c7ba47678ede225c3b34f85806a01da7c1c0a500993d3601480728f4f20243a8c0890ea21de23a1c7a70f5e1d0c3a7875b100e3d327c0c043000607623a5c7ab02c61d2c7bfc77301113df6044876f0ee61d0c3a5875b10063d367a680429ef702241fb87731ef322244014f778f5e20ec4034f75832207627b9c3bb07ed3dc62f683bb07f93dbe1dd84ff07f93db6017804c9ed717b41fd4f6980563a0a7b3c09b042a02243b787730e861d2c3ad877f1ecb00fc00080f89ceb00b473a42ab855602227b1c02d009d3d8602e82a70ed23d7e44c87c69ebb11c40464f5b9eaa02227a8cf5101113d66444877e9eaf027c1d38f009eab1dfc7a9c8890ee53d463ba8e9f01f10aae3bb82ab1e9f1d3c3e64f4d800a0fda7a5c687151d3bee0a28efa8e8f1d1c40684148ef7225c3bd4f49804602647a3c03f1dfb022477e875a9e8b13fc080478d90de1e327a1c2f311a53d061418f3f8336095a79ec45b01193cee0f981e9060603e279cc15f01f13cde010803e9e6b0e9c1534f33912e1e9a3c4c8990f113cc6144819504ad3cbe05383b29e5b225c3ff477191321dc2795c77101113ca61d583949e4f1d0c792c79702e53c8e04f8f209e173c2c3bb4f2182e23c7e0448f1d9dfa1e5a78dc029009d3c6606081049e2f1d2c3af80468f031e0443787ac9e2b03e401f8f138ef6225c3ad4f1191562202787c09f1e013c3675d808c9e17075c784c74f0f5d3c1e3288f05915a218644f8860839f1ebc044874f0eed071e0e38011039d3c0e0c881d69e030a9c77fc0890f8a3bf644b876e9df700c40394ef9832607a277bc19303d53bd6458887b8d561d563aa887a9de700bc0274ef18df21ce4726ce4d0e3d39a60178e688e4f1bcc29e87269ddf06740cf86ee9d7715e475d47578eae2252776c6f30e653bae0b5859e9dd31be439d4ee78e3e1d4c44647d3913e1f4a771c6f51dc51d663ac889b91361cb2772c63d05893b8e16b82fc9dc31c3476a4edf8b3e227642087538ea6227439647238de21c8a76ece9300353a5637884bb0a7a3a5276dc7050e753a5607284ea8fab1cb474a87d49db3121c3614ed78ad61cca76ac6f10e4d221644286d89da71284363482d912220b2768c08d016a0eca767c6f10c6e1c2439247238c6e1c8a766c0b305893b2e0be85ba9d930d941b382e504a13b1e75f86ee9d8b22443ea4ec385860232760c6af0e653afe00a80170b9d05ee2bc806702f6054275ec1a304a13aee0bc806702a11fee36e8e5e8e830f7400687fb112e1d0275cc66f0ad610942274eb78e6e1aa4257c8a9115621d2252c4a5011612ba75ac00f002e0f920cbc197032a0da2759c3691d6306541284eaf8a3a14540694ead845a0142755c57103053aa617c80c501d10bee37a82fa987f30fc311862d188130fe6228625187d3a9e074801503953a9644b87c48fd7225c3f54ea38116060a750c8051d3f21bc3c04e9d881217dc30086ee9d370b6417d4e998bb63a5e396884d1d2b22444504e93832e066437745258e1e149423c84089d2311e42034e8f8d863a36241808c9d1715c422a4e898dc61ba42934e878e121ca2742c0ad03053a0e056804c906b225c41a4e81818203aa73fc57108b139f633b87328e571bc439545a98b5239ee23a84ac9cf3192432187090e4d39de0578229009d39d6116804e9ce71ffc738c897103d14ae29586e50a4916be2d787328b47060c2d187329cdf149c292870f1cdb11cc735c3c1081139a6058804e9ccf11cc2044e6581620132731c473080d398633b86df1cbf15e43994e5d9156226a72dc19b049d3966446884b913e212a72bc26d1cab1cb43e0887d1145394e33b8e518ae21cca727c6111c8539364458e4b915622a2724c37706fa2b02723c9f706ea26c2722c4bf0982006a721c19b03e139065ba853516ed) (ReplayFast.packedGroup 6 0x15605780549fb7026c0ff829303223f6a884c4c30ace16242ae5107818604f40905105838e072416d82fca207025c013843900c1440638e8634a11b0484068855c9ebf096c0c78f5e8c1b173484646078c0e183437750ff8b9e1bba87ec5751dd943ee2bb8732a1f3147408350f7879a0f2c3774771852a0d3c3b850f58ae2113a879c2031e0543c625d84e8a1df0e847e750ed89021022875c2d705f53fc605b8ff0a1d311fc20750e78faa0bda872c4e70e653f2e101804680bf007c21c80411f96017a871c765104e1252870c1490e65437e3378668a12f0a4c0c88f7f0eee1eac3dd9096a1bb1adc16450db8d7e1cca86cc27d0e65435e2ba8732a1ab0d3c0b08114a1a703ac07980c505f5434634d86990b8a19a2867c0af009943361db83f4a1971a3c04650c98ce61cca863c7f30f6143163b48798a1873aac1f450c1820a003c02650bf8eb20d4a85ec1d900160fda85dc4830d3542e618c83110ddd42de3c081dca16b19b43344fa39f4605ca7fecffd1e0542ce3ef87aca1630c2479c50af85a60d4a856c69f0c8542ae2ba84eaa153147420350a788e6129a852c6bb0e65428e0478046a1430f042848406a13f00641f3509d9d26072284dc6f10e653c964238f24a133036c0dc801aa12f075c1228303068a0e427edc25f003e3f6a84ace930399407e1db83f69ffb1eb43ef833a9ebf0a2c7af82429fcb005406582fd03993f861a2839b07213f6e80f82429f1b19c414247b384b6063c3d94f6f80ba40443b54f49816a060a755c3c7078a1bba753c03f1e263ce23d2c1b50f4a1eda729cf970e6d39267848763007d391e05a84a6915700c47294325820e1c4c18f431d863a1b9c19248a78e3a0d023d9c28b0f652296015804c914705647a445258a4a149a44fc4611fb522661478fe0912f119c7b748918af23aaa444c0371d4d22160ac80fa90fb05647f2487388be0fda438c2931f1921be7248e4690d7224444248579122215a426c8911099205644f8814801b2224006485b9112216a3eec8890fb91e9644487a4908f225c7fe480b912e21aa3fcc89710151fde3fc87f68fd31fe43f447d78ff21f5a3e1c7f90f851e563fc8794908b211c4224831908e20c240dc84710351e4e423879290cb21f4432485990fa216240cc87d1031213e43e884e90bf22ac42f48539156214a3f9c7f310e520f63f9883c904f1fcc413483b907621c242ec83b10b91f8641d87e0907321bc41c483390de20ca3efc86f0fbd1e76437879c8e8b22643a247a391321e8a396c8a70e59221e452872c8e93228c39646d9910e1b62006c74900191d163a2800c9f9f02647e75093869e058414a838c9e7302fc79c4f1b814a3c6a7dfc4731f7d3a562bb8e948e4f1c2c3934e878de23a1a754c0371d5116a605a85a885ff1bd417f44eb8de613aa278c6f309e113b637984ec89d31bcc27444ef8de613ba17ec6f505f90c0637a83008e4b1bc439247298de21ca2391c7090e453a6e37a8e9a9d230f247485091816239d2847c02f1d05394e0a28e528f671ecc1214fcf9f9e00fa818c59b206142362e5801aa11719bc39947c190fa1f02729c0a700ea01cc7298182a11319dc1415087851e027c1d182a6a10b003c74150838b4e060a840c5a703093fce0ff8ff2a0ff164483ec4c30ac51fc641d87f09f3f057c793c3091fb1367e18283071b3d204605780528f5f1fcc4084787912e1e1a3a6c00d0e9a1eba3b7c09f1f3e166c793876ea0f7030c00d4e77805a39da83cc04f03d141de0c981c8a0e31b048385075809e07aa839c60503d541c6057822307620b32837c45d07763dea3b8c771048941b60178e64a0d7164c0bb50698e0a22023bac02d1cc902263ba80889f3f11747cf404f8022013a833c0b71f11419605b903a8ecf1d9c030506383e6013a830c4810119417e36086429e7702bc0464055805e08bc02a47738ee602223bfc6a509211dce3b78773112e22243ad877f1e7541761828f52a0b71d0c0ec504b8b4e14a23ffd04b0ffd41662ee84089e773cec01f505780820fd482acf2d0eb53b4623b8ed0a0a702ac039504da09a0fda1dec3bd110141460118f469f8b3f140bb504f87760d32826c7ff0436412e44b875b008d412601f90478006075a7a9cf5301113c0e1498f02a08b2004406c8991019410e18281dea08302243b788970eb6010c0018ff4a07f0aec046503d8166060a81dc475011940e605f815f1eab02247aa80faa06f010400283f4a06b0c541cc503381520232818c0471f4605da817c593092940b6011820b008540ae05985baa0530c2c7ec502787760fd2812c0b30119408e0058ff4a04302dc046501f80861d7c3db501d816a02327ffc09b08ca3ffa80dc45d1ee54066044876f112e207c248501787ea405627981069e173c2c0445013814e0232808c75f0085403e1a781168ef31de4044500d80020102805c4ff01f5402601a8072a00f063c1318240869b193420c4347869a0d1c440500583e607aa801c5991ce1400618380f89fff08647be4ffd8ede02223e6c7cd008e20ec3b14ffb8f8a0e9c1564ff983223fd27fbc4f911013fd60e781d8900722244014883913e220c36c4ff381363f627f8c6c105993fbe0fc8023007d3fb61058023054e00fc3af87c89dfb3bf40234feb8782101a7f4c0231fcf083c01f4fe58132)) (q (ReplayFast.packedGroup 6 0x3e8e7d1803e906b1e5c3a8c8350b0d124e3a88492a5f31a042f84f7585263dd2681c6750e6532ee681843719754bde37486e30a5140a637a8e5e8c3b0a6481446198c3a1b8c30c52f58aea4602979c1591a214bc63bd80f8a5df1be439b52ed8cee01c422c52eb8776104a974c1b10bb54b9e339866d085d44d6005800322694b962df85d4a5c715ac8bd52e18e161c9296fc4b309a144861db9120a5bb1c3439252db8ada1cca96cc22f00a541e61119078a06f1d844029036a5af197c3308614a25b056c89652d5873e07f415652d384ae0b7c1b252d18a22041a967c56d02a94b360c692cb85360762964c48f2023404441152c7805e0142962c60524514b0e0458188a5831a4c2e28614a57f066c13c82510cda0b2295ec08b0d393c860ad83a11e414aee77781e8a5730e7c10b82aca56f057c05f8100a56b059c3bb52b3898a4ac61e886eea55f031400882db01d14ab61e1803900354aae14981dea55315ac20e9118a54f1bd473e52a588fa196c951c3d1085d4a862088560a53f1d24432865092531894494529d8df61c7a94dc4bb25331c4c37752978b82175294ac5730b6d4a4e261855d235a14b2948c5d70da6134a947c6f90e3d4a3636984cd0bb14a1e1be9286a517109422b528990362142943c05b0e92206422052858e26148a941c67f0b8246ae8d58650a5031704424885f0ca149fe33b8071050949f601a807aa4f70ebc93cc29f0d5549de4268878a4eb3a5c8e85273837a0a02938c2d5070e48fa937c3d91d3149b63848724a4d718ec0f8526985920eca933d1a1239d499629f919ea4c70f642ea5261834e3a6292fc83109a149762bc8454a4b70afc36552598af63e6292bc3e709dd495633d8738a4a703540a952518ade14ec8c0524f8e5a1e5409c524d8b82175a925c5f50ddd49263a487550d51491e43d8748a48b1d2442785d4a48706b48e8513788ca44da920cf970e7148fe1b7922ea47b39dc1d947578eae134a91dc86b115d45ae8b588a0a47346842685237833607aa91ac21d20ed48ce0c9821d03d548c63438753115a4872917c23f217d06860d081a30ddd48b637781a306d148ae1458776a453064c11081eaa44f169c2c84f7188d23dc2912c42f0ad646e2911c467108d488614c81691efd06d60fc818d036909de054827700ed487e1b08120a43b1c0439c521b8ae248662238732a42f120420652158d8211cc254521384ea06541275211802e47e472280ea99f3484467c82031bf5484610b81fd042a33b2907c62d184d22a6454888aa41b131428d83cd0ddd45b6261916ca27f15cc29d84bb227d482e2e085d8a413390c11a5207886a10cc69052058d561d544495203816a029c693513388be44cc1fd52018c9a3d7a3dec7f30f7947fe01b80eea3fb18440f840bd817a02fc68951fb8076006a8fcc5c70e221bba8fbc08b0d3147d615b867723e701a414251f18516063c12d8242a3df11b42f083f6a3db022c83a51eb8d4a0ab28f4c0c90219479e28491e588fe10328d6c47923593d6e0ac8f5b01fd0e461b08390a3c70d8412751e18ca60dfc11e8362a3bf09fc8eec0a900ed476e1d881470e6547661c782df06c5475e2bc807102a929368eb862d0c5e29328ebcb650c62292a8ead1d307653ee61bf8fb8a3a741942dd4da1860e36828e8c5bf0bad473e259853109a547362df86810bae17cc4298848a38712cc8e151cb9096175a8e4c531238f15fc7db859f238b211445951c38a623edc269882d115d4706318871ea37f1b9c17e51bd8ade1cca8ddc56f09d146e6261855e81e7030c09040ed81e6003c07651b78cfe1ce28dac37f1f6d46ce25e84e8a36315048ce51af8cda1cca8d6c3c9081146ae2ea91a9909a218a8d3c1a705f50fb601c83e687c70f8c00983eca34b1d243aa86aca34702ac03b51a19062221a8cfc70b1da946762b484bd09d5466e0d38300a33320ac42585d50da613428cbc4bd09dd0d5e1c08356a32b0b6417f519385b20bf28c8c89b10be19528c7c7130a5946363898320a3170afc3625189897613b28c3c82d09a1461672a8270a3071d244328656a30312ec275517f85ae0bfa8bec85f0f7d45ee37a8732a2f3092c1b451778cfe19528bac17d076145ce2b584250ab945c62b6916ca2df217c409516d823a157a8b5c82d09a545a615f83b2a2cf1e543965165837a43aa8b1c3d50ba9458607184eea2bf12f42ae515d8dbe1cca8adc0e505fd456606c8138a2af0ae41d9435986b23e743c85155849619928a9c89b05a63e741ac515184960d8a8a7c2d906c5453615c86c6a2970b4c1ac514981ca0c028a3c2b1075d4476245843c9bff05bc09b4d9fa23a367c1848dfea28b11d48a1c4a3011945062e08656a27f0394275513d8ce21cca89dc361073144e62b58562a18b17cc42c86d880bb05c4862805c8ed31da44004d4d813a024404d8d4ca26f0eec89ac3f7226741540214d4b85220a746a55131816a40ea897c4ff112e3a84080512d851e0e8c1c6512b804a026c10c8042a25317143315127851e0e8c892c7770fe20e32891c57302a9448601283f720aa010288fc02900e944766cf8daaa237032408251198b1e130c2ae51178192048288ac67708ad444e045869b0b8a1a62888c6a10bc21a2a7ebc22b1fad443e16282cb0d6e08da886d0c90591442e06782d90241) (q (ReplayFast.packedGroup 6 0x4f560ca903f051139862b5811d1cc2157a9e6c67f0c5a393215dc2bb27994f4e4188895251d4d369a68c2aa7a3101c30f53cf8a5e3b5285fc2d3217d4f362b5915da2ba157a9e5c67f1de14f262988c1893970cac4e553c781b245aa9dfc33513e94eae19a93aaa7770cd45f852ad938e0ddc58f528391623eda8c1cfb7169d454e43288b10e7131fe5aa89c5168a2d3c8e1812f23910aee63f82ba99334f0c5f64c8f8a5e3eec26c4c858d02487263fcc770ad61074210811f048e023400d849f00d216dc22c80b300760a22637cc63066a2fca3b5c5c106ee460a15dc76b0576043c11e84112776277c9d78bcba2a62f2a4efc36d06f6277a3b3cc6306562e52319c3e908b10aee3b5856b047a104439982bb1682284464c8c4885771bc41238361023e4efc20e84210862096415d808d0036023c05b80b50162128400e82890d3200dc0df86490ece31fc3198a4c85771bc4123811f0ed64efc2b5841d08421044218845907aa023400d92ad003a00ec017828905760acc324928318de03644634c6f991e324c6428c9518de118410892c8a5072d545ab8a4d25054f160b7889ca7870cd462849e386da0dec4f153c18ea62234947512b938e0dc45874d4ba352175a655ca050c5a280a654c37b06e627d2483c331120d3296446871e99470cac19b88d49943454c5ea4c9f993e0dec1b989ec993f26f41bb8b1499374ebc5a24c9986f64eba64bcb1306ee26e2644c9c506ee2c72640c16f026931f69d78c108ed71dac63b4c7b85720eba63cc01104ad31de12b801502412e2e1958b8a98eb0cac4ea4c7182de2ff2636c5370a62307250bc53112a125964b7853512c91dae9df856b083a10842188259023e0d8412387330de2023400d808f003a31d405b80b5088602c425082890d3200dc0df86490ece293463f863318da01843b5875f18e204b450b4c71993a326c8958c7098db31e46368c7d190231dc6a58169043231ea319c6f101b2263c5018633140931fe6498c8b18de325c644816904320a7463dc46f0d4639723b3cc9f194632a463f8ca119560574147846f0ecd31d600e808f0de210c412c8459007200ec017828901660aec1598649194a293463a80610ed61d7c63d8c831932285e4c98a190c66285a64cc12d18e2326410980449907036445f4c7b9926323c2cc8c8298eb31ec63e859918e9329664f8ca90b3232928c3d18710c54efe20e806901194eee58489c127762d529deca19276b0cd44f649dd86da0dec4ee4bc1a76a2f029ddc5c106e2460a9dcc91d276f242c1978906a76b0db48a953b3866a289a1acc2d306b204e29d8c373275f226c42f9140a75b0dec06c924ea7570cac5b6435786ae2c329d4c5370a622d429d3cb0d06e227129d2c53712393e8e04c8fa2a59302749645099838242623b8c1610ee13e7e1018f9ea06302748184fe581823f927b0c0951ec1473631191cca5f31c0497c5037813a40da96ac28f25a93c9e1018f26a5730a3c95c51eb814647aa899c09d22653cd604f8f34a25f059c897511188da44427f9c28d1fe54e8e05888a4a0df027483753118ce24c429d0c163022d4a2e2b5928aa5371bcc94d41b5804606d27b5c46d1ed5483e312920ea42b02dc90a4fd7816e3f5a800c1652001017e04b805e9f930a547e4489f8142227a44cc09f11310d36234834ca09f11948274fa5852e3e927e6c01f1f994e3e2b6938ea6f315a49bc533780764cda994c45d26514bb62bc92eca73f188c8e8516d8ada45b2987c5f9261d3af632e8ebca70f01d401a9386a73b00ec1f3539ba70a4e4c03b5399885e12f49cbc3c309dd4e5606180e8a727004412853918bda416a9c7c11d0ac14e36398938b823a4e262af86ed06d14e1e0189196a70b022c9c1c251003210ba850c47f21414e06245859ca6ff1b9c1b1537d836209c29bdc17d25294de608e933284df3954137537785be0c7a9bad2851e314dce31d926ca6e3188439252438c4e490a9b7c015001e072a9b6c19303d94dae1849358a6d344d40ed53678dd6186a9b2c09b20b54d8e3768322a6c30b641b2535f843a3be29aec25b210d4d6e23e865f0d2d416e89a905aa6b306340fb81d6a5570644955535786d6242a9aac3d924154d4e1bd837d15294d4606c890ca69f15bc275496192c20f644b6534d8d0219fc612534b86d209d47595349927a4d1e19a890ca68b1c4c28e832294bf0f6452f5343989e0f6462053418c4618b46144f6f803e3dba99fd2770d554cf6043808503ae1e063c080fea677063414c81d6a23f029488f5339934e0f644d45337845609d499ac19503914cce25e855ea6631bbc755932f8b92006a726c6f91c9a1cda996c3c11cc54cae29b8ee6a6530ee42198412a64f0da41cc53258bfa43b2991c19b04a1417614c905c9edf02447b75321815a014a98fc2250bfe07ba98ec66f0b96108c331531ba63606b40d7899ca637261c0d88988a6330b1433a82cca62f02cc0c08189058a0b3498ac5731a0543be0ad90eea627064c0f8531184960a0a987c6e30dba1ba4112930d9dde07aa7eacfd5022d4c2e05792d8a59717b496553098af20552983c57509dd227644e85a0a60b048c90f45ab8b561cca981c159013e3d52980c2410f7648aa02ec09300b94bfe75083fca017059c80543e5888646741f252fd8ad6115297dc30b10f9) (ReplayFast.packedGroup 6 0x11c41ab45318996047c2af42ed847a50d420882ed057214c43ea8a711d9e3eec310863d18224ebc8a0837b10c6284c4c9884d035e4742538c7d505da14c415c8a7118a219545c54a71847a50d420893af06f627ea3eac2ed0a620ae4123823d057650d420887d52136154c9f78ecf16b63eec31e8a7114020f641bd863294e32e141948a7096b74ebc8a0837b10c6219c432884d103622c4a2589cf140e1c143438b5a8fab0bb429882b9047a0aeca1a841122961f54513865518e92e5e297853328a628723eac2bb286a0bb415c8531082250e411e914b27b60f641bd80d90caa1f545cb8b9b05a2221c17b881b28792e5e1ec837b01b20caca288887172e20c426c84d70a5e5134258940aa7b7310c32a832b1709452e9d7914106f6218c433884d1036512c506865518ff0cac4e74655871e0eba298c2ed047a0aec20886550a622c925add2670e7114c615d9439286a513c4e28b3907b24f6c5b1909b0ace2d542988c7f1d9e2d6a298d3cf0a621c2c5a74c7f9672271415c8411288622b41d7943906fe487463f867b229a452ca2ac471085d4f6e1ec84110df251445ad93db0a5e14cc5a794538986502a9edc2b90822510c44693db0e3d510e40a882b2885514615c85bf0c4a17544248851075e392c40d837f08764874243867b2299513e15c823d082245044318867109a206c591944b87b24d54a1ec43f034e015c14453db8c421b2c8ab901d88e24072933c37f075d3eee36586c508e21a7232ac2b919364ebc59c83d90c67221c40d843b087e121c02b86cb0512188493042ed847a50d420886550c6608f415d943508220bb4644837306f627ac8a083d910c6219c426881b26aa10fc0d381af00ae0a2415a898c85db0bb42618633047a0aeca1c94350822499c7dd53c9988614dc61c4fbba75e3eeca258c06a7670cd45f352678a5e148c94286e70db60e5c1b285530e650bb611e943508220bb432a4bf18c6e4642176c633047a0aeca1a841117e232241b9837b13de27ac38185c1228212cc431886b109a0bb49aa4bf18c6608f415d943508224ecc84d856717e24ebc93383d918aa287c2988a1c98ab03649ed93c918a9499e61b853118712fc611e93af289e0364a1e8bf124ce2fcaa27ca1d288e2822a1ed3af01b2512c61b943d18714ece319823d057650d420893af276651345138c4318ba03641ec93db89664f6aa26c53318314ece9d793b317e227d425993c6a7674ebc9d980d9066a310ca25c3d92343468426c5449896645aa96fc3d925bd461e4dd89bf07b245042598533230d31f64dd83d918f9511e259944587b248e2a21c4d9026610faa20c70f0c2950fe16f91f8949318c4524543d82de50ee2bf8edea8730f2423c842e8c671044a1a8632a86f14dc29993af18a94fc69f893af16c550d62b6915d823a4572a19c47d0d3950c61938b8c943714cc50d499b8666266aa17c1af23e717047c942bb857610748f9542d8c72072a94fc5c1253d47ce81f91f3011950ae2ba844323654dd69ba852aa8531c2430f54278e1e187aa12c4710b65508e1b889b8a84318b45975397803603a49cb507b82de232a654c4e909d60f0c83d4c8999523222a0ec01307864e529abd41d26ae2c028b0c57507c24582a0fc863109a4a5a9cad39509dd50761b9836d173d506e00981ca927f0cd449f541985620a22a0bc4c50035505626c84d105e64a32a09c85f10e9504638283830e71503e0778152a81b005c00980eea74f043c0a949e393c64e9aa05c70f0a45502611e940788224ebaa02c70b0a45500e4188850a803270c1bb8b1aa7ff0cd44a34c218a6e30829fec6e90dc6148a9fdc621251d4fe634086291de14fde36b84d2a7eb02d42564af9865e2be257ec32f15f94fce31686aaa7e327241bb8b20a7df0e3c969449f88fa1a6224bc49f092e02329f6c52f0a66148c5a753eb905a0bc42695167a2ce04ea9f4c83109ad4f7e2df862324894f6e8d084d6a7b321849ebc8770d514f5638086810e6d4646384861493ef0dec1b989f6984f19fc3438c26a2ef1c94395870b0a89317e33f868718bd452e1e780170de21c2c29692b305be04125aec67f0d0e2d72798c01b05ce398626386ee994306042db4c9786622be2319c23d0c6531f62e093d70ba92f2e06083229783131c081918e961f00ec1f44a7b814640623f3c333066a29ea32acc9f18f918ce48c8c97275d0d5e23e86c68577108420e856b057639841ab8071011a095c24f863286af01c47308f3106ae10742b580711cc22c3c9ef93d52136023405980b723ae116406a87e707aa08f420893db27b219549d783730cfe2eaa32acbc123220dcc32a8ba510c620b49f34bc1a7622eb23f3c3d5021e08f4650917706da2f2c8a587e7105a2f049f3c53709b145de19a8ba886af15ac0388e6106ae2c3e0a9855f0996095c586c01101dd0d5e9ef93d51cc215ac20e8421021e046c038823d06ae2c3c5868288961f01c40468257016e18ce0088632961b08f420881a7032a006c0df93af161e0dac58f8b0d14792c3e5878a3b161b45dc2e0862f1a950d5e58e8b0d06d61d641ab53df9cc210749ef53e582f202329f1c36d22954f8619b88e699432f541b68ca0a7bf01c412b808d032a4f7615b8288a7ab01c420e8e6127a94f6e1b693aea7b34ec45d153d5a7aa095a9ebd1a90cad)))) (q (q (ReplayFast.packedGroup 6 0x3c4a1a812b0aa2289c4e289af14120de40d883d9110e1d2474c8831109e1884a0a852f0e551546a1a855122824ebc431886706f2213440d89a726724d5494b843b26361884243925a8aa326ec4ce83d92282218c433884d10364d5421f826b275d04ae4f5943501e20aec991823d2872104409589c5135e28241bc81b107b21cb44438e990f86206c310826d08760a7c24386ca825708f4208812b0aa2154c2b68c8b275e0de44f8c32b133d154639986df0db61b742af811d275e45041bc88632672213494b86210c4a186c4d6412b847a04ac2b6918718fa188431289c30c321c3c75e861a82571ccc36f86db0dba157c08e8c7d0c42189430d89c281e327ac15d898d272608f409180f113e204ac51080d906f650e4647909b0ace15442a98c8b172a0f64443883109b214bca028c54972b2b545c281b114b70b448734a21847a296a099c47d011904ae208893f08224ebc208837d26a62a1c84d914107b2159c2a9886310ce2a34416881b087e10ec09581331abe165426c49f1847a10444f88a2101b20dec9cd932328722f9c2b38553190e0f641958c8b27ce2e52645c2df071e0d92643c71727924f041958625170a30f41c78bf38e224dda5f3c37b07360d1439986df191a321c6498c730abe1cb4235810f06c21e5409a8c8b065605740498299224928861bd823d275d27c64f7893f95220df449f49ef94422a1c1ec914110c6219c426881b252e10ec3108631090e1b2c15f8a2a93d70aec9cd823d082232644f589f117ce2fec4f78b2097cf2f9c1b993af144e310c2b6811d02a60f642af80d5110e12c49f44be797e62d8a4f8c9eb057626349c9939b047a104464f938313de2afc5f389f506f215b408e815307b2221c4f880d528a127be9d78379156e27bc4d15383936e46162b68ee5823a503a64fc9eb05764e6c11e833508222fcc54889c506ea15b408e8153110e157c4f880d5106212c42694bf3a75e0dd4543899d13df0f648a0856d023a054c431855f01aa20b425884d693d70aec64c823d082227bc4f58be917f62c8456185c107b245040d891a90bb127ae15d89ef19324d4c11e841113d62fcc6474c99a70a2fd49c14c8f95de2f946214bf588e211f41ab8ee50d852fce1bb940893df0aec11e89ef082229241bd8a5b157e2f9c5f2c1b114eb016c8c24a5b86f6501a524ca83163a28861be93ae93df0aec19a89ee93e314bc208855f23720f3ca1b9425085d27be1bb8411047a27ae9d7893e937f18849e0498d802a094249fca9116721f9e1ec852380b6221c40d843e85db00cc03a42bb857650d417685232136154c1b3836905be50b41cb45238a460aeca1a82ed285a326415d94350a460bb4a1687e7277a26f23f3c2bb286a148c176942d193e50e42088b25127e2fbc39687e718961f5437086db0dba0d8c1cb929f0cf61a1c627861f0c2a0794310942f14e91f9ea2582df286118ce312929c8a470bb415d8a5b0a461f9c15d943505da50b46448411163a2f9c5f9856707b2221c3198831207e323ca1247e7a86a50b4644945b287210444c687d50db626fc19a8c4307b218cc15a87e6937f2d8c59c93ed07b24f0431982b5149126365fa8c628a47296c15d943505da50b4a2d943908222f944df89f913d627c43ea86e10db61b741b183970b820f644c694530a5e14cc29189ee931b18843188625131a27cc0f2861a937f28843ea86db137e0dcc44387491036213c19a8a0d07b2513a4dfc9c928ba14bc2998523137d28869df8a20a6ff4a149bf4be5857650d4176942d28b22f942b39389021e2c4c06c837b2759516615d943505da50b4a2d837717ca159c3ea93890dc21b6c36e810f06c60dfc1cb945901b24eb639693ad0f2a015c09a828502d6517aa2cd4390822516437c889b1c961ce433d868728c214bc2999285164d51869e083390c421b1430a82b5148d517e2db8471207d2f9615d943505da50b45f2537f8a460e5c9bf4a5b857650d41768a5b285b0ae41ab8283050a10bc019801900ea02ac8a686cb285a1a72a2dc6ed0ab60da258dc6871635512e3ca87f702de0ddc1b48363021e0dfc6ff83a900ae0a7c1424be585da0aeca1a841114b62f946318bf317eb0cd45aa4be597ca2fd45108c3b06ee512a5f2cbe513e24efe19a89c097cb4efc58c946117c94efe1bb833528962cd252dc2bb286a296c4c18c8928b64efc4e2545ba8b62c745f380d907b24f9e443883127cd516e19a8b2c94b70bb415d94350822296ca2d89c9141a27e41ec837328bd516ea2d8be9164251861ec837b28bf221c3a4881b109e513aa2dc37702de516439680d90fee1e54640813b021e015c1b3828506fe516aa2ccb3d2897221c3a483d91036213c21f944b2415296e17682bb286a14dc52d945d066a27ac2e083d928a618843189459131951764dd85c107b2514c31086311312516615a8283050a1b2c0df80ab00e9296e29b841128b22c4c06c837b253e221c9e0867b066e20c431086c527ce0ad41ec8a5aa8b305bc1bb853708225162a2dc29f0751516694f889d278219eca2bc4870c421b0aa29c5d51cb24a3aa28c83109b1513e9aa843f2897069c02b8286a87b4d54a05d289087d4fbe59b93db8d0e4a7a8a5c3d10b9d326664c8b449f7715349424b8b8476447c1444b5b821e46e2538c33513d51f562b3873286af) (q (ReplayFast.packedGroup 6 0x2cce599892b865624aa599c56b066a22745ee4af9a7ee0bda54dc2bf0d8d26fe15d80f10aa203641bd856b137e2a6c4508ec5105a2be40d891f305ee188436b82d109a614bc3958b7e95f3426c5684a9b81b20dec20893af114208f4762882d23b22a6c55a81b123e60bdc31086d709a614bc3958be095370dec3968795114220b4762929f0cf603642b58a9b036247cc17b86210dae1b0c269849d0a5e1cac6118c8116b631b254dcad1103a0ccc51949bf857603c42a880d906f626fc4508ec5105a0cac5248a9695073b0c1d949bf88220aec078855101b20dec9d788a1047a3b1441691d914920cd455a45518aa22cb240ec70d17cd15462088551103a15ac4df909b166126fe4df8a7f86fa2a124dfc41d08224a7c33d8b1315e626fc76185370d8e127459449bfa7820cc4310918b147d20761bb856b253e2284447881d137e3b3c598481d8cf6207457c849d0b661b0c29793fa94e3127436149ef858202322a8c5510ad610444f7889d13192836991937693df4ebc11e91d9162522768ec838f0e664c8c36d93768aa3104444e8377253e26fc3888551166126fe3438b2a913b0ddc2b5929f0cf62074594849d0b661b0c29789be903b0ddc29b816f2782515c44e4131887e4a242ec40f181e2321c15d8131103a26f44d48411142a0de43a488650ed6284c450884d287217040d8929f0bae19ec31089ef150628624f7c6210c62264c8c593b4903b04c4608813101e20aec40e49cf909a4dc42eb499f806601ea40ec4112872267c4e7837b0e5a1d243e188650ed627bc40e91d903624a7c8f9867b0c421b0c362918b08e20a7c21782730032016c0f48619186120761bd84110e9221943b589ef110e206c39687c303624a7c8f9867b0c42207402d8723887a09cc2438722903b50e46188c3517e2207495149efa872104456f8adb253e1c2431b867b0d8629fc30a49cf95122ccc5a4837d00b64a7c443867b0d0e206c5a1843d0c6e3b624cfcb2506f61cb444387c31036273c4f791d9133e281e1958b8093df0dec443881b0e5a1f0c4f5899f80b610f424381b1253e47cc139867b133d27ae19a8be2939f0cd455c91d906562a6a4cfc6210e470a7c364413181e2321ca1c82bb026227bc4cf84d1941226bc1bc81b107b2273c5138887114220c442685d90da616fc2688a230a5e1c8a4e7c88711423a64418884d0c4a176451186d3172e13424cfc2bb01e2321c09889ef082229c44f794390822267c1bc89eb23b232341bc88a1109a2f944e785c103624a34168906893d71044646874910ca50e42088a0d103a4a7c3b5842f0cf6281c1e88bf0933f10444d389b3267227ac1b9909b1346154c8ec8c7d06d20d9c4cf88ad0dd60dfc38287390cf61a1c5f889ac94e3321c647837914e247646468c7e94e30de46468a70991f321c19a89a323b227c263ec5c1109621849aa92970ca24c6c310867b231527be4ce89c5137610444f78411138a323c4e48c7d213618842a9836919271b9c3924c8f93760f642e08c8d06ea26dc63e86210c62262415f918b0d9619ec243865122de10ea63ec9bb07b2170463e85d504ca502a646c3d9110e22849d7881b109a10fc1319354990f15b49c54bf586562a7a098c2bb01e204c4596943908222fd406c837b2872104426c87e718862e5437891d905be1c3440e8c55885e2b561e792b089b32b5457783d9110e20c426c84d70a5e12c4259940515c12fd606c837b15321f9c5ca91d927652a6606c837b15aa0f64443832b10622a7c26c84d70a5e14cc258928515c128869ed8c40826304c407882bb144120760458bf4902f03641bd843f102e2074416879509ae4564258810f0abd288606c837b0822288454c89ef17c92f9e31e872497cb1d24432888710621cb43eb943908221dac0d8929f23e60bdc33d86210dae0b4436184d308e214bc217872b07a231045c387110c292a661bd841113de1d24432943908222b5c94f876b0cf62b4c31b8a8397e21b0c53fc3d128a928861bd872d0fae0364443883108222884524c1b123e60bdc36b871d09a528861bd832b144247644f78a9894430dec4f78335156d27be1ec89ea8ed7170c3438650826303c4a1c82bb082204c43b5855306ce0da41bf86eb05be170459183d913d60df49a98a7f0e0a2a0c33d868717e22a3a4f5c5c1110e228494f881b109a19ec21d94570ba91dae09882bb0ed61044443881b21362cf454a83d900b610fa3b5d09b26a5154631b8724826303c415d8345082204c42b3855306ce0dfc2a885c116460f643b5837d151a1be451085370876510ca298487115a1e9631092550d851dae3d293ae8aa30d144f58550826303c415d834508221dac4f787330dc20d8c2e0837f16460f643d2837d0df2288421f843b0262121c5248a839e0e1ce2524c67b0d8e0eac1f18c9c94431be440b8813109a392c2ea87390c4218c433d918b145527be208876b068a27ae59187a5131b0df41bb8a828f4b0f642e0888711424a7c40d884d052e10fc9aa85d500b601640c790070c621e923b5c9ef0aa31dac524412b931a4e4c9cd8ee481e30aec4c69393273603c40958b250aa2461450a4551847a1044a1a89a906f24eba095c0f1057608f4095837b14421542095c411057608f4078812a8aa32b745f28c3282572a241be8c9a81e30aec11e841113d6) (ReplayFast.packedGroup 6 0x2724590810f16b62cf45ac8b9780b6221c3c98dfe971b1c3c3774b87830202cc05386c70d9639fc33d862107aa46aa5c0c4e9233a0fb61e183ec9633221c02d879310362c625adcb5b085e0064009939696b7022c2388ca09667016c58cc43f02722b761ea80d509dd2b4e33a8059153315a47764a8d86e6221c3c988a1109a320406a84ef07aa0bcc9054a4985be15a425e86f30e2250fc377842f0b92022c524801a94b71c449984a49a70e0a1c518c569097a00ec01b84ee94330afc1194a078d0e1dac782921c93d71bc416f870d0ddd274633a914c939f0ad414448178ed63c1440b49bfa4be21424dbc1b1035e28c24c6c98d133a0dd44db493f86e60dec1bc89a291030f6460345d18ba2220247bcb19151a2d4c1ba93da902f1a1c38087368fcf0f648cc44d1871e07945f9412b86f204aa25ac32b152d04ae0d891f281e31c2c377405980b203c433986750e62104409584b509a230cc50a8add00b606c41bc8749110e1f0440c879304e209cc21e823d053e121c9c4810f026e05ac2db8c491bfe0ecc5f644d1896a03c433a8673025601642688675135206c41bc84110fce28642e088a1253e273c343870914251f9e38b93b507362742391c7c110322194139843d0ca20a7c243867b0d911a2627f8d2a89a3134425a837b01e20164208868903621c8c0d8837b0ce630d42e088a1253e273c343870918611a261bd867508222b7c76789be89a312d402c80f106f61cc433986750e5e104426881b10d121c8e02d8749253e47cc3e088190cf6188439146898a6206c44f58a07082247644cd823d1862450431284d990c621348e844d18cea2b1a25ac05916490aee1688b8680b303c433994390cea10440958059057613444e242bb8ce619d449f80d906f60aec0d884b50e92221c450884f10623b1417b86d50dae175c26986210a5e1c743958c42896b0dec3f342bb86f6036454c84d880b3104415d805906f2323407886750ce604ac25a8673118112d615d805901e219cc3988411036203641bc93af110e22848f9823d0f2620c476286212712292417b810f0dae0b3c368813509a60d8c0b5852f06fe1cac2da8f9b0b2e30ea02cc2bb01e219d4339812b096a205c02c80f10cea1a2476789b290cf5144428468981e219d439787310a6210441a2868906e6268c4cd89f08d130f6494f8749275e1a24427881926aa10fc21d81b3200e025c7e04059902e0f6407880590575205e07886750ce623da25ac6750822219c4d283d900b31cc41a2841101b20dec40b805907b24a7c3a493af110e1a24427883126aa135c0d49007096a12dc75249ed85be47641c7870d26460c7a433c6730cea2b4c4d3868706f64a7a15dc0f108220aec4f683d9191a09ac8a0826504c250f2135c3d910c6219c426881b26aa09ac21f49ed8ce62c8a4cdc711191647642ad9393034250fc00d42bb857603c2473c57f0e6d04ae398812b27191546386831e857719d454240f193361544078856b057610444f6849d0b66457429789a9142a26f41bc81b10b82239c424884f10be224c3b58651142619ec36186210c6e4a3c50c49ed81e215ac84d841101e215ac2a8899b1666296c2b5915d13a328644f6832b066e2744500899294b71044078856b0aa2266c59993c3082215444cd80f10ad62ccc19a83271432312c5c6811d22da321c2e082df188e08f452d865696672d144de8b41023a45b4643855f167e08f4376914114b70d94432837f2505266e078856b2136266a4dfd3db15b5266e15d80f10aa2266c4df837b158e304420e841114b62fbc0d88b3294b70cac9d7823d17b247645b94a01871e272e15f83ae937f104415d80f10aa2266c20e8a89168a2c541be929f0cf63b0c769808c93372c9419a8c148fef1c4419145518aa203c42b5841d057626fc4e5915d0fee280452d837903622e0424e84110b82239c424885f0ca219ec36186c71d8627e431b876b13e51fde20888cb073612742db85c114020dcc3fb88b70362239c424885f0ca219ec36186c70c7a3b323fbc3730b8226cc0d8832711ce275c42487f710be1dac51286391335272e4df855101e215ac15d89cb16b645745c0d09b144d2d6e2b5915d0ad610745008a5b06f206c484d841113f22cce94f91f30cf6188476186c494b7426c4d94a01a13627224e5c9bf0aa203c42b582bb14b6280408e916d2136157c62e8aef16c6318c37687030afe0de44e54a5b937e1544078856b0576104452d811d22da321c84d855f047a1bb48a0836510ca0dfc45893b116b23edc5a84a5b8822296c1b98b3303620dcc8f98621064e281496e89cc966726cc94f86871d9e26b252dc9c9133a0dd494f86871d9e270a4e5c36506fe3e6a4dfc55101e226fc2b5915d140126fe52d89bf0aa203c42b582bb22ba15ac4e5837913461ccc36d886913e1272e2088b3313964a7c33d89a5036247cc31086312316263a599c411275e08f48ec89e894b70cd44dfc55101e215ac8ae89b890d347641c78a0c8fef05ac1cd86c30d9619ec34e829f0166194438882c510d207943fb83a906fe4dda473c5c12416175c1ea862108b21b0c36580570cf60a7c328917d04e52276033940e8aa303c415d8551137e03641bd856b166622745ad81b12136296c5cd489d8ad6239c84d889d17f52d6e84d8aee91cf0ccc4c1881d11cd))) (q (ReplayFast.packedGroup 6 0x322626286ee990320b46404c8787423e6a640cc7509a531fe16c8c7d9d663a6a63ac0d505f931be0778c3498db15fc9ea487f908a21fa631c39706c9312615286aa988f004400a8a48988719fc3828736987311ec2174b8986562e2261bc57b271d2bf657e8b1e986b053c0a980a700ed30ce29b895294a30cac5284c319e3239ba524c0ef1491305e59493a51649301e9a4895a97ef0cd419b88d897e30ccc4754b9794ba4ee25cac061170b11ec2c84965970a31b44b24b85981a308c2998c1696db101c30c462b91b625544ad862b1de12d6e083831c9673122c5914b1795160dd458b4b2d8b8619f43294b1b8dfe1bf457b4b19950a0dd45894aef85b2039417e4913922a14d44894ae78a9613a2572c2e506c92a7e29a8950951b046459942e585ca0b9c00d4a5d94ba0e6c5698327125d2976569894a9493053c0a980a70311288e1e9801a943f0f0c2174a1d8cfe4bba493c32b124d28362e1868723c248724ebc4bb0a7a13a24eac6810c521aa24e2c61b0c2e26ae2408406933708f44eb495f85be283247bc67f0ca21b3439c489d88f250e43e0c89d011909c645087491d8a1f0417b827100ae494a465c63b1d0d1dae06a863382d6053a298c1b106f23a6221ec48b00b610f221dc38f07610fb6082852c81af0dcc1bc8abe80c3016425e856901ae01842a091b10b6646eca1583ec80c301642b484bd0abe043c298937900c210ec59688cb026e1364297813706f623dc4c1443b80b21bcc2b480d7097a14c49bc90c916b5035e02c8569097a157c087937900c21bcc20880d71a062464465837b0ad212f444387931036257c3b5890081af035c02c82bb8ad2091e339909a81af01642b484bd0abe043c9bc80610de6104415d82470e6619d406b89c516722a441be8b1881af1bcc2b487330cea4de406b837b06f226ba06bc569097a157c37987330cea043c9bc841101ae10ec6218a2716322bba21dc569097a1bcc3998675287214c49bc843b0c6614bc29a8a1d250a31d2319c753111a18cc1958a231336275221dc569097a157c37987330cea50e40878531082223dc2978535233a13a406a83d51356221c3c9881b026a166c21d49ab986e4a145ca48f78de615a43998675097a104447b832b110e1e4c40d83370ed628dc5008a9e91ef1bcc9e0832b0c4a2e144cd8c3c848f0184596806100b24de464482bb11ee19d461694390ad212f42af853126f231bc4d5852f0a6a467427480390786006c123937f277526ae19a93c1065618943188b6d17ee297416f8a490e2207941b0831e91ef016403093790ad212f42af810f0576322420880d711ee310c5138bfb172e2bba47bc06127fd035e61c8a1f16322b9a030c05900c2035c2b785410b6611c4a15842f097a0f0c8dd472386f206c454640d780c23b3c02c84bd0ad2018415d943917e21bcc39986750822035c4f693790e462ca44dc89170d0e205c94f857f06fa2a2a391d3790e4623dc4648687102e4a7c2bf8379135523de1bd8c0711364ebc94f82cf05a2392c11e868706c646d45c74723980627fc1bd8723253e1a1c57240d780b20aec2b49379097a157c37987330cea043c2088c31131a4fbc396929f11ee1e5458d8f4b0d0e035c4e14c3180b201849bc84bd0ad2157c15d8c330822507437987330cea24fc61883e6986710442b484bd0de61ccc33a893f272a30c60089393229627ac1cb8363059e301e2e08569097a228494f89d30d0e06c447f4bf387063eda5f8c53d28092fb67628be58daa0bda5f1c37913652836506836297bb1c442e486ee970f0e5c7644b83815201ca510c6e90dca28825c0c14109dd2cce128836895a70cd4195891e953b396438f4a2183ce187a4ebc37f06cd0aee02c81378de619cc86b406180b21bcc20884bd0ad24de42af810f0e6619d4339813700c2272459e8a9526a62c62030c13700b212f42b480610de61ccc33a937908220aec4d983790362170445093af13a608f416891d913ad0aee09b805905761bcc2b487330cea241215dc05900c204dc2b485310de61ccc33a867306f610440d887230b8215a425e86f30822228451089d313360aea546c8a113a73b1442682f715ba176209bc05926f204dc4dc813700b215a437987330cea2a142088059097a15a42af810f0de61ccc339837d0e921cb440c879516461dae1be8b32826f018402c876b0de615a439986750a6210449bc813713361db619589cc826f04dc3b689ac826f1a1c09b82ef253d1db61bc81b1275e04dc11e91d90656274a3b5c06100b21bcc2b487330ce619d4298841106561dac4cd8b710e462a5a3b5c6f30e660cac1bd874910ca1dac3398675275e08f48ec876d0e462a723b6c32b17051c8e1bd87490b8204ac02d81b10c421c8a26cc569097a2e0209bc62509b21daa06bc05b1bfd018602c937915a612f42b485310abe4d2409b8a8d119e252c208856926f212f42af8b87086224fc087834518462284443929f275e21343c982971bfe320406a80d709d613bc29783d5278a482c04b81b1200e1db40304a8d80b24de49a48a0526922f8402c84bd0ad24de4298855f16b62b4c9a48137184612f42b4855f021e2a3209bc10f08222a544c68bdd026e2e1e33985c1093a2e1c2db413793922c845ac88a1110e4fc40b7884d0f2604d409b80d504c613bc1ea920a97bb) (q (ReplayFast.packedGroup 6 0xe0c25acf971909099602c811d02f6023420e858b271d04c6311867d04c10166132805905b20b7c25a81310ece2d52098c83f026212d402c82df124d12d602c84b510c62a8c16f892a954712d4132898293370afc933486380b212d416c8918907f2aec02c44b5954604c402c82df059e1bb441f8abb023a15b42b1841122da15ec25a85c103620de44e98863115e266a55dc2d9121920fe02c8aa322da15ec098883f0a6e253a41fc11d0ada1bb42b1841105b20b9c0a78eeb108220fc4308e4b133745044cd8ee8954701643768fc08e471a9c72e413184ca24141328059059e0b642e081310dda24742bb872295431c3c3778a8b8b8e4cba516cbdd0035016602c8952913b0f7c27747c180760f9c3d0c01903911b4629a8ac88b1f209c3d042678cfe099a138c1ad172901662c7827100b109ae14780a31e010166368858f154631f4546811d19163acc1b28b3306d200443e080590a6a14dc5c44059823a322c02c8bf50ada08f41bf811d19161dac1958337251e28b4310862d04d62a8202cd323047a0dfc7e086e90dca01623e0c11d264608f413287c10a6a4ea459f47c186fe15b437c8b450ed647049478621029e0eac11988d28ed7223444588611c96450477484110af615822c7ca190ed61c4c2c786f309762e1a2c7c76b18fa2a3408e84c322da15b459985630b1e004400c87c1085d1dae368876b154631f4546811d1f820d94599836909621b94374837f002208f49918059113a14d429b8ad8913b0cd455c8abb0afe3edc7cc93eb115d01661bc81b10ada047437c912511421d4c7cd86d5109a22b42bd857f0bae1ce42b086250c5a19ec02c889d0c3e31623b5c6d1154631f408e856d06ca0dfc58a8a8b151214d48e3876b1e0d2c5608e8369047a0d941bf856d162a1d4c3a48f99115a21942bd91832542450258ac375162e45bc58a4aa397222a8c138c11d04e22cca5c8c1310de6286455184bb0e262e1e08e8eec95471b440984a19823a318a368c4bd1f8118ce0dc81c100350d9e759813d05f909ae9918a1882630994611826517222e1c098826b0dda0b7c5518265023a15b47e091710ac615ec2c784111d920dfc76d808d115a3aec0bc881515ae05441ec8057087d09ae132811d0ada0d94599837f04d609c608e80190ada45b4261858f0ac6023475d842e84d7326c57180d50c664722098cb871722327413582df059e1bb4132813103620de408e856d224a08f41b38f05125d04c61328b630b8204742b68fc122e2158c2c784111e1a2cf41ec8131191909ae5c38c9d04ca0474645836506fe09ac5b18b9b036209c2135c11d06d208f41b2837f0ada170413583790ea644949d788ad0da2104461b873a84d70474599856d1abe04746458aff06d208f42b68ebb011a10742b1938f0dbe15ec524826b16c9311e202861e970f311c08e8b86a45b19cc22c51e187b2219c9aa51b18cfe18bc13051ab898a47e2782c37f04e315b408e870505a20de41388f9b047a15ec9c4426b8cfe310c782865284cf18b4130c2670ea6226c8f9887710be1aac12d90c8826309ac32b82610261099e13388771096218492682612191461ea0f90c8a0d318b44b6500785164c0263fc0a30d4a0a4472e4b958c622e3a5c9c46908252e46132896e971f1c7c72c924c949319cc72f4a0d87b2300a132ca49141a25e2098c26502612bde29e8728951b00545464ae180da4c22524c6f1023a15b4524870b22da130c776858f20fe0b6416f82e7230e1bc4261811d0e16401a524c56d023a2834378906918fe1ccc5708fc10cf21ba43768ebb06ca0da41bf823d2646023420e938f0af6120c23f942918be4562506ca4923562832570c11d1f821bb459984bd0ada2e52506c11d1f821bb41b4823d06ca0dfc524856d15ee46c44f68753115a3edc5068ae1172206c41688270941b04741b2837f0ea622b47db889b10be0da411e93af141a4324208867f271e15ec76d8b931d9e2e3a5cac2471abd2bde52489ed193a2bdc8d8811d1f821bb41b2837f245a2e548f0522d86fe1bc42b68733023a19e475d808d083a47869c791b58af63e6a8d8d1b106f223d28d8cc9d121946ae64e870b13da1bc408e856d22da130c2c785631dda0b9c8c3c1051e1a1c2ca1c842f0a52004c29e8c6ea30b19fc317873722fb3e549264b939f6e3b6c5c942478af2091a5a7c5bf11052d165a78b4522df47243b591c2a2b34324782873c9a97088439242678b821aac12e82671a9643228a9c84b2415453633f90c895ef1c0c3828af6a24b06c413850e7846249ac11d50d7a2a643262e08652986b041c1914a498de204742b68a4920d21c2c8b684c30b1e158c776842f05b20b9c00983c3186a275c07750699f821bb425e8c46949304743788a490e16130c803ceed170f0b7c5c34eeda45a2cca524c11d1dda1bb459980111d66132c25e856d1d3629227e0c56d023a45c45c2cb850ac5311e2b6811d1d663a6c6234f4b9d2e4a5a783d1c3151509be1ba82a504dd3bb608e913922e210742c84ee58892054276cc1ad11a53b4e93b86ac83a7074c7034c7d823a31f2623cc4716653a9626b9403252d23ce1bc88f29d0f069c74d4e6f9d560f9a6ffd0f7081d357e008801518dd053e0a78151006203ba64fc08b0b21327608e8c7e9937470c5714c998662247a647c87f0b39) (ReplayFast.packedGroup 6 0x6343a6933aa39b1c048e651eb8e5e22aa7f9c29123d537861848ff28a7f1c2c29f4b638cda37824c6c07116c524fe49f898ca51719bc9454de78ace379a58fc56d163d46ce2b491b2a4230304083512780324842229c15b224d1146229873108a14eae182933aa0af0a3c3bb8f4f25711d3e2f6874f25953e063d687611f0140de81b8e9f110a00240009056a7530ad40de823aa7370adc046539780723ad4075453f8a7e1ca29cac1bd05f54e4e05b83b285bb0b7417e538d86e21d4a9c5c1bd1d354e260b7859e915322a494748df92220cdc46f538780ca4f729c2c10325ed4e0e081852926ff471c293537d9abe3c129bcc4050d2251029b8c6e50dce034a052c0a500ed3a0e7418154a6ab05f48b453098ada4c2299cc6eb0dc60c82503c6f9140d4cc630786eea65f05f48915309a2320232980c7110c354ac60bc83b2a5471a3412b51c982aa054406191fea2df00e40774c89a2de006a62cc4c507a52fde3898c8897e32fc48e48bf718b1317691f8c5c9cc3326446c4e0f85ae47e2136c23f04d9379e2c491b89bc31a343324d4f8e1e39826a4d2bd0d91350e6a18e0f1a9e098c6f34d439a86096c1348d489a87350c12f8de0a543357c9415299a0fa1584944c4750b2109be30c826f1d212c7e08d8b1ea507130c94c4b6d84de2db2935c67b06fe3bc2933c08b0589497e0ca8254a4b70f0c00d4bb5976a14dc5d8525585720a22857c36d215d494e15c8257050548ee32682429db713bc5ccc6ed05f91cee39d8edb1731481612d8ab4a34712748d151c997ee242a8e3c47f0811470e27f9038a3830b5c94c518386de3bea192c3250639399e73390ed0d9145be2b684cb023645bc8b8cc390ac545be2b6855f22db046c00d515d94c2470c532514396e62ddc29b8b7e96df1c446af86ee96d32da45b7514187022d9a892c85f0ca541fe1e08ee4953f2a7c4a94fcd97de0e045e14fc186463c1e06686ee9e0b1c4c7304eed849e19a2775c0db00353b9616d82dd0035357e1708d5e9d934af436345138a263aee28386ee9abf0b8c00d4d0188ea129a67cc69d0d91327666484ff1a01326e0a0907e991b30cc4a74b6f975a0e1c5b74b1b9636252a63ec713098e0b8c3774c6f8aee391400d80dd09d5316e038925c97331c045cc4a17942e253a5f8c91d17e2252a62cc33911a530de4a5892f065a23aa5fac32f067223525b4c38307022da25cdccf90436085c1028ce0972b1c345c34b918ae6426a5c4c0c5018e1bba5c3c2e3063d2d8e2bc911496c334247e68d5696ab15b42ae477183221dc25a2c38119092c7e265855e88b312b422c436786ce0bea58dcbd90a66250257ecac70a662b2250cd44d18210b9e1ef801a84df1c3c30b40d780b215cc06b86f304de28640be873315fa0b9c33c843b163601640be832b066e45a446a4b1b80b205f4379857316aa14ec58d83b3076245a486d837f26f615ec39d88af111e470451f42e780b215cc06b8a1902fa1bcc1738732963b0cac49042e7897a0b9a57ec059143205f421d8a1900b215cc06b86f30e662bf458e867902fa2d1402c817d0a8245a4497832911d52c7602c8b1f0a82256a57ec0590ae6035c3798a190e6609bc58e867915fa2d5602c817d0ae62d162dd90db07652bf602c80d704de2bf258ecb1d163f01642b986f30e6605f42dd844b23652c7602c8afd8a82247257dc1050a512b4e56993b6957718b45674a1994321c5c1378c0694bb15cc3994a1992b6297441f8a5d1dc22862548c44b0b752976137805901ae15046034a078e061c0462d492795da06c45af4863923a06c4482483f8dce3b523d2c1b1167911261e0840a866b1704328427784723eb4119426f95de035a133c6310c5a29aa0a7ca071851035e02c80d7029e1bb455d80590ae6035c0a786e10e661bb40be82e70cf1053e0a780d682f705f421d414f823a099413b40d7829e035c16c82df04de035c22480d705be0b640a7817b066a099c41f8a9284cf0cd41338afc82f7035c16c86ed029e1c5c8b8857b14ba4f3458f40d781ae31f40bd476b8df2223445687a50e3d05ee0bd886284df09bc197833515f509be9d58b1c81af31f40a780590ae604741b28b3306d2249c1bf81a3047a4c8c02b80d704de0cd45b086f90ed6435c57e928f0cf62d7431087110c2d09be58f8ac106f239549be40d781ae2d1419a826f15212d4637e8ee681af18b45a28b1d01ae4f025a2c62d27952c8631982fa962f131495983d2962b19fc902928e907f18b49e0839d2795053e41f8449029d2bfe1ec8c0a957705f48b8858b150511263708a49162d053e41f844900b22aec0a78afe85cf04747728562829f01640be857305b20b9c0a74aff85be0b641678aff14bb0b7c52e4aff96422d245b18b6516a22bfc2e0867f09661c0c58a4b3f87b225320a7c11d029d11262248b1785b20b9c37680590ae604748b885630b1610bc0098c6e8893112402c4b15a4765042224c57321361b9c376811d22e2158c22481510b4e3b52586c49b22852b6633c8732957716248b64aa3835a3a62546caf103622d92495c84b27ad249e54680590ae62ccc5868152907f099441f427780b205f42b98b3306d2054400882770765218e02c8573023a357c599483f823a01642b98eb316660bec6af417b8ce601642b9811d22ba05ec2c5808c8ecf))))) (q (q (q (ReplayFast.packedGroup 6 0x349c8338d1caa4317b41db846d07f9547e28e951d8e6a34aa825d04b0a59492e2fd924a80cb01940aa551b85821b2c058823aaa3332344ad55179186231c29b88ceaa2b0bec771922f806e03aa6cdc36f05aa48ba6bdcd6b1af6096c6c04d798a1e1414377451b8a2a146c7774caf995e07ba69ac09902e134c6698826304b634d2698cd3104be366a657d313047524a6494892e8f671ecc6bc8d1b04d2359a3d9cd69195e347404d87b2aa271484377518d9abe4632a88c8f9116e0364476550f8c22485a6c8c579089d10dea878d91086e349aa87c43908663492a86c28f1e8d404604e90112881542e24093af0c220064207550982b213dc07f482188be166c24a474788665104326874710413e961818fa4aa0f10c41f1544188665102a82d23724660a1aa81c3c307d150263469408aa0300241fa4ddbaa02376c10d8cd0aa03083c1088ceca283450448f54ff8dd6197499354fd91c623640b788b4a9f7033c09049b7936e28f2a7cc37506ee2692a7bc0af1ed953d625d8b8ca9e7122c2d04d6984c6097c6b451258cee397a3dfc6e70dd61852136c26d047e44943df54f183ca08e269dc70d0e5132d62d586ca825304a469d4cb3996632bea788caf04b632d2a78c25f04c633529b3c6e726cd46fe8df8724a9df345c2e98d209ef71644678c5670ac5334e66f864d19dd025e04b8f7a996732cc669826919e153b62618564a9d719d484d54e9802e13240909138a9cf2a7494b4ae58036047c572441d883a162c2ae54e584964c4414394e3815201d2a70c61f1d22198aa6fc58b0b6d53761ec9296a9b716640ae8176a9b325f42458962866b104419a4b3d967a2d22a39d4731241535e0f2863ea9ab187c31f4e599cb24e7a59ec3d916793d0e1078f42a9a7187c3224af595ea0cc45214c97866e325aa68c18d03f2076aa67c1ad1511533608e8c8aa9970cdc46d54c9866e238aa63c17d0b69531612591d8a9870bcc9cf4f119e22175282ad055008953060f88230a97f16fc92254bd8c5a2562a5dc53712ed52e66298623189d52de082801503e13bfe0518efea96b1c141c38371248145f68be91b6a96719c42e28664a963092c12681c8a95f15d4a1654ad85660a22a55c06505114ede14f93b6a1f71bcc87d54a98c3e4aec18786eea94f06b492654a59712006aa51c6f306463f0494d8106a94303cc89c426d86de09b2a4fd1991949427e008909ea93b00c403d537da6fa006a9c7c48320493b4e10782151da6176a6fec425271d37d6241847b225137c614b8293051637f26f7cdf51be2118c6f74df588be11b46fa549b81360864353946682eb16640ba40a58e620542014c0290149526613c82c6a92f49442b7853b292b00e42745493870e0b541a946538cfe194aa48c4830d312d8e2e28b62a91f1adc9ad548d8aee13ba75bc6230d021c0475b50f5893a43d2a45c68d225134de1829488824b04b40928d36a9130a640ee54878bce51429c8c46d27213e5e04880429bf7056c050877891ef1d244328f9711ed37a6239840c9b6f36dc10b8211040a37526dbcdb703ee08246fd4db79bd207f46ed4d6383ca08ca6b0c63d0e5534f62d980b50b6934e669c8129024a34f269ccd39025a36da6adcd5b1a3135766ae81271ac5356e6ad81271ac11d3e6908d191a4611b40c683b70e9d521610c8046a9071bcc8de4f8183fe3e02a40c015049d42361b0908ca8ff17fc0f5547d84be0a2c153547b8342093a50fc471143d51e6090946b801e51aaa3bc2d506a951d6195891aa8e70cac4865471862a0eb2a37c7ab25993bfe1488eff1fe51ece68e8d170f66346aa36c6730cde47daa35c01707cd3f160ac8fc501f151a6145825b1e01519e14582aca8cb02c402954638ce22e42a30c19b03d1517e05782cca8bb0324083545b805603baa2cc4790792103aa2bc1c720ee514e16b803705f951463d3902307ed23164a0816f1189513e1e18c388b3b11bc231859ca89b3e0c118544b8cea0a0a341c4252271160e34185830e6d510e0608108a84b162ca12855ca8831174248543f80760732649cc9305f550f616c86eea873171c201861aa7a712cc29993d309a550de31694359dce1b347c9543181ca3b8aa17c6fb0d0e1cda1e8c6e90abe158c1e88c3895fb2bf44824e0f8dea383aa16c66f213524ae33f892b249949ee34091d127e2212c1bf887724f550ae35492770ba942ce18293ab21660cf2a0fc6e705f550769d991b6a8231a049cf927727e5503e18293f0a817079418e54098b8a185aa03c67b1de150161ab868f0cc509ae230816904d5500e1bf81d1063d4ffe42c88b0a7670dfc9d953fb85624c429fbc42d0ab94fc66428f95273d4fbe05184611e014ede2e0884f10ca4edc2eb53d9a7b219429f6c03b24b54d96146936485eb212c41587530bb60bd426b477f81461dfa9f5c6051cd507160e29193049d43ce18490f2a7d3117c27b90cca7cf02c481d502788ca409a0d1c253049e068c33153dd8cbe1a62999c56926654f6e04d8042a2ab17148aa53d785320e329e6c46d031a1d3a9e4c64b0d2d4f161d58238a7874e7c1be8e96a77f15ec45453bd8eaa49e29ddc6eb0dc60c8a3abc7570e3d4ee627f9036a76f43240d3823d05054ed633a82b90d894ece14f83aea2ab19c48aa53b183424b4a9d7c61103d54eb677181ca8e9b) (q (ReplayFast.packedGroup 6 0x75c0b3816306065436688911b1a2542161dd90852a130fdc2f38d2ca67b3474051820b0046010c3ad8f2d1e664cf468c828d031a3e640eb8d2f0606120c23e8d2b1a4a488c813816702c613cc68891e91a254cf668e80a30416008c0218765104e1d8c7a7875b1e5a116c99e85dd2a1234bc241847d1a56349481384f309fe3444a5b945d062a344c68f81612a19542668e820b01460a4495c86a5246e0aa4a80c25b1a354cf622d80a32036349423e8d2f0d4a10fe21f8494a0eb084c51ac023226d1a260868d10809f064c68b804f0a7331cc0088019033e067429c819b034e022c05680b1015e3474140819b1a36096c6948d271a2a166c00c8c73080e102428d86050b7234b41068a348a7335e4203808b009513d6746868887cb064c10f81ea80fb082499e8d1900fa0f94043828b0522346c697902707f634942ee865f286501f640288091d3e1d94a8480fd01fe3454000807d02ce00fc6958cad015a41d49f38e8d1a5a14e469343e5a67a34641f28cad013640b43ad877b01fa03fc004808507e90f961f2845f01463d6c68a907509ea34b21f2cd2707ca37862358de11a550f9629790cd1a4200bc81383f51a4a0ed41f2533d851a0c240c69359267a1eb43d88e9f1012540407e50758b0234bc05685ff044e41d22c0d53d0b023472a9ec22f264116060568f6d1a420edca9e8e6500961604693553d815a3db4690953d005a345caa08d19044e014aaa1c64b23e2346aaa0c1f52a4217b44038f09259954fe9858d1caa7b02b4279953d1a2254fc7b683b71a4154fe0568107001e39940258d270b0208bc68e50858776119481383f7210a34bc2f68d19044e4c82842d0851f6154f627980ad09ee13fc6948d2b211e169c84185450aee465a842c4f3090634ac27f8d11210a041aa9cc09d008514e68478d2f02da347473b94ee89eb14e469083b709ea418e01694ee8a7300bc27a83bb1a4a14e423e8fb08a7300bc297862108be0fbc697816d0bc2347438e853907f613cc27b8d110216014469d82230c32260229cc6a10bc202b4403885d20c6440227ac4f51a5e05b42f091ef0d423474403885d220207cc10282111a32345c9af8193275913d6056845f0a720fd427a88339d1a34aa29cc0ad011a201441984831a5613d42ca871d0a714f3605186a7092917ae8478d208b034f342f58cac8aa7154c681443f88da21cc80d83fb04ba34942c0843f1a5554de10d8044a8df0eec827880f1ef247ba3dec29704861ef434552a3aa72197c6978d2b08de0b3416286ed04ea0bfca9b92a31a2e3464325829b0d3e51baa9cc2cd058a1bb413a82ff2a6e4c64a9c847d08f634bc69583952a771cd468f5539879e31cc76b842eaa6f092c2aa8060a5470b3491b8f3f03364a8c6979319011a0e546fa951d1a3d54d679c8d12aa670c0c1d58d150ab6056405e80f8aa630ee47798d20a4331de47fa87af00161062863c50d0b21410610081f503fe34b468b8cad20324244693501982da34b47cc8ead19593e66051829b03fe4e427afcd21143f110c50f4c7f813e057463f4de188be4f9c6934c7f8d46178c100886d851a3fd43bb8e5d0316064441d82591a361a2c8f1824f0c960d74599485b8d1610c4325842e9027161424a480b88ba41023f9cde11a21195e6398732887f117c32b886d10163de440f83f70efe0ed400583b7086210fc690465785221a9422f868b0c96195c1fb8f7910461dfc2188c390ab2005c689816102be347c68883150209195e63983b5076e30e4690856b243110fe23d82910d4a117c61c85590c96344c9ce816102ae057c68b8d1f1a2a344421f8d190bda07d434590c703b110fe0b68d2d0d4a028c18a808d015a32b410a85eb1ebe518468d425d877634941db8d21001200141da816d1a5a0a4435280a308be1de404487772032209c3f9878d0f7610c412e868b0bba17b468c843f1a561564689939d022e345c1a291f11a36396c91b825903e631fa21fc0a30d4a0a4444f8d15211e32b49148f47070b082c68b425d87760edc1df800b0146117c21f88131032217c3a4865704ba0aac1b5900682db54c40b682171fe505b610b95310bc20a4435280a308be0aa41ba816d070a0fda0b6c6a50522028ca9882a906ea178422f816d07f60e164038f7910ba208c7bf8635092a0e142c28f9882db1a9414880a32a620aa41ba845f02da208c7bf84950b021c0c1c28f9a82db0edc690800b000a1a9414880a32a620aa41ba82590bc2117c3af87ab10b6010c0ec8635195a346401795331a2e096c68d93230c9644443f9880b0ef2207c24a816d0b0214d476f5533843e41daa98c5e105221a94051845f0f921f143e78f791016209c8f783fb22221dfc24a83b5077615fc32584311a4a30e469552b99a3a0a44352845f03e6028c2f58d2d2a6254d47a782a904b20ab495c95331a3d54d6403876323de00140215533a72234641cd81930bc244841ca8d21232650faa98cd1d0bd600f411d45eb8522028c0f993911a321a9422f82211a2e008c021875b0ec61d944058f4f104e0aa4156849504b20dd412d839f1a364c8c325868b1e8e17ac2c28f9aa79b07cc113822d1a324f3468b552f855a54b61d38d14aa573994656552988be11b46938d2f1d1a4a942509112aa4f39dca92c1f71a2d51be34581f728de21b2a91c6a10d46) (ReplayFast.packedGroup 6 0x55441a0833b02ee05c468d82ef0b32066c09c810f01120a3c14e8d1d1a5e088c0f481eb0c1e4b4c2ee85ff25ae3dcc692413982721e447258f9d27c60e3414e92ee97b7160468a815901fe13fc6958089051e0a7468e8d2f015e3a3251ec5811a2a02840ac8e9f0f3a1f7c79c817106760dec92749b7860e06340fb82991e150d6618385811a2a05641ac8d19031a07dc14c81d70fdf1eb474f80ff09e613fc69585a525110d662c08d1506fe26dc6908e6903e6088c1138d1d075a1fbc04f828f060e0e840d3815904b20a04843823d0f921f143e58f590fba1fac3ce8f3906760e340b882ef06b11fbe696830707422dac0f98307074207949028d1b1cb60d1489687ed0fde1f743e58341113218a45ed49b781620c1c2c08d1507420dfc0d38159218245fca9e822720e234741d6828f1a3a082451e81a7136e06c41408f57246e11b42ff8d2ea183160483c83ad16d53ec61838d1080fb13dc03e45eb8e6a34ba2c0d08f0b0234b47d794ee8b033ec469185811a5e17ac68c9321045a08bc68b91ed1a3917ae05690c10096087c1138d171a5a174c2f550c1805a00bc860822729de34b2860c01103d6418c69686050bfe348c2c08d2ea0c700bc83150b7a16e03fa7d8d0c11f6154f62e98d2ca3db02b47d58d2701460232860d0c11a32089c30291eca18311e423980ad20c234bc860953d1a39430614d80ad1cea345c0c681d11a4a349c0fe908f1a4243040eb87a9101a4ca2abbc5e70bc6348cabad0611a5d430618180ad1a320c248608d10aae705941858f7f1f421eac00381de94f71a9453d51e982b2056c835cd111fd70c5468f44438c22348c2ff8d2d011e022c2218cad016202b479d8d271a2a347422f86a70516096c1068e5d055205743e78d2b104e3db44108d288887069c3088d230bfe34b42ee808f0116008c1098043226e1d6c3b18d251f4e3fac7a78d1d0516096c8f882a90c9653bc35383c31a4e110c2174feb816e349c7f5845f08c6348c3088d2e9fd702cc68a80b71a4e023c045877b1e5a008c2ee8c731fd6348c89988732a7213cc00487610f3a47a40418295052e347c69786090c1e559468884ff01f234ac18183970b220e6c8355565862a0434783c0cb1e0d47a645188471a22055c0ad8d131a3e0c548f44feb8166345405b8d27011e022c01186111a5e0a5c45188472a7234440ae95650bba069c3ad8f332ae634643028d2d1fd653baab9c18f052607e40ec556f816e349c22e845f08c2118c6928d231a5634bc1e4851d135540be0578cad004602cc68a80b71a4e023c0ac956f1a3240bc22e845f2ae2349469181eb03e251640f9830309e600fc78980fea05f023c0578cad01663454ab78d1902b2008c0458c73205e348cab981eb03e207cc181803f11461d6c14a877b1a3e03fc187831709e637fa817c0b31a2a02bc6568159016e349c047808b206e13fc7f484f31a561d6c3b28847104e0a5c69790bb0d3e40bc2c855738032022c204557198e6117422f84611a4a348c695851b28b155be0ac82931e4d3f860828d1084830a2c12d8fed1fc20902344c4f309fe1a22a86c16702c65432ab6cc73002a033cab686ef1e0a1c3c0f8556d8176005c00a84f30c1207c418180fd0f0a20248768d2317823a3495e865b204e3492ab4cf2d0ef655a418183152ad703fc68855699c9e390c69185dd07f5559e69486210e521c7447555658a3a34aa801c4612005558e32f8f7aaabf0d842ab839918e60c3c18b90f70dde182c8e3476f86c2155c23f808d011e31cc3b78d1d015e32b4aaf95619e4e3462aafce5b0566518491b8711061e182c377476f8ede42862ac8d248edf557c1b0855708fe02340478c7308ba1de43d7876f1a5242842848d21240e101c1dc8415003231de32582568edf023c22e80890f3a0d842cd876f02ee048c1cd921f18ee0e4400780170b8a2dbaaafd1ad238e479c69280171a52487c091876ea6d713cc14d95612abe178c696909126d6345aab0c7ad1d3e0c2407f555f85360c240ee5525800e07627b1c1f301623d8ca92555d805a5492aadc60523da10229b4d3692ab317742f3869b0d6e34b2aabc303062a3ce46885555868a554e09181209e430e840ad829501123c843f7812321260e3468983450241154e0cd865f26b64b4c2a98250aaa30a547bf5021851a408468e554f88ee16942c8554d842a086c68e930f1a5947ee75591faaa9731cc816803f1a2e00740c9802500363aac69055499d1a34ba7b6c15902ae3444689850d28b9203e05083bb08ba4c2c68e90851eda203c4118f7f02ba05640ab8d2b1a22344c064954910423f44694554988ba1a7c3528d2f1d1a47dca3fc64b08313db622e83bb1ef20fdc2ee80a1210a51fc695815d0b32211c40f889f1eda1a7c352808b0d3634baa3fd08508ba0eec7bc83f70bba409c27987ab02d651fc0ad815902ae347c6888d1323d20c0c18a8d190bda4d640fe81d71e0634bc68b818b1a3642ec016822d038a0d848ab8394a8ff51fcaa3cead1a2d51fe842845d0142211c3e283bb1ef20fdc2ee83a704123bfc1568d2f0d3e42ea842c28b051a0a4468d8d191a5e066c113947e814707d40c6828d08be028c045848308fa34ac69290851a2a05742cc8847103e3db2aa2c3a702ed3db622f848f1eda481a842c45f210a201c7bc8f091efe))) (q (ReplayFast.packedGroup 6 0xd1c69141398ec21f7c3ce875b0fd605941d090ef077a0d0419d82ef027155662ee861110e6348aaa4c223246e17fc2f2550b82ca0274a9e95470eb61d7c796877b01fe03e427980092a6a34bca858d2308be21ccaa885dd246e346aaa3c09d008154f60b2809d000a000401180f91a2e1e147ac9233101217744398d230c2234bca9ac463053a3dfa7e5c09d1f954f6e0ff93daaa67120479d474f813a3464691818d25961ec441385811a2a1d3c41086a50d42347402a8d2ca5b302dc96c536b813201027d2c22f044618622efc09d08da0a5c2ef816902ba347c68a90b7204a3e940f993911a32089410e923b9a5a0d1c68b4fa598e64c5a2efc09d08da0a5c423875b24763e942f68d192466345c01185df00853e9614b846d247602743bb8f090ef220247be905507f6344427985df1a323e94085523b813a1de440485dd1efa41541fd81f31a2213cc083810b041e345c771936ea16f0e6c04e83ab1a2a057478f83bca09f0894164847b0486349480d8801101a42dc8278d1aa16f11ec692901b10121d9404e82751fd33fa468b4fe79a36062c3dbc2972475090e04e85dd216e32b49b58d19044a48cc91b808d03d60b2468b8d1b090611ec0c58259004634bc69282970c9a090c3db875f1fcd4dae2f69548a16f160468a880f1a4a11ec79d4e718b0234544078d2508f61e042ee8e71216e082468b50b7a45207f468c4e718b0234547b69547210a1a7c2ee85811a2a203c692845f013a39c472e8d1b207234bc2f68d19044e48da81cc65f257939c623d808c9cbb096c72e4515875a29620fdc1fb07920f04690953308a210dc4a641fb88fe160468a91c7080e142428e8d291a2207ec68c86110c0a34bc696876f0a2a4dac693451588c614523b7c2910f0114560ac809d0b361a8473841fb88fe101c28e8d110a2a13cc8e385dd0b02345463995331a4e42dc04e81fb1a5a17dc2fe8e9d1a5e0a6c81c95730ede344c68f955d06be2dbc1cc41fba16e54cc693847f0b0234540fd876f051a1e0679d8d1c8edf471c2ee847f080e13cc28e8d1102b21e0468f809d1ff240e468d876f1a2542dea998d270b02345423f84070a3a34440ac84f3238e177404384631a5e4c9469681fb061242da3c0c30b0f0252220fdc1fb0402345c73b8d1caa6711fc9b5c0b101193d8e2c08d151a2205647b1936aa9b74c9469654b7808e1d6c3bd90b0a5a71444688409d813a0284969545f8406416a9f1d06d29dd4bfe6978d2507924c927ebc2751fad1ae635c84ac8343068412b52ef813e026c969cd150b0232b22f5c5eb1a55493e145825b1e6939a61488e68a40b026c1cf828f1fda0e3412c825b1a360d1472d51ed8a9634a2860ce9f0ec2011a83cc0231a2d41d610b8d1ca0e311b4697506f9d4203fa831c56f09dd415627f83fa860f0c1c68f4f738ef654d27abccad0432347c1d1828f0132204c68b80231fda096412d8d1b0336393c72182511a46177432f91371a493c2e13a82c89cd31a8c156491f9e0a101a409c16b1a3e4d7c68e83ad07460c1c48f47458536081c22d847f08e611e46958d271a4a0274409880a89eb178482a83fa81ef064c68b81e31a2237ec27f8d2b0316177401e84f51a5e11b43a28e691a4a03dc6939203016e345468e820b114539a60f3819b033a156499347459a2e344427f8d2b03160044046847508f6349c69280f7009632b207bc3bb0046406c837880101ee1d1227ac19b1a36064c68b8e690c22110c27a8d229cd3066c68d81931a2e13cc00c8bdb1a4613fc27b8d2b1a52120c746902f244e553c05c4dfb8336346c0c98d1709e6006414b8d2f147a3a3469584ff1a4618445edc481081d28f614b8d2f05163474221902e9067021c03f83bb147a17740f78e4303e24c4c0f98d1b002a345c14580231a3a010c3ad8f2d07ea13cc0868d1109fe40bc4194a3d80fe28f468e935f20ea345a51ec3bb010e0fdc404876500fe52124dbc08700fe188405b808d20ce11dc2388d231a5e34942f083bb0bca413465647ef85160a5c68e8d2f0e3302dc7d445e5815e088c02590631a59177e91983bf841e345a1a3c45f004654e43b288270eb63cb404e83471a5e1a842f084952266406c692847b0afe34aa1a3c0232a721d6c3c38f2d08fa120c6928d2b2036409c27f84f90bba17942ef84f31a22041ca5b945d01760c5468993a1068e347a1dec09d29b50d6611182271a3a05b469642118422160468a815906b234643f7818d25964d640ed8d2f051a11dcaac8d1c86b3160468a815906b2088c1138d1d1a5a0e9c9f38d2b09fe03fc3c187850fc220241a0833b0e320bac17783bf0bbe0ef41fa43bf87fa0efc1de43598162160468a81591cd2012c9f38d21002234ac1db81eb09fe17744db421186b2347c2c08d1502b207cc10881f7041234b468c8d1d00aa02bc83c804b1a4237841818011076e07ac2ee87911a4e4f9c69584ff136f4bfc07f4791a61e0c5c639830f0dde015469083b70606378405785811a2a05644078d2507ee201474f80ff2a6613fca2f82c51a5611ec81f43598b0234540ac83591a4e117c05089b71a321e440f98211041234b468e8055015e012c6908011076e07ac2ee85ff07ee34bc404829d1bf51e462c08d1502b2117c05089b71a320c1c1d0837f07de28f44028bdb0f063d643f887e10f36) (q (ReplayFast.packedGroup 6 0x34ac27984f70b2234a42d385a501720af48004785844602c468e8d270d4e25622aac443002a003403e81f10bba0a546918087002e003c3c2880907ee41541dd83b71a56349469085550ab21a0c1f342119a4e02dc0588d1d290a32b203ec76f1a5e003463982e300fa132c128407d85c60c0c3b78d2f052a348c221864b001a021c041807f0176005c007801518e607ac0f987ef1a3a0a2c1478d1b1a3e197432f8315062e1bbc6928d111c8a03441dd8d13123e32b410f8d172aae01f43be8d29101a08441f48415240e349a48fd0c101f11fbe9198223044a345c6568d2d218e26dc693476f852a348c221800d010e01fc00a867b053a0a5c1488d1f1a3634743b78d2507761e443f781eb044608946568d2d0bc241323f7d12903ca19b43389499071e093a3c8cd2303e207a49af85dd03e63e9468b8a3519591dbe1488d1d053a347c33d82951a46003400a876f03e207a49af81f31f4a089468b8cad1a5a26dc1cb8d27057a0d1c046476f88860a5c68d86610522347414e8d1f0cf60a54691800d010e020c03f80bb002a31cc18182e3062a0c5c3778d1101a2344c3b785dd03ca18543f78cad25b21e4469347efa24203e46908e9f266e1d847f4476f83d648cc0f982231a2e32b40118ea6852b110c0068c73052a34943c38d2f053a1dbc68f4787802e00548fe86110cb60b8c3f7476f852a349423c808d001a00541488d1d0ede07a415e83968edf0a54692847908860a5c68d8661002e31cc171891e852b110c006808300fe02ec00a84110f0e0c0c17182951a3e0c543b78d111e0a34bc14b82911a36347412792130ce2345c3319129261e07ac2f281f3195a008c78a4f059a22005c3088bdb098e55b4069429585c6110c006801718e60a7414a8d2f1a36184432e87ef9e0a2f6a3b7c3450f0e0c0c006808301760c5468887ef195a03e43be87890ede120423f8d2f1a560a5c9d08d1b1e530d84689476f801a005c3b78d2f0c2210223f7c787001a0c5417180171e52349c3f784731a360d8406984c7080d3ca60418787001a0c546888303017603e474f87612326005c7948d2f0c2243b2794c443001e005414b8d1b0496551c0e690788f0f1044221800d002e003c00a8c7303e207a48fe85c52252181430981f31a5e19ac33786711a5a0a441278d1d05ca548c833935f04461bbc6938d17195a3914011901107d63482221c00d017600542218d2f053a0a5c1488d1f1a36347479f932306c20d1413a8d131a2e3ca40f481f3044a0acc1118d2d011a32b44db80231a4e0d1ca9c8d230eb611fc3c393a11a553ca600684431a5e0a5c68d8f3f053a347c1b08017001e0b9418a8ea18996034a080cea10201110e00680bb002a110c240848308fa348c6958d251e5207c418190351a2213fc7a28ea19d42409a81ac015001a3ca40f88c730192033418d83151a3e4ec4aae4f3185c6032418a83649e53110c2408d2308fa34941dd84831a56003404380bb002e003c63985dd07ee20043c48f29068a0b949d0825101a2344a794c4430bba11f469284831a561204691800d0176005412b8d1b052a347c1cc903506061e2e8978d1088870034043807f002e003c00a8c73011a1e2c12b8d1b05160a5468e8d1f1e7632b43c785dd0bfe182430884431a5a348c68b935f06062dbc18a904d0436034468880051d4e344a3c7c697058207aa3c5c00d002e003c63982e509961a74128c6092661003600a8d1905360a341498d2f1a3a346c006878b04a240fc34c478b9a320a4c68d82991a3e1e2c1b08017001e0b94006829b1a5e0054639865d0f1e34ac41e84c71e62147c069483d8996558a3c7cd190526346c14d8d2f0cbe349432582991a3e1e2c1b08d13068a0a3468e800d204a34548108d27010e020c05d80170b324e843c787af107a10642c383bb09e626ac691478b9a320a3468e800d0532347c04682931a36005412782b70729003668c90211a4e0a4c68d828d1a3a0a6468f829b1a5e01fc05d801518e6120c695800d07323ca41ca825706060b8c68a839b0cba16647e083191f8a3442006c29b1a5e11f469284811a460eec2418d2b2042349c1498d1b051a347414c8d1f010e02ec00b800f068a0b941b08d1327421e2c3c78f790f5e1064994864b1a424d2c68b818d001a008c65680552a11408614d8d2f08ee4082912c4f30b2a34a428890271a45067e23e865b24490676abe8c730a3634ac0ce819f1af234a40cd8019081234bc68d84791a4a19ac326957f8b2a442460f557d8032102a3a2c5e30536081c0ec87b1104e1d12abdc64d1a3555e600a8fe108c602742ee80192af255ec68c819b0c0a346c69682970d421ddc423883b103e1a2c325864d1a4a11e42178431092155eeabc829b08c602740c58f7f0f560c240ef557982ce05646958d1508fe4092aacc46308da349caa9d0671a4543be0ac80bb000202f4aa98fcea18f008c0f9809d044a34b48778043011a1d6c3b080b305820af4796877b0f3a431c68890010012556434d50c79a2a0274aa48d1f02b60e841de903102ee34ac6948593218d557614a8d1aaa930c541cb50019a2a056480080f91a3e0c0c1cb40bf82ca1d7c04e95511a361d6c7968009000202fc4238299051e346468e9549195a556491b92331c8607cc1128d171a5a43bc181808d027202cc68a50ef8902) (ReplayFast.packedGroup 6 0x346c22d808b0192344c006847f08f212046958d251a5e058c3bc87af069a54c4290c20319590fce20b80551a36116c0648d13001a1484691847f08f212046958d251a5e058c32687790f5e0fca290c5211a4e01f468c841700aa346c0c8845b0192344c00680bb0e9634bc241847d1a5634940b180891efe3fd43c68f790bd217bc9d0902706920d447fb474b8322116c0648d13001a4b2c2f687b11ff220240b188731a560eec2aac47b1a49148620b80551a36116c045807d1a320324689800d08e63ea423a8d231a5e34ac2f6874a882f0324066809d1a4e11d4238856482c3410468e82032a4e32b202ac45b00fa34640648d13001a01540b181571a563454241847f0b0234bc6918cad0bda517a02ac45b0116042c68f807d1a320324689800d01121ddc7bf87790f1a3c2441d8f790f5e0584697841708f211ec2388d231a56349c2f6887300160edc9658d2103e6410468e85210c9644443458d2d0d3e015416690b71959148605d801504ae110e1a28116882f0324689800d08b601f468c80890f1a1de43d781611a5e3dfc7bc80bb002a349420b8257068a4e84695847f08ea348c69385ed2035105e692845b001a1de43d7864b07e7116c00b800f0832105c1dc843107ce34820b0c45b01760054240848308fa348c6958d2527420eec2aa410b8192344c065800d017600541bf816102161ee43e5878d07e6116c240848308fa1de46918d2b1a4a1ebc9d083bb069e110c20c43f38f961e3408587b90192344c0b0837f00fa346406680cb001a005463985210bba181c9258d231a5a247c51a8d1b07e61dc4325865f1a5634942359218946b058405d900e923f08041038d1d1e7632b23b8c3f30cba197c377870f1ef5148604687cb0f1a042c3dc80c91a2605841bf807d1a32033406580bb002e00540cf85211a4a1dc41f9900f1a35148600b810b0a42247c69187b90192344c006816101960334046819f0ef21ebc1dd947f0d39148608587b90192344c006816100fa346400b80cb019a02340cf87790f5e1f2c3c6837f017600546398d2b146a34949d0834f1a360fcc32e864b0dde10641dd8d230a422f6a51acd130ee22506217856b0abd1dc6325865f0ee2346a0cfcc73128234ac23584671a4634945ed819f2a252506639891f1a46117c693894108ca34924a0c69b0942128c95286ef0a3e164248fc51d17b51f2e08587b90192344c0b080cd0196003400b8c730112250469587cb08be11746918d250a3a181ca2c47cb802e032c066810b0192344c0b0800d00fa34643dc808908b602344a08d2b0f961eb41bf80151a4e480c83280b11a2a347465683a303fe0ab434f891f1a461194692869b0bba3dd468d865f07e5247e639891e928331cc2358d23123f181c87647b9811e02743c8c08d08ee349a085cd2f0216023c04e87910119110e32583f31a35042e69780c91a26058403e8d19001a042c22187771efe3c247bc87b909e6547c69185ed07fa002c82147b9aa3a01f468c80c91a2600340b084430eee3c2400b90e91a4617b4182905d26b241041018d171a3a39dc656444381960324237846d08d234ac6918d251d5e5162085c4430e1e1c4408544438bba34bc0648d1302c20dfc03e8d19019a032c006800f002a31cc37785c507e6346c0c8834f08863f2412c85eb1ff207cc0e481ad1a2d17ae06580c9002e11bc231846d1a56349c6918eaf1cc5110e05d87b90f1a045a1f9c36504ad01f60648d13019a032c0068c7300fa0c0c18d83150dde347c0b084431a460fcc0f282510b8a34bc7988f3f08da346c1a785eb0eee1fc4849839b073e0e8468e93171a2917ae79f8d1b001e023c04e808d0096349c2388cad1a4a55343268a5487e701f418a8d1f07e6023c04e808d1a4e11dc23a85ea87e700540f581f30886348c0648d1300fa0c5468f816101960334639831b0dde0c0c006891f1a5e0fcc693845f0eee1fc44a0839f1a3a48cc1118d1720a232b24a0c161001a0054849838d1a360d1432e825687e70324689807d06060c5468f84431a4600540f5891f1a5e07cc0b08103001a3eac23b8d15011a0e8405b80b128e232b44a2894107e63bf248fc1f302c2003400a846d0eee1fc47a7876f1a4e1e440469203016e345468e8f35074244b412c9093068a093c68d47919a4e11d4a8e476f88da07cc1ac8cad257208947be85e11a59110e03e83151a3e032c0668c7306361bbc08180170c162f6c2078d2f08fe547203ec0cd0196005463981f100fa348c04dc60b0c261bba03ecc73019a032c00a81f104a234bc2ee81e90192344c00683ef00fa0a54656809b0886058c695847b08ea349469387912571026e23680bb002a027404d8d271a3a11c423a82251a4a34ac69683bb07ee51bc4008d1b0f1220349d0855588320d1463b444398e6094414a8cad1a5e11b40f985dd1ef90a56697846d07de07cc2c08fa5044e345468e8d2d02ae0e9c04f87771e9e39a203ecc73019a032c00a81f104a234bc0f4808d00fa32b41ac80b11a4d01f6046808f18e60334065801503e20944697846d03d207cc2ee80c91a2600347be808d02ae345490190252571003600a8c73001a1dbc697807d03e20a5468880cb019a094214ac4430ede34bc00a800d00fa07c4349808d0bfe34b434681e9052a348c04180bb0aaa1e143f7d00b01f6)))) (q (q (ReplayFast.packedGroup 6 0xaaa069c1151a3e105c68e92ef00aa34440af800d01763cac3c4819f082e347497780d2822b105c68e80891a320154688830b0229105e0ef8d2f0112346402a8d1102be00343dc82e51e763c9c65642e583be34bc02a8d1102be0104691800d08b611f424187791a4a34ac40483bb1fbd0a5602a8d1101123464184829485570e641729326852b34740448d190082348c02a8d11052a116c22f8de1011a480c656887d1a290a5668e92ef03be34bc0448d1900aa34440af810f0082348c00680bb0eee3e8478484f309fe13dc6958d2909063a3485d92bd2a9e19b4913883d1a4e02e468d86cb1ce24aaa08ad2ef03be34bc0448d1900aa34440af80411a46003400a82951e56105c08a880d1a360d1412b864b0cbe34941dd8418852b010469180551a22116c22f808d1a4e02c49018cad25f634520efc0411a46022468c85ed00aa34440ef83090215077e02a8d110112346418481de8423406c69241df8082348c23680d28217010469180551a2202ec047809d011a349c23a84711a5644bc6924089821e022402a8015021607c2044c10f00aa005404481e902170b8c75040d380aa34440af81608113022468e810f03be0154688815f0082348c006810b1a5e034c14a846d044232b44238d170eb640b2085c10b1a4e043c0ef80551a22057c0208d23017617fc23b8d2d011a0844058875b0ef61fba085c1e503e6022468e810f0216077c02a8d1102be0104691800d08be1dbc3bb8d2f1e9e17fc69686a7055a0e6c1cb4089821e077c02a8d1102be0104691800d002a0aac693808903d24d7c3b782231a2e34bc8638cac81130154688815f001a043c08581df0082348c1558d2708be022474f95568557043c0ef80411a460154688800d016e41940468d2b08b6470a0efc5dd0082348c02a8d1101760054047809d25de1ee40468d271a3a034c23a8471044a07a46958d25060644ba085c055021e4dc400a81df1a5a042c97782aa8217077c6968055021e4dc400a810b0557347411281e905c60c82085c0551a22347c0ef8d2d0bfe34bc08580411a4611b40af800d01763e8427984f71a5213fc6958015082e346c08a8345049e3cfc12c86711bea0104691846d00aa34440af800d07020aac35285910b4a349a08ac0411a460154688815f017600347d084f71a5213fc69587770fe23cac3c48453071a045468a839b0246420220bc0411a460154688815f017600347d084f71a5213fc69587770fe23cac3c490d5069e424c09184530736420468a41df9a3e043c0208d2300aa344431080d30f72077c22d845f011a349c9018211016e02c468a875b1a3a1dec79c83031ead077e02a8041021e188406987b91a22057c00680bb01123a7c08580f881a74dc43df86150dd2034a020c04103be042c68f41df98e6077c20b8d1900820c0c00b800f07320b94265809a8bd702342a7c4731a4d147e02a83091a21110e1d38efe882f0154688830900810fce1018d1886a31a7c35290bb1a5d0d36012901121410d261b08d1a83bf010418180551a2200540f883091a310106020847f1a560154688845b02ce11cc693809d02c302ec0068f508083003c0208d272a5605841a68d1c82c301048338d268083005c20485dd080e003404e83511a5607ec656834d069234743c18e9f02c23c243b08d190082000c0ef434d802e101c00683490f063a7c784876106320d3468c4351813a005c20384f300aa344400680bb02ce11847d04319a5de3f8ca428d2127d634b20b0c01518e60c6404690672ab20584693434d83fe411c9ed434980aa344405d84f301f90c6602a8d11001a02ec046808f016634540ac8f5082c311746978d250c221e1c3c7410b80aa3ec2065c09b081103260f8840f060613cc95b407d8eea349a02ac0c91a26005c02a81611a4601f40b190a91a5501f602a808d0632345490180cb1a5e409468e86a508c60d24047810b1a3e01f468c834d10d90c660658d2f0bd60c621a6c1611a46015400b905886330324689815700aa0584691801720b201f468c80c91a26003402a808d011e02243c683490216347c05d8f53033f0c0c221839882c3032c697834900aa0234047807d1a320324689800d0bda11b40b08d1502ae51420b0c08f019b16049c88cac81970d2402a808d0216347c03e8d1901920334065801718e60fcc20b8d2506a205840cf86ef0cba53fc68d830302063c0c3d4880d0699058602a83510d361a7c06480cb0216347c1f98349011a023c689800d01760c640b08399072e0d141cd8ec31a3a0ab43e38789274234ac28f883c86a331cc06480cb019a042c68f83f3082e34942ee860706a2348a20bc65b0cbe058437743f380aa033406580c9002e31cc34e86990bba181c69183511a4a2504973854f0e650d461a48055011a023c03e8d190192344c006846528a2055c68a858120b632b21a6c64b0b8a10645ed83bb1a450d2602a807d1a320334065801718e6247c69683491d3a348a1a4c05500fa34641a48d2f2082347479d85208693032c066805518e601f468c891f1a5a492c34d86b703fa34720b0c319264d015603e8d190192344c00680bb0116116c20b80551a360fcc1a68d2302c234bc7d4848308fa349c6958d2502c60eec0448f7f0f1a3de49d08873204e0d241a885e90bde3fda1a6c3f303e601f468c841700aa) (q (ReplayFast.packedGroup 6 0x10c421790392a851796011808f26d6010c68a820b0166347227bc00d09e613dc02a451f801a13cc27b8d11062a043227ac1ff25de3c5a20bc3030209104e1e092ef279a125469686a5264a34ba172c765104e1d6c3fc845d1cd63484903802520220ee43bf84150d3e4f2469742959ec634620efcd1b243e344a0cfc00d0209058638c8d2d08ee1ad47d48487240602c4656819f1a32347410a8d15074e00340ef8d1b02c23c0c87983031fc1077e7d480b108ee1ad4656819f1a32347410a869b0bba17f4691936508ca349432f91f6833f17fc34d416183fa0a3497787ab1e661f243ad82a704b6345c848810b808e32b207ec7f3195903d6254857109590206181807f1a32080c0ee407f862a54ea001d2ef1a3a0274693808100fe023c7d49067019a34bc69188070bc23c24068821b09ea0074001802303b2345c68c8193043a4eb49af40d1801a4052067d2ef1a3a027469380cf20ca34aa067cd1125de347404e8d2720ce348c066880510123a7c3b2900b000254da066c08f013a349c9778d1d1f5234bc833808d1a4611c48f783bb1a4901160668d2303d617741db8025019e34bcaac912107ee027404c88091a4e34543b283ab008a3fc410d8d2c819f17742ff8d2d019e1c6469340cf813a117c82640cd83d20c54688830f03d61c4418185dd001a31cc9d7907321ee026c6978d2d0bca5564a918cad20ce006c10d8d27003a0274aa38ea70ec61d94689885d104e44042488d2908620334690855b086d033626d83e281770eac76640898ce20a2202ac1071a2101068328d15195a3474040808500aa34640208d1f074602ec18180890b263f140bb80010f361d7c9b54089860634541d18cad010a116c6398591011213cc38984c3017a344c07f877d0f061e243f88f4f022e424c1a28d1b28f6096410a90868177347c1d18cad0102021c7ab88131a5a345c2ff8fed1c865402044c45b18e602ec2c840419a2a32b402a8d1908b631cc0448591008202ee2ac8d2508ca348c30885090a3607c40f5869b1a52467440e95188083116c2c884f30102003405e8d1300820d1444283991d3e0c3c18b8761042a552a044c0f50b4a451469490bb0c22183c69184f712a2130c2944055810202140438f268083021422d859109e63f54442400d8082348c0448d13001a11ac23290a11a55003602a8d11001a02ec0858d2b01fa03346978483011a033c693920320ca34549818d1c819f042c695819f01fa0154688800d0176033c68a81591ea9033e067810b1a56067c2c08cad0ffe0104691810b1a5603f40448d13204e4282067c0cd1a5e033c68c810b1a5607cc0688d150b024e3c65681ff1a3903460858d2b033e03f40208d2300aa3444007903701a103360858d2b033e03f40208d2300aa344400781611a3a419469380cd03e6077c68a90371f8632b20efc0cd03e6042c69581611a3a03f402a8d11019e34640cf800d0082348c2f695731a3e160481283ab016632b423d9267059a3dac0fc8d250d3e201c68b883b04ea55ec34540cd821634ac0208d23019e34642f6819f01fa0154688800d01a605640668d1482c3010469180cf1a3217b40858d2b033e03f402a8d11001a410406981591a2a16048988cad1f32349a07ec10b1a56067c0208d2300aa344427b8d2909e6033c68c810b1a56003407e81591a2a16041558cad1a5e080c9c840fd80aa34440678d19061201540b08d1081a3014465640cf821634ac0448d1301a2033c02a8d11001a02ec00a8c73033e0a5407e8d2f04a2120c0f8808d06063e840ac81651a2a347cab68591023e05fc1ca40fd852a077c0858d2b033e010469180551a2202ec00a82e5195a40dc68a84130bba0fec40288091d3e1d9420b81e9060603f220bc1f3008d104e1728cad0082348c00a81eb03e64ae491982252476409214ac1df021634ac0cf80891a26034406780551a22003405d801518e60a5465685811a2a05641728d2f04a207c41818f5085cb022468980d10082348c00b800f002a31cc1ac81e903d62dbc2fc8d2d0bca05b468e42958082348c02a8d1109ee34a40ef810b1a56067c0448d13001a02ec00a829502b23454172808b0236420a172c4f30082348c02a8d1109ee489c69442ab8906489a14acf510ef21dcc1818809000a07c42ee887283bf042c695819f0112344c0208d2300aa344400680bb002e0054693913108ea34540468159016232b42ac8d2507763cac3b9880d004a008c2098d211a2e10c49ce419f811e027404684751a4d042e0448d1301a2033c0208d2300aa344400a8c7309fe077c68c810b060607c40f4825103e634bc0cf92ef1a3a4d7c11282231a2e34b4656802309e9042e0ef8d1900aa34440b380411a4613fc00680bb1f420104691801525de1ee40858d1d1a5e17842ee8d2d044a07aa0efc51f0082348c0ef8d2f0bda0154688816709fe003405d810b1f41077e3dc819f80aa34440b380411a4613fc00680bb1ea904562f6904101a71e9c81183fc8113010469180551a2200340af80891a32105c68e829525de17740698d2b09fe11ac3bc880907fa002c1db8ff51a4207cc0ff92c71959034e08a8d1f082e347497782e5011a0a540ef8d2f0112346402a810f26e201046918d11002e003c069846508be37846928d27240632b4a948d150c3621f435a830327ba) (ReplayFast.packedGroup 6 0x54ba0fac28d08be179c9e688231ef21eac85e41cf851a4bbc0f980511a5a160468a8159039e348c22f9486839f160468a8159051a014469686a725de400c029c1fb1a5501462c08d1504ba34440ac81cf1a4e027402881f3045e089c1168d1d1a32345c84283a706124d643d687ab1e121e743e4864f055a12243bb405180a634bc0fa8d23264a004c02841f58b02345412e8d11039e349c04e88111a3a421422f81591efe3de446d85151d5a34640fa8d1680a7204468e82951a46073c69380531a3241042824295839e349c23188111a3a421404e85811a2a0974688815903f634ac2cc8f1f0c9d073ea9f862102c234bc12e8d110b0234549f38d2b08de424468b815925de42143148295044e346418481cf26b10a5631081611a5e0974058804b0026398caad82948c534214977862102c234bc12e8d110b0234549f38d2b08de05646918e6509fe004401787a71a4254841db8d1907fa089c2ee8f5b060607b212ec6210a3613cc12e8d272122058468b8d2f0c5234a4288930b28ca41b46918d1d044e3484aa08d188c53097469380b11f12160468a851b04ba349c9f38d2b0b2e18840b08d2f08de18a42798d231cca00bc69090cd100a1e7432792d91a39193e97795448c53160468a815d27ce34aa12ec51b0b02345412e815d02ae34ac689851d1a46203c850425d84ba54fa2cdc47d1e75146e006810684bb15f484285811a2a097469183a70a1f345404e800d020e147469584611e3909762c08d15101e34942878d21078600bc22f857d210a02740068c730a3609744238d2f103e123c2188107020a4a94950457d8b02345400685990b36196a28dc5811a2a0e9c006845f0a363de480b451b813a1e6c0bb450f88be421404e800d076e041c27987a707e90d6622f901e80a70d642c08d15101e349422f930b00a6014428a8d1d0116004400988071ef20a4435281eb1076208c3bf85dd10b5141669185811a2a143c68c90190bda345c96687ab0f921412287c3590a1e1f247bc851588be4b1c0288d2100220edc7ee81ea8a1f160428744fd8b02345422f847d09063494695880f0b324f3469640a39a46346427e8d17031a028c6978f99259632b43d585810f92143e68a8505874e3fca27ec28d013a116c045800d203234bc23e84831a4a34ac1dd84fd28a21ddc4238f7f0bce3c243ad8f791a5a0fd43448303209239d465644fd801a05740b38d151a2216040688cad204e201c4048f090eca105c82440a3853e028c99e8cac869734bc23e8d25090634ac1dd818b013a116c00681d10326066c68b8d1b0516096c2078e5d0eee3dfc80386a70f763de48f883f507ee193c34484fd09f213fc8628d1106963faa207c34d2a190d4668e86a725de120423c8d2f1a4a0d440c9819b1a2e346c106920086a311e4692847f1a561204697845b25de00340f881eb03e60d3418c8cad0b02110c68a434d82ce05a483543198522116c53d8f47240e00741e0801a85cb03246958461013a31cc9198d1700460d0424084791a5e34941728d2d04261a8402190110eb61d94690877b104e0f0424a85951a52102c27985110a0a143c6888eef02ce07c418180fe85cb08940ce9072819311fc1a091e71a5211fc6398d1d05ca103c28e851b1a220c643ad877b03d607cc0648d13011a00f41a88d2d069a4fac69042e5803240141e08d21004a0f24692847f013a0b9402143418272023218dd1e901320c0c006831b1a3a0e847909559068234bc693834f2062117c22e84611a52348c6928d2b0c221424a2c434f8436083c6968d170bfe48ca1a0c0b71e790c6e11e829f02e207cc28a41719a3634742be8d1f063634742be8d1f074647a40b5830325de00341d6851503ca24c44a2834f1a26048409181710f361e7c3ee8f4f0c520d022bec28b23d20c0c977800d062a0c5c1878d111ece0e9caa5845b06061d6c3b0877b0f3a03fc0bb84f30b2615f42c88d2a8cbb079468e83a7042a47a418192ef001a19743458d1f062a0c5c1878d112a9625143ad838f0ef643bc07c468b83ca347432e83a702d60dfc1d689448cbb078410a92ef0cba347c147831b049e09643e68f34863747a418192ef001a0d1416f912d0fda1fc43af8f652a960c6c688465d874e08548f4830325de003418a8317061e34447b28f4f0fc20d043148d1b2a961d6c3b0877b0f3a3ce469a93051a2518a62ee83a725de519c92786291a2e48a469645159a3a0e9c10a816b06fe145209cd2331a2e003409c8e431a3640bc7f04139a466345c01180b31a2a02dc693808f23d204e41078d2d007e08943af81eb246e55c468d9551205e41aa09cc0b71a4e02cc68a83032466345c047800d0426011c3b0879d0fbe04e468883151a3e0e8445383bd0cb734a427bcfd11a5504e604780b71a4e48cc68b8213008e1d6c3bd80b31a2a0c0c011902f1e72346c6898139246e066c68f82b323c500f668e821909ee1d843ef8621007a14bc38e8caf0606229c1cf8d1f062e1ca44ad44f7811e179468b9233290a3472004cd2d2452345c2f2875b1e5a13dc69692291a2e17943b288270ec21e743ad877b1f4e1d7c0b08d2708be023c81383f51a4a0ed4004865b263e02cca478d151a36166c44291e92aa205dc6888d1f0736552232dcd170116347432d869726b6550a32dcd1d1a2e023c045869f0922))) (q (ReplayFast.packedGroup 6 0x29a2023c2250d6e4374a8286710d29000e0178cad0006177402780471a320d049198d1700a2348c2f08d2f0e32014a028c02f195a0b942a74047aaee000a021d4d100463922001c02f195a086c0218d2f0006011c68c40038006010c6978621005e32b4006808d08b6014469187bf019a349c23a89b71a56058c9af8d1700aa04140674163805e32b41a68f7d00fe033a066c02f195a0034639809d00aa345c9af81930e2247ec6908359004a01f640487652a71014622d800d20ce11fc20084051a4e34ac028801d0036079cabc4051805e32b48338d270d420274a9c87630eca21744138635092a1c5c2c9859523d9000e0178cad00a234641a092331a2e000c02a8d2320ce0b946934003805e32b400180ce80ab00bc6568023226e34942388053868e349a028c0431a5e011e046829b005e32b422d804720b6348c833847f08f2349c6958d250d42202c3a2816302d206446898d1f1a360d84909818d1a2d011e0178cad001a033c06688071e123e3c0824043805e32b438c8d27011a0274240847d1a46349480d88090eca010c02791370046345c91980471a31013e0178cad040e084c68c92331a2d010e38c8d27005e32b423e8d250902348c80d88090eca120c695809d008e3464307804f069e010a027c02f195a00346398001004a008c6908d1726be064c8fd830306261e2a023c02f195a081c023404b87563452017c04b0bba00bc02780551a39013e03e802f009617740e78d23009e34bc22f808d08fa13f469288230776200a017c0511a5a02bc68e82170096013c69781db1a32183c30480511a5a02bc68e80b11a4e1a9c0e78d2308be17742c08d1518e600bc688857d279a208c4128f791e9e0fec44c84f32aca347a017c1db1a32014469680af1a3a02c469381cf1a46117c047804b0bba160468a800d02b2014c9e68823103e3de41fb835907f60eec69088471a4a00bc6fd925a80a7012c0278d2f03b6346430480b11a4e02bc68e808f0116073c691805300a234b42c08d1518e6164c2cc8d2b03ea0a2c1478d1b1a3e518418792830b2107d60ac845f108e1a9c7fd41db839e348c0288d2d0162349c22f80af1a3a023c045804b0bba160468a891f051a07ec0fa404b839e348c0288d2d0b0234540258d190bce076c045808f015e02c448f8d1d1a4e07d4146845f03f715f4979945083b7073c69180511a5a012c68c85e7009e34bc2c08d1503b607ec68e87190b36349c0468d2508be120c1dd8d2b07ee39cc44f41fb9a32073c0278d2f00a234b4100808d08ee028c69341db839e348c0288d2d009634642f3804f1a5e015468e86a70f2101560e78d23009e34bc02985811a2a1c642cd8d27011a349404e845f09060eec69583f70b323de44118055091d012e02985811a2a07bc91b81eb07ca47a468d80111a2e012c0e78d2300a234b404780af01623474693828b04b6083422f8722839f014c0e781db0446345c0fd8d190a7207aa0fdc0511a5a013c69795331a3a073c0588d270d4e07ea111c1db00a234b40278d2f2a6634740e780b11a4e1a9c1f28d1903f70a3410081fb104a3d3c12e41fb83b60144696804f1a5e54cc68e81cf0162349c35392ef090207ec20441db80a234b40278d2f2a6634740e780b11a4e1a9c977800d0bba184468c828d0402076c3e487cf0f56209c0ec818b031a345c016801b03f70f041e48d21288234920edc04f1a5e54cc68e80511a5a184468c8201051a073c0588d270d4e09720e7c04f2ae905de12d82a8809f013c03ec1cf1a4d013e0278d2300a234b40b68d1d015e014c0bb404f80a60144696804f011601f468e81779cee3bcca77407d809e11e469285811a2a11fc695815d08e6349c2cc80511a5a1a8404e845b0116014c148849300ab3bcc903404f80a234b40278f3b20e9013e3c0805300aa3464027807d02ee34aa0e7c05328c905de02985811a2a4f9c0f48d2723d2118c221407d8b023454237815d011a02c42218d2680ab07ec695953b08de014469685811a2a31fc3c0405380a6347403e809d1a4e419c0298d1d1e76348c0f980531a3a08a468b82231a320144696807d013a349c38c8d2f0bc64b343d88809001a11c423a8d251a563dc444b84f300a901f60298d1d0452345c1118d19031a02bc0f980511a5a160468a800d1e76116c03e808320420a6c6938d2f2a66166c24195771a46349469583bb0b320fdc402880710723c240ed83030d12161a03ec0511a5a014c68e8f3b08b6088c68c81f30b02345403e8d2f2a66120c6918d2b0bce0574a28407d80a234b40298d1d1e76116c1118d190452345c0f985811a2a178c96687ab1efe057469584751eda11fc693874f1a51014e0298d2700a234b49f1807d00a707cc2c08d15039e34641d382951a22056402984891a45014e0288d2d0d4e4bbc2c08d1500a605dc3cd879f1eb23d3ca338899055e39a468d8d1f04b234bc0cd8e4f23c6555c68940538b0234542cc80528913073c68c85811a2a0a546888159074e4bbc0288d2d02da34bc24485991a563a343c291691279122622f81770b1e4f3214ac5811a2a073c68c83a700a234b435381f3001a15f408291e9062a347c14788990a1e1f3c691882708be4f320e7c0511a5a1a9c0f985811a2a003414681cf1a2215f40fa8d2304ba1f3c413889f21f234aa12ed2ef0b02) (q (ReplayFast.packedGroup 6 0x117c977875b0eca3cb4413843e808f010c6919229008e345a025c28b02ed011e001829f005e32b499e808c8087000c977802f195a003430292c50192345c6958023041611848308d2f033a0a4435281f1019a0c0c1a68d291ece0152001c02f195a34740018d2d0086012c69380471a321814172404f82ce3442023c02f195a080c0278d1700a2346c68e80471eea3ccc3ad804b1a4e00bc7e58cac80a301440258d271a3a010c0018d2d005e32b40468f0b266e11e434f8d211a4a0094808404f8096349c68e8043008e013a028c04b1a4e34740218047000634b40f9822b044a345c68c804f809e1d6c79992cd2ae9013e0178cad013a3fba025cd1d20ce010e0468d23008e000c696802f195a31cc22d8043009e1cc4025805100a63fc41668d2f1a4e1a7c03f8d19261e541430180811a4a11ec69585df1a364a8ca54953a8103027480d8f7910461254a2084910b26348421883e309c215dc69481871042345203fc25908b600bc656829b031a07e468b82751a36177c0c8807e80a3011c001802f195a0e6c0288d19036a34540408d27039e34bc24181631a56033c40241cf805e32b414d8203031902060178cad036a345404c845b001a05848328471204234bc6958d2502ba3dfc7bc87ab1ee2225c34480811a2106d60178cad0756347c10182991a6e1ec440481631a5e063469390652a3906360178cad013a4e420b1c16108fa0844693405180961cc40018047008654140018d2d0bfe34bc02582b904b2011c021845b005e32b40288d27013a413c69585df02c6346c68f9461062a0eac68893b91a29014622d906508e234ac0288d2482c7000c696802f195a413ca8e404b8006011c021845b1a5a00bc65690dd059234bc3608d27013a058c3a19135259634640688d17004644cca9c875b1e5a406c692847b009634aa0b1c02f195a03d468c80d1077d03d6017852081a3515c9af404f8006011c69180431a5a00bc656804f01a20b2435e917b041e071c68b40d1805e32b432b827d077d01fe3de8d2b0c9a1552027c003008e348c0218d2d005e32b4639804f1a4e01fc86e847d1a4a406c40487652a72008c86c8d1680ff116c691802f195a011c0278d27013a1d0c89a8003008631cc69792cb1a3201fc692847b1a56177c68d92bf0e65033e3ce83bc80ff116c6918047005e32b40278d27013a44d43a18d2f259634640018d2d18e61044242904f0d7a1cca027c003008e010c22d8d2d02c21b0483284711a5e0b246958d2504b21b040288d19009e345c7eb8d1b0c9a21c2028c3bb00960ff440088051f163a7c0288303069a01fcab5405183d251847f3404b89fe012a027c259259a06343d48f8b0c921edc84d82791a35010e696802f195a07cc11582251a2e346401180431a5e4b343d88f3310121d6ca9c8d2720ca11c46958d25112e3dc4025c0d11a21010e0178cad004600340b084831a4e34ac04e91330d120c0c0214047800634b40178cad001a011c68c805103e608ac68b8023009e033c69185ed0bde17a40258d2f02c21adc8878d2704b2117c12195391a561d6c3ae8f2d1e661fe43d181b505d603d423e8d250776409c27c86890db20c0c4328f0302c503d62f68d2f0bba31cc89e8696819f000c69685dd019e349c36084731bd212b4932863e819f013c0178cad000634b4028822b1a2e008c0f980471a321774046845b08fe11e42408d2b1a4a34bc14d80cf1a420f04205809d005e32b4a9c8f470eb6059c7968d110a32489428884eb2a0e4b22067c487086e40441dc95390cfa1d6c3fc8414809f000c69680510456345c0f980471a32033c0278d270096348c046809d005e32b422d847f090234ac697829b216e347c91087ab2755012e00180471a3201440278d27057e0e6c0178cad1a5a08ac68b802303e6090ca9c8d2b0eb61d84799879d27560ef40258d1e819f1cc40178cad000634b4028822b1a2e008c0f980471a32023422d804f1a4e03d41658259050e08f40678d230bda17bc2f482431a5e54e4695847d0eb61d746928f2d0ff21e8c1dd9027036a13e417586d910ca058e8648418819f349c04e845b005e32b423f8479090234ac697829b039e34a406781631e4e34420e7c0230b2a54e4964875d086e52fc3d182ef0369058e00692d081eb027422d802f195a08ac68b802303e6003434f86b71a5e0a6c2f68d2308fe34ac0668d29019e3c9c02ad2d11a2101460238d190bba000c696805100a634bc2f68d23235a015469386c1242a39b423982c701ea445202ac0031a5a01440298d2f008e34642f68d230bba46b46928469053600bc6568c73013a01540469319058a0b3423f82750d3e34ac68b873303f2008c0668d291e8e033e0ae8d150b5a4b0a066c59521c654e202ac09d000634b402880531a5e011c68c85ed1a4617748d68d2508d20a6c68d81910c9a015469083c11cd6102c8e392671a564c6412c86670f6e55fc3dd8d29256a4b4a02ac469077242b43a340538d6e0b32028c0471a32000c69680510d6e1b046978d27053617b46919559005e32b4046847f1a5642dca9d4051800617743218d2c809f058469785ed2aa5011e2ee80031a5a0894023905f1a4d011e2ee80031a5a089491b8d1b008e34bc04680511a4600bc656930f0bbe34ac121847b216a3494326802f195a48cc68b8225041e) (ReplayFast.packedGroup 6 0x2c0028d111a3e05940178cad0006023c423875b008e348403e801d0046345c0c9802f195a00340f881e90bba006c92d83c11a4a08846918fff1a5901f60028d111a3e05940178cad0006023c7a34047805e32b4012804680ab00bc65681f303fe07a468c40478006023c017803f1959002e68f800b008e3462028c0f91e2640b2023c303000a34440b28003011e211c7bf87971eb2011c0028d1102ca000c047802f195a00346939203016e345468e8f390746114c68995551a69011e0028d1102ca00bc6568303008e3d9c68e404f832647ea023c003005e32b40028d11060604e40f2950a807b211c7a8875b2019002e00281d106390016028800b1e66000c002851b011e022c0178cad18e6067c1818713007a346402381f3057a0acc781804f1a360b7c02a829b1a5e3af437793690a32348a02ac03d1a32002c799819f0606011c0f98f031a36000c00282bd009e146c389805101663454047884726ee055c7944047807a34640178cad0406011a028c0032ade0012023c03d1a32067c181800b1e66000c00280b31a2a02dc693808f000e3c0c3af8d1b008e0e6c02780511a3e056ca4482992a6a17744238d2f257a117432f8d2480a3146c0018005016634541b09193029a2fc493294fc809f00f468c800b1e66067c1818f031a3600149098d1726760e5468f4047807a34640058f33033e0c0c7818d1b0a361c4c00180050166345405b8d27005e32b463988d9056e011c127947b0316141c0eb8d29010640c2023c03d1a32067c181800b0fd6000c00280b31a2a0d141c78d1f02b64f5a01ec19f0606002c3f58003000a02cc68a802f195a04e418a91e903ca347c1d0803d068a0e3414e8d2f069e236a01ec02f195a000c00280b31a2a067c18a8d1f0636346c1d0813903ca079c1279213056e345c10788d88017146c001802f195a00140058d1902721c3c3ad808f001a31cc2f28fe31a2e34849af8193062647ea005c75b001300bc6568203000f000c047802f0215001628d80071a46147469585111a5200bc6568d1d000a3464001808f09ea1e6c41180091a4e11842ca848f092a104c9e692070d4a4bfc69640098a36001c691851d1a5614446948d1d000602d468a815d0b2e193a003cd1d000a3464146802f195a07fc28d84f3000e1d6c7968f33001201540ec800b07f1002628d84f3000e1d6c7968d1d000a3464146802f195a07fc799800d1a4e117c1fa800b082e075a003c02f195a34740028d1903fe428c00140059a3a146c001808f005e32b400681050e260c4c10a80050eb6552a002c0071a4600bc6568d1d001a041410a83151a3e0a3c001808f001234b4002803d1a523f44695846b069a211a002c00d020a146c38984f30bba079400284f72acd002600681050626146c38984f318e600242ee85f9000a1bbc28b8d2a801318843f5802f195a00340828215062a347c1cf828f0006023c63992291a2e00246948fd11a5611ac1a694692446346c69287350aa634ba004c02f195a008c10a8303000600249028d2f23d2011c9018d14800f003408283130a361c4c001808b18e6146487b80ca800b11ac79683fa800700340278d23000e023423f8d2b02ce34440838007009e348c046847f1a56059c688840500a2349c79e804f1a46001468c800325de00bc65685110a3a34a46958595235a13d46928823091e104c90340079e7a000c0028d19051a4bbc7bf808d0f5600bc656800325de3cf40028d19051a013c69184791a4a3cac3c481ff08fe34ac91187c500a2349c2408d2f0d4a0ab41cd807d1a3601fc68f8397072a0c0c1a2836103ae344c003811680ff000c0028d19051a4bbc0278d2308f2349423f8d2b24461f140288d27090234bc35292d480fb01446938f3d009e348c00180051a320a340178cad03fe4bbc0c88ff924563dfc2ee87bb0ebe01f469083c1235a43b46928d2f0c9a3bfc122839b0702425c68f407d804a54e2029c1591a2901460278f891a45013e006804f010a0142027c0051a32013c6938055005e32b400181ff051a4bbc82d405180a2405402940558bda0152029c07d08ca014c692407d809e349c00180051a320a340178cad03fe4bbc069811500ab179c0b08d2e80a7013c7ae8d2680a3000c0028d19005e03f2027c3ef0006001468c802f195a07fc051808c808f00bc65695390ec60e7c7a78ff2808703246954005800600bc65680051a4e3d7469280471a4608540214047800a17aa021c0051a4e010c81d8d2a808711940028d2700064bbc0178cad008634b40b08d2f0522103c7be8f470bba008c9148d1680870eec00192ef005e32b404684771a5e47bc40487652909001600192ef053e00bc65680051a5a0864353808d08b6010c1a88d2302da34bc1a5848308fa07c46958d2506060d340238d11062a415c68f404789fe0404813800100f9010e0178cad1a5a000c3538219090e4bbc14f800d0086348c308847f08f2101469786c91a56349453581e503c6043402783188087177422d802f195a000c353821925de05b4697848308fa1a4c6958d252036201c7bc8f4f10464f3444f85931a2a06241cd949b055e346c12c9322800b000c14f802f195a010c69180470bba17fc69792b905221a94028821525de00bc6569539003a001401188731a2e201c0c98f4f0392096415440518d4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aeca2e4083844a0eba040d03d075d01fe31185bf285501f6284847f0b2101561be852280a70df453a40518a664b7a027c57715cd012e15883b2808f0dd43a940458ce2092c3344043a5160f7c020c01b0b9a093401ec42521bd00be0e180e705fd008e33b8c5a801b19f42e1826c80170bec18080c50062052c03a857501d500268a08383070e24c2003d20f268230ba002c6950d3611f433440038cde44a2000c0051a22010c1838043060600f468c800b000a34440178cad000e0004001808f001a00249af8d17004628f401f8d1b0eb6066ca30877b00820af405e90008013010c181803d1a32002c0178cad000e00040438003011e347405c8291051600246978d1b1a46058472188330c4217743078d2522424b5c7af4043807a34640028d11005e32b400380010006023c00680431a3a02e4148828b051e34bc68d8d1f02c2066ca4280411ee61d6a021c03d1a3200040028d11000600bc656800d18e604e40218d1f008a346c51e82971a2e34bc9af8193043a183c187804e808b010c68f803d1a32002c0028d11005e32b40038003011e00340cd80411a263a9c00e80231a2e087413a81c48087000c05b8d27007a346400580051a2200bc6568001010e020c047829d2a7a34bc01f875b017e4bc2020d21f23c615b4032403d800e000400682990526347c68d803d1a264b3c90f403d800a3444001800b005e32b404794b6801700bc65683f3000200bc656800b1a3e0a3c14e8d1d069e34ba005c001010e00bc656804b00160efa003c001010e000c0178cad01663474146828f1a32347c003804b0416002c68b40078002000c0598d1d051e347c1458d1b052234bc1468d19010e020c0028d110012348c003875b2ad213cc28f84ff1a520aac695400980020a3c68f828b1a360a44697828d1a32021c0418003011e022c0178cad001a31cc3088e4f061e0c5c6ff84f32a9655a43ad4001800a3444001808f005e32b40048085007a00040289202807b014c68e802f195a07fc01e8d18800300240178053000602e40208d251a2a011469180051a22010c68c80010eb61dec7998e91235a13cc2ee9525110901060028d11005e11a42338040800334540218d19000a34440178cad00a6000c05c8d1d00120114691808f007e011c0008d211cda4cb42ee84f31f023a7c4424043805e32b40298d1d008600240228d230006023c03e8d1703264b148fe8d2d1a5e1f3402a407d805e32b40298d1d0086000c047902d0eb61d8c7d38f4f00fe346c9ae807d1a3d01fe3b18f4f00a634740218009008a348c001808f1c86393c3028d2f1a5a1a8c734889907360e5c68f403d80a63474004802f195a00f41c24053801202140028d110006023c0178cad016e349c028c0532ac1010e00480451a4602140028d110006023c045802f195a0c0c0218d1900a2118c22e8d2f1a4a0f247ec891f29b501460028d11000600bc6568d27240602dc68a887d1a39010e18180451a4602140028d110006023c0178cad0086345c0298d27240602dc68a8d1d041640b40288f6502e21d6c05e8f4f0ef603fc2798fbf1a5a01fca878d2e80ff000c0298d27016e34749018d15008a348c351846f113234acaaf8d1e80a70114691802f195a11842318d2b1a5e18440644043808a348c001802f195a00f4029821d03ca01fc68a920308c2010a03fc02f195a19740b840558006023c2318e69240654b2029c03d11b501160028d11000600bc22f846d08d6349c90180419a5e0104695403d832600bc65681f303d600f468e82191a5a4b142ff90711a4500f600180b72ab2349c697845f0c22348a005c19303e607ac388802f195a0034639830f23f6085469080451a3900260178cad001a31cc00580091a3200f40f9804b061e0c5c10a820f1a3a345c0c9804f809e0114690404b83e600146888003011e00bc65681e903de3be468b820b0426347469680b7016618146938d151a4603dc81b403d800a344401e8053007a001c3b18f4f0eb63cb47d380051a22059c695815f1a26002c0048d1900aa3474001920300fe0c3c18b80811a46027468b804b1a36066c1b091e30113022479f404b8006023c8f8804b0c961a7c35291f71a5d02760019203000a34440178cad001a31cc0c9804f1a420d641db93e90bba0fd469481eb09e64ae41558d2e8103000c90180051a22059c695815f1a2600bc6568c730192155c04d407f8006480c0b5803d000e1d94413876310ba3d3c3ad8fa7000a34440af8d1302ce002c0048d1900aa3474047802f195a003403f8d1b00fa345c77c93130442177469686a7279a526c88083a51dbd01fe90f8179072101f60c782408013002c0028d110006023c03e80090eb601fc68a8159108d01fe799877b000a3444001802f195a00340bc90f32162077a03ec0f500160014688807d02be344c003875b1e660e5c18183951e060d2203ec0f5007b00f40014055800a344400180b31a2a056401ec08f005e3bf4656400b800a3444001808f005e32b468f816500163464185803c80170014688802f195a000c02a8d1d016634540058d1f26be345c451802f195a4d7c68b80230006001468880b71a4e059404781f328c2346caa8875f2a8d0156005802f195a01f410581ff00aa345c0c98d1880fb000c047802f195a00146888d1f02ca01f430e8d1880fb) (q (ReplayFast.packedGroup 6 0x128e25186c68caf152c26c45cd993a3432124c6710b9a0924332465182ce4fba327c24b1f1918d60de83008c53159c2db461d98be318230bc53312d9184620b876922050d7e1af94fa8c1f377c6a0825f1bc9182621986508c0700aca5245ef86da26822f6c31503e117ae26185268bd30cac48845e795e24fc457645e58b9610b433545e38856165a2efc8cd01b2246a2e1cd690001166e71c86a31c2d165e2b3858b0ac1163e37782fd018e47ea2c0c0b7095915f654f895a883b107482290268aab15c424e86cb08aa02a429c45538dda12fc260863322b515461ec886724c5153e37386eb0c2d14e622a9009089d000e2128002866b218419a452589161ab2291c0570501148674981ca8a3f1c5c60b451d9abe006c2e6929a8a3708f45b14517836e06fc00d4515897646ea287c96f119e036448e445980de0f8422c4505a8422cc227ece4b243913e6a7d8ec7024113de21292fc8923130c248855c89eb026c19144e1844a3cfc1404349869225e224ac97b129205bc466449398ca31c45144491898646e488b8524891f143488b91b888db1b9c370846c891344ac1b6837b13c911c61bd8371160d11b637681a088d3277c23489c088d704842b1446993be0dc4584431b83be0c6a121c6230485119e235905488cb1c0c47344538de653d2221c42129d110fe04a947c886f159ca1244358cda501220ec46525d50c1e2b7830682af1b740ab4269816e09a220bc45f2199105633b92e2882715d444e440f8ace10721fec67321e90fee15c944a87f3007c7cb43f78e1e50e21f9c1f727550fbe33a925487cb15a48af415f828a057a1dfc66d29150ef625d9496877719d492943a39dd21cea1cfc2e31f810e463368eec871b1c249e8436785b20d9a1c2c00f1fc90e0e37a91c086b309044ad435585c22f721a8c3c1079613ba1a7c0371db90d3607480ed007246ca1a5c6e526c5055e37186eb02ad0d2683d8946868f0f6429b949e868b1d5407f43418cea43ea18dd12500b10c662bf8bf3238a4e22189c2bd25610c461c393f88617079c0d243078a8213aa175c57323a90b962b98eca85a70e7c43d42c781920f9a162c573298d083610691ba855f0f8c6c642ad8e123b52155c37d11410aa625e8a3121390a7669e84a90b650a561f183e9006a3a2a13cc1b123a109b61368c690d0e31aa136c67f0d02319a134c4770d71056e0ae815b11510976984842b0119096e1be805b1caa09ca085c2a302150936378870b09861bba122c4252942132c075803900624a2a121c5bf27aa4ffc97c407f8d0201fa120c94f0a662542114ca1712a5088e2ba84e8843313940cf42138b62391a0cec19d1a6234ca108c4bd0de6494429d85891bce4424a4b80c30786149478c911726ea0b7c52d91ac841b30c42d9420b85a60db417b408585be0e3c0428c8a840f04745994201a61a0c8a0ffc83f05f507ee2a0872a825f04bc2cf41e38d5621fc2cf41df8cde397a0d5c59527a9063e0d8884b0fa62f942eb414d807a1ba4341414b8c1a42d202fc48303c62a0c85d805f0dba1b6c37086f10e5e3a342b681e302a2120c0a5855921a2047489d83b3057a4e6c3248e5b268a4c020a5d0bb0906156408e90d107660af49cd86491cb6478c00c89c480bf15b40a8805f00fb04741cc405f9d1a15b40a881e302aa030c087837f090619ec2bd8123071e155c2ac805f0b2207d4399871128da077c37782cf06220c3c17082d715060ecc14f82bd015e02dc9cd85bb00fa17f40fc814d038e164c06a819f01de00740c78a4b1472062c0a5418f92062cbc0d5837905ee1f447258f9d0e7e0d543818bc4829b18840fd414b8362063a03ec52f038e4b7403e814b029a099c53e414b8296393453e407d80fa1aac43a8e4b0e7901f60e3814d04ce29b202fc56d03c6055474684830246162438981ff25ba2a0c85d949122264a0c1879367287201f49508039005600dc071928b046e5464252805f029a236a0ffc56d1d821c4c2b6815102aa030c2c485590aae3a3433d857b2176524488985fd2496470418882e10a5207e4310945b22de4a2c25280b912b207ee1bf873d095e49e20fcc0e309ca288a0fac483217646bc34e41e38ada054408e839483bf2a2c889802b0d621acc05c41db88be40da0b9c15902e507660ac8fce83af1acc39941d18192173c75f801101d1073e25e8425294213ba0e2c1c513460dac4d041c586ea0dbc4ec41b599fa10d467d419f807250341f4419d80ae34c46cc82691b49066e490832d12790646008801501d5063e66b8dc11b3a05647d1418d81c2036c545418b94be29820c4c63b25b9061e464896901b2245a0bbc035218505c66218f95252d05b61ec8ea480bf355c71b8e2d00be34220b4c0c7282d0596338909a82c70b5c7078a2c82c319d454c415f814e00c403a4157a1ee102a0a6c2051bb5052e6ed820303ee337209cc019049d045e2e6803c822b005400781c8821718bc340933f24850406338824b050d03fe24586a881fb19cc72840f98cea06fc4e740f78cea0ae436540f587c24c1a069d45321d5033e33b8288819b0b5c8758ee3075e0c7c01b9234819715bc2dd40c9802e004c07440c595e22bac2458ad6817f52ec4b440bd866e246a051cea30b21027637286ed0641021e0b493ee810b1bc438692dd1dc2154419083af261e) (ReplayFast.packedGroup 6 0x4f041958113172d092601e814d0fa24f044bc8b96829b00f49ab80550fde0db45928b2f15e61be42828387022620041888ef127962c8c595867b00062462089c52f05d6305a02ac7a7007b09240898c15185e2dfc5dd872d0fd23beca49810f047a00f450294b50cf61a0433f8c29185a17140a6866b29662bfc605841100aa2b4201ecc150e0a0e1c39687e91df6043c2b6803d06b246d48dc403d870e1c1477d9493021e08f47cd889b110e15ec72588312372157c8db8c1d0dd230b496f803d1815044e3e68113000e41a4316829d184214bc2998c1b0e1e379c2c491170bd50a7608990690f9a09243f686f9195618b43e88267065e1f3c2e88c1b070e226c3968f9b1f3a1e542bd8efb021e46e4a76856b08220d4c4b08c0900aa2b3a089c7cd04924f0429786f90a56044c5b9875913f6524c11e8efb021e0e1c6098f9b296a1d242bd867b0d0219fc40c8c0f18221714335814d296610ac332841117fe2b1c398843d053a3032089c7cd04924f04295852f0a661f4c07d8c210922306a07dc759070e0b5429985370df23beca49810f0fc21d4ca5a811102263e6c3ec846f0d020cc42c388371eb21eac07d8f7506191f8641e8de713fd1f4e297914316ea12462b384908a5714bc5d88bb50a66159c5d984919bce16248848491222e0f2429547cda97a1f344d187908f9b4f04124c24913610d6e33f87d2849309245dd836b06de2f8456889a30f9a0dbc5688b7f070e1c146178c150ada45ec20a867115fe30b48cc88ad236d0926124862104ce1fb4479836f0f962aea124c933049214bc4d0894684930dbc2b6928f111a1f941ad8b7318262b1c16a838706224f2c77888a9181e0924608435b8df20dbc37a880106b61f84567912518111f861c3928f111a466437c880106de15b437a93cb0fc222048928acc8fc31bd48bd87a30ce22b121adc1230fc22502124c67b0af652cc1248b1f047a1ec41ad806b01c24e9a4d8c93306e222fa37fc6ff1dcd268e29789a185d654624bcc52f22860bae0be82eb0589251e49e836b126525065b98b7d126320145b8483d907a27ea48fc571254d1a4e349808c91e71fb41b587ce91cf1a4c9608479225121ee27182fc8fe321ec3f88b00914f05bc451c05b22cd227e199890c8fff1ffc49e489d864e24f244cc03b1c891e061ea8780912f06c41054885857a0232291c88512410d4e15881bd05f6451c31a83b3059e0dfc06a816b06a604ec11e8522910b0cc446d487f9092217c864487d89762a823aec4ef0eba130425f81c30376006a159c2b3011910ce0458180836b06d465d8433087232e243dc36d06f22a9a439cacb03622caa438c5bd248921b626c83e490cf08dc867823290cb08dca7b823287c30f845cf8375154d1fb63f68bba90bb535c11d485ba6a222fa423c19105fd20fe318862514cd20f6502853313f920ee1bd8a7e80f302a403c432792420c9c486432d865a236a41cc22b0d8d20ce2b99315235e035a413d45d0641200e6178c0b0f6e200c6114825896614cc6404823a9f227a41be8ab4904339f440fc1df04c9204e5f08373166120461b988f2901f1514770480b8dea46ba37ed1d725da40744c645d18dfa12cc16a85d116a1201631683d9100a2002404c6d324c5201e33b909a868f0f641a388058d9a1b3c4df85d49007122c71548018fce32923ffc90d0666236a3d3c7a716cd1fe637a80fc8fe715e4a1647f186de0db454247ef86da508a3f6c62d17711fae762820a8fc32a5c89289cc850f19dc03882868fa71d549db86aa8fa32df43168b7e8f9f2f7c3168be08f9b188413387cb837a0ac4180823b1ed20eca3e2c14707650f861b7836b156901061ef83e10081018e341811f22e6109433683610296199c74684a100c64bf2021c04307c24a2a14ac2951d711efe3de83610d051ef63378425007a199c2e290ba8f7745cc6fe86e90f7315ac212803d211a15823dbcaff18291ec626593f7003501061f38683023e01023d7c60d0ddd1eb62b483d18c1a0f423d4c1b90c66172c34547a786562c023d1c56b21151e7e3398e7e8f3b0f7c111479781c23baa3c8c93d12b61e3e19789208f1b3c1c083478b8b8a19c43358e5b285106d60da8cb68f13188c93d4787a3260e621eec3b707b91e161d5831c8f0719bc2b8917a8f032a742ed477f87aa3a623aec75d05fd1df6072915b0dda52323bcc0e522b61bb4275477787320ec23bac20f040637623b9c67322f51dc6381917c8edf051c8ab4769847e461a3b2c6ed269d1d8e2b491968ebb1bb427744f181ca13c2067c071019d17462e892388eb703945cc948c8e9f07f466a474b8cea45ea3a3c56f0b651d162b391ae8cfb19f435447438b7e188c2ea473f93620dec549462794da189c614473b8076441239ac26d1c511c8e6fb820319e51c6637586e70dda4aec30d46db8442535236ccbaf09162ee235cc37d1d3113c62bb84f08c1318243544077811601da350c0171dc64264875408981120a02317c6a10d4e386a233c0ad0765099e1338c2f0c5e29b210fc21f1f65059e0b384ff20de119a35ac7130a524bdc37686a28d6715bc27846b19c8a13ba351cbf726f91a5e16b8320874f0e841d38da88d171bbc265c4cb0992006a22ec45f08c611747184689a2f24d2a32fc1a727e119765ac820b179d196e1b8836d1391))) (q (ReplayFast.packedGroup 6 0x19fc43b88ad283a1aaa260c6ed09822f9625f8b2094af292c1b68a568c5f0ac411d459b8c5e166a5f0c36d11e12f7e38c82fc929325241b9891a97bb05141404aada71601622dcc13d0b712a062b98f87056225ce33c917a925b25cc49649b595ce09ee13d91dc92e70cc447446178c2e25ca4ceca81133a0dbc4da492596ee14dc4924a93a23e48224f9d40106f60dcc4f940f980d603e211acf41046929f633a8a9307f51c663708718825329f41ba836b155904966ad8125025236d255ec1f50d9126b655e89ad06e22ab255ec37d06de2782515ca2b135a0dd44f94a2b86ee0df455e498794560dec1bc8986945726241be8a2a952f00cc54b4bdb9d461a725e2c2bf176b08ec989823897670d7c07982fc97572e9c0e081b9173d0fb62618b1f07d92e9e17d830101c23b920eccdc119ae07646ce4b9f9dca1e5c17e4397872e0d8e16c83631d352e361ec928686c73ac41b14b7585f60bf45b3c115245d211e16d884696b33a6c1cc4a8186fa0dc45404a2f93623b44365427184e228ba58cca93050500f638b803c84e309c44088717163109c6408871704e2077a584cacf06fa280a583ca39233909c6138881115e71c5c3c84a17a4a2032428a427184e2188450b8ac1857e1f3c58686910d9109c640887170f2209c44088717007a04dc02c8b07142e152c8b48ea30b2221b246cc67721f92356a3a892c90fb1bcc43e432f91b20cbc46a4ab59dca2ac622a82fc938f12ec2b4856329f627fa4d2c9a506d60dd455849a595820dbc5d5483b907626941bc89b88e7f1cfc55a837d138d29fe2b3846a904b0df41bc89b484e3204438b81df0e3a09c44128b092691209653f827085570df4a1d427190222c1c38b8631007a035c579879510221c5c01e82d90df228cc5308271131e20941554b5185122cce7c1823a96331e44408871714fe077a584c8110e2e077c01e8a7f2716194a583caf3142e204457fc7170a0a00f2579c81128e52bb604582ca95d72e240754ae7806600dc0aa4ad78dd60802565c4c711911fae3f588a0957739142744ab585d20de439f4aa785623e1a552cc2112d92a768e985b4943715bc2418ca09423286c5084a9780e63e446a448c98e264e0a0b7c8c902de25da549c2ed050929fe8ab862101ef4ed47d580f68943128424c808c93833afc5c4497192d214cc4b84555938219cca19855494fb2af41b78ba694f70dec9e34a758a6a25c2538cebf18f9276664f85388b3f0e842cf41c5838a27641b8837d1549297e00c80130391296ea2e831c94ab1be49204811902228ba04ec09d261928be31289548ccf4ccc23d8a388347068c3334271959230641388a62945b28b41bc836d145d28f63b19479266528e625e856908d6030c2b14a35a8ae2792516ca3b06de28aa511c03502a920464088a178c62236a4ffc6f3097a1bba4fec6f31c8a2dba4fdc6c904a21cbc36549e98026449a4f2c32313bf0b5c08380c105f9209e3109145011a40ac364445581ce2502227c2df104e0d920bbc44f02ee11524ecc3770389273e19c88da939b1ba4305852c938319cc53849bf8f2e3b8a28ac3bd0a2926dea4a84ea93631cc4362451587ce14524d1c6e90a324c02408d4bd13464d240f287111021268e31082bf1ac653c44d0cfaf22d120de25e883690230b5c4088979872a0c7a4a3d5150322040c35a494181be006a479c54905d520f62c5855d081e4dec213842b28a920de3798a31212920660d380ce90233a6c0e091650dea0b7c310871103ca0c8c1c28b21151643dc98047ed85ae3b8c5e587d28fcb0e7c61a47d983c206e411b47d38c6643aa329cbf51cc117464088b1883bf52f40ef4505a3260b6417d81b903824e2c37a81690a0a2a840c685c501be1e52282c1691719077e0ef947288a71cc427441df92b20e1c74d81a70df2077c4ab85c1249a45f4424837f10be453c11e865283bf0e1c74d9193006e069c16c85d10df2077c282871f0a5e1f4c06f852311ea22fc30681b906fa39143ec8a9f08a61f8693a89548fb31dfc8dd47d3991a3a6c0d3878311ea253c45f837d24de2532282c88f11ea0aac45f41df870e464c37c879101ca253c0ef871f0a5e0bac61941df870e1e448c980e5129e148c74d80db0c66069c37c888d1096175c3698e9b034e212c9cf919301aa1d5c619919301b6039474d803705b21bd417581df0a5e152428287d1898a2a823e7c08d0f9b05fc3d3c2bd07651e5616c86ff85f6070475991930bd7030c07545e99c8a1e722e8c38728e64e2c291458787aa0354a46452b8cfe03fa282cc0f100a3012248c55309d50e1e4ad803d807a0e1c3c844478d1a462a1c3c52306a70e644e5420d897615bc10643118a761452106d2510a760832186c36f0ea50a76216866281f719cc8144055847e435a01ec95b28e652f449080fb00aa00f437f852f097a15a48ce91b301be11ac26c844722f509be11f914c81f752f4490803d01ca015407d86fe80ab01544d8414d85625134a0c4113a8c209ba02ac05502260db448641138f4e015601e80e512660dbc02a80fb8a5e467202ac0e500aa2b3c31a852280ab0394316928f111a212c25e948d07aa466c2ed403d92b600f4124803d12420a7401e892128ea053402a8113124203ec9e042498bd22dca089c03d0492044c14ec32b0a09044e01e814d0492) (q (ReplayFast.packedGroup 6 0x16e62dc895a9ad3042416b8cb89ab7171c30c849f07a5354e68483f91aad308e6178c15185215446054b6d83920b2400c8199011647dc5b649e585ae1c444f242ab983a281456882ab1845344605982c88c03180487b801a9a0b24ec4829271125d220e37a8d108b7316e468e888324da4b7439286e705f64db46828d4d9736236a682c72b0e4a1b9c17d917705fa00dc07580c3269634142d6917b04fa0452682d2dd0eed1c8e46d87231a0a081466947238436080c3918e0d0c9a38126a0c8db1a6f085410782031ba9349e69385b1076534d63848a3516ea34ce16c83989a6335347cf48838c422564441894e9a5f4a04926477194d61dc4531400d92b2255447a800d126534b62a285ad0e650086010801f0001339e8ae8a628b734dcc2dc87cb1a19334e6698ce69a5307c411c45b9a6e616e4686cd0d12b1341e69487610fbe0d0a01fc03900760c02012cd071a9a0fe401f80251aa534ae1158d0b87320eba682cd0519e619346874d079a0e33dc7f98d0a9a5335341fc8f3700010cd6617867908a21c0c33f833517e5349e05b82c8970719e45c184509a4b3eb402680e70601348e2728ba187be2e82690c4a51a3f15d4260822309d60f7c06f882190422c8268ecf4d1f660c022cdc59b1c7a38643528e3692831c2450f937323ee060c1d88d1712820e6268dc08b1d4649a268cd35f03d20bec9578300943f1bd450f49418dea43ac77180d305ae27a40dd8940943f0b648c98ab1143d345e51a839905523a6a51ad0eb05ae28d268ad0eb05ae1c3477b89e49a271bac1e94ab18dd6171c5584d119dc625c43888b889107254438188829a1b255409888f499fb08fc56f48838966220c5f94cd58b024fd41d94c8f96fa2ee49388ace8d5b323c3564cbba92252a2255c0b5095532e617d82fd006e3a0265bc60b064532ae5d1864899533a8c9fa4ca1a5ba1c3416b80d321d6072411089e4943f137437745b9856218d49c581bd19aa434a2a8c6230b7e1542108d251062244246f385890422287c2dc4aff897a2bfc1e18562993b47e45458b6e990310848b6416d896605b263fc6d309ad202629b85a085eb202417a459d891603fca7993810d5a1674148815d1e4531de25d82229887069c8be4c1ba07e52ac04648838b82212c441924d059e469a5d4c5c11e212e8641082fc95ff12f48b8933295f7159c3a54ac188062ade2a68afa95534bb401181bb24b52a06976925b004528768a480e50e761d6a508c67f162a4f2c50e826b0d5127064e080ea8bbf177c4b64a0f86d60dd455449cd956e0dbc5d04825837a0ad633a82b5104920fe37a8a5c904b0a0c1448e43289920863768c1a8c4f1b8c4e643478a6e0d1a0edc5791041063e41f862682eb0de40c740d185720342050c0a102e9026604c81da8f3f0dbc4124779893a1e7a236c5770ef10d761ae846c882712fc20949af828e138c07641f989ba07e20b1c6f502c525c616b951491e3086c76942a98de60aa20e7c56b039d034611580d0916f19c4a7247ed92e2260214dc29b272105d60ae8174870b07dc8594235942214dc29a8a0e83bf2abc11a8ee303be18e465041df846a0b5c38881e506463b8c06081070fda077a11acaff155e077c2978235070a23c445b82eb153d23c655781df0a5e08d416c8e9b1d6623c46218c8c91e33a6c0e081b90a5e13042b48ca907ca2a7c2c587ce83bf077c47890eb18b626ba0efc1df007923ce0728c9d26aa2a02084d44305ba0422478c385046a077c45bc8b706fa0dbc45e48b7916e0dc447841df846a2abc38b91930a0a077c02c80e511e5077e55784d10e2e077c5604ba58dea31fa560c271155e141437c871f111a212c11a87951d3615a426081a70e2e2b042a584e907aa176a560c6f50e662b0463b4ba3a7160ac465c8cb719763cfc6404ab991ea27d41ba836f0a6e2e92557ccab070a2aae47a8375127927d64fa8ab906de2e8a4fac37506d62aaa4d7c71105ae0794771832301b6041a49bc937157e0dbc5d4493786ea0dac5574935926a2afc1be89f4926b0dd41bb89ae8a6724d42998936995745949c5803c846b4e2c0de8cab0c7208d2655d16518650e161c281bd1d3632aa67dc67700d252b20efc63903bd3356018802b09c208c265dc2b10c6a06f48a480e7196e1384797807498e71c3c3758c731dc90a1e12b8286997306f48448f3f196f4e540de82311f0611b493946678dd61b9c37683d3093e187a217ca39085e03cc3334cad82be0eca655c38522ca00f211ac675056a08d4652cf83051132060de8b3324e5319637a802f1cdd0e161c28639190231947718ca1857e45a47b494f098cb320416b871103ca0c7c1918c65072932762a98413175532061c2863919020afc8b4835305b20d9c3ca84bd158227ee31c8183015a02d44fd823899030e5c01e4ab18b922ac263fc73318ef1f3c207867893bf0b648c980df10f90e1661982d70e220794191827121d60e144ef93c098e7100c30f49df85ae1c440f2832313be1fb629790eb0372034c771816901a61c440f287ed1516100c9429491284d31c60818c69a3562c82632ce9b18bf277c62dc2d70e22079419186f5020646ac3194c4385d61e52619c71703bd30c65d583df0eb530862269122892303942484c1b85b6115407a8ee49813384c7fe8e0897eb14bc2dd896497e7) (ReplayFast.packedGroup 6 0x7c65485e309da166c72282231959166e5d182ad0c9213b417c80df038606ec37a828508aa2ac47228c9d07a651843038b9b11d62a7c2cd892c8bc7007c2a583b30e123a8c8098285143e095a276cb9909d9034600f827d1531007e37a801f1b82363400fc01f01a21bd42f188830cda45a44e5837f09fe34b43658d610c420d64334876b929e25344ad87e70ed519a637a801f110645a42f180d10cda0c240de81c1037219a427f8eb89107178c00f8883199243ac423823b21ce18fa664c883003e069c0de895512b222fc9e188f48cd30f8c1f483c30cde005c2e58cc90cd1333633894189107007c9b980d10b8a220c6044cc9849e03ac8c94ca999520eca2f1c01f057e178c8758cb19d362d9c9b9838693573a444d5866a91df4d841c345e3803e178c47782bf181330cc4ad4b6792b22554340812c8bc7007c11591770e4a1b9c17e81c101d6030c06882bd0bc60232477c01f045608740dc82b1057e07cc1cd82e906064b746da89e50a920d64003824f181118ae398912886870f8c92d90de8663485c33540258e2e0cc490b83430fba1f7c3e4876100490cc637285cb02cf10b41e9401f9a3a059c00f8c93024f43ac46b401f8662059c068801f0cda049c47786ca824f0cc40b38127003e03dc6b480d10756484c6ed8b6324660c741c343318766007c15c816701a20ec41bf83310cf61a346ed83590c550cc600f82b901a219b465841678662059c184d0eb1d36342a0b3c1670662211c068801f0cda0ae41848e9b03fe093c66641678662211c00f80d10cda455c1d982fb1d361adc127816686632d9c77191931a162d9c8c98cc9003e034433682b924260c241988ccc96cf332400f80d10cda1bd406a819116ce0ebc1bf84ff0d8e1a340f590cb02fe151402e4b6785722d9a664c01f19920342666cb630c893326336915707661adc658cb6723260bf490981678dd6199200fc01f21d6059c46bce9b070d059e00f884721d603440ff8c9305f63a6c2a286eb0c86059c2d6817f02ca1a4c1db8e910d2f093c33543b783d250a20b3c01f0b5504b64998921296a22fa00fc01f024f034416c9193006e03ac06194b106d10016002866480bb08a4673401f82ce0edc1ac8d69003e15240d382671a12017410a82031c3238241d5935f24664ce4441405d91d6235c45a88e906e250da00fc6971ad2059c1db835904ce34246e983b31b6205641cd82e91f22484c6ab801f00ba04544b8935f1b32080c704405d84b2070c02e8127025a36e42f58d948d2f059c2a483b781a21cac39292dd0dce0bf401b87770a8a03ac2d681650229059e32486f51cf2059c1db83af01a2190c2a285ad02ca34d21dbc0d12426192432187091ad23b541d580b30a8a1c842d6869702ca4d7c86e86430b8a50a4748866a82cf1bd473c80d10a8a059c6ea877682cf1bd433887d481a3059c06883b7196245a4662cf69060132c668e83b781a2211c8758167076e0afc11d89a18c7253021dbc0d11d360eda3f1cc93070d0ede06883b71926118e8758386876f034474d80d1196207fc1ac8463108e09544d090eb1ad20c043f183b71a8607a467588d0876f07fc8758621075634641db4cb188c603444238255134243ac0b385490c6e0c2418081ed23d61af447a8d41196500e601c83e8934303442d5d0eb16b20ec2231c0d102ce086e1fd8c7b06ba0bea068c16701a226847d940d181a2086c231872b02ce1bd42d589cb057e07043ca8239070e3b8c4b894f1062e3afc57548ef816a060c2e6c49b011916ae068821b08c61cac477446382ce1524392926d25ba1b9c5e28b748437034410d80f702cd034623181670b561734068862104361bd42fd8cb10f2a3314339816d82da3b8c1c3416d81aa05b2662c167075e0d6454d867b06fe3bc44ad4cb182ce118c2d585cd11df2dd416c82d7070d17ee35d84fe8b9b358419845ab8436059c37a81bd038619d42d5864522f617344e885fb0bea220c57585e1a3260e1a2e6c5af016a3a8c44884a68b57059c33a84630c42086c37a86371daa1b9c8bd82fd01aa13fc4e892bd112205b64ab8951129e05b44a644ff8b5e3d22231c21b02ce15242a2863d0b5a169c3a58b750dda442c2af40d18c42086c0b382bf05720eac35e80d11ad20c74184833106b20ede6d0892f117623bc1be93c08663376476a43098a9215142d6909a8437086c1d882979dc61e1a10dc16722d20be48ab8b74840b236c4ad83311241026635f85aa8127024c1018e071c06382c6e18da309fe026204bc21b040a33346728ce319de32c46628cdf19d20edc23185e1052e056404b409399da33cc6678cbd19921734149809306123d6a6efc2fb05b653026d6c037213933de5318a6127a629b2673cce719d733ac0fe820319ed33ae67582151bf136866d08309060a36b26d0cda11c01376e3928dd98dce2dd26eacee301a606440e4416782ce255a3d0c7a107d1370617d83010dce1bac0158aea9b6b3b8c06985eb191522a600b801301d516e6869830082cf16e46198db50b721c5c1ac854904e2059c34a8c271c79059e2ee871706b215241388d691b621bd41818ee305ae25c44f28883018e026c99c8e3306fe059c4544db59b3a16e26d4c5ab1b4b125c33c4d9d8e2e18fc0ef86489b3336c470483091811153e2a7936708021a626c6cfaf2479)))) (q (q (ReplayFast.packedGroup 6 0x37c005807b007615bc14581b922f60b9c33c429383ca2792145c01f001601ec013803b04be3b840848ee303ae037c2b786f50f82515c133933513ca476434a917b0242112c2dd817f242211247068e151b66343c6dd910d052634c212fc56f1a4625ca013c01f00f615bc0058edb03ae009c8dd84c123761b9476a856f22f60a2c6d2825e851746ec37286e90ade3b6c17c80e70dea1f940c98e44804f007c013807b0ade3b6c26e800b1749009e1ae801f004e01ec2b78edb0a82002c0eb825f84ce45ec6198c2d066a3072013c2bb003e01ec2b78edb0016075c1ae85410ade3b6c06f841b004e3a442288972804f07cc2c9825f13ca001c34a84491c7638d47178d591a1e10e422f80272591097e0f9839b043a4c8c0f283b3000e1a5422485a7020e38ec6ac8e151c3a38fc6d9828b04be194220dc59314be099ca2b89e522f6102c34a86790862112471d8e351c5e35647068d0f08be009c10192c886bb002c03d86f51b510aee00f807b001615bc2a08edb09ba0be406f80e70dea192431f81b90f9a2ad455886010e660f4c33c841b0119075e7c88fb48213192431f822113c90246272835c80f701ec04890eb1d360d7400f830121d63a6c2a584e31926426c35e8d0a8123007c03d82fb05b60c04073800b156a024427383df12e5024603d8e9b21d60d74005854b0122025e9b980a2812301ec00f830100161bd427187330cf201ec17d86ed0dd6007c16d830101ce002c55a86f509c61ccc04880971d2211445c18fb4812f01ec00f854b1926190c17d82db21d61bac4a083b68123129466a844508e60f4a03dc01f012201ec2a58137021245a415f8ea31c8e130404b86c90d961cc4275869d05f227ea04bc01f021206e40e08091156a025c1e384c100f61bd431c81d7070e0aa638a943c83af042400f81b903822ad404b83c300163ac477191d914710426048801f026e002c52f939d012f01ec00f854b2365024e35d809280f70244767807b0c7a20745e2407b8122002c00f807b1daa1b9c52f82bb05fa039c1f391b281271b0427f83b280f70244767800b003e1bd4154872525ba1b9c084936d05760bf407384e509c601ec3998a5f266a13ec04983b317b61b22049cecf08160aec16181d7011a116c75185011872236c04b80928a031c8c4ab44fb8d7e0ecc7518e468553002c00f87210551077e6f4844507a502460058091014734344ab40918016007c04882ad11d6153c05194f11811028e3b8801f11d606e40e0822113ca2ad41e0800b0122347c03d81090c420f54156857d1a42153c0ef81f307360ba405182fd1a0e0b3c4ba8983198e33fc28084fb1751028e00f8091055a23ac0ef87710372070455a83c300162ac4310854f034e1bd417c858f0dee0f9405183ad06fe26148be89828a9f06e40e086f5057a087411584c11a3e2ad433c854f05fa43946ad840188020232475c091055a15f400588eb0ee200ec156839b05d2099c3249077266a27945cd81091b3123ae04882ad00161dc401d88838c9241dc5b64771812246cc00f40918016007c2a593730e12024468b83ae8123002c2a593730122086e68883b08123007c2a5937300161c2468b400b803e2e8c04890eb1d36086c00586430fc50d760ff83868017007c048830101ce0bec16d821b21d62e8c005856f1106150465586eb0dce07a42a789c48017007c048830105f6002c33b877107660ebc0af835d0501220e37690eb03fe13a432488828ee30adc3b8818307611dc604880d19d3643ac1cc400b85f60b6c37386ed1d361bd47e3800b03420a0a005c2fb05b60c040738ab5043643ac5d182b703d2538c005854f100e1922048c01f0122034433a948281a3007c04880d1034e2e8c37a864303f6063c8de827d075e0dfc77b8770812303440e181bb034e007c5d1829b0c86024455a83c32366152c2cd92dd04fa4db443dcb9b14ce1e24535429b857219d48ab8183016a3b22048c091053519a62be86950bc738f4224cc2726990a6e00f83b301460f92048c01f17460344321827d1f2248cc2cd872b031e46cc224857d0d2a355c6848e091c6638f404882030535166e2a58725213613b6373887a81a3007c0688e9109da166c15c867522ae0d5c0bf808c8b37070c0dd8ab5002e0f0c72291bb0a822e8c65581631df2356a276c0d1003e06ec0e18ab50786166c15c84ec8b37007c0dd81c3156a0f0c8d985e30e62166a276c76304fa2ac47488ba30dea127c2768e790c2a1864388935e89db152c271909a81a3070c0dd801f0dea0344276867522ae31ec72280f7290619d47518183202602d414286c706ba492a276c0d1038606ec00f8ba309da19a433b83b328d60f9c722816307823be4475892d055a192430c8fab29221d1a496c54109ca19245ef48eb81a213b4334801f1746070c33b946b037639140b18ef9075e0dfc0d388eb055a1924133877197361dc453448eb81a213b43348677003e2e8c0e1946b037639140b18ef907ce0f04558854b128250a2334c01f0dea46f40e181bb003e2e8c2f182ad0c9219a477182fd110741fc38c4669855a06ec17c860718ca1c44604460787be1152276c0d1038606ec00f84ed0e62166c3038e452375181e00f83b30b4e0f922cdc1c303761bd4558875d1c8a0be427486ef0e12152a276c01f0dea46f406881c30376) (q (ReplayFast.packedGroup 6 0x10b48f283d283d33424875818b0552085413e8e1882db12944014133804e192431f829318110176a6c8c2e804f01740058027026605b412383e282db026408591491a4618f4a7587c08267002c2a4854b01ca4cbc01a8d2307ce0f049aa86f502664c543e041338aee0394997803507ce0f1c771817d26aa427c0f486f5235e456c8ca86e70776520c8d191df057616dc30d8abc804f0174005813302da0394236802709d505b602e877307c504ce02e800b013315dc2bc83e280ef3b444d8405d8016044c02e809900ee3b3c3ad91e51bd24dec2a240779d22002c2a4854b01ca1df41a8817d07fa1d749978ae700ee101a04cc05d0dea044c8d7800b02663b3c3ad854502fa4d547c3917522ae0b0c68a81ef013216dc7468a8308f60e648bd82d91d363acc1b086bd0a0104ce37a91af001615242a588f301ca1df4a46817d265e1d7437286e9097e2b9c8d1813722f641dc2db91df0576271455e405d80ba002c17581130e561d6c07b86f5235e01640b683871dc609441549169057e0a4c0bc813d0d9204cc34e84830ac10aa677180d50e560d64a2b89e5031e3424704820319ed094617590db076605e409e8f5d253105b6089800b00ba1cac3ad835901ee1bd48d790eb01ae0e1a02ec11300161d6c175917b0d7a0ebc1bf86730dea1d2c12891af02da3b3c6b08ee11daa4db43738c7500b905b6005875b05d60164310816c84a31bd408991af001643ac0ff874b214a0b9402c8386822715b40054109a3260bf43738ed5070d011634683bf02262d8a013c4bf007604dc1f3401f92b2253424589528017007c0058d251a3a0af4233400b803e002c1738109024e0114013801f055206e421c84290472069c01f841b0212002c37a84c1156a172c1ef84451a52342c16c82510cd611ce11e845f98662b4460580531409111600b86f505ae11148fd4439807e0f0c55a4429808a0af410e81b9055200fc08480270016007c37a8429156a005c1e0843908be0b6438a91fa88bf0424214838688731a4c30c4429808a087400f8ee3087228e2154c109024e009c022800b003e07040dc82a9085234a411c8ee301be0b5c37a84c10c1a1bbc222c317075d10a60228027055208e40dc81c10016106c00f84c1156a10b42e286f507a6026c309950f05b251ec33542a9808a06e40e0800b003e0af41548ab5080310a404642a9808a0af410e81b90382009c20d81090016007c37a844509822ad42e583d3080201ec154824e8803172c20083d2888b3b8c4f280df0872484c08382d706460d2c371807b07a62ad221ccc8b071e296a20dc1bd0c5d04260138c9324da0e32013c41b024e009c02281bd083604240d383d50c4230cc50286b915a1106e013801f08360c0427281fe883701149b9838d834e0aae4ac878912a9009e01382ab024d0d7632c861e8557009c022801f037a08ac08484c106ba46ec2be83b302d630cc155435d803e01140dc81c1156a005c115800b0a9615bc3e683b321061ec2198c369070d009e022800b003e4dcc01382fb1d360c040ff86ed0dd60b6c07384e3156a0594127816700f73a441984027803e002c02281c1037208ac0138e45075e2ad42e591b30dea1c8469986ee808b002c00f86f5008a0c0403d91af09c6139c8d9407b808a43ac74d800b0fc6192400f830101ce0bec16d86eb0dce1bb474d90eb03fe01ec27284e302ca426c3218ab506ba3a442fe869686bb1bac37683d30cb250a21a9c64501ef03dc8ab43358e4a13b43954045803e002c02282e78cda2a6208bc64f0731042e392872b0dce139417e4045808a302408b800b003e1c94395926d0dce0bf427181650215045e3248045022e007c00586431df2171438482ad143e150452f8d1b071a1ddc1cc83af0166437208bc01f001619c454c409189162dda022c00b1dc6034c048804501a61f040e49335022d011600f80df03764fb430680451471024600f800b004e1924048945713ca042e4ac88db12aa042c47a40918016007c37a8671237a166c8d940279dc61bd4770870d09c6137474981651941002e0058e9b21d60c0400f8091004d0aee35794d283af109c046407b8dea4aea013c01f00f6002c17d86ed23761504093400b803e01ec37a802703ae002c0e081b9057e130455a82bb051608e431e863905ce4d3c17c87151d550b9e013800b057e070403d87cd003e15bc37a81d709820a2c11c90a529061abc0dc8ab505760f041e191690b4e1214046428b857e06e437a835305b22c3414542bb80f6007c013800b057e07043e6948322d2075c0dc8ab5098215bc37a8edb23760be42a085a70b620a2c11c86af0c721c5404686ef21ee452c242428b844207c412886c88017002c013801f051604dc3e0428b803e46cc03d801f03ae150410241d7804e069c00f807b00161bd477180d305ae075c1ea84df09ca3b8409b87c107ce272c15f87cd05260f1c377808d062e126c11c87470c4215ec2ed88491c96255c4ad942f12a9075e03d800b003e075c8dd86e5098228d20ebc02700f6007c0eb91691396169c1c78bb32665097e4ab8b8f12b5075e00f807b004e002c77181d70ef2034c52f933523b210ba013c00b0516007c03d802704be15bc15d8d1f12e50aee01d825f0dea3be488281c909be39e40fd8e9318661c54536888317350a2e00f80271dc6) (ReplayFast.packedGroup 6 0x190c005919f0e161c9437a81d305b210241cc808088130b643bb429b8126049c12f829b00161c2c39286f526e608ac1d983af1d46102469990f68537002c38587250e4e3a6c18090d300260a6c20493730c0a002c180872701aa3a6c8cf852f08521294233c01f07470e8c10782031bad02465be809116e110a60c58a6114a6263c1b891a0855734443bb425f824e002c8cf852f0e161c9439380930dea097c0d382ab08520ecc1d781830732464c06a803715d603ac88981150c864554231c957129e47844a6442980161c9c21482d9232600dc07580c30d120452214cef900161c2c3928727233e1bd421482b704fa070c1f186430986118c29685a30eed118e261911b0a1a32e42b28ee5085a199a214c00b0e161c943218ef90e161c943938b750dd610a430f42ab84be069c093809326e60aaa12fc12700161c2c392809304be190c17d86eb0e4e211c74d83b71a163a6c222829b27351116385872508534374059877684bf1c9c4238e9b21ce0af414d808c824f10a412f81270126129431f8445034e4d7c0038c3300ba30bc6148b7f281e381a222c2fb046e0b6c0f844298852049a1d1ccd903ee33a2093c127074510e616c83868853002c282838684bf097c1d1c09306131534a8c813284bf097c8c98d0a84bf024c093825f05f20c2212fc0df01ce002c17d887d037207b631f8d28824f178412f82db0126002c22a83a303da049a1d1c4030c921c62013cb9b004d097e17d80df01ce002c049887d26da049a049c00b0dea097c38587271d9e2f9c04982d712e232e426382008127097c005870b17ce1c9c04982b916ea0b64761829b87323a8c1d84093875e1e1c12f8ecf00161c2c5f383b31d46404c39286f501261c9c1d183af0dea0bec5ba8037053619d44e8828515d644eca7f43a39a660eba12fc00b04be0afc15c83a321d63b8c1fec2d707fa2dd220dc2d70dea15344a343fd8e261bd425d8dac87a31c3c545861e8747097c15f820484bf0ebc1d9800b0746153412f8ee301a60b5c1c7929b220e037c27183d084bf0ebc1cc83b300160e8c2a6852f1d46391c37a91931d3600dc27181a713be46bc03e862104be1be44ad43a3875e0ecc00586f5074643ac77180d305ae1c4c1c7910701363a0408183150f5a528a04dc7130646064c35a8169258a43dc04d8e6687470ebc1d1839885bb3c6416e810487473a6c0d383af0766464c01b8ea31c8e0dfc00586f507fa14145e2938b037218840b4841b235e1e54274886d07aa15ec2ed88491c960e8a20dd1930e62106c27383e288370ecc7518e47075e002c1fe8505178a18841bf91b32a321daa1fece9b05b20eec33a8b750f8246ca1ddce9b232600dc00586f50d961b1c32285f50e1e277c575427b8ae6436c13d937a86a316ec2da80b721b611d425443438286202a19dc36f15450ab627293968553022c16442978ace16ea13dc58d1d8507be4d693c083a717dc6bc41638b8a0512099c3e30265054633686ca828b353c3e8801a824f063c32284a51866009c5bf805d03a630a2085c4970215044e3368cb482171624314407da35e33e2013cc3314d900967d78cc48017002c0128d8d0601002e012800b01c23da47a687a7009900960058025004e01f42a29175052e002c0128113004e01f42a280e10216036c7c381270e1a4b741158497155228d2093c00b004a044c013807d0a8a15e4a169175123e09941cc410b81a245d203ecd230eb5009e005810b004e3e1c2b9817d060226d499740278016044c0858f87004a009c37a80db01c201f487582d725ba09ec11581451516190a03ec00b01c2042c8ba8f870ae605f4093827b00fa05420a2cf870e4208ac7c3857302fa054439986ef04fa349c2ab85b6824f2d648ba410b8016044c01280270a8a50c43ad810b22922bbc26d909f0e4210e41f28d2b0aee039417e917b0eb600fc83f86eb2292042c37a8a1d0c86059413e8cbb075d044e012800b0dea152c0be85731f0e1524072875b02aa00fc52e8d2323bd0096005811305d63b840ff82ad0e56009c37a864304560ebc012831b073100960898ed50e5607fc01382ad0c8608ac1d986e705fa002c0a386f50e66051484c81bd03e60bac072822907360ba412884a5004a19e2089c00b02260aa4162812700760fa400b810703de002c175857d06a23b8c0138113024e00ec15482c507d2005c1e28163000e0c0c1cd82e9068636c40f9833b0fb61f7c3bd87611e72354c0a08db886a3009c60443438226049c01d800b05520b14175857d03de009c09182670f4209640388b60858b03945d042a98226002c128c09907c6427c072846d113213aa0f7c1ef00160bac089803f004e192431f82931a3e2eac46b81bd04a20f1c1e2801700321bd498e834324960b6409c42519b3a0164682895683df002c08980270132192424883e2834b094c0d241e980ce12b2099cc3302d9044e00582eb0266002c08986f5063640a4337802703d207bc1c38293000e19a20f7c1330016044c37a831b205219bc2bc92a7004e099c1c3866928ae27920f4c11300161bd418d84628267002c08986f50636009c324863f05260e1a089c00b004e044c0be82c505ca11d49c984a882271bd400584f106b2044c3998027026605b461988111dc6034c71680db03d21f2c5d582930fb219e4264860d0f62))) (q (ReplayFast.packedGroup 6 0x1b9c0494133802e1c3c5604033806604cc1d7802707660e648c98059028e202a099c033004e002c37a819305fa0bec06d80e501c205c402c860d032e54642a6831b0265065e07086f50e160ecc377813d032e05a20dac6f50c9218fc3e88baa83270b640b8c0331a15042e495896a8127439c1188ab70c0a18fa019c0270016024c01982bf14be042c17e879702e24b841c3819706860162085c03301260afc52f8ec30dd61b9c37681150216002c082817126f24b842a6937f156d05c601980270d7a15b48bd40338126042c013800b0dea00cc17e80e102e20724102870b09863a4a0b8c02705fa038406d935f034e002c37a8bab04561f4497080072a3215347048c3318522dfca078c2e8067024c085935f0dce1bac16c82db05f2484c0c981c914be049c39d803303a605c422883870e4a4c9446d866b03da25344ab81b5191e007c47841718dce0b640b8809326be1b9c37582d905f2042c0c982db039200cc0e98411034e009c00586210c92467c29785090ada4b3c8dc816b021e07bc3f9894f03da25344a985db233221244208f9d29e62b3c5be9183177107be059820d03de2b32106c1ef176e2dec1b78759230507be33f8d2e83db2cfc4a741e3941a30320e9c02702e21924321942921ba05e4967419385b21b9c11581718e4a0e1a085c02700161d6c50e803f058a0f9c1e182bd2611024e013800b0dea452474d830105f62e9c06d86ed0dce024c161810b156e1c941cc86bd23b5024e01382fb0dce1bb418080e11d36002c37a83870e4a024c95d8643088a31ca049c02700162e9c15e809302170ffc0464093804e0bec373800b1d362e9c18083870e4a0af49b98621233e14bc16d824f0dd61bb414f877702d63c64046852d08f6120c2bd866b07a60f54224809303c602ce6478c2a8127024c60f817116ed024e30e8bcd15d21da463040278126002c01390eb1dc6034c05983b30326042c37a80fd0e260b5c0e9897119722dd400b84c70646412c11081e51ccd074e29d83111d5614520c9c71305ae1bd448f9165032625c465c84c720960a6c100419398ca0c42085c02721d6002c38982d7012602cc085832303263b8c1d7838f06fe035406992650dea515c0f281d312e2005c2638a7111921e0c29781ee83a71bd418880df1d56006a085c00b21d61c4c16b86f5020632e425d83111d2647ea059c00b004e1c4c16b809301660eac08580cd0622247c63240b3804e024c00586f50166042e38982d701a63b8c87586f515d632e4191821d2466189c248858d273502ce29d856f062202cc5488732804f024c00592650dea009c0e983af076607b408586750b5e0eec1cc410b81261bd401380fd06a207b400592650f820c4408541ed8126074c1d9817f004e1bd40058409037a06e40e081ed05fa05a414582770bf6088c046858d041a1e5433690cb153507b6005809324ca10e20e9c093004e002c15f82b91d8616341068b752216379a085c43916e9009e049800b24ca0d4408581bd1df21924013800b012649941a8810b03861bd413a827d237a178417c80930016499407580c30661042e08583af0f0e024c08583510016074c77c92650c92009a0e9c03707660b740059265037205a40f6870f07f9042e085800b012649942f0410b86a2024c00582f90216074c1d58b750a7615bc54e41d38436042e0498351082a0eac0e9803705f2069c005926501d6030c111810b08e60da2111c0930446002a20ac0930f9a00dc0059265011a163410680eb018623ba204c2fb0dce1bb418083b31bbe3c641fec46d20950d46049800b1d36088e932838683a7002c37a853b1a3e02ce29d856f06a1029e05381828127002c37a81d30e161c9c392809321d63b8c06982d70165024e04984090016074c38587250e4e024c37a82230f46105495486430f2a1ddc8128d0a85570af40c142238016074c049841526e61c9c5ba82d90556342a0e9c42921d6074c0dd916500161c4c16b80d31dc61bd4111816907fa32e410043fd8e260a6c20d4223885243ac0e991650376024c005871305ae034c77186f509764a6c06f86070c1a088c558820122963f441f241d3801610a416b80d31dc643ac04986f507fa074c15f81370a9a3a0404d44a98d46097e2e586e90c1a153446441d383a6097c21441d38852002c389809303a604dc23a849185ae2dd223ac2d722d218e40f2838c83a710a416b80d321d6002c37a81d320ee072432487f713460d52236c6f508da00dc17c81b9028a17dc305823888db08ec30282308853024c60484098ce64b8a093c2a90b01024e00586f5024e43ac77180d305ae1c4c049872725ba02ce5758cb9064608842fc8ef68127002c093871305ae034c77190eb0dea024c87b80b30812471c2a68aeb19723a22204c00b024e43ac77180d3012602cc389829b85ae1bd45758cb9196d02ce16b87130dea43dc25d80df069d024e09380d31dc6002c20d8093024e0a6c875800b08121c4c16b86f509764a6c749864721d6069c214818303d602cc43d4429a1d6034c77180df00161c4c16b8429071e2ecc3d64429863e48cc1d644098016049c0698ee308360b5c558929a83df001c61181ef0df63b9c9fc8b088537049c0e9829a871b4f1418f429b824e024c12fc38d21d5074e8758c5b0015049e049800b024e1c2c392825f0536) (q (ReplayFast.packedGroup 6 0x232c34d434386860d4423e859086a31b9c0128bab07861d6c1e7801708fa2adc1458349a6e61a6a1a1c02517560f0c3ad85450dce0fb4012433586ee26ca198c5cb22d612c40b342dd8e162c5a16acc0f18262f643b38b7285870a94a0842bb8c7e001c39a4193a3e6064a15ad1f31d32220460842638d2a112447a8deb1c22098c6a8427b83e208da0b1c42d09920f4a096c24f21bd044e5e38c5d15c5032e41c86c2815f104c2b4829b08d6109c9cc40a3930a4fc44c0409786fa0dd44fc40498c462612012c00b012e00cc02480af004a16e411682dc804b028c04b8025006602c406580af812e00cc0058049025a058c2dc822d034e02c405780a30dea1e449b98113001225649f889548227044c6a4416385b2058c8c940978146002c04b82d91d36464c9ca81c1044609ec0b18ed50dca1cac3108e9b034e15bc27483d5057509ee04b82d90016464c74d81c10146088c2a0816381d6030c6314097812e088c4658d6116cd025e04b82b504f5025e11180a326e61bd40b185712116025c31e8554812f1bd4051822302c615c48458096830b002c00441638446028c932800b038a14bc0b1894f129a511c4a84163814604b40b1876505f9058e09680a30ade037c0c284e902c604220c2c6ed17c9058e1ef8820825b028c2a082228147028c0de93950dda0b6437382ad056a04b2084c4d91471028e0b180a30f2a028c0b182c30212002c57981851ac20b520c2c00b07262bcc0c286f500120cc4465869503fe07040758ebf17121c2c1148dcd1c4e0d2433f84948663241449d892f1b36260a161c0a3051604b60b1812d12b219fc4ab40a382c6028c00583968147002c05182c31ac2058c57982d5927624bc16a8af30012241449d923f13050c6617d86e717ce088a051c16300160e5c05143098cf22a6216ec72b0f21028e0b182c300161e4446580a28587002c29783870a7a254449e892112a60c6445f416382c64e540de86ed0dce0b6415682b505ba0c241618386863712941c98009129a253c00f83d91c3d0c262a6937316cd0ad60de82b50c724ea216ec163272a0b6437682db0c6a039c14d8ab4855b1bd40198f83015e009a145c5450a9a1c2c5f3416385160704156820505fa058c165c0eb018e030c341420585b23b9409c8204855b058c11182ad0c7a45da161c8cb16cd0ab60b1894f003e23d44a68b8d117d058e0b1866d0446426c31e833482c70a2c0dc81c1156a39140d3800b02c60a6c8c980170b9639142b4842d0f62164423f848307a64c742f283d5055a08f422f872b0c420aee4118e988537005c2b4816f885a11aa0b1c00b051606e40e0816305b21bd47228ab50b961bbc3858c0882c72ad40b182fd0dce172c21689c682c72ad42e58e45034e1bd417c81630dde1c2c003863f072606140048dcf092a4fc40b789448517002c17d86e719622f9c3c8427b96ce09de00593730f2109d616594c084cf371c6e886a51b95088e00587908437093c03d420da49a4e7c63342058dd606d477241efa3e631aa0ebc443003501de15f91af00ee05420e9c4790cd507261d7821d063906d621190de8343172c3354197970a157a0b8c42b2231051e9f88c4100a62892082c3d918a5034e9cf80be81a3075c98440cd971e026e8e8897e81272bc46358bd724e22e72019cfad009a00ac180402785020a2433881a08017009c0058e77004a0eca013c00b06023da42d5400b8016009c01980931f0e0bac16b90eb0dea297413d827d01a22eac3e68bf7011a172c2c68da926f5024e01380331dc6024c04d876f0e95026e04980331dc6002c38982d701a643ac37a809b233e2f9c83b8dad0a0e0c8a04dc03300161c4c04980cd004e50c437a8ee321d61534082809b098636b204dc03300161c4c16b80d31dc643ac37a9169057e11d40dc838d0bda026a082c00b00661c4c04980271dc60b5c06990eb0dea04140e490771b5a19140cc83230a320aec510917b0d6e1f12082c02700660b5c00587130dea024c7718bab22d213149598147027a158a049c03301a60b5c005802728621bd487581050376459477180db02e21a8c8d585cb0c864b7404941058066034c16b800b0e26009ca1886f521863b8c06d90eb020a36b483b93350dd20c8c28985191dc254640da82671c124c046848e2d0126080c0c5866f0009041601980d305ae002c389802728621bd477180db21d6069c18184f307360ba40f98bab18b60ed45fb90f72566172c556925f0d2a024c38b92dd019a08ac110837f076622ac0bc808d08b611240c9833d0fb61f7c7968f330ec20fd408283f91aa9064e61293f1185504166698f0319e9024e34a95190a9a06d400385e28067009c00580331f0e499437a8a5d0126034413e88d681a31bd47c3827b22ea0bac16480b701524dec99785030a1636b40684093804e00cc005913f17561f3400b84c5011a04142c683ff26f614b424b8f5d0dc60f8c62c4033804e00cc049874b22ae31ec0a387868127009c00581931d2a00cc37a912507c64b840b880930032005c00984c50c862a84545840305b20edc62c847d27ca1dda0c9c03304b2009c091800b02e2005c009838705b22bbc74d938b036a54642a6830904ce3be46848e0900e2080c7b78d5682e32e9c0dd81c3173d024e013800b175606f49ca82b10f96006400b84c52292) (ReplayFast.packedGroup 6 0x86e8bf80e7036a11540f082058c7e219a0ffd0eb001107c600482d705f607c40f28c5f0fed07c600482d705f6069c77180d50016204437c80478e3e223442585d723a21b4c41584d3008d078e005800905ae0bec0d3881103c61b3437d81291f25078e38f8ee7111a212c4d2939f025106f60de86fb14564f020efc5bd0259076e2df85f2837b1c7c446884b1dce21bc9cf8a2a834320449e0419d8cde43f20c2c4d9160d058e95e84a2812f025c0b18ac2830315bc2db83e5086631520b9d1ad07ca471c90691e482c7025c19a415987ca162c2d289ef0d91055e2578c48808f2b6c0238bea829f31fc931410d89ca043203dc15700f5019e0c28066823b127473f95030a71043645480388213053c4c140fb8a5e43c42be40e5830216ea05cc0e71575024e2de8f928123042407985a5266500fe94489d880530f646004025a89e28f2004c03f0dea002407e803f004a15cc37a8009235e00a40d3800b0f2218f46b08be703f61b9c17e80d50a5e118a019cc5113ea48c462740298632002600482d9004a00fc9ca86f5005230245c881db0cf100a60048025001b03c45d54009804a2eac0148277007e009437a809124ca13243ea80fb001218d417e86790dce108476a8b550776169c610400984ee00fc048926509921bd43ea8013003200a40058393001200cc0d08725034e06f43718679023a1a5404984491c4a255c4ac86a70019024e34a84491c5100ce13b8029012200fc932802501ca132407d80190ae600cc9ca81bd01261b9c1f182ad017103ee07d91e516a902e626483bb0822109c159823109c205042af857b12ae205c4aa4033801609dc0148091007e499437a87d5004a002400b84c9021a0ed400980190d2a2bcc1c9859302460ba40f982550cf210c4210840f19e210340a0813d017208bc1138e65045a00cc047815902c6077c0b9819d1b7d077e3cd87990fba20345c98d9f067d06761338dc71b8a48046e441599b5e38947088dd108ba37c40ac8f2482c736ac6d38d97033a19341d38abe817319e40b182fb0456125c05c808c82c70be4131411d8896077a048c27700521a540058af307262da415d4029804a2eac012802905fa039401f822305f62e4433783e324ca06e49ca82770b96086c0b14029823a009413b86eb1756004c16d86ed007e078c0de82f9040a10b4014830704360f8c1c64029804a09dc5d5803f0ae6004c0f181bd040a0be431f80910bca00a49098e5b0471078e08e802504ee1bac5d5801305b600fc00583012292078ca3181ff040a086c297946301aa0f8c1f0826883c7078c012411d804a1b9c08e803e83c709dc5d5801305b618fc0d0c1f110cd024613b800b012106161b7837517590476884858917560f241f6403f804a00fc16c8bab272a0164078c11d0ada13242168562816713140784091876e00cc1a8403f804a00fc5d5406795660dac561403f8016009401f83970f2100a60148e82807f00fc048802500ce09dc0c2931d0892002c1c9931d0032024c71480b30c46255209ccc5119fa2f0a033c00b030a00fc048931d004a006404982770c4204e41f0833100160e4c012809304c6019c7c18274812706f4143409184ee024c1e08251004a1d6c00580fb0796006401f81a1030a02449ca81bd04f50246252839308920f843968e211c4a15b42b187e903c6024408794770db1068604983cd004a03ec00c803f034109460058025012600fc07d839104a2002425283930892007c7124251879a00640d04093804a0b1404986f50785024e1df831b058a00fc012800b0eb60eec9ca82fb05fa069c06a825101260b5439483498dca1b8c1e942d5872614bc2a2834309e60024224834905aa388c71083d9083909462e382510445024e0058af304da2da41c983bb1c424e5417d93430cbe024a1dfc2c5004a1bd41df83c381320f8c072863515b10efe16283910c420c6c00583bb272a0bec0d3800903270f840c943bb8dda344a1c8c63b044509ee37382ad04f50d260048348863700941e1875b00160f0c18d434987260f8422482d5253e22047104331834e064a162c019007e172c21681a18cc60684338824e84d30cc416a42518c76464201fc0251756009401f80fb090200641e6825104d2088c5f387090d3909a61df88250721094601f822309020d2207dc3c9175500fe012825101f600fa099c749234248e4427928c807f0eec1288025026600fc9b98694807f0f3c01f82c507d2006400b83c7025a06f45408269019d0f3e4c683c597560b762e581b5827206d2099c3bb004a09442bc86f521161a541e7802504a20b141dd8bab078a04cc16e43cf804a2eac00c80130b8e132c1e943bb804a094407d80251756108c24f4251804a088c12883979ac22f9c37382fd01ca0a2a16ecb5509061642128c223004a094416e83e301ca46fa16ec75b22ed094616e802504a24e540de838d22920f8a128c2230c760edc16e802500160eec1f1825101323e1407285531d2a0e5c0aa43bb8c42002c16e867b004a0e3417d81a700120f847c986cd24810ede045869a872f4b0c9138b54871b1bb437583d317550e1e2e5839086a31a6c5768bb485bb00945d583c30eb611f400582dd0a8a0d421a1c9f5126e478450789cc85bb1bd4952802517560d0c005879107860b721a1c34308fa002c1a8c7911ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x88c1138009097a0a6c06f87d2812300248b2809104460354023800b038a02e40798de68123011c005800922ca071404883590f6e088c06a91a118290246005800905ae011c11180df01ce28e4208865702de10bc21381ff034e06d410e82210d3a0244364800704da34bc616416f8ad200240b790ea804b0094a358a7e84ab002416b8cb90645089e0c090ea83eb0b5c06f8c351a9607fa0d2c749109e058c9a1939f02090606386817785ae32e46a58322820b04146224163910e1d24418884f0bb21b4c2df84d7189d05660b3801a82971ba42e59256828710bc56a8a38821b34e46ae800081af3a5c2ec920b0b7e319a05cc0b9129501f603e8bfc817324144b188cf114e25f2049c493114501f658d8bf917d215445f74047808e45940044073803605a40608526806322dc0188100808f002c05c80470c722abc004871103ca5022023c0d700121c4c03991931d360b5c0238eb3018607040dc801b0dea4acc05c807d2212257c1bf91fb10221c5c049856907ca03ec9df407d8e260b5c74d91931d66030c37a836700b2050c5868297252a3f442c6832313de088403e403f807e157206bc009017201cc37c804705ae3a6c0dc91931d66070408780d5034e204400580d7286239142b4810d019a14bc8dd83d50bb621443c98b0d104614bc2dd816b026a22fa094c56915aa30d40c0822103ea0562086c009008e01cc74d81c10372035ca1885691c8a1be40d388110e2e002c54f854b0e3e13a49e0888d07aa454c49a40d7808e002416b80731d36464c75980b90e2e024c1b3805902862c345fa80d681270024039804705ae1bfa039c047001202e40498073021a50c42ba87130ce60b5c37a8ee301ce037c09493a320a6052c1ef92b308ad052e00d863303c2058c3ec41299dc6037c2ba94310e260b5c00587d307be48b48758a97044225e2086c0b9012619cc81480730126011c00482d70dea3b8c0c8822681cb4acc0bb40cb844243aa039c0b9012600240a594310aea19cc023800b034a127409480e50196039c08680730ef1032e00494310172127433980470252002c8bf80cb14361a720d2c0930012052c02387170a960b5c77180df04aa078461a86e30372069212ac0e70bd211520a5c0b90126011c38b800b04aa259424e857102950956023800905ae0bec0d3881103e31be4066c71f111a212c06641638d8208c208ec073023a04a6160816280e701cc0548162812700240058129286207140f8809321d508ae2de916283e307c400481290a5e002c02394310456071440881ff0372070472291bb07aa52fc7a58c2484572a7c0f8c6f9001600240949431038a20447734129808e002416b800b0dea07fc0d381b902523b8c06a81f1045606f455c422b8012011c0ff81a7102208aa0f8c811068650d20ded28322964422094c1ff034e011c00488110e2e0d6437c812882971c5c2978b1b15fa1fb42998a190b660e04343823f0af64562094c71f111a20ac4258b8f23a2315c61e92df1899011e023819d0172011c3fc81ff038206e400482d70e2e1bd425487170172011c3fc800910221be44b2871f111a002c37a8a4910461d4a075c1e3044208741e281c103723b8c0f880ea808f07fc0e081b9017219b4004814b03c6011c0de91932906037c094425194b60d920dec1ff008e0024a18814b03c602e4336881100160714a418a9f2781011e38b800903fe052c0f18359037a464c06a86f9034e2044005804683c707040dc82d70dea1c4c35183230b96040c31941bd8e2e0024408835900160f849e0414b83fe07040dc80b90cda002416b81bd0296464ca418ab501be172c94d81298cda15a409487b10d1e16420a5c1ff037a002405c8e5b038206e477180df029506f60ff8221001207040dc80b90cda204416b87170dea078c8c982510d46183406183691d7a06f2128c3e304a1078e37a81ff0382002416b81b903c61a8c110821d01721c5c30681f19dc61bd416b86a30b9619b40f88cb504bd078e05c81ff037207040f182210012204438b825186b215240f68e2c82cf132c0b342239dc600220f1ceb507d64fb41c341bd843a088436241b5872a0c920abc60d036a006a0a5c01b085a052a094c60d053a006a05cc00b00120b5c09481e3001204a40de852f05ae055c3898ee321d606e42b480b88127069c40882d701264a6a0abc1ff038206e40d381bd00160024094943110462044722877f0a5e46ec7c985bf14ea25da05cc0df01ce1bd400d8eab017104a600482d700161bd4094871103ca2abc2e2839f18d21f92094c0091022002c11181291d36069c555822a825300240058811037a055c38982d705f6069c12889a5045e04a2128c00905ae088c40882fb034e08aa117d3f128064732115d1f31f2616fc4bf42278886173c941415782ae3a1c1134223837a14bc00482d700161bd41118e9b2326069c0dc81c1044e1a8c0b485cb11921832113c71716362bf430b82c30fd9088e0de800910220b5c00586f502ae07fc0dc81c10d46172c5d586f50016002440881bd02ae0b5c0ff81b903821a8c2de800b038a069c00488111f2507c606388c882af1c5c2998b1b15fa185c3f68b450d02055a0b7c1b9099605bc31941bd80120b5c00581f1037a078e38881e5155e1714a5141bd83c607c474d81a7001250c4408800b0379) (q (ReplayFast.packedGroup 6 0x83633891bc840f19b4a4141ff966e0f645a141f5a4fa52743b141ef87b20bd2030c08d00c2157424286df1d810186215806083c7212c8cc92e50bb629cc0d68ada83af27dc956403392260cdc01941c5897a1d8c883819683831ba456b41bda7c2246206fc4bd0ad2037c4ff41b985be0e3c4af81b50dc64a6a0dac2df071e47649918250834b28b419b88ec833b03ac3b14193933a1e7c1bd85ee83030b841854145828a006c37684030a5905de2c8928909061b1a0b7c4bb230226dc0b74173a4a20ef425d853b02df032446480e882db0e3c12b416791be14dca64851e82af532c48640bd817a23a20a3c9bd271a2c120a1c7ef16010506148809f02ba3c02094cc9714a2291208ecca3120e28fa089cb39165104260bf90ca81d7032421740e781ce0dec1bc89a881cf2a241be89bc81cb26ec1be837b150d037ea7d8196806b22dc01a810080fb002c03e40d7886a0232065c5130645011e023890481871714a7040b38ca630da04bc87f2499024e74990fe812347445e8407d80fa0ce464c407d80120cba033c99513260d1c4c8405589721d02017c02f05f606ec55a40478da223f2019c8e30a6a2382006cc4b07b230ea004c0090066003416b86f503ca31c43fb4033801a0a4c004400d8dea00cc023926500aa2eac00682d901664e5403e400d8066002496e8033008e1c2c02a800b001a002416b90eb17ce45941e281a70c42088418f837f032501560ff800900aa00cc023870b02ed01560198727008f00cc023800905ae3b8c87580db012d011e004822300ce0154023406780661c340fa4055806600247708541044d011e019870d0a8a09540658d3a807f15c48454033801a1bd401982d90012459487581b9038200fc35180470d42183413240478066002487586f5007e1c4c0d39165001a011c02a895f0ad60dfc399867301450156019800921d607040dc86f505b200fc3518ee3034e45940068047033a078c2f5821d04420da41b28ebd06fe028c25086c8807f003437a806714920024019916500ce003433987f921d607040dc8ee305b20154759856b0996030c5908421007d019e019800922ca003437a881f00660024875916500aa011c0d3836306fe028a02ac00921d60704771800d033a0b2a019c00d0dea00cc2bc809100aa002416b8ee321d61c4c07080db0372019c3398093137e153435191fb256643dc07293fd08ae126464d409381260032033c00b008e037c00490eb034e459403380d681bf00cc0049165078a003202ac00d0066011c005800922ca3b8c87580e101b6069c0dc815700aa19cc0498bab0173132c210913916aa0504944925c812719cc41f405584da024c5fe8bd715e231ac503838100a9024e0498ac317f22eb45fd939f047e46a48a6409384da024c05c80df18ce281c1c090d681bf4e7c4248e4b168902e613680930702179c9f8823f18cd024e5e98ab30126188c93b8c4881230034618803381be00cc04881ff00120b5c17e81c10e261bd44e04091801200cc06f80b922ca003407590ea8067037c05c800b00124594023800d01ce088c06a81ff038202444b28032812319cc2b8811c80670714450882d012200cc4a5838122d6512436b811281cf037c00682450445037e00681ff0372070411180df03ad02e6005800922ca071402380b903fe069c06bc8a1109a001c10681ee817300341118245001a00248b280df01ce18340ab81b90435024e5e9939f17ad02465e18bc7239e2f3a03ec5cb00b1003604882d9272a3a6c03e81b9040e01f4006809180fa002416b8ee321d6036c0498097233e002c004807d21d63b8c0499165286202440d380d50a5e0d0c96e81a70c420ad2049c0910012459403e90eb034e50c4023800b012500ce7e6803281271edc03380d6812301f437a809100120b5c77190eb01c2036c0dc860d0d45024603e8047012202e4004916505ae3b8c87580db03722eac049842d070d024e1f182290a8a05b438680931a7502e6048807d008e002c37a8573235e00248b282d71dc643ac06a80db034e025c03381a4812f1c343928093844230d2048c07d2862002203ec09105b23a6c8c993950382024c75985eb0122002403e87130dea0b6474d81b901264e5453891fb037a464c06a8047001615a44eb80968127024416c80091d36070437a81b900fa1a8c389919301aa4e540d380470016078c3d485cb043a088408f8ae51bce0da41bf823d1d7a198483e89b125ba179c0a3809280fb024474d82d9272a01f475981c1232617ac04882d9272a01f4004919301aa011c00581090252207404bc097017104a604882d9272a0c22084c07d01223a6c16c93951d66047c0048363232615a431981c10372132c0d3804700161bd4184881d012e04248d9843710da0f5434e88271d310426586881d02e60dfc08f84e502520d24208810880fb002403e881d00161bd40488745008e0b649ca80972326035405c407d828600240488e9b0382069c16c93952326011c005818101aa17ac1b48365047a0dfc03e41438dea15a48d780911d3606e40e0919301be2ad40058143008e0b649ca80970c1a069c37a8173000e1dfc0b34093812e28a4622809315e1050e06f8e450c1a27ac004407d812e01f42f38985054a395a048c00901221c3416b86f502de088c0a181ff038227020b7c0090122) (ReplayFast.packedGroup 6 0x1dc0228031066e20ec03380e523b2531411e891901d602f2072c0a700a600c487583370285019e19b881121d611a45ab91d9298a08f448c914d0cfe218404b887704124fca018c081014e2044875805300ee01140728987068e044c1bd819d05de26640338031091624ac4cb4113a1d6261c07289891496290c1b88a3b23b200c411e891901d74534a09852a8103029c8758053008a03ac0c9838f010210ea072ca4506f62652029c077008a029c875815b00a6204419b8b2f066e1c5c32484a5022646941048df280a7056c19b8045014e43ac0758b23014e2044875815b066e0394450884d150a26e40d694a700a6146c48c415b80ee236a0a7cb35066e29ba072c077008a1c5c07280a721d60d4c40882590736056c0a7833710221d4c9e08b2f031e2caa0a7c25910221d4c1cd814f14d5063e4568877035627520a7c8ad10ee053a0adc75310ee22b40ad83371229056e53c814f829e2392072c077014e43ac40888a1109a0b6419b88d104f22392053c0770a45027e004814280ef01dc38e894d0566027c1bd88be813f056c07280a70e2e027c3a9887705622564604852b03ca255c118911f1999056e0538717013e18fc158818f047608cc1d7911f0502390c1c78f3e829f1a044ea8c8527aa09ac92340a7801220ec4a6804501ca002404f8077014e1d4c43b8887103614bc00f8959153e22fc47a924913aa10f429584bb0cf6255420889570c560a5a072c04512a5027e02280eb001220ec47a8749109e01dc29780a7013e4ba41ea91b2813f01dc0048045014e0b9c48c8f4b07aa14bc0048913153212ec2294077814e1bcc0fa809f0c4209c43168077029d027e0fa80a703e601141cd928f1126222c3aa8e4b013e0db41bd8379118e039410d815b1416276c50880311411056e1cd837b06f207cc501928f112a21144458e4b11261d5437c858329e6149407f815b04c70a44787421ba51e225442288930eaa002439f859d134d0396053816103ea027c1bd837900120b1c4f8409fa51e222c72588930eaa22340fa80a7001207cc1cd829d013e039459d826304b228440188918813f0a749478895108a222c72588930eaa223440a86f903ea00240f98045073609cc12c82b10436192c0a79311199a11a4132805729e6149424585830d0a4474220809f054e0ee420c880d0f8d0a7602280eb03ea09ce004883a83eb4f043128273102209c400482c103ea068633681a084e709c44088c330012092633681a11655089e0d89434834318e4223418f856219c45c54089856208c41408089075e0d84645414797fe14dc60140a7828e0acc0228717014e0deca8b88cd1182201446140a78e2e011405388112a324f020a3c0450e2e54640a380a71402097c15941478342029a073c00901ce0ac440886f90caa051a075c0eb07dd053e00482ba814f053c053804500120cac46a8925126209220a7c0a700120b040538009008a053c41d82b10a3e1be438f8147111a224c988884b0eaa2464113890e814f029c0c7862104e219b48c5868d03eb1c5c1958928831f029c14e80a7008a0cac49293c0814f0afc053862104e219b40a8918b0d1a063c310800901da2ed4119862520da390c54781ff030e35ea053c009008a07d441d9169014e0fba0fac009029f011428f93c0828f1c7c44681470fce098a022c04521d60b140fa827310221be416a833711ba22d4474837b110e22843a98831109a2fcc9f0820d11be0f6406c814e84e7532c48d883b11da234c48788b90e5a0a8c0d6805b0f8609ca0fac2c5008a1c5c165804521d60b5441d82ad03ea15bc1628811278214bc4088717117e253447a829700b606c437286e90dda3514a6b94a285ab0114875890c855b0114875881110760b52073c2ad01cd0b1602290eb058a055a16dc84b22c50b1602282db102243ac16282c7121a23d40d887e085b70fec1f7915718f605fc1c7808d00ea126c00889d12196095a16cc8d3122e490c47642d5921a228447a884d03da4ba2165c2b1228e1f341c782cb10ba08c2165c2b1223e01346668c7905010b1e5008192858b0afc31c8d62858714ec50b42c18c5a235215dc73f27f6122215cc00b023901160228c328567002448642ad900a039214ec32b06f622ea0c7c2b128322a4c141407d8656248a022c2ad00fa1884138818f0b8a1a3414e8044831f0ab403e8717031e0ab403e862104e219b4a8d90cb23150ab615c83ef01ee455c88f815f02fe0c0403a811d0022268214ec2bf0c721b243e685cc80fb01f408e829d0cf601f441d899b14a90a7603e829d02390a960fb818a853b272c14e8009107614bc1bf87cd054a1cc42e692590b650a9615f87cd0b9a1b1a14ec009053720ec9e0429789d626dc16384e88527002468e42118a760842143c56915fd09ee00b8aca830317240c04277897e1e7213ac6db0c9107e606e81f884d30ae453e42678f1644a2031c0630f7e1eea132c88d11260d14131422384462cea131c9bb271a2c0a0cec37b06da262a01ac573107a0232018c03500621d8a075c0a722ad009625e80eb004a06720f7c84b03dd097e1bd836d11790836379820c84ab4ed43468a46848b17144fe8401225108fe3798577227908a691b86411b6d086e4258919252e1704430821b165d089ea6e82230a562d02111cb57068e2d1a10dc67f0c11))) (q (ReplayFast.packedGroup 6 0x1960438065028a19d463d84a1153619ec1bf88110e2e04dca8c8ef0828b021c03291570cea2804158814500620fbc0a68c1b21c20924069414580ca18e403b80870e2e051c2a6827b1022145c0a2831301a1051638b951918f60dfc8ab86751d46391c0a2414782c201920a2d40715350196043807700121c5c31f81e509a201940758677029a06dc0df81450206145c26284031f760f448ff84830886475c9fa8a80828b06dc31f84d103ca1c4ca0587f727761b8417181ee81d71c5c2a69519028d02be074841280cb021c38b863f00ee1bcc25d806509a20794158814d046219c47c1835504ae0a02032c077010e12ec38b863f056206fc057806502062a2c379823480cb15dc0df81b709761bcc31f81e50e261fdc9dd82e31abe03ac0a2840324b609d429481f91d1a05e403240af837e12ec37987170c7e0ac40578103151608d685c83ae815f12ec31f84d103ca1fdc1718d5f1d5202ba0f7c63f037e145c0a2840304ea3a34221817900d2017a075c63f037e145c0a2840304ea3164216949080ef01dc0f7807701d601c433b80090e2e152c04382b1283249fc0db81bf03ea008c11a863f1402095a11ac4d104ad03ae03b80eb03df2a9c04340eb80ee021c15880eb03de280433a9157062605dc0468357046a0fec1f7814d1e7e4384124c6dd086908d61108b1f020e0d2c5aa41ef8e2e152c54f8147894a0f8c0f6801f1c5503ae03b834100ee1c5c2a58a9f102218fc38881e5044646741bf80e324224eec1a5804f07ce0f04a03861e8187002460340778012204438b808701d619dc0a3871100ee0794268814d034e07bc11180ab8e2e0d6433b80ab0e2e0d6493580c284470794388940b170e041a0f7c6770de646f40c2c67703ca05342a582770e2208ac0f281bf1c8a357c85592110fed051e33b88110e2e18fc63d837f09422a6c33d88d906b23bc2075c0870012204438b8031034e0884075871100ee13440a38359017e1f348a3837f030a19c434980c2817f00c40d38811017d051e0048031037e06dc0a3820d0ade451c1bf818f0a5e077e7228296831f00c40d38185a86a12249e589e2828f1c5c2a5818481d700c40db808710221c5c31f8a010cea455c63d837f02c203ac3e68269011a095c24d806681d71c5c1ac8ea31c8e1daa073ce850765034e1108f3f07f502fe0739434815750d407589e2810f00249a4407f801201fc947888d010e088c1249199035607fa043c84b03bd01fe00481f30e36051c28f80bf154a1a042df80ab12ce0f640f7807f10aa21dc45685f327e64f546428299010d02ae05f86810916063c924884b05de034a028c0090e2e25949478895108a222c72588930eaa2234415884b03e609541118051015608d459b42558e2e25940efd3c105de0bc48e881df12d109265a381ab168504be37c88110e2e259438f8895108a222c725888d10c220ac9e0824904aa04bc0d38283047a246c4088b2d1232531411a846884930bbc124412f96a62d345a189c30afe04bc8e7425590221c7c446884b23a21d4c5c789c306e22464a628b0a849320ac42591d10bae1d4c369837b05e2134c509423598da06aa073c0091022122411a80e713ba0bc40ef423588d208d429a84708457005417081e1186900e61f4803915c1086e212866f052903c607882dc840f15b458f87b0804701c433794190af2008c8e441f584ee31ba0efc6f9251e3b9c3ab888d05de1b4c8e541cf91422fb47c941aba51e224c3aa8859111a212c37c85bf23a24b944ea93f90d0217cc2f883f31eee105a0d0c66f083e068c337841f08ee36420adc4071cc611fc9bd41418af211345c0412987ba0a9c7a787fc804705e433b80712832023420f898d00463eac98e8b0e823f04241a741178ce61fea089c1af1231042600c941a81574e0429280ff29e611bc0a04063a70253cc29280ff0b0a098a028cb4b1682014459a4061897a00d2021ce59253900f601e8af2808312f409b86f30cde45cc34187d50082047c73d80ab008500f601e82b880a74a3c4458e4b0df246dc9d98b14807b014c01e8c33001215ac33989cb057e1ccc36f84a100c62a6c36586390d3a4af4241848100c103ae37c928f1dce224c1ad848881cb064c9e040a7927e19ec340915513e5010625e80411d7102062ba84bd084a073c23583d5002a077c2ea405395e6002c029407da3a213f4424406793a204248ab405380ce014c03e4067921e014e3c780530c4a019c1958b6b006230cc19582710c4203dc0e381a116f1019e58980530c62189413880310e2e019c124942080cf18845268255038d014e56980530062069c033890d06f60cac8f98b7a80ef18e407b406780a600c40d3806706f60caca1a8e991f26228429783d507b21b5476282f701aa01dc5b991891c8101de3598b7280cf014c033808100ee20ec0b08c3280ef01dc57a8347025101de01881a7014e01dc5a983471685029e38b91d1109e224c60b928e8103020403b811c810300c40d38f930b7e2caa03bc1a11865019e033837d00622a1408e87cd0562451c176811680cf00c40d38e9907b22c941038c3280a71db445c4045862208ac94d4031806243ac0224031a68e00c449e40458062194c018871700122e5a018c07700a6029c8758031008a0cdc487404594820dec4c840318102029c40890eb00a6) (q (ReplayFast.packedGroup 6 0x3b48a3837f01a21f3407b803b02da0a0c58c81a70ae21ccc0168c9480774d24158803716a2009c9a482b11f0e204401b948301da451c1bf80f7034e00b464a913d0ae20f8c0f68d8e805b177c9f88186804f4d244088027056200b401d867700cd00ee9a48027056200b40b3803701ee02f414f80430e22204458a81bd11ce4e6a016d349004e0ac40168577006e03dc05e829f10221c5c11f81bd0b8219fc58a93f301f60b6c43b402da692009c158803b005a059c01b80f7017a0a7c40893c1162a01fa01dc67704fa00c2016c6f3006e4d2407b8027056202f415b80430e22204437c802d0976024c018857506aa00ec0de805306b619fc29788b10e6e4bd413b89b70af601ca01dc5750e2217144738459015d00b601b934901ee009c15880bd053e010c388881100664a3c58a8893037a1d542e293f30cf644a47488614804f2044028802d004e019c067927f26de04240ca91ff003600ec37e4027805a4d2437c803701ee02f402880430e222044379857700de19c41d783b3037a0dfc1c7805322fa14bc01981a7230212ec455802680df01442bb86f3005a4d2401b80f7017a010c408806f097602541418289019e4e1c11e806b06aa02ac0de816d0cfe461c1d683d502be13ba055c6930489025625d86f30e224dbc1aa811f039600eca46406f805a4d2401b80f7017a010c38888110e2e00cc947889306b606f44738591097a0f948b98656805b4d240288043006e03dc037802d0cee03aa016c06f1ac653c40168259028a07940f985dd0736204438b830312ca151c6538e191c120a340ee87ab0f920a9c79a80951ba643846ab406f9ac653c401680f710221c5c0a2854b030a04ba028d349006e03dc408805100de02f40b38067251e4f0433b889306b601fe0de94c5029e050a037c0370086358ca78802d028a00dc02193491ac6069c07b84d103ca014438888110e2e088c4b280ab017d01460219349006e03dc4088051017a1be403786770ce20ebc01881bd06fe310a037c0372692010c02886f300fe12ec049803105060a240378355015e17142e38a8b02da060a057c4bb0de631f40578b6e812712ec37983551462072a03fc0372692010c02886f901ee02f43888811006601dc38f889306b606f42e280de80a3039ca784043806e4d2407b881100860a7c15880bd02fe1bec02881670e3e224c3aa868127e501469a48043056205fc2df803701ee02f414f805110221c5c2bb868127e621dc43c884b111e175494783d501f5010e0288043269200dc07b8811019e01fc05e817f0df6019c3408577012619c41d783b3037a0dfc9e590d70a5e00cc11e8bdd2301024e0218037269203dc03f8717050608a446d407fa692010c01b80d10476329433883af02da3e0c140405180864d2401b80f7102200c4028829f056202f40bf85bf0d024fcc43b88791096223c2ea928f07aa14bc0198c7702cd01469a48043006219dc01b80f71022014405e817f00fe059c04984f3035501fe01b934901ee014405e8717008600c433b8283045205fc408857500fe13cc0b081aa80ff1a0401981ab1c9a15fc5324051808600c433b8289006e2cca021d349006e03dc03f804305620142021c1a7102202f4084817f008614bc01981670e2612ec2bb89b7028d014603f9349036e014493f80cd004605b48a340cd8de64492028c037269203dc03f81a70736096440880510aee067433883b3019a12ec0e8918109d204f414341d18a5e07c2066c1a70df203320cec07f102209649a4803701ee0e6c87d8050825f129454f801f1c6d01fe01b934901ee06741588037269203dc0ce807f076604bc8a3418382064632097cea30cee06dc1c78183202647d405a84f704ad024e01b934901ee04ba03fc037269203dc0ce81bf036e0e6c12c881100fe014439787310ce20ebc1d98183015a391411c8317061e1bbc04981d1078e1ac20cec1a7102202f4444817f008614bc019871302ce1bcc8c484bb007614820bfc8e5066e245a03fd349006e03dc1cd825910222a64028c05109e601fa0b0c52f02dd033654f80cc829f0cdc0ce41479abe08ba0a2c1e507ee219c6af81450a2d03460f081b7046500ae432823710ce00ac831406584ba0344644403780ca051c57d8036818f1c4416b86f512e232e406387f7064217fc30285f929510196032871717e200dc0fc814722ae05fc046849b0d222742043c71305ae0bec65c8ef7064500de0a7816105ae0bec0dd8ee3006e1bd40f78711010e06343454161829e0b5c17d8ee3006e06ec55a94310dea27a40f7414f828e0194408871717e2455c63d816b06fe1be40b088df02ce20049478ef1112a19ec42289d1090e1284404814e83f31c5c32241ef8e2e0194322414780ca1c5c324406782ce4a3c446882b1096237c37c880100ce3b9c177890e810f0b5c37a8711197225c43fb80c70bf21bba03bc38f089d019e46f814f2656175c36984d305e2243a032c81100ee01940a38675010e1f345008c7b06fe023424d858d1536019c33d906101a62f040a68517098a4a142978ef0828f019403b88110e2e18fc0f280870f9a451c1bf81470cee15c40a681bf011a125c2c684050b662f041e8852f280d051e1588f870f9a002438b82c305960f8c0df81e5011a16342028bc11516145c1e88c590d26127a0a2c1030fed) (ReplayFast.packedGroup 6 0x129400f8d8a80df177c9ef81868023030c03d856d00220afc8d783130dba035a008c0030066203c03780c3006601ec0048010819b10942b591730ac21b9437486ed28ba1ee4190407b8066203c4b28547001203b4001850f192201ec3368ed701071edc157407b8066203c4b28547001203b4001850f19221e8c037403381861bcc0a39373103a4b7438687270c4208ac03d806d010605b40668569097a00cc27c92db0cf20ac41d981c5027e0f549308280819b030c0a3872700f601b4386822b26e61bcc2ba84bd003613e40194083828e020c0614095820e3afc3c6407b828e030c0428147295e01ec0a3870d0e4e15a406f803301e60484007814a81074b740418727028101ee0a3870d01861c9c11592dd0c424dcc2bb87f302ca053c127807b012a0ecc3798009097a071441b80b907aa423c09b830f10e21bba04ac57704560eac04a80cd01c6288a0a7d2dd010605020a3c00312b5028e1428289032a05b201dc37f0cde1a6c0d18cfb034e028a003c009000e00ea0a2c3af05560ec20a0cb9516b5047e7c39175056236a408f412d83ca1fdc1af940a823f0eaca6f888481d3157458f810706950396004811f24a20ef402080e8804b0184108806d097a0024012840f0f9d01b61c791470369006e25e91610036065c1ef916c8073499496e8f870626089406e80348047001c31f8d948023008ca6682dd00220fa494580e50342404c8b4401185ba19bc212801100da04b4945925d0dd2045c01c85a922e50256a66820723ca164424180cd012a0f9a09bc785046101861898060825f0c4c12e411f8a760bac0b940dd8e1a1bc437486ed0fc902e6a2e803280371d8c25e856922c2037400d842101720f942b1814125121142066c76301c6037430681588187030c40e818912aa256431187010d02033449e40c184160e241c581b127dd02be057891c80830b8c060804082372d943118b5e812f0bbc1bd8a27144a28a4311809682130bbc1b6837b27e22782081c65b16220dec4f340fb81f62a541b78b1081f70de41b68ab281e31cb43eb80eb96622eec5688a050362036410540e7896629ea037c4a507c6150c03740e5a51606840f48eb881a315fc12140cd8e920b4c92040c58d02492205fc57f0b3e3eda05ec7030afe321ca1d40af9f260bcc8b540ab818a122c3d240738e922284427882d01561d0c03940ab96ca50546294073989e50545af406f8f6e259402e8e2a80a7014425a896080a330141ec8c0e806715a4019404783ca0024a7880470461013e74c94bf05e62d7a023c621034e47cc0e7891880871d2442791d1039e2d7a01dcc290e92213c43191d0806f1c4437984bd153219e42e286ef05be11ac748835c806712f40cb402787423eda001c0730016009c01d80030a5e09042b38589098634f421b808c80630bac189808d0ae620f42618548804f01cc0018027102200cc01b852f05d6071c018804f0ade1bcc41d804523e6422c0de403780e6000c01380330a5e0bac03780370ade1bcc25e91b3233a2c1c4db834d002a073490d8030806f15bc37982df071e06e412883af211608740184033800601cc0138811006e013c9e08043107605ec019404583623b6201bc0030ade1bcc039802710224a3c446884b006e0b7c399838f191606e4022917528ba19bc0e48030800701cc0058003191a00ee0138811017a0a6a01bc811004e02ba019c8ed251e00ec4464003897a15a437980030a5e46744db803700661c4c02380c9069a357c95080c1270a13d41004047804e00dc02780030a5e46cc1ea807310225334023404f91da0cdc46840478a62242419d88d2806f12f42b480030a5e26dc8ce803701920d346af80c1153e05bc020c1e50fed00de001852f23660f548ce8073004e204438b94cd006e011c0558a8517c23d2c4804037800614bc8d983d5102214c4159400380e6009c4088003038e010401b803080832044001928f111a12f40398027299a01040d293c08083014401dc30d1211000e0398027102202fc001803781ca01040dc4003817e01cc0138811000600ec09b80371202014c4814037826e4a3c44684bd00a2246402984bd00a22cba001c073017e009c4088037251e222c72588fd11f611947db867b06fe272c4818c6d00a623fc0018900806f2044947888d10961be425e91610ad21bcc40887170a96013c0fa83d503c20d542ed8037034e46bc10240bf804e204405e8031034e20dc51886f7039a005407487810ec502f6039802710225334057c7f1278102ae06e80e30ad205c428e8885085a41f409e83b2812b093c2f24093816e023424d82c880ff0bbc178929080e724f49a48009139d01be38983bd24a203a41718103064607940b94067909605d456e92e880a3212c0ba858725d1010e1bc8226807712ec8b0868301e2046c28e40378e3e223442594e725d22462016cb5d1231009e013800b004e00244e7893c804f055c9a48027006e03dc1cd881103e60ac43e680d1228e3e1c1bf802d0cee19c401882ed02da069c01d80ed0086177c37c917d1f79010e1818d851afe000421f87c90ebe1eac7818d77043e0fe4660403b90224d24013914706fe0e3c0168671006e03dc33b82b11f0e063c2978031037e1cc406881de805b4d2415883b3006e00b4a788faf1ac500b6013934905623e1c40880372906)))) (q (q (ReplayFast.packedGroup 6 0x52404c8ccd045a0884009896100a22ebc2a88bb08027000465f8d811ae600841468f6080230424244400d800e0034004800326a603ec00894cd139100460018379299a26ca006c007001202143f84007800e000c008400781860034009800700c200c2003c013018600340048003000e008c287820d0049008e00180c3001a004c00387cd011a116c8a3838f009605ac1bf8593073600240f983030046221c450875311361e4c76288ad1f3a00ac014891916ca0cf44e491b70cfe1f6c09a81110e061d4439e402b97ae2f544f388f7026a1044087859680530ac410590af034e08f414186770595008e004891d0046069c3f58bba804719c41588ccd0506015c11e90bf22ce279a003c0130186000c003809b10d21c4c0da40078026000c061800d001200a406a850f24a21bcc00388a10e2207942e2884d04561f943769063287e2194310802305e62472014c013018600ac01484d1000600244508ec501d60222015c0130006030c006800900522284762884d1662079437980e50b8a1c443f282cf0dda0e7c2b784d105ee069c0158621010200da014c0130006001a011c71103ca1714a5186ed0de60e7c072822b09a200242ed83d520c603241a7860304620af412789ab0d26187a009c00d018600e4386800d24ca08ac0618ee10a8214bc96e862126e61bc400480290562451c02587cd06fe05ac2d685a70b62023489e869502da01a43a982b5115a069c1408057223e01d41188013061e173c20586ef090a12c420880230bbe32140c34023910e1e4c011813b22d6258447b8a14805300340618ee10a824b7431093730736002400180290bbe061c3a986810e02228442a9241109a014a014cee10a8214bc96e862124ca4dcc0048029006651240208c1902562c9a019c07b010500a6770852f24ca00cc01f944900524682020d449159100ce770854100124b743109373007e035c0198ac6807f1bc401f403383622c92006c003001a004640e895a801b030c02780110066000c02c82b100de2284426800d09a2010c0d3804112de011c267920b1305011e450884d251a0354099944507aa1bf44b14041834e22847628009008e08b432e80410092017404793a480bb22847628887106200248d08af907aa02ac59e40499692082c5e140438562033c02e400d8022000c061804f00de1d4c45688a1109a01641588033073609b40068049299a010a024c009009201ca055c56d24fe01c4067898d032a054c0df8c8080e72d2462994c3189d00364c28981001a20649cf404391423b143a98877115a02b400481f300e6041c1ec8043034e033c0829343167a02ac5df40ad801207cc5a48c53178652e462780ab818a4f5435580c1243901be02c80c3002200cc004937325ba3b848a386210a5e0dfc034806f0ea6035c43b82f312322ca45958b2f167219f2037c753004622b4028844924390166027801100060164037809b9136217c4c1893b130a09bc482404183ca002402091ff28b608da029d1d100a6076a037cee10a5e4b743109373002200cc004806f1142213405591f3013502ae179887312322a140988b2e810724645a38b4302622a22037c621001207cc18188a10ea6008c42b88ad01560f6c1eb916b0da61b3c25b84491f2621cc39c874d0be5013e01980090006013c40e850f01da01bc041408f841624ea044cb491786225c56f406f8012207428780ed0a9a546464886731dad013e019800300de023c061800300660044037804f00ba4b7402586211d46023480980ad01e60222027c04f011f4dcc02e404f8012023c287804e811f002496e8ee10c4214bc04785df2a22061c15a813103622462047c023015622044b083d9184e0984562406f8066002407680110186000c057850f01e20964158867700de1534a8c81e50bba0e6c0f98303192235d46c1828d03ba1eac3e482a71e6a023c6b2811b91221cca083c107297103c600880330186000c08d84d1001202bc2a6850f01da5464078813904a635f208dc00300de02be004937325ba3b84386880f0c4201a44f680af0bbe54440c381311f7902be297856b091e4a4c2bd8887106202ac26984490d9e394a034c2b1228e19dc84d804b014601a444840ab964a01ee0e781b1158d008e8d08f4b297e3132008c0330186000c0088023103a0afc336854d00f60c4c8b490cb0d8e128404690a722624ff421a407b903a0024076850f00f6020ea8c854d010501ee40e80090a1e03b4a8c854d19221e8a011c011018604bc011400d930a26043a193d5001a165431180c480bb54642a687b707c601742528e2a809f2284426807b124e2a343118743001a02ac0624049930201244c085bf009e133c26680ae820f046c4508ec5110e20c403985d315f103ce0d380d79d323e4c2df805080a70bcc1c2403b803e37b2011c0110066030c004800301da014c287802301e6035ca6284c3084a4aa4341808d222e04b401d40f38046531415880090a1e130c076871301e60eb475184ab2a32153402e8d928047002428780ed020e134401141078012143c26180ed01ae15ac212917308d652043de40f38d06445ca7d832080a7030c9b980f300660f8c00480ed00a60512079c6f10f45035ea8c854d00ba12946c9407b8086058ca5c83d9187d01be004850f01da008ea8c854d0045014e1bf805300de) (q (ReplayFast.packedGroup 6 0x3ee47cd40218ea6298c534870317e5003e16b801f001e0bfc08a8ef71869007e16b90eb1dc6038406d90771869001e4a9801f0006001c3868ed50a8a0b5c5ba82d70e1a1bc48758ee314be03843cb90770332032a003c007003e00443868ed528621c9c49e94f90ea622b4420852f00420a8401180271189008e16b87530fea0ea41bf80b90641008605f88fa803f001c00ec0130021006e52c80bd11c1005e471894306662452009c89f1279003e0c8800d83d62f2c61a40078016008c007800725ba0ecc35e86f125b5001e96e800f1d9e008c0038003038e1bc4990801b0e4e00740098247001a005c05d801e802f0f8c0f68016801b000c0e3800d0d7a4b6a006c3af062a003200ec01b0e4e4b7400189ed0c4228b400e824705690076014824703163d2a00dcee125ba000c9908ecf038e1c34378854511b643ec04a86bd03820ebc012800c801f008c09180070006071c96e8ee10736006c01583b307624c2c1548699059202dc0548011101e13cc3218013006200749678f0d043211442618559231e181400783a300421184016403189e6048c2868511062a37bc00783a3004200b6050815d0b3220d2009c1ad002500ae0118007005605e437892db0cf24aa4046402b9dc2006c2a24029923206c451b401b8006008c00389ed25ba190c39381c70de2094c0c0857725b6006c33c4023a5ba001c001862113da00540c991f312ad007e38686f1013a0c7200ec3e303da00ea008c00311b5001e37880070cda4b6c003866d25ba021400886b7034610ac761401180220eca00bcde3042a335a008d03d00064c840e3801d001a001c33686f11dc24b747678085002e3a8c00f86c70cf6000c990872701da192c0e3852f0c420e6c38684c3202651ec3d183e30316078c42a80232a22061c0088cb30e02076c6ee8d3f1fb6378a011c7b31465007e10980b5023500760018017000e3b3c38686f109864c3200bc0070cda3b8454c8544801f1dd466d400d802e007a003c003038e3b8496e839b0e1a1bc400681230fe6129400285c5000e00a4393802b005a4c2c01883b100460b2405492cf01de0074007846707c6062c0ec4031817605e418e90dd1fa500b62e283b302f21a4c623808c805700a400285c5001a000c01582a9011a09340bc830f076100ae014800d076605e412e40298de23b84002800d010a1c342a2802901ba0d54a3d802b02f2327c1d980a9259e038c103402b8b8a1a4c04681d30c3d00a60068ee1000a151487d86f10b8a021496e870d000617fc302826700520aa4819808d02f20ec4052855b295100a63868ee10a8a0ebc012c30f13fd00866de82031995007e69b874f19a1005e10481f7041e338200ac0450029003600286f11dc21714003800d003e1c9c0428003024240f496e930b024e005c1d8802306961a0c0124017802e0ec200fc70d0b8a021477080df0a89003600285c51dc21c34378800d003e0b840f380ca803f003439380ed09e61bc477080050b8a001c0428003038e4b7438683af049e048400b80210bfa008c1a58683094a0f8c0128f1b264200a40159511003e183a015c0011ace35b46b78d6b0b861842014c3e3263604341528124804b0f8c0e3801f03da003c6f640238a0e42e2010c5c50c3e199428487312371005e2e286f1061e4a0a00ac8d1002706bc4764011aa223d0c659400f838e007c02283a311a1003677080050a8a1714042870d01bd001e00a800f002e31f44fe8544800b4b7432180038012000c0038005103a204c40e8009057e28048b489cb01f6040c0bc80f70cea05f407c808d001a034c051814d00e205240db80fb0cea02341ab810300ca05dc074400d8cea0afc1ab90cb086a274437481171a022d52002c009001a301c003800d00122524003800d000a004c0088189001200b4485839d074a245c3118ef524390046003818905be1c341b982ef045e2512002c011001a001c004867100420b7c8a8917904960dfc0c480050046075c4f980a7004a188c64281a711624ef49884025849619c4004800500464fc44f940238b960464306851700d60402010c00d000e004e00493568023003400380090ba1003600380090006003400880130562451c7c3838f020500460018007001a0044004937324ca01b401084890326451c1bf81090285008677086f10ae6047a008c0090022004c15894c51f0e040a009d35301f60e3c8ba8be3139100460048ee1007202140c9804b0b5a0592006c0070012000c006801100262474003800d0022004c001836d00420e3c5dd402186f60bc41b682ef00260ac412c839b03e6000c1d68bbb05be476464584d1047a09b434a8097023204f409f83251b0e36246b88001051e087c7b080211985004e004937325ba3b848a3804b0c4214bc1bf838f00d205ac0098b2f16522ce42d088430eaa00b4354401385de0db40098851108a008c5e686d90b41008e0098851108a4fc45e494f31779004e9268090802300240088003123a0044003836d001a5314001893a8023003433894c504b2001c1cd800903e64dcc96e8ee102ca012c310852f135e004400987f3062643ec0a4808d199a116c0d3802310a2212c422887716522cbc0318b22804747440ff85da8027531404f4011a28e0dfc025816526e619c41588259073600240f9836d05e20dec00887f321f6) (ReplayFast.packedGroup 5 0x46ec1ea801710921d0a012c94f12b2008401182d10c4212cc4aa85bf0031008e00189208043000c4ac8021004622b445988450e4a1c2c4a886f70dca1cac297926d12422554168802503f6254c2bf9381129a15d4403862300ce23d2012c94f09662d3a011c021003a1c9438589510e5614bc936895912aa0014642895306fe45d40fd88bf01ce253a010c01d003f002c486401d8006006e009889c802f1a043828e4b10a6005c64240198d021c1443590c5115e0c146424017860a076a00ac003064d004e00180130012066c527401380120cb4001800903362962008cb7f14da0ca4598400f800602ca006c0030079001e3da8079133e08ea002c95112b231b44aa4003828e1c343788003000a499476a8541001e0b5c003800c801f0044009870d000a1c940078ed50a821bc44a780170006159c68180fd07c603b40e3801503da216c6b5400f803a00143868ed50e4a00442b386210a8214bc3788085001e1ccc0b28807003205f47c382b7273609fc01a858b02aa12c49bd80d5090e006c0f684d5105e213c2ed92970225006e4b68911035e042a00cc94f121a06bc12f8019117d003e002870d1daa1c940018643010a00442b386210a824994378800f14ba05f48ba8f870592024c054937b014a055402f8559281a067c0ad845104ce19e2007c8bf001e000c0c98015121a006606c81ce801f00644b688c311f20a8c8d8825b12d6003c4ae401794ba1af47c3400f8886003a003c0071dc6005c07090eb031a06ec345400f819a169410d400d85ae003c771800d037643aa003c2d7000d00660d794ce802f1c3476a8541018e1c92003c01f16e900160018007002e006477190eb0376002c0e181a705ae1c34378880f02d2001496e86370c42021c06d87af12aa255c49e868723e60e7403e4005800e006400b880f0e1a001439290eb0376070c77181690006031c0c683828033000c3ff801700064b74310808511b624340d780271d3247cc0e7894f03da255c3f98c82802f001c001801705ae3b8c017801900360b5c38692dd0e4e18dc006401b802e50c400386f105ae00bc7718019000627a4386864315ee003200bc007002e15a4a754017800e0084001801700261c349e780030e4e006c51f837314b10086010897b00423b84297870d0e4e01dc48d802306da24e2010c95300064b743108ee10a5e1c34393807700420094011802702862c9c2bb87030afe05948c28918804f0db449940238e4e008c4a84025835e082454c86710cee246459c85c10cfe4f6435684110af60f92010c727004229e453b8a57004500863938a3f153219c4010836d14a5008e2bf87032876))) (q (ReplayFast.packedGroup 4 0x34007800b1239008602d84310036096c14f88db042e08540fe80210046447c4cf8cdc8047351410f8cbc80432e6c78d8d46801b003400dc003003600840be8a8300090046001811d00210086010849b0009008601187250e1200940018027004232bc5da8d4c804345d41498020804f008c01291750de215cc01385b7262e00240104027804600948ba8003004e002444e402781164c6474782cc8047000c00791750732008c007c00f180d008e172937b0a5e16342a486f30045009600186f10e560e64297802390660012010c0031139007e7678be71ac218f45e286e50516013445280f4801f0024007401790b6253a002c005002e00760018b1d12b5005e002801d0016000c6198b30800b007400f80210c42000c4ac800512a2467c393852f00324dcc490894f12aa005c424882900fe226a002c00526e6006600189210652236a002c959003a0084310802305a20014012895512a615044a785bf09660062012c02312aa0e6c31085bf0e0e0ca4168857f18da1a0400b80d100323adc457884910ea12cc245848d10ae1d0c9cf86ab03b606c40d981d50251001601289590042008c16884f30c4225543408005115a22c442587550b7e03443a1939f01fe00641f881a9036612cc02a40259daa1b944ac802100461884012895512a6) (q (ReplayFast.packedGroup 3 0x400d88da80030024486800f0006001400a8ecf17ce3584490863d127a2554372870b05a2003400080f7057e170434389510a8a23d4008846506f206c44e988ae801f003c00e82b28037000c0cd40118e6228ba007c00f00160042006c00112a5001e39286e324da000400182bf178a054421a80b1003e129a000c0031242006c45f8001129a001c2b888070019005e34f8004801b001c3928709003600fc2aa80048003001c000853f0e5607ec297800501ee254449e894f06ee511a000c8f50002001e006895a8003006c2188021000e002402d81fb01da005c00040218042236c0d3832900461c94a0f890c8047) (ReplayFast.packedGroup 1 0xb89590002255c001893d0016243400780190c7a001a001c0150736004a000c0010006002c00c890c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40687 : (runProg 6 (evenMask 217) (s40687,get4 s40687 0) p40687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h79 h87 h94 h100 h109 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4001 u12 12) u36 36) u76 76) u100 100)
  have u67 := (R (R (R (R Z4002 u12 12) u36 36) u76 76) u100 100)
  have u5 := (R (R (R (R Z4003 u12 12) u36 36) u76 76) u100 100)
  have u69 := (R (R (R (R Z4004 u12 12) u36 36) u76 76) u100 100)
  have u50 := (R (R (R (R (R Z4843 u12 12) u36 36) u76 76) u100 100) u114 114)
  have u63 := (R (R (R (R (R Z4848 u12 12) u36 36) u76 76) u100 100) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40687 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,(R (R Z4998 u36 36) u100 100),Z977,Z977⟩,⟨Z1803,(R (R Z5654 u36 36) u100 100),Z1803,Z1803⟩,⟨Z2647,Z7601,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z306 7),Z3833,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),Z5194,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),Z6098,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 Z2830 63)⟩,⟨⟨(R Z519 u3 3),(R (R Z4780 u12 12) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5328 u36 36) u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2209,Z6867,Z2209,Z2209⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4896 u12 12) u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u63 Z1557 63),Z5454,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2408,Z7120,Z2408,Z2408⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1000,Z5040,Z1000,Z1000⟩,⟨(R u109 Z1902 109),(R (R Z5690 u36 36) u100 100),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2666,Z7775,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z343 7),Z3876,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z5219,Z1193,Z1193⟩,⟨Z2072,Z6526,Z2072,Z2072⟩,Z2884⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R (R Z4801 u12 12) u36 36) u76 76) u100 100),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1390 u92 92),Z5350,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2235,Z6893,Z2235,Z2235⟩,Z3105⟩,⟨⟨(R u65 Z854 65),Z4923,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u28 Z1612 28),Z5510,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7223,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3475⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z3759,(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R Z1044 u5 5),Z5077,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5745,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2714 u114 114)⟩,⟨⟨(R u65 Z415 65),(R (R Z4740 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1227,Z5244,Z1227,Z1227⟩,⟨(R u121 Z2119 121),Z6746,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2923⟩,⟨⟨Z683,(R (R Z4829 u12 12) u76 76),Z683,Z683⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5375,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2280,Z6954,Z2280,Z2280⟩,Z3317⟩,⟨⟨Z904,Z4945,Z904,Z904⟩,⟨(R u65 Z1689 65),Z5547,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7403,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3531⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3803,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1081,(R (R Z5128 u36 36) u100 100),Z1081,Z1081⟩,⟨(R u7 Z1986 7),Z5847,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2764⟩,⟨⟨Z483,(R (R Z4759 u12 12) u76 76),Z483,Z483⟩,⟨(R u121 Z1276 121),Z5281,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,Z6807,Z2173,Z2173⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z719 7),(R (R Z4856 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,Z5412,Z1487,Z1487⟩,⟨(R (R u109 Z2345 109) u125 125),Z7069,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3355⟩,⟨⟨Z945,Z4974,Z945,Z945⟩,⟨Z1756,(R (R Z5596 u36 36) u100 100),Z1756,Z1756⟩,⟨Z2619,Z7508,Z2619,Z2619⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z981 28),Z5008,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5660 u36 36) u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2652,Z7628,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3854,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1128 u94 94),Z5198,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2038,Z6126,Z2038,Z2038⟩,(R u63 Z2840 63)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4785 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1349 28),Z5333,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2220,Z6879,Z2220,Z2220⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4905,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u63 Z1568 63),Z5464,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u109 Z2428 109),Z7144,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z5054,Z1008,Z1008⟩,⟨Z1909,(R (R Z5700 u36 36) u100 100),Z1909,Z1909⟩,⟨Z2671,Z7796,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z363 71),Z3880,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,Z5224,Z1205,Z1205⟩,⟨(R Z2079 u100 100),Z6702,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z657,(R (R Z4808 u12 12) u76 76),Z657,Z657⟩,⟨(R u28 Z1396 28),(R (R Z5356 u36 36) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2239,Z6897,Z2239,Z2239⟩,(R Z3121 u92 92)⟩,⟨⟨(R u50 Z873 50),Z4927,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R Z1630 u64 64),Z5517,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2489,Z7239,Z2489,Z2489⟩,Z3500⟩⟩,⟨⟨⟨Z179,Z3775,Z179,Z179⟩,⟨Z1056,Z5084,Z1056,Z1056⟩,⟨Z1960,Z5770,Z1960,Z1960⟩,(R (R Z2718 u100 100) u114 114)⟩,⟨⟨(R u65 Z424 65),(R (R Z4746 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1231 u87 87),(R (R Z5249 u36 36) u100 100),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6762,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R Z2929 u128 128)⟩,⟨⟨Z693,(R (R Z4835 u12 12) u76 76),Z693,Z693⟩,⟨Z1455,Z5380,Z1455,Z1455⟩,⟨(R (R Z2292 u76 76) u100 100),Z6978,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3321⟩,⟨⟨(R Z913 u114 114),Z4950,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1698 65),Z5567,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z7455,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3547⟩⟩,⟨⟨⟨Z289,Z3809,Z289,Z289⟩,⟨Z1088,(R (R Z5134 u36 36) u100 100),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5866,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2770 u125 125)⟩,⟨⟨(R Z487 u76 76),(R (R Z4765 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1288,Z5295,Z1288,Z1288⟩,⟨Z2183,Z6813,Z2183,Z2183⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z725 7),(R (R Z4863 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5429,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7084,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3373⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R Z4979 u36 36) u100 100),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5606,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2629,Z7520,Z2629,Z2629⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z985 28),Z5014,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1871,(R (R Z5668 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2658,Z7659,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5204,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u36 36),Z6154,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2857⟩,⟨⟨Z602,(R (R Z4789 u12 12) u76 76),Z602,Z602⟩,⟨Z1379,Z5338,Z1379,Z1379⟩,⟨Z2224,Z6884,Z2224,Z2224⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z823 1),Z4910,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5477,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7158,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1017 u92 92),Z5060,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨(R u50 Z2681 50),Z7822,(R u50 Z2681 50),(R u50 Z2681 50)⟩⟩,⟨⟨(R u71 Z367 71),Z3884,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1219,Z5232,Z1219,Z1219⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,Z2907⟩,⟨⟨Z666,(R (R Z4813 u12 12) u76 76),Z666,Z666⟩,⟨(R u28 Z1403 28),(R (R Z5361 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2243,Z6903,Z2243,Z2243⟩,(R u126 Z3207 126)⟩,⟨⟨(R u50 Z882 50),Z4934,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5522 u36 36) u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2498,Z7288,Z2498,Z2498⟩,Z3506⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z3782,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5095,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1972,Z5784,Z1972,Z1972⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u65 Z431 65),(R (R Z4751 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R Z5256 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6793,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z702 u94 94),(R (R (R (R Z4840 u12 12) u36 36) u76 76) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1464,Z5388,Z1464,Z1464⟩,⟨(R u109 Z2326 109),Z7008,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3328⟩,⟨⟨Z917,Z4956,Z917,Z917⟩,⟨(R u65 Z1704 65),Z5577,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u50 Z2563 50),Z7460,(R u50 Z2563 50),(R u50 Z2563 50)⟩,Z3563⟩⟩,⟨⟨⟨Z293,Z3824,Z293,Z293⟩,⟨(R Z1101 u54 54),Z5144,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2007 71),Z5970,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2807 126)⟩,⟨⟨Z491,(R (R Z4770 u12 12) u76 76),Z491,Z491⟩,⟨(R u28 Z1300 28),Z5310,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2188,Z6818,Z2188,Z2188⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z779 u12 12),(R (R Z4871 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u62 Z1510 62),(R (R Z5443 u36 36) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2388 126),Z7094,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3384⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z4984,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1779,Z5621,Z1779,Z1779⟩,⟨Z2634,Z7551,Z2634,Z2634⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3675,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z5019,Z989,Z989⟩,⟨(R (R Z1897 u5 5) u45 45),(R (R Z5676 u36 36) u100 100),(R (R Z1897 u5 5) u45 45),(R (R Z1897 u5 5) u45 45)⟩,⟨Z2662,Z7728,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5211,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,Z6294,Z2059,Z2059⟩,(R (R Z2875 u87 87) u127 127)⟩,⟨⟨Z631,(R (R Z4795 u12 12) u76 76),Z631,Z631⟩,⟨Z1386,Z5345,Z1386,Z1386⟩,⟨Z2230,Z6888,Z2230,Z2230⟩,(R u28 Z3080 28)⟩,⟨⟨(R u65 Z847 65),Z4918,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5501,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2463,Z7203,Z2463,Z2463⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1021 u92 92),Z5070,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1937,Z5734,Z1937,Z1937⟩,⟨Z2699,Z7845,Z2699,Z2699⟩⟩,⟨⟨Z386,(R (R Z4735 u12 12) u76 76),Z386,Z386⟩,⟨Z1223,Z5237,Z1223,Z1223⟩,⟨(R u57 Z2099 57),Z6725,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2914⟩,⟨⟨(R Z677 u46 46),(R (R Z4823 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1412 28),Z5369,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6924,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z892,(R (R Z4940 u36 36) u100 100),Z892,Z892⟩,⟨(R u1 Z1666 1),(R (R Z5529 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2505 u128 128),Z7393,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3522⟩⟩,⟨⟨⟨Z265,Z3789,Z265,Z265⟩,⟨Z1076,(R (R Z5115 u36 36) u100 100),Z1076,Z1076⟩,⟨Z1976,Z5808,Z1976,Z1976⟩,Z2748⟩,⟨⟨Z459,(R (R Z4755 u12 12) u76 76),Z459,Z459⟩,⟨(R u121 Z1268 121),Z5268,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6801,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z4846 u12 12) u36 36) u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1472 u61 61),Z5401,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u109 Z2336 109),Z7036,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3341⟩,⟨⟨(R Z940 u3 3),Z4966,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u50 Z1729 50),(R (R Z5588 u36 36) u100 100),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7498,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3574⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3828,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1106,Z5175,Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z6066,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2821 u114 114)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4774 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1322,Z5320,Z1322,Z1322⟩,⟨Z2200,Z6837,Z2200,Z2200⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z798,(R (R Z4885 u12 12) u76 76),Z798,Z798⟩,⟨(R u62 Z1518 62),(R (R Z5449 u36 36) u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2394 126),Z7107,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3390⟩,⟨⟨Z973,Z4989,Z973,Z973⟩,⟨(R (R Z1789 u3 3) u36 36),Z5645,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2643,Z7584,Z2643,Z2643⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z978 28),(R (R Z4999 u36 36) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1805,(R (R Z5656 u36 36) u100 100),Z1805,Z1805⟩,⟨Z2648,Z7616,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z314 7),Z3835,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),Z5195,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),Z6110,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 Z2833 63)⟩,⟨⟨Z535,(R (R Z4781 u12 12) u76 76),Z535,Z535⟩,⟨Z1341,Z5329,Z1341,Z1341⟩,⟨Z2216,Z6869,Z2216,Z2216⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4899 u12 12) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u63 Z1560 63),Z5459,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2409 63),Z7124,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1002,Z5047,Z1002,Z1002⟩,⟨Z1903,(R (R Z5691 u36 36) u100 100),Z1903,Z1903⟩,⟨(R u50 Z2667 50),Z7781,(R u50 Z2667 50),(R u50 Z2667 50)⟩⟩,⟨⟨(R u7 Z344 7),Z3877,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,Z5220,Z1195,Z1195⟩,⟨Z2076,Z6594,Z2076,Z2076⟩,Z2885⟩,⟨⟨Z652,(R (R Z4802 u12 12) u76 76),Z652,Z652⟩,⟨(R Z1391 u92 92),(R (R Z5352 u36 36) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2236,Z6894,Z2236,Z2236⟩,(R Z3118 u128 128)⟩,⟨⟨(R u65 Z856 65),Z4924,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1614,Z5511,Z1614,Z1614⟩,⟨Z2484,Z7225,Z2484,Z2484⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3761,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R Z1046 u5 5),Z5078,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1951,Z5748,Z1951,Z1951⟩,(R (R Z2715 u100 100) u114 114)⟩,⟨⟨(R u65 Z418 65),(R (R Z4741 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,Z5245,Z1228,Z1228⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6747,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R Z2925 u128 128)⟩,⟨⟨Z685,(R (R Z4831 u12 12) u76 76),Z685,Z685⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5377,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R Z2289 u100 100),Z6955,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3318⟩,⟨⟨Z907,Z4947,Z907,Z907⟩,⟨(R u65 Z1692 65),Z5549,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z7421,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3534⟩⟩,⟨⟨⟨Z286,Z3805,Z286,Z286⟩,⟨Z1082,(R (R Z5129 u36 36) u100 100),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5848,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2766 u125 125)⟩,⟨⟨Z484,(R (R Z4761 u12 12) u76 76),Z484,Z484⟩,⟨(R u121 Z1277 121),Z5283,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2175,Z6810,Z2175,Z2175⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z720 7),(R (R Z4857 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5413,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7074,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3357⟩,⟨⟨Z947,Z4975,Z947,Z947⟩,⟨(R (R Z1759 u100 100) u114 114),Z5598,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2620,Z7514,Z2620,Z2620⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,Z5009,Z982,Z982⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5661 u36 36) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2655,Z7630,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),Z3858,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5199,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z6134,Z2044,Z2044⟩,Z2848⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z4786 u12 12) u76 76),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1358,Z5335,Z1358,Z1358⟩,⟨Z2221,Z6880,Z2221,Z2221⟩,(R u121 Z3047 121)⟩,⟨⟨Z811,Z4907,Z811,Z811⟩,⟨(R u63 Z1569 63),Z5469,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u109 Z2429 109),Z7147,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z5057,Z1009,Z1009⟩,⟨(R u109 Z1911 109),(R (R Z5702 u36 36) u100 100),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2675,Z7808,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z364 71),Z3881,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1206,Z5225,Z1206,Z1206⟩,⟨Z2080,Z6710,Z2080,Z2080⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z660,(R (R Z4809 u12 12) u76 76),Z660,Z660⟩,⟨(R u28 Z1398 28),(R (R Z5358 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2240,Z6898,Z2240,Z2240⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z875,Z4928,Z875,Z875⟩,⟨Z1640,Z5518,Z1640,Z1640⟩,⟨Z2491,Z7259,Z2491,Z2491⟩,Z3501⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3776,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨Z1058,Z5085,Z1058,Z1058⟩,⟨Z1962,Z5772,Z1962,Z1962⟩,Z2719⟩,⟨⟨(R u65 Z427 65),(R (R Z4747 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u87 87),(R (R Z5253 u36 36) u100 100),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6779,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R Z2930 u128 128)⟩,⟨⟨Z696,(R (R Z4836 u12 12) u76 76),Z696,Z696⟩,⟨Z1458,Z5383,Z1458,Z1458⟩,⟨(R (R Z2293 u76 76) u100 100),Z6983,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3322⟩,⟨⟨(R Z914 u114 114),Z4953,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1700 65),Z5568,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z7456,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3548⟩⟩,⟨⟨⟨Z290,Z3818,Z290,Z290⟩,⟨Z1093,(R (R Z5135 u36 36) u100 100),Z1093,Z1093⟩,⟨(R u7 Z1995 7),Z5869,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2771 u125 125)⟩,⟨⟨(R Z488 u76 76),(R (R Z4766 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1290 28),Z5296,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2185,Z6814,Z2185,Z2185⟩,(R u121 Z2962 121)⟩,⟨⟨Z758,(R (R Z4864 u12 12) u76 76),Z758,Z758⟩,⟨(R u62 Z1504 62),(R (R Z5431 u36 36) u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7087,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3375⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z4980,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R Z1763 u114 114),Z5612,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2630,Z7538,Z2630,Z2630⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z5016,Z986,Z986⟩,⟨(R (R Z1893 u5 5) u45 45),(R (R Z5669 u36 36) u100 100),(R (R Z1893 u5 5) u45 45),(R (R Z1893 u5 5) u45 45)⟩,⟨Z2659,Z7683,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z336 7),Z3862,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5205,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,Z6158,Z2054,Z2054⟩,Z2863⟩,⟨⟨Z605,(R (R Z4790 u12 12) u76 76),Z605,Z605⟩,⟨Z1381,(R (R Z5340 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2225,Z6885,Z2225,Z2225⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z840 65),Z4911,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5478,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2454,Z7163,Z2454,Z2454⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3729,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1018 u92 92),(R (R Z5061 u36 36) u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1925,Z5713,Z1925,Z1925⟩,⟨Z2684,Z7828,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z368 71),Z3885,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1220,Z5233,Z1220,Z1220⟩,⟨(R u57 Z2086 57),Z6719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2908⟩,⟨⟨Z669,(R (R (R (R Z4814 u12 12) u36 36) u76 76) u100 100),Z669,Z669⟩,⟨(R u28 Z1405 28),Z5363,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2245,Z6905,Z2245,Z2245⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u50 Z884 50),Z4935,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5523 u36 36) u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2501 u128 128),Z7292,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3517⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),Z3784,(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5103 u36 36) u100 100),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1973,Z5786,Z1973,Z1973⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z436,(R (R Z4752 u12 12) u76 76),Z436,Z436⟩,⟨(R u57 Z1242 57),Z5263,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6794,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z4842 u12 12) u36 36) u76 76) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1469 u61 61),Z5398,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u109 Z2330 109),Z7012,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3331⟩,⟨⟨Z926,Z4961,Z926,Z926⟩,⟨Z1706,Z5579,Z1706,Z1706⟩,⟨(R u50 Z2576 50),Z7484,(R u50 Z2576 50),(R u50 Z2576 50)⟩,Z3564⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3825,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1102 u54 54),Z5152,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2010 71),Z6030,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z2812 126)⟩,⟨⟨(R Z492 u76 76),(R (R Z4771 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1302 28),(R (R Z5315 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2189,Z6827,Z2189,Z2189⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z780 u12 12),(R (R Z4873 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u62 Z1513 62),(R (R Z5444 u36 36) u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2390 126),Z7099,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3385⟩,⟨⟨Z970,Z4986,Z970,Z970⟩,⟨Z1782,Z5634,Z1782,Z1782⟩,⟨Z2635,Z7559,Z2635,Z2635⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3677,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z990 28),Z5022,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1898,(R (R Z5677 u36 36) u100 100),Z1898,Z1898⟩,⟨Z2663,Z7729,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z340 7),Z3873,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5212,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,Z6306,Z2064,Z2064⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨(R u109 Z632 109),(R (R Z4796 u12 12) u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1387,Z5347,Z1387,Z1387⟩,⟨Z2232,Z6889,Z2232,Z2232⟩,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z849 65),Z4919,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1606,Z5504,Z1606,Z1606⟩,⟨Z2472,Z7204,Z2472,Z2472⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1022 u92 92),Z5074,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5736,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2701,Z7848,Z2701,Z2701⟩⟩,⟨⟨Z387,(R (R Z4736 u12 12) u76 76),Z387,Z387⟩,⟨Z1224,Z5238,Z1224,Z1224⟩,⟨(R u121 Z2112 121),Z6726,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2916⟩,⟨⟨(R Z678 u46 46),(R (R Z4824 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5370,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2269,Z6933,Z2269,Z2269⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z895,Z4941,Z895,Z895⟩,⟨(R u1 Z1672 1),(R (R Z5530 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u128 128),Z7397,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3524⟩⟩,⟨⟨⟨Z267,Z3795,Z267,Z267⟩,⟨Z1077,Z5116,Z1077,Z1077⟩,⟨Z1977,Z5809,Z1977,Z1977⟩,Z2757⟩,⟨⟨Z472,(R (R (R (R Z4756 u12 12) u36 36) u76 76) u100 100),Z472,Z472⟩,⟨(R u121 Z1270 121),Z5272,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,Z6803,Z2164,Z2164⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4847 u12 12) u36 36) u76 76) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1473 u61 61),Z5408,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u109 Z2339 109),Z7055,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3351⟩,⟨⟨(R Z941 u3 3),Z4968,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u50 Z1732 50),(R (R Z5593 u36 36) u100 100),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z7499,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,Z3581⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3829,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1114,Z5188,Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6082,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2825⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4775 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5323,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2204,Z6857,Z2204,Z2204⟩,(R u57 Z3020 57)⟩,⟨⟨Z799,(R (R Z4886 u12 12) u76 76),Z799,Z799⟩,⟨(R u62 Z1519 62),(R (R Z5450 u36 36) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2401,Z7110,Z2401,Z2401⟩,Z3422⟩,⟨⟨Z974,(R (R Z4992 u36 36) u100 100),Z974,Z974⟩,⟨(R (R Z1790 u3 3) u36 36),Z5648,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2644,Z7586,Z2644,Z2644⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z979 28),(R (R Z5000 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1808,(R (R Z5658 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2649,Z7621,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z315 7),Z3837,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R (R Z5196 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2024,Z6114,Z2024,Z2024⟩,(R u63 Z2834 63)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4782 u12 12) u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1346 28),Z5330,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2217,Z6872,Z2217,Z2217⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4901 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u63 Z1563 63),Z5460,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2411 63),Z7126,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,Z5049,Z1003,Z1003⟩,⟨(R u109 Z1905 109),(R (R Z5698 u36 36) u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u50 Z2668 50),Z7790,(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨(R u71 Z361 71),Z3878,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,Z5222,Z1197,Z1197⟩,⟨(R Z2077 u100 100),Z6682,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2888⟩,⟨⟨Z653,(R (R Z4803 u12 12) u76 76),Z653,Z653⟩,⟨(R Z1392 u92 92),(R (R Z5353 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2237,Z6895,Z2237,Z2237⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z859,(R (R Z4925 u36 36) u100 100),Z859,Z859⟩,⟨(R u28 Z1617 28),Z5514,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2485,Z7227,Z2485,Z2485⟩,Z3491⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),Z3762,(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R Z1049 u5 5),Z5081,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1953,Z5750,Z1953,Z1953⟩,(R (R Z2716 u100 100) u114 114)⟩,⟨⟨(R u65 Z421 65),(R (R Z4742 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u87 87),(R (R Z5247 u36 36) u100 100),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u121 Z2123 121),Z6751,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2926 u128 128)⟩,⟨⟨Z689,(R (R Z4833 u12 12) u76 76),Z689,Z689⟩,⟨Z1447,Z5378,Z1447,Z1447⟩,⟨(R (R Z2290 u76 76) u100 100),Z6957,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3319⟩,⟨⟨Z911,Z4948,Z911,Z911⟩,⟨(R u65 Z1694 65),Z5556,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z7425,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3545⟩⟩,⟨⟨⟨Z287,Z3806,Z287,Z287⟩,⟨Z1084,(R (R Z5131 u36 36) u100 100),Z1084,Z1084⟩,⟨(R u7 Z1990 7),Z5850,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2767 u125 125)⟩,⟨⟨Z485,(R (R Z4763 u12 12) u76 76),Z485,Z485⟩,⟨(R u121 Z1279 121),Z5293,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z6811,Z2177,Z2177⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z722 7),(R (R Z4859 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5415,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7078,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3359⟩,⟨⟨Z952,Z4976,Z952,Z952⟩,⟨(R Z1760 u100 100),Z5601,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2621,Z7517,Z2621,Z2621⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3663,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z983,Z5010,Z983,Z983⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5665 u36 36) u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2656,Z7632,Z2656,Z2656⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),Z3859,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨(R u7 Z1135 7),Z5201,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2050,Z6142,Z2050,Z2050⟩,Z2852⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R (R (R Z4787 u12 12) u36 36) u76 76) u100 100),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1367,Z5336,Z1367,Z1367⟩,⟨Z2222,Z6881,Z2222,Z2222⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z814 1),Z4908,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1574,Z5471,Z1574,Z1574⟩,⟨Z2432,Z7148,Z2432,Z2432⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1012,Z5058,Z1012,Z1012⟩,⟨(R u109 Z1914 109),(R (R Z5703 u36 36) u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u50 Z2677 50),Z7813,(R u50 Z2677 50),(R u50 Z2677 50)⟩⟩,⟨⟨(R u71 Z365 71),Z3882,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1207,Z5230,Z1207,Z1207⟩,⟨(R Z2081 u100 100),Z6713,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z663,(R (R Z4810 u12 12) u76 76),Z663,Z663⟩,⟨(R u28 Z1399 28),(R (R Z5359 u36 36) u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2241,Z6899,Z2241,Z2241⟩,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u50 Z877 50),Z4932,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5519,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2493,Z7261,Z2493,Z2493⟩,Z3503⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z3778,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨Z1067,Z5086,Z1067,Z1067⟩,⟨Z1969,Z5779,Z1969,Z1969⟩,Z2735⟩,⟨⟨(R u65 Z428 65),(R (R Z4748 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1233 u87 87),(R (R Z5254 u36 36) u100 100),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2145,Z6780,Z2145,Z2145⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z699 u94 94),(R (R (R (R Z4838 u12 12) u36 36) u76 76) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1459,Z5385,Z1459,Z1459⟩,⟨(R (R Z2294 u76 76) u100 100),Z6987,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3325⟩,⟨⟨(R Z915 u114 114),(R (R Z4954 u36 36) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1701 65),Z5569,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z7457,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3550⟩⟩,⟨⟨⟨Z291,Z3821,Z291,Z291⟩,⟨(R Z1098 u54 54),(R (R Z5136 u36 36) u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1996 7),Z5954,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z2800 126)⟩,⟨⟨(R Z489 u76 76),(R (R Z4768 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1293,Z5305,Z1293,Z1293⟩,⟨Z2186,Z6816,Z2186,Z2186⟩,(R u121 Z2963 121)⟩,⟨⟨Z768,(R (R Z4865 u12 12) u76 76),Z768,Z768⟩,⟨(R u62 Z1507 62),Z5439,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7088,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3378⟩,⟨⟨(R Z967 u67 67),Z4981,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5613,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2632,Z7541,Z2632,Z2632⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3672,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z987 28),Z5017,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1894 u5 5),(R (R Z5670 u36 36) u100 100),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2660,Z7687,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z337 7),Z3863,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5206,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u36 36),Z6162,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z2873 u87 87) u127 127)⟩,⟨⟨(R Z620 u5 5),(R (R Z4792 u12 12) u76 76),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1384,Z5342,Z1384,Z1384⟩,⟨Z2226,Z6886,Z2226,Z2226⟩,(R Z3069 u127 127)⟩,⟨⟨(R u65 Z843 65),Z4914,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5490,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2459,Z7168,Z2459,Z2459⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,Z5066,Z1019,Z1019⟩,⟨Z1928,Z5715,Z1928,Z1928⟩,⟨(R Z2691 u36 36),Z7832,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4733 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1221,(R (R Z5235 u36 36) u100 100),Z1221,Z1221⟩,⟨(R u57 Z2091 57),Z6720,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z2910⟩,⟨⟨(R Z675 u46 46),(R (R Z4816 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1407 28),Z5366,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2248,Z6906,Z2248,Z2248⟩,(R u63 Z3231 63)⟩,⟨⟨Z885,Z4938,Z885,Z885⟩,⟨Z1659,(R (R Z5525 u36 36) u100 100),Z1659,Z1659⟩,⟨(R Z2503 u128 128),Z7294,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3786,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1074 u69 69),Z5111,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1974,Z5798,Z1974,Z1974⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z440,(R (R Z4753 u12 12) u76 76),Z440,Z440⟩,⟨(R u57 Z1248 57),Z5264,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2160 u58 58),Z6795,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z704 u94 94),(R (R (R (R Z4844 u12 12) u36 36) u76 76) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1470 u61 61),Z5399,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u109 Z2332 109),Z7021,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3335⟩,⟨⟨Z935,Z4962,Z935,Z935⟩,⟨Z1712,Z5582,Z1712,Z1712⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z7490,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,Z3566⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3826,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1103,Z5155,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z6042,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z2813 126)⟩,⟨⟨Z493,(R (R (R (R Z4772 u12 12) u36 36) u76 76) u100 100),Z493,Z493⟩,⟨Z1305,Z5317,Z1305,Z1305⟩,⟨Z2194,Z6828,Z2194,Z2194⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z782,(R (R Z4874 u12 12) u76 76),Z782,Z782⟩,⟨(R u62 Z1515 62),(R (R Z5445 u36 36) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2391 126),Z7103,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3386⟩,⟨⟨Z971,Z4987,Z971,Z971⟩,⟨(R (R Z1787 u3 3) u36 36),Z5636,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2640,Z7560,Z2640,Z2640⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨Z35,Z3679,Z35,Z35⟩,⟨Z997,Z5025,Z997,Z997⟩,⟨(R u109 Z1899 109),(R (R Z5678 u36 36) u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2664,Z7732,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z341 7),Z3874,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5217,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,Z6318,Z2070,Z2070⟩,(R (R Z2877 u87 87) u127 127)⟩,⟨⟨(R u109 Z635 109),(R (R Z4797 u12 12) u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1388 u92 92),Z5348,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2233,Z6890,Z2233,Z2233⟩,(R u28 Z3091 28)⟩,⟨⟨(R u65 Z851 65),Z4921,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u28 Z1607 28),Z5506,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7207,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3472⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,⟨Z1023,Z5075,Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),Z5743,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2710,Z7851,Z2710,Z2710⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4737 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1225,Z5242,Z1225,Z1225⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6729,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z2917⟩,⟨⟨Z679,(R (R (R (R Z4826 u12 12) u36 36) u76 76) u100 100),Z679,Z679⟩,⟨(R u28 Z1416 28),Z5371,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2271,Z6938,Z2271,Z2271⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z901,Z4942,Z901,Z901⟩,⟨(R u1 Z1674 1),Z5537,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z7398,Z2507,Z2507⟩,Z3525⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3799,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1078,Z5123,Z1078,Z1078⟩,⟨(R u7 Z1981 7),Z5812,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2758⟩,⟨⟨Z473,(R (R Z4757 u12 12) u76 76),Z473,Z473⟩,⟨(R u121 Z1271 121),Z5273,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,Z6804,Z2166,Z2166⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z714 7),(R (R Z4849 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1484,Z5409,Z1484,Z1484⟩,⟨(R (R u109 Z2342 109) u125 125),Z7060,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3352⟩,⟨⟨(R Z942 u3 3),Z4969,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1734 u36 36),(R (R Z5594 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2613,Z7504,Z2613,Z2613⟩,Z3583⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3830,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1115,Z5190,Z1115,Z1115⟩,⟨(R u71 Z2019 71),Z6090,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2826⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4777 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5324,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2206,Z6858,Z2206,Z2206⟩,(R u57 Z3021 57)⟩,⟨⟨Z800,(R (R Z4887 u12 12) u76 76),Z800,Z800⟩,⟨(R u62 Z1520 62),(R (R Z5451 u36 36) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2406,Z7114,Z2406,Z2406⟩,Z3424⟩,⟨⟨(R u28 Z975 28),(R (R Z4993 u36 36) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1791 u3 3),Z5650,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2645,Z7587,Z2645,Z2645⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z5007,Z980,Z980⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5659 u36 36) u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2651,Z7625,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),Z3839,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),Z5197,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,(R u63 Z2836 63)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4784 u12 12) u76 76),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1347 28),Z5331,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2219,Z6874,Z2219,Z2219⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z808 u79 79),Z4904,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u63 Z1566 63),Z5462,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2423 u45 45),Z7127,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,Z5052,Z1006,Z1006⟩,⟨(R u109 Z1908 109),(R (R Z5699 u36 36) u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u50 Z2670 50),Z7793,(R u50 Z2670 50),(R u50 Z2670 50)⟩⟩,⟨⟨(R u71 Z362 71),Z3879,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R (R Z5223 u36 36) u100 100),Z1203,Z1203⟩,⟨(R Z2078 u100 100),Z6694,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2897⟩,⟨⟨Z654,(R (R Z4806 u12 12) u76 76),Z654,Z654⟩,⟨(R u28 Z1395 28),(R (R Z5354 u36 36) u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2238,Z6896,Z2238,Z2238⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z864,Z4926,Z864,Z864⟩,⟨(R u28 Z1623 28),Z5516,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2487,Z7229,Z2487,Z2487⟩,Z3498⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),Z3763,(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨Z1054,Z5083,Z1054,Z1054⟩,⟨Z1956,Z5759,Z1956,Z1956⟩,(R Z2717 u100 100)⟩,⟨⟨(R u65 Z422 65),(R (R Z4744 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1230 u87 87),(R (R Z5248 u36 36) u100 100),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u121 Z2125 121),Z6760,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2928 u128 128)⟩,⟨⟨Z691,(R (R Z4834 u12 12) u76 76),Z691,Z691⟩,⟨Z1450,Z5379,Z1450,Z1450⟩,⟨(R Z2291 u76 76),Z6969,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3320⟩,⟨⟨(R Z912 u114 114),Z4949,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1695 65),Z5557,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z7435,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3546⟩⟩,⟨⟨⟨Z288,Z3808,Z288,Z288⟩,⟨Z1087,(R (R Z5133 u36 36) u100 100),Z1087,Z1087⟩,⟨(R u7 Z1992 7),Z5864,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2769 u125 125)⟩,⟨⟨Z486,(R (R Z4764 u12 12) u76 76),Z486,Z486⟩,⟨(R u121 Z1280 121),Z5294,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,Z6812,Z2180,Z2180⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z723 7),(R (R Z4861 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5419 u36 36) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7083,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3372⟩,⟨⟨Z958,Z4977,Z958,Z958⟩,⟨(R (R Z1761 u100 100) u114 114),Z5604,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2623,Z7518,Z2623,Z2623⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z984 28),Z5012,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1817 u67 67),(R (R Z5667 u36 36) u100 100),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2657,Z7639,Z2657,Z2657⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨(R u7 Z1137 7),Z5203,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u36 36),Z6150,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2854⟩,⟨⟨Z599,(R (R Z4788 u12 12) u76 76),Z599,Z599⟩,⟨Z1378,Z5337,Z1378,Z1378⟩,⟨Z2223,Z6883,Z2223,Z2223⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z817 1),(R (R Z4909 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1580,Z5476,Z1580,Z1580⟩,⟨(R u109 Z2438 109),Z7150,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1015,Z5059,Z1015,Z1015⟩,⟨(R Z1920 u69 69),(R (R Z5705 u36 36) u100 100),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u50 Z2679 50),Z7817,(R u50 Z2679 50),(R u50 Z2679 50)⟩⟩,⟨⟨(R u71 Z366 71),Z3883,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1208,Z5231,Z1208,Z1208⟩,⟨(R Z2082 u100 100),Z6717,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2905⟩,⟨⟨Z664,(R (R Z4811 u12 12) u76 76),Z664,Z664⟩,⟨(R u28 Z1401 28),(R (R Z5360 u36 36) u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,(R u126 Z3204 126)⟩,⟨⟨(R u50 Z879 50),Z4933,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5521 u36 36) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2495,Z7264,Z2495,Z2495⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3780,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5090 u36 36) u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1971,Z5781,Z1971,Z1971⟩,Z2738⟩,⟨⟨(R u65 Z430 65),(R (R Z4749 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5255 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2151,Z6791,Z2151,Z2151⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z701 u94 94),(R (R (R (R Z4839 u12 12) u36 36) u76 76) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1461,Z5386,Z1461,Z1461⟩,⟨(R u109 Z2323 109),Z6988,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3326⟩,⟨⟨(R Z916 u114 114),Z4955,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1703 65),Z5570,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u114 114),Z7459,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3551⟩⟩,⟨⟨⟨Z292,Z3823,Z292,Z292⟩,⟨(R Z1100 u54 54),Z5141,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1997 7),Z5958,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2806 126)⟩,⟨⟨(R Z490 u76 76),(R (R Z4769 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1299 28),Z5308,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2187,Z6817,Z2187,Z2187⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z774,(R (R Z4866 u12 12) u76 76),Z774,Z774⟩,⟨(R u62 Z1509 62),Z5441,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2386 126),Z7090,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3382⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z4982,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨Z2633,Z7547,Z2633,Z2633⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3674,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z988 28),Z5018,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1895 u5 5) u45 45),(R (R Z5673 u36 36) u100 100),(R (R Z1895 u5 5) u45 45),(R (R Z1895 u5 5) u45 45)⟩,⟨Z2661,Z7723,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z338 7),Z3866,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z5210 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,Z6166,Z2058,Z2058⟩,(R Z2874 u87 87)⟩,⟨⟨(R (R Z625 u5 5) u45 45),(R (R Z4794 u12 12) u76 76),(R (R Z625 u5 5) u45 45),(R (R Z625 u5 5) u45 45)⟩,⟨Z1385,Z5343,Z1385,Z1385⟩,⟨Z2228,Z6887,Z2228,Z2228⟩,Z3071⟩,⟨⟨(R u65 Z845 65),Z4917,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5499,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2461,Z7193,Z2461,Z2461⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3753,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1020 u92 92),Z5069,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1931,Z5721,Z1931,Z1931⟩,⟨Z2697,Z7844,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4734 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,Z5236,Z1222,Z1222⟩,⟨(R u57 Z2093 57),Z6723,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2911⟩,⟨⟨(R Z676 u46 46),(R (R Z4817 u12 12) u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1409 28),Z5368,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2254,Z6919,Z2254,Z2254⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z891,Z4939,Z891,Z891⟩,⟨(R u1 Z1663 1),(R (R Z5528 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u128 128),Z7299,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3521⟩⟩,⟨⟨⟨Z247,Z3787,Z247,Z247⟩,⟨(R (R Z1075 u69 69) u87 87),Z5112,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1975,Z5807,Z1975,Z1975⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z457,(R (R Z4754 u12 12) u76 76),Z457,Z457⟩,⟨(R u121 Z1265 121),Z5266,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6798,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4845 u12 12) u36 36) u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1471 u61 61),Z5400,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u109 Z2334 109),Z7032,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3337⟩,⟨⟨(R Z938 u3 3),Z4964,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u50 Z1720 50),Z5584,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),Z7496,(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,Z3570⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3827,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1105,Z5162,Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z6058,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z2818 126)⟩,⟨⟨Z506,(R (R Z4773 u12 12) u76 76),Z506,Z506⟩,⟨(R Z1313 u58 58),Z5318,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2198,Z6835,Z2198,Z2198⟩,Z3018⟩,⟨⟨(R Z783 u12 12),(R (R Z4884 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u62 Z1516 62),(R (R Z5447 u36 36) u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2393 126),Z7105,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3388⟩,⟨⟨(R u28 Z972 28),Z4988,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1788 u3 3) u36 36),Z5643,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2642,Z7576,Z2642,Z2642⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z5038,Z999,Z999⟩,⟨Z1900,(R (R Z5689 u36 36) u100 100),Z1900,Z1900⟩,⟨Z2665,Z7771,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z342 7),Z3875,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5218,Z1182,Z1182⟩,⟨Z2071,Z6342,Z2071,Z2071⟩,Z2878⟩,⟨⟨(R u109 Z644 109),(R (R Z4800 u12 12) u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1389 u92 92),Z5349,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2234,Z6892,Z2234,Z2234⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u65 Z853 65),Z4922,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u28 Z1611 28),(R (R Z5509 u36 36) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7221,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3473⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3758,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1032,(R (R Z5076 u36 36) u100 100),Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),Z5744,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7852,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4739 u12 12) u36 36) u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1226,Z5243,Z1226,Z1226⟩,⟨(R u121 Z2117 121),Z6740,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2920⟩,⟨⟨Z680,(R (R Z4828 u12 12) u76 76),Z680,Z680⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5373,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2274,Z6951,Z2274,Z2274⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z902,Z4943,Z902,Z902⟩,⟨(R u1 Z1675 1),Z5540,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7402,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3527⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3801,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1079,(R (R Z5127 u36 36) u100 100),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5844,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2761⟩,⟨⟨Z476,(R (R Z4758 u12 12) u76 76),Z476,Z476⟩,⟨(R u121 Z1274 121),Z5275,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z6806,Z2171,Z2171⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z716 7),(R (R Z4855 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1485,Z5410,Z1485,Z1485⟩,⟨(R (R u109 Z2344 109) u125 125),Z7065,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3353⟩,⟨⟨(R Z943 u3 3),Z4972,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1743,(R (R Z5595 u36 36) u100 100),Z1743,Z1743⟩,⟨Z2616,Z7507,Z2616,Z2616⟩,Z3585⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3831,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,Z5193,Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6094,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 Z2827 63)⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4779 u12 12) u76 76),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1339 u94 94),Z5325,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2207,Z6865,Z2207,Z2207⟩,(R u57 Z3022 57)⟩,⟨⟨Z804,(R (R Z4894 u12 12) u76 76),Z804,Z804⟩,⟨Z1553,(R (R Z5452 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u63 Z2407 63),Z7116,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3425⟩,⟨⟨Z976,(R (R Z4995 u36 36) u100 100),Z976,Z976⟩,⟨Z1802,(R (R Z5653 u36 36) u100 100),Z1802,Z1802⟩,⟨Z2646,Z7599,Z2646,Z2646⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40687 ok40687)
