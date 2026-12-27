import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s17335 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918839883811356736) (lf 90117) (lf 90117)) (node (lf 1581231) (lf 1044953872617635888) (lf 1581231) (lf 1581231)) (lf 132506990543024) (lf 1080949679992668188)) (node (node (lf 385041) (lf 954875277900152908) (lf 385041) (lf 385041)) (lf 129207314768067) (lf 3178801) (lf 8265096200508301541416)) (node (node (lf 33537319477269) (lf 5682227753418909384712) (lf 33537319477269) (lf 33537319477269)) (lf 14765719765) (lf 3309935) (lf 8855401020266358947884)) (node (node (lf 33538393350187) (lf 7674539165976971395084) (lf 33538393350187) (lf 33538393350187)) (lf 1585320401054597152) (lf 16644104312) (lf 15435874404))) (node (node (node (lf 1409359877) (lf 1116998268758032448) (lf 1409359877) (lf 1409359877)) (lf 55531042021443) (lf 7986798679) (lf 9150666010240467468316)) (node (node (lf 2214731789) (lf 8634040113371674230868) (lf 2214731789) (lf 2214731789)) (lf 121510062301381) (lf 3162439) (lf 9150620980841263448104)) (node (node (lf 10625756967207516225552) (lf 7674566185375712411656) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 66526963769431) (lf 3187075) (lf 12885491776)) (node (node (lf 7449485359) (lf 765696601867108372) (lf 7449485359) (lf 7449485359)) (lf 15571148998) (lf 1053965467436007520) (lf 1053947873035026490))) (node (node (node (lf 1368199) (lf 1035944469373550664) (lf 1368199) (lf 1368199)) (lf 98531217785703672605851654) (lf 3482023) (lf 126455112319016)) (node (node (lf 14027202705) (lf 8265123247394833252438) (lf 14027202705) (lf 14027202705)) (lf 7449731147) (lf 3375445) (lf 981879282807029804)) (node (node (lf 88859811084653856798556166) (lf 1044931879700398088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1558312547387064394) (lf 92368305455144) (lf 15435874376)) (node (node (lf 91882494649641645491191824) (lf 7231844337501482516506) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 61030076604459) (lf 8486276978811053899804) (lf 963886874261880890))) (node (node (node (lf 1400971) (lf 1117012562409111624) (lf 1400971) (lf 1400971)) (lf 48933703852101) (lf 3277079) (lf 918826688061177896)) (node (node (lf 118757994446984) (lf 9150666047623862812768) (lf 118757994446984) (lf 118757994446984)) (lf 132505178579089) (lf 3473761) (lf 981879282807144492)) (node (node (lf 128104447402121) (lf 693631310173995020) (lf 128104447402121) (lf 128104447402121)) (lf 14832738461) (lf 13691314252) (lf 131955623329876)) (node (node (lf 8855301943827497287824) (lf 1044931881713664038) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1080994218401956012) (lf 981870486714007580) (lf 131948912345146)))) (node (node (node (node (lf 155659) (lf 954868680830386240) (lf 155659) (lf 155659)) (node (lf 1441187618913386528) (lf 1044949475913236548) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1007735) (lf 9150503880653881835548)) (node (node (lf 1187979) (lf 9150539935839179931724) (lf 1187979) (lf 1187979)) (lf 8634058124478159274122) (lf 3178809) (lf 8265105207707556298792)) (node (node (lf 990879889489084556) (lf 7305541231908302716936) (lf 990879889489084556) (lf 990879889489084556)) (lf 48934106488855) (lf 3457393) (lf 1116987273641754668)) (node (node (lf 1351112876580225036) (lf 7305631306099873546252) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 15101206689) (lf 112155286896647) (lf 128658296356966))) (node (node (node (lf 9463472261) (lf 963882476215304264) (lf 9463472261) (lf 9463472261)) (lf 55531042086981) (lf 2040040) (lf 7895981175048344272936)) (node (node (lf 3288604689) (lf 9150566961834990714964) (lf 3288604689) (lf 3288604689)) (lf 130305886822541) (lf 3342663) (lf 11543199788)) (node (node (lf 106113677893777) (lf 7453232278088559411208) (lf 106113677893777) (lf 106113677893777)) (lf 66526426865737) (lf 3416479) (lf 119859653066816)) (node (node (lf 11879702699) (lf 765699900402040852) (lf 11879702699) (lf 11879702699)) (lf 15503769766) (lf 1053968765702455398) (lf 117653516124218))) (node (node (node (lf 79791760605864921497911300) (lf 981902372551442504) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127007486173379) (lf 3260681) (lf 864783491727310888)) (node (node (lf 46731190509587) (lf 8634085150467459645526) (lf 46731190509587) (lf 46731190509587)) (lf 1712335) (lf 3490133) (lf 1053936877918699564)) (node (node (lf 126455112851590) (lf 7674728314962298044424) (lf 126455112851590) (lf 126455112851590)) (lf 14832853195) (lf 92368037249064) (lf 116561923440716)) (node (node (lf 106114751783081) (lf 7969759136447480545306) (lf 106114751783081) (lf 106114751783081)) (lf 130307900137643) (lf 105563585773596) (lf 1053958868151468090))) (node (node (node (lf 80999653353768227677749252) (lf 1080987063388209224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12101460473106039095364) (lf 3178785) (lf 92365688209448)) (node (node (lf 50031738724379) (lf 1117024657037197412) (lf 50031738724379) (lf 50031738724379)) (lf 1080978823360118928) (lf 3391845) (lf 1053936877918814252)) (node (node (lf 128104984289417) (lf 792710503452540940) (lf 128104984289417) (lf 128104984289417)) (lf 1843415) (lf 14362402902) (lf 126458199326806)) (node (node (lf 20938948672) (lf 1044949473899970598) (lf 20938948672) (lf 20938948672)) (lf 13503521126143398363182) (lf 1116978477548388380) (lf 1117021358502264890)))) (node (node (node (node (lf 1106053) (lf 9150539929242110165056) (lf 1106053) (lf 1106053)) (node (lf 4765294659) (lf 127556637278278) (lf 4765294659) (lf 4765294659)) (lf 1007699) (lf 8855401011470265925660)) (node (node (lf 1433739) (lf 1035940071327170636) (lf 1433739) (lf 1433739)) (lf 42336231399437) (lf 3359035) (lf 8265123222106065813544)) (node (node (lf 2214846487) (lf 720650709317615624) (lf 2214846487) (lf 2214846487)) (lf 119311441649815) (lf 3424627) (lf 13690830906)) (node (node (lf 11879686285) (lf 7969876222341210996748) (lf 11879686285) (lf 11879686285)) (lf 7181475939) (lf 123151745351691) (lf 136355548954736))) (node (node (node (lf 13221601413) (lf 1035940071326974024) (lf 13221601413) (lf 13221601413)) (lf 117111747289221) (lf 1007675) (lf 11274764328)) (node (node (lf 10805715085) (lf 9150593983432754987092) (lf 10805715085) (lf 10805715085)) (lf 8707854109071898132620) (lf 3244363) (lf 117659287601196)) (node (node (lf 123708011454609) (lf 6494019600652427411464) (lf 123708011454609) (lf 123708011454609)) (lf 136904298930391) (lf 3539325) (lf 128655746220096)) (node (node (lf 1433771) (lf 936839987327189012) (lf 1433771) (lf 1433771)) (lf 136905372803241) (lf 7084306414808068325404) (lf 126450682888250))) (node (node (node (lf 756683911430455428) (lf 1053959967663112264) (lf 756683911430455428) (lf 756683911430455428)) (lf 1035945575395639430) (lf 3244301) (lf 92365688094760)) (node (node (lf 10256777031044682629126) (lf 8855491115348650704982) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1712209) (lf 3391835) (lf 7822284272944942678060)) (node (node (lf 3288670247) (lf 891787500392595464) (lf 3288670247) (lf 3288670247)) (lf 14832853205) (lf 1080956277062172683) (lf 128656551526476)) (node (node (lf 132504104607917) (lf 1044946174559731738) (lf 132504104607917) (lf 132504104607917)) (lf 129758144315562) (lf 117658213859356) (lf 1008923970718318650))) (node (node (node (lf 112710479093893) (lf 131948912345160) (lf 112710479093893) (lf 112710479093893)) (lf 99740291179273090748661770) (lf 3211559) (lf 1116985074618269736)) (node (node (lf 14631002250) (lf 127554087247904) (lf 14631002250) (lf 14631002250)) (lf 6107603027) (lf 3539301) (lf 9150503889449974857772)) (node (node (lf 58827831877675) (lf 936825693675880460) (lf 58827831877675) (lf 58827831877675)) (lf 1794255) (lf 15033524320) (lf 14630551642)) (node (node (lf 1414197357230645274) (lf 7969876238833885413418) (lf 1414197357230645274) (lf 1414197357230645274)) (lf 202317723713616) (lf 9150449837458353291292) (lf 963875879145504832)))) (node (node (node (node (lf 1597579) (lf 1008911876358930496) (lf 1597579) (lf 1597579)) (node (lf 13624713411) (lf 127557845237848) (lf 13624713411) (lf 13624713411)) (lf 958565) (lf 1080949679992897564)) (node (node (lf 1695919) (lf 8855473095452583051340) (lf 1695919) (lf 1695919)) (lf 114912724082885) (lf 3408193) (lf 8855446054063609479208)) (node (node (lf 35736342732817) (lf 7674539163777948139528) (lf 35736342732817) (lf 35736342732817)) (lf 53332287348821) (lf 3424633) (lf 15033172026)) (node (node (lf 1062946280693907596) (lf 7969903243938975268876) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 195720855199812) (lf 128652189450312) (lf 981890277923356730))) (node (node (node (lf 319495) (lf 963886874261880904) (lf 319495) (lf 319495)) (lf 116561924366468) (lf 3187075) (lf 116559507521576)) (node (node (lf 11879456905) (lf 8634112170965712289876) (lf 11879456905) (lf 11879456905)) (lf 5436465227) (lf 3178833) (lf 864785690750566444)) (node (node (lf 1384581) (lf 7305703361494888349704) (lf 1384581) (lf 1384581)) (lf 16711885013) (lf 1080949681536499740) (lf 14362001480)) (node (node (lf 62125695672361) (lf 127557308121108) (lf 62125695672361) (lf 62125695672361)) (lf 136355080093864) (lf 774704902646890524) (lf 954875276826345530))) (node (node (node (lf 352267) (lf 119853479051336) (lf 352267) (lf 352267)) (lf 40136939708425) (lf 3293455) (lf 8265006128515753967656)) (node (node (lf 14563942551) (lf 1053965465221365856) (lf 14563942551) (lf 14563942551)) (lf 62128917192777) (lf 3318163) (lf 9150449846254446313516)) (node (node (lf 11879653543) (lf 936823496666382344) (lf 11879653543) (lf 11879653543)) (lf 15101305037) (lf 1138746) (lf 123159530176596)) (node (node (lf 132504104607889) (lf 7674728328156437577760) (lf 132504104607889) (lf 132504104607889)) (lf 15906726061) (lf 136349911810076) (lf 1080983764853276730))) (node (node (node (lf 7527046280383705464964) (lf 1117019159478976584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 120410282221763) (lf 3326247) (lf 8633995053186144632872)) (node (node (lf 33537319477275) (lf 127556637335622) (lf 33537319477275) (lf 33537319477275)) (lf 12544308436063486623812) (lf 3457387) (lf 8855392013067104190508)) (node (node (lf 95669055742090) (lf 6272586616372495335436) (lf 95669055742090) (lf 95669055742090)) (lf 53332287299617) (lf 15436177510) (lf 126458870415456)) (node (node (lf 4094124061) (lf 1044953872214982698) (lf 4094124061) (lf 4094124061)) (lf 132507057856689) (lf 1008892084880998428) (lf 1035933474257174592))))) (node (node (node (node (node (lf 155653) (lf 9150503900445091135552) (lf 155653) (lf 155653)) (node (lf 1573038) (lf 7674737355146901635140) (lf 1573038) (lf 1573038)) (lf 132506722107568) (lf 1116978477548503068)) (node (node (lf 253963) (lf 8486457149184428113996) (lf 253963) (lf 253963)) (lf 8043708269824413548682) (lf 3211569) (lf 954855486690852904)) (node (node (lf 10478020867438799962124) (lf 5903588682303826657288) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 14497259716) (lf 3342703) (lf 8486511174787770613804)) (node (node (lf 26941055131661) (lf 7969687071156861091852) (lf 26941055131661) (lf 26941055131661)) (lf 15101305041) (lf 16644137080) (lf 15704342628))) (node (node (node (lf 4630585349) (lf 9150620994035402981440) (lf 4630585349) (lf 4630585349)) (lf 46734412161093) (lf 2039929) (lf 774711499716657192)) (node (node (lf 3288473613) (lf 8855401042256591503444) (lf 3288473613) (lf 3288473613)) (lf 130306155323589) (lf 3211591) (lf 8855491090059883266088)) (node (node (lf 10805813393) (lf 6272640657369000624136) (lf 10805813393) (lf 10805813393)) (lf 66526426882121) (lf 3219847) (lf 112163071557696)) (node (node (lf 3154468903) (lf 882790193923571732) (lf 3154468903) (lf 3154468903)) (lf 15571148966) (lf 128651921014884) (lf 1116998268757737530))) (node (node (node (lf 1630343) (lf 1053958868151468104) (lf 1630343) (lf 1630343)) (lf 98531217821732469624815622) (lf 3383707) (lf 128654135607336)) (node (node (lf 1543675923) (lf 8855419057754612645974) (lf 1543675923) (lf 1543675923)) (lf 7449731143) (lf 3391829) (lf 1008900880973905964)) (node (node (lf 10847144907794660253702) (lf 792708308590264328) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1558312547387064346) (lf 954855489039663144) (lf 15704342600)) (node (node (lf 91882494649641645491159056) (lf 7305631313796454940698) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 13355992209000575549514) (lf 8633850931400998748188) (lf 981901273039798330))) (node (node (node (lf 1663115) (lf 123152013983816) (lf 1663115) (lf 1663115)) (lf 44535120437257) (lf 3293463) (lf 954855485617012776)) (node (node (lf 14496825494) (lf 1117019159478976612) (lf 14496825494) (lf 14496825494)) (lf 132506252353681) (lf 3490145) (lf 1008900880974020652)) (node (node (lf 11879653513) (lf 720652908340871180) (lf 11879653513) (lf 11879653513)) (lf 8265136760400524181660) (lf 13691347020) (lf 136353669906516)) (node (node (lf 8855301943827363070096) (lf 7305793449980110340134) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 62129856929895) (lf 85768618328092) (lf 136347495727162)))) (node (node (node (node (lf 286739) (lf 8486457142587358347328) (lf 286739) (lf 286739)) (node (lf 12953460897) (lf 1044953873959813188) (lf 12953460897) (lf 12953460897)) (lf 974947) (lf 954848889621086236)) (node (node (lf 1187975) (lf 9150566957436944203852) (lf 1187975) (lf 1187975)) (lf 1679437) (lf 3227961) (lf 963862685945610280)) (node (node (lf 120956816408716) (lf 7453115184498247565320) (lf 120956816408716) (lf 120956816408716)) (lf 12618104419557713788998) (lf 3482023) (lf 9150638997438796218412)) (node (node (lf 1351112876781576204) (lf 7674566187574735667212) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 123709622460577) (lf 116557561364552) (lf 136354877866086))) (node (node (node (lf 1122437) (lf 981896874993221704) (lf 1122437) (lf 1122437)) (lf 55531042021381) (lf 2040024) (lf 8264916056523206393896)) (node (node (lf 5436088337) (lf 1008922871475208276) (lf 5436088337) (lf 5436088337)) (lf 8707854109071898132676) (lf 3408201) (lf 105564659515436)) (node (node (lf 123708011454621) (lf 7674593206973476683784) (lf 123708011454621) (lf 123708011454621)) (lf 66526963769417) (lf 3441021) (lf 123158187999296)) (node (node (lf 11879702695) (lf 882793492458504212) (lf 11879702695) (lf 11879702695)) (lf 136905372803303) (lf 1080992562758418538) (lf 119852807815226))) (node (node (node (lf 9740205152083120300038) (lf 1008923970718318664) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 127008023044291) (lf 3293449) (lf 918826688061063208)) (node (node (lf 1243008891726479364) (lf 9150593984532266614870) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 13893198023) (lf 3359063) (lf 1116987273641410604)) (node (node (lf 1035923583082487942) (lf 1044942874816839688) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14698504347) (lf 1035920282332479528) (lf 117661435084876)) (node (node (lf 132503030849705) (lf 7674728324857902694426) (lf 132503030849705) (lf 132503030849705)) (lf 15839617226) (lf 10469572636) (lf 1080980466318344250))) (node (node (node (lf 81000833945388945089052676) (lf 1117015860944044104) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1663051) (lf 3211553) (lf 1035920280117641256)) (node (node (lf 50031738740763) (lf 9150639029324633423974) (lf 50031738740763) (lf 50031738740763)) (lf 1080987069898670224) (lf 3424613) (lf 1116987273641525292)) (node (node (lf 1044931881915957384) (lf 882782497342128140) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1843407) (lf 14362435670) (lf 128657222615126)) (node (node (lf 171531867521064) (lf 1044953871946547238) (lf 171531867521064) (lf 171531867521064)) (lf 13503516619794991923246) (lf 864776895194464284) (lf 1117024657037197370)))) (node (node (node (node (lf 1138821) (lf 8265105220901695832128) (lf 1138821) (lf 1138821)) (node (lf 5033730115) (lf 1044949476315889738) (lf 5033730115) (lf 5033730115)) (lf 811091) (lf 9150548916650155622428)) (node (node (lf 1695883) (lf 1053954470105088076) (lf 1695883) (lf 1695883)) (lf 44535388872717) (lf 3506491) (lf 9150566937645734903848)) (node (node (lf 2080595991) (lf 936823494652624904) (lf 2080595991) (lf 2080595991)) (lf 14430036119) (lf 3252619) (lf 14227767354)) (node (node (lf 15906250925) (lf 1044942875085275148) (lf 15906250925) (lf 15906250925)) (lf 7181492323) (lf 123154631229512) (lf 105557948629050))) (node (node (node (lf 1613957) (lf 1053954470104891464) (lf 1613957) (lf 1613957)) (lf 116561924366530) (lf 208915397509180) (lf 105564391079976)) (node (node (lf 11879456909) (lf 1053958868151599188) (lf 11879456909) (lf 11879456909)) (lf 8707854107422429315212) (lf 3293515) (lf 11543543852)) (node (node (lf 1008911880453062800) (lf 7231889363602151653384) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 15101272279) (lf 3383707) (lf 136352327729216)) (node (node (lf 1433767) (lf 936856480001851412) (lf 1433767) (lf 1433767)) (lf 136355549880550) (lf 8855193845887406506012) (lf 128649974579258))) (node (node (node (lf 1138699) (lf 1080981565829988424) (lf 1138699) (lf 1138699)) (lf 1035945575865442438) (lf 3162383) (lf 1080956277062320168)) (node (node (lf 10256777031044682629126) (lf 9150639020528540401750) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 53331750395977) (lf 3440987) (lf 8265006130714777223212)) (node (node (lf 26940786663433) (lf 7674755336560062316552) (lf 26940786663433) (lf 26940786663433)) (lf 14832853197) (lf 11543863340) (lf 136353133035596)) (node (node (lf 132503030833297) (lf 1044949473094664218) (lf 132503030833297) (lf 132503030833297)) (lf 15772237994) (lf 10469802012) (lf 1117010363385823290))) (node (node (node (lf 112711552966797) (lf 136347495727176) (lf 112711552966797) (lf 112711552966797)) (lf 99740291233317385855918090) (lf 3227943) (lf 7822338313941447966760)) (node (node (lf 1286173) (lf 882802292242808880) (lf 1286173) (lf 1286173)) (lf 6107619411) (lf 3359083) (lf 8265096202707324796972)) (node (node (lf 90068884478223274941366282) (lf 972854491231715340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1761487) (lf 1106020) (lf 128657491050586)) (node (node (lf 11585104750433446215706) (lf 1044942877098541098) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 202317723713584) (lf 954848888547246108) (lf 981890277923422272)))) (node (node (node (node (lf 106661890015364) (lf 8486511185782886891584) (lf 106661890015364) (lf 106661890015364)) (lf 13624729795) (lf 958549) (lf 1116978477548732444)) (node (node (lf 927837190414745734) (lf 9150621000632472748108) (lf 927837190414745734) (lf 927837190414745734)) (lf 121510062301387) (lf 3522881) (lf 9150593959243499175976)) (node (node (lf 53330676293661) (lf 693629116787933192) (lf 53330676293661) (lf 53330676293661)) (lf 48934106603593) (lf 3449251) (lf 819258)) (node (node (lf 1433647) (lf 7969930265536739541004) (lf 1433647) (lf 1433647)) (lf 1892455) (lf 1053958870366240852) (lf 1008911876090232890))) (node (node (node (lf 581639) (lf 981901273039798344) (lf 581639) (lf 581639)) (lf 1630279) (lf 3293443) (lf 117659019165736)) (node (node (lf 14026940553) (lf 8855491114249139077204) (lf 14026940553) (lf 14026940553)) (lf 5436465223) (lf 3211601) (lf 94562832302124)) (node (node (lf 1417349) (lf 7453277314084833198088) (lf 1417349) (lf 1417349)) (lf 16711950553) (lf 11275395112) (lf 14630469704)) (node (node (lf 62126769446957) (lf 7674728322658879438870) (lf 62126769446957) (lf 62126769446957)) (lf 1117024664621465768) (lf 7527046286976412385308) (lf 981896874993221690))) (node (node (node (lf 614411) (lf 1035947767908483144) (lf 614411) (lf 614411)) (lf 48933703852103) (lf 3227925) (lf 8486367057400671240232)) (node (node (lf 14563860617) (lf 1080987063388242016) (lf 14563860617) (lf 14563860617)) (lf 101553310987325458780586000) (lf 3375457) (lf 918828887084433452)) (node (node (lf 11342766217) (lf 1044953869933281288) (lf 11342766217) (lf 11342766217)) (lf 15101304989) (lf 12886007872) (lf 14227898452)) (node (node (lf 8855301943827497320616) (lf 7674737335355692335136) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16175177933) (lf 864776894657544220) (lf 1117012562409111610))) (node (node (node (lf 7527046286980976582794) (lf 1117021358502264904) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 129206375243971) (lf 3162411) (lf 8855355982071061905448)) (node (node (lf 15944730714125) (lf 127557845344344) (lf 15944730714125) (lf 15944730714125)) (lf 12544308436063486623764) (lf 3162479) (lf 9150539918246993887276)) (node (node (lf 1053937981860438154) (lf 7231817308207136849932) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 193520556769360) (lf 15704580202) (lf 128657893703776)) (node (node (lf 4362575917) (lf 7674728336952530599984) (lf 4362575917) (lf 4362575917)) (lf 132506789224625) (lf 85768618442780) (lf 1053947873035092032))))) (node (node (node (node (node (lf 286725) (lf 7896161332227578953792) (lf 286725) (lf 286725)) (node (lf 1581121) (lf 1044943978355015748) (lf 1581121) (lf 1581121)) (lf 958563) (lf 8265060165114212745244)) (node (node (lf 385055) (lf 8634031101774372962380) (lf 385055) (lf 385055)) (lf 8634004080183119200394) (lf 3244337) (lf 8855392010868080934952)) (node (node (lf 87971467575436) (lf 6493884492663606050824) (lf 87971467575436) (lf 87971467575436)) (lf 14765695172) (lf 3408241) (lf 8855446056262632734764)) (node (node (lf 1351112876781576234) (lf 6272613637970259607564) (lf 1351112876781576234) (lf 1351112876781576234)) (lf 15101272273) (lf 9060515898) (lf 16107044964))) (node (node (node (lf 1409392645) (lf 8855491103254022799424) (lf 1409392645) (lf 1409392645)) (lf 55530505183301) (lf 1693419988264583256) (lf 7527046293573482151976)) (node (node (lf 3288473609) (lf 9150548947436481200212) (lf 3288473609) (lf 3288473609)) (lf 121510062301325) (lf 3227975) (lf 9150638995239772962856)) (node (node (lf 12953329821) (lf 7231871349203642138632) (lf 12953329821) (lf 12953329821)) (lf 53332287332425) (lf 3375485) (lf 116561118134336)) (node (node (lf 7449468971) (lf 891797393312530452) (lf 7449468971) (lf 7449468971)) (lf 127558852591782) (lf 128652189450340) (lf 112155286896698))) (node (node (node (lf 9740061023700435124228) (lf 1080980466318344264) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 98531217821735768226848774) (lf 3178761) (lf 131952670539816)) (node (node (lf 1812111379) (lf 9150566962934502342742) (lf 1812111379) (lf 1812111379)) (lf 14027448523) (lf 3424597) (lf 94564711350316)) (node (node (lf 127005338443943) (lf 7305793433487435923464) (lf 127005338443943) (lf 127005338443943)) (lf 1558312547386998810) (lf 963862688294420520) (lf 16107044936)) (node (node (lf 106114751783085) (lf 7674566195271317061658) (lf 106114751783085) (lf 106114751783085)) (lf 13355992209000575549482) (lf 9150359765465805717532) (lf 1008922871206674490))) (node (node (node (lf 1155085) (lf 1035951066443415624) (lf 1155085) (lf 1155085)) (lf 48933166948361) (lf 3490077) (lf 963862685005971496)) (node (node (lf 14496743560) (lf 1080992560946430052) (lf 14496743560) (lf 14496743560)) (lf 1080987069898670284) (lf 3514795) (lf 94564711465004)) (node (node (lf 15637815465) (lf 747674506507747340) (lf 15637815465) (lf 15637815465)) (lf 15101288663) (lf 14228185172) (lf 123159664394326)) (node (node (lf 8120705065) (lf 7674728331454972461094) (lf 8120705065) (lf 8120705065)) (lf 110620845065368920025317422) (lf 1035913683047759900) (lf 1117019159478976570)))) (node (node (node (node (lf 548899) (lf 8634031095177303195712) (lf 548899) (lf 548899)) (node (lf 12953452704) (lf 1044949476047454278) (lf 12953452704) (lf 12953452704)) (lf 974931) (lf 8855392004271011168284)) (node (node (lf 1433745) (lf 1008918473428697164) (lf 1433745) (lf 1433745)) (lf 44535388921925) (lf 3277113) (lf 8855401018067335692328)) (node (node (lf 120957017759884) (lf 7674476113383164837896) (lf 120957017759884) (lf 120957017759884)) (lf 14564384967) (lf 3506545) (lf 12885426234)) (node (node (lf 11879686315) (lf 7674638245168773726220) (lf 11879686315) (lf 11879686315)) (lf 1013430876934635680) (lf 119856096297032) (lf 131957099724906))) (node (node (node (lf 13221568645) (lf 1008918473160097864) (lf 13221568645) (lf 13221568645)) (lf 97926681079912863791333380) (lf 1007723) (lf 774711501595705384)) (node (node (lf 5436219409) (lf 8486511196778003169364) (lf 5436219409) (lf 5436219409)) (lf 8117504253868195217548) (lf 3162443) (lf 11543314476)) (node (node (lf 12953329809) (lf 1044926382142177288) (lf 12953329809) (lf 12953329809)) (lf 123709622509781) (lf 3473789) (lf 12885721152)) (node (node (lf 1450159) (lf 891800691847462932) (lf 1450159) (lf 1450159)) (lf 132506789404841) (lf 92369446043676) (lf 123151745351738))) (node (node (node (lf 9731907717) (lf 117654455763016) (lf 9731907717) (lf 9731907717)) (lf 963883583311200390) (lf 3326217) (lf 954855485616898088)) (node (node (lf 1237015) (lf 1080981565830103126) (lf 1237015) (lf 1237015)) (lf 1695947) (lf 3408215) (lf 864785691287486508)) (node (node (lf 126455515504774) (lf 882780301137838088) (lf 126455515504774) (lf 126455515504774)) (lf 120960977551514) (lf 1053934681110429736) (lf 13691027532)) (node (node (lf 132504104607919) (lf 1044942876024799258) (lf 132504104607919) (lf 132504104607919)) (lf 15839617194) (lf 112160655638556) (lf 1117009263874179130))) (node (node (node (lf 112710479126669) (lf 126450683117640) (lf 112710479126669) (lf 112710479126669)) (lf 58829979623499) (lf 3244321) (lf 1053934678895558696)) (node (node (lf 10470252682) (lf 936823497136144392) (lf 10470252682) (lf 10470252682)) (lf 1080987069898653840) (lf 3457381) (lf 918828888695078956)) (node (node (lf 1400875) (lf 891789696731086860) (lf 1400875) (lf 1400875)) (lf 14698602703) (lf 14630871130) (lf 131955757547606)) (node (node (lf 33539064422427) (lf 7969786166841337839658) (lf 33539064422427) (lf 33539064422427)) (lf 1974385) (lf 7822284264148849655836) (lf 918839882200711232)))) (node (node (node (node (lf 1597573) (lf 8855401031261475225664) (lf 1597573) (lf 1597573)) (node (lf 5033746499) (lf 1044953874765119568) (lf 5033746499) (lf 5033746499)) (lf 13651140118578578866258) (lf 8855419025868775440412)) (node (node (lf 1433735) (lf 1080976068271964236) (lf 1433735) (lf 1433735)) (lf 1495239061920104516) (lf 3522875) (lf 1008898682219397160)) (node (node (lf 1318945) (lf 675614718278418440) (lf 1318945) (lf 1318945)) (lf 118761685827734) (lf 3375481) (lf 14362001466)) (node (node (lf 130304007577741) (lf 7674737324360576057356) (lf 130304007577741) (lf 130304007577741)) (lf 1603345245797105732) (lf 9328951368) (lf 918839882200645690))) (node (node (node (lf 73735) (lf 1080976068271767624) (lf 73735) (lf 73735)) (lf 112163408068740) (lf 1941725) (lf 11274879016)) (node (node (lf 14026940557) (lf 1080980466318475348) (lf 14026940557) (lf 14026940557)) (lf 8707854109071898083468) (lf 3457357) (lf 128654404042796)) (node (node (lf 2886000675) (lf 7674611221371986198536) (lf 2886000675) (lf 2886000675)) (lf 16711885015) (lf 1138695) (lf 13690830920)) (node (node (lf 1450033) (lf 127556502716436) (lf 1450033) (lf 1450033)) (lf 1117024664621465768) (lf 774704901707366428) (lf 131948912115770))) (node (node (node (lf 106507) (lf 1117010363385823304) (lf 106507) (lf 106507)) (lf 8486466157489704943750) (lf 3211535) (lf 1116985074618155048)) (node (node (lf 14362534022) (lf 1117012562409193562) (lf 14362534022) (lf 14362534022)) (lf 62127843418185) (lf 3473755) (lf 864785693166534700)) (node (node (lf 2751782921) (lf 7969930263337716285448) (lf 2751782921) (lf 2751782921)) (lf 14832853149) (lf 94567060504620) (lf 117661971955796)) (node (node (lf 106114751733905) (lf 1044953871141240858) (lf 106114751733905) (lf 106114751733905)) (lf 16175177963) (lf 126454307012636) (lf 1008926169741606970))) (node (node (node (lf 6346382602072256233604) (lf 1053968763756265544) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 113813212455107) (lf 3260711) (lf 8265060171711282511912)) (node (node (lf 18143888236565) (lf 936856482484977732) (lf 18143888236565) (lf 18143888236565)) (lf 1744981) (lf 3391851) (lf 954857685714108460)) (node (node (lf 90068884532267569981440010) (lf 127552744226828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 123159933796558) (lf 1138788) (lf 136354072559706)) (node (node (lf 4362575931) (lf 7674737340853250474026) (lf 4362575931) (lf 4362575931)) (lf 202317723467824) (lf 963856087936204828) (lf 1008911876090298432)))) (node (node (node (node (lf 1089541) (lf 9150593972437638709312) (lf 1089541) (lf 1089541)) (lf 111063963566275) (lf 8121147495) (lf 9150620974244193681436)) (node (node (lf 1187857) (lf 9150666036628746534988) (lf 1187857) (lf 1187857)) (lf 130306155323595) (lf 3547567) (lf 1080956277062664232)) (node (node (lf 10625612834976808796176) (lf 7231844327605877866504) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 66526426882133) (lf 3473785) (lf 15704342586)) (node (node (lf 3288719403) (lf 1044949472155140108) (lf 3288719403) (lf 3288719403)) (lf 61029808136231) (lf 1035945571099918422) (lf 105559827677242))) (node (node (node (lf 1122439) (lf 1008922871206674504) (lf 1122439) (lf 1122439)) (lf 56630687899719) (lf 3318163) (lf 123156577386536)) (node (node (lf 11879587985) (lf 9150639019429028773972) (lf 11879587985) (lf 11879587985)) (lf 7449747535) (lf 3244369) (lf 918828887084318764)) (node (node (lf 11544100996) (lf 7674638242969750470664) (lf 11544100996) (lf 11544100996)) (lf 1117015867454570708) (lf 864783491727163403) (lf 15033172040)) (node (node (lf 62126769446953) (lf 1044953870872805398) (lf 62126769446953) (lf 62126769446953)) (lf 136355549880488) (lf 7822194192156302082076) (lf 112156897542202))) (node (node (node (lf 1155211) (lf 1053962166686400584) (lf 1155211) (lf 1155211)) (lf 44535120453641) (lf 3162391) (lf 8855301938875533361192)) (node (node (lf 14563942537) (lf 1117015860944076896) (lf 14563942537) (lf 14563942537)) (lf 101553901283135817486237712) (lf 3408225) (lf 954857684640268332)) (node (node (lf 15637749927) (lf 972852293685411848) (lf 15637749927) (lf 15637749927)) (lf 14832804045) (lf 1105992) (lf 126458065109076)) (node (node (lf 8855234388183685070992) (lf 7231916401692590342182) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16175177901) (lf 85766739279900) (lf 1117015860944044090))) (node (node (node (lf 7527046286980775231620) (lf 1117024657037197384) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 129207314784459) (lf 3195179) (lf 9150503887250951602216)) (node (node (lf 33537051025429) (lf 630578715964833800) (lf 33537051025429) (lf 33537051025429)) (lf 12544308436063486509076) (lf 3244399) (lf 8265105209906579554348)) (node (node (lf 128654538793098) (lf 7305604284502109274124) (lf 128654538793098) (lf 128654538793098)) (lf 193520556769312) (lf 15704612970) (lf 131956428636256)) (node (node (lf 4362575901) (lf 7674737344151785357360) (lf 4362575901) (lf 4362575901)) (lf 132506990739664) (lf 1035913683047874588) (lf 1080969471201968192))))) (node (node (node (node (node (lf 548869) (lf 8265096213702441074752) (lf 548869) (lf 548869)) (node (lf 4362477601) (lf 7969930296323065118788) (lf 4362477601) (lf 4362477601)) (lf 958547) (lf 8855355975473992138780)) (node (node (lf 81605370723245044590002182) (lf 8855392030659290234956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 8634058124478226456714) (lf 3309873) (lf 9150539916047970631720)) (node (node (lf 120957017759898) (lf 7231754255613330292744) (lf 120957017759898) (lf 120957017759898)) (lf 1761367) (lf 3441009) (lf 9150593961442522431532)) (node (node (lf 11068316686594672508940) (lf 7231844329804901122060) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 15101272225) (lf 136348502523962) (lf 16643981412))) (node (node (node (lf 4630683653) (lf 954875276826345544) (lf 4630683653) (lf 4630683653)) (lf 55531042054213) (lf 16712007896) (lf 7822194198753371848744)) (node (node (lf 5435957257) (lf 8855419056655101018196) (lf 5435957257) (lf 5435957257)) (lf 121509793800333) (lf 3293511) (lf 9150666016837537234984)) (node (node (lf 15100813469) (lf 7305658325498614562824) (lf 15100813469) (lf 15100813469)) (lf 66526963769429) (lf 3391869) (lf 117660629778496)) (node (node (lf 7449468967) (lf 936833390257324052) (lf 7449468967) (lf 7449468967)) (lf 127558852591782) (lf 136348502524004) (lf 116553870278714))) (node (node (node (lf 9740205138888510980100) (lf 1117009263874179144) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 118211393151171) (lf 3227913) (lf 136350717116456)) (node (node (lf 1812127763) (lf 8486511197877514797142) (lf 1812127763) (lf 1812127763)) (lf 14027448519) (lf 3473749) (lf 1035922479140782124)) (node (node (lf 95668787273862) (lf 7453367386077380771848) (lf 95668787273862) (lf 95668787273862)) (lf 12765696388194831515674) (lf 1008898684568207400) (lf 16643981384)) (node (node (lf 132503030849709) (lf 1044926383350136858) (lf 132503030849709) (lf 132503030849709)) (lf 13355992207350703931434) (lf 10469457948) (lf 116554944118842))) (node (node (node (lf 42334217805837) (lf 1053965465221333064) (lf 42334217805837) (lf 42334217805837)) (lf 48933703852041) (lf 3522845) (lf 1008898681950765096)) (node (node (lf 14496825480) (lf 1117021358502264932) (lf 14496825480) (lf 14496825480)) (lf 1008921229322190992) (lf 3375461) (lf 1035922479140896812)) (node (node (lf 15637749897) (lf 765688905285664780) (lf 15637749897) (lf 15637749897)) (lf 1843419) (lf 14228217940) (lf 14362116182)) (node (node (lf 20938489896) (lf 7674737338654227218470) (lf 20938489896) (lf 20938489896)) (lf 13503521126143666798638) (lf 1053928081825677340) (lf 1080992560946430010)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855392024062220468288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1597507) (lf 1044953874094030918) (lf 1597507) (lf 1597507)) (lf 1007715) (lf 9150539909450900865052)) (node (node (lf 1695889) (lf 9150593979034708475980) (lf 1695889) (lf 1695889)) (lf 44535388921869) (lf 3309881) (lf 9150548923247225389096)) (node (node (lf 2214846491) (lf 693629111150739464) (lf 2214846491) (lf 2214846491)) (lf 14564384919) (lf 3359091) (lf 589882)) (node (node (lf 11611234445) (lf 7674728317161321299980) (lf 11611234445) (lf 11611234445)) (lf 6913040483) (lf 123151745351687) (lf 136355146301546))) (node (node (node (lf 1155205) (lf 112156897542216) (lf 1155205) (lf 1155205)) (lf 117111747289283) (lf 1007707) (lf 9150359772062875484200)) (node (node (lf 9731940489) (lf 8634085149367948017748) (lf 9731940489) (lf 9731940489)) (lf 8707800064226900869260) (lf 3195211) (lf 112161729380396)) (node (node (lf 15101075617) (lf 747672312316477448) (lf 15101075617) (lf 15101075617)) (lf 14564384981) (lf 3506557) (lf 126456722931776)) (node (node (lf 11745452199) (lf 936836688792256532) (lf 11745452199) (lf 11745452199)) (lf 136904835915945) (lf 756690503197851676) (lf 6711476282))) (node (node (node (lf 11342585993) (lf 1035945568885194824) (lf 11342585993) (lf 11342585993)) (lf 1035941177349128326) (lf 3195149) (lf 1008898681950650408)) (node (node (lf 1252017190627065862) (lf 1117010363385938006) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1695943) (lf 3359067) (lf 7527136367765052981292)) (node (node (lf 1384489) (lf 1044943974328483848) (lf 1384489) (lf 1384489)) (lf 15101305051) (lf 1080956278606266408) (lf 126457528238156)) (node (node (lf 106114751766673) (lf 7674755346455666966554) (lf 106114751766673) (lf 106114751766673)) (lf 129758144315562) (lf 116558702215196) (lf 981902372551442490))) (node (node (node (lf 112711552868493) (lf 128649974808648) (lf 112711552868493) (lf 112711552868493)) (lf 99739700883462732043010058) (lf 3162407) (lf 1080956277062434856)) (node (node (lf 119857237680266) (lf 972854493581082636) (lf 119857237680266) (lf 119857237680266)) (lf 5839167571) (lf 3506533) (lf 8633995055385167888428)) (node (node (lf 32438613270563) (lf 909804095509004300) (lf 32438613270563) (lf 32438613270563)) (lf 1794263) (lf 15033491552) (lf 136353804124246)) (node (node (lf 1414197357230645290) (lf 7674728333653995716650) (lf 1414197357230645290) (lf 1414197357230645290)) (lf 62129856716849) (lf 864776897073512476) (lf 954868679756546112)))) (node (node (node (node (lf 1597575) (lf 9150548936441364922432) (lf 1597575) (lf 1597575)) (node (lf 13356277955) (lf 127557308366928) (lf 13356277955) (lf 13356277955)) (lf 991349) (lf 9150566931048665137180)) (node (node (lf 1695879) (lf 1117004865827799116) (lf 1695879) (lf 1695879)) (lf 1495239061920055308) (lf 3350935) (lf 8634085125178692206632)) (node (node (lf 35736342749213) (lf 5903651732698609958920) (lf 35736342749213) (lf 35736342749213)) (lf 1777753) (lf 3408249) (lf 14630469690)) (node (node (lf 15906218125) (lf 7969885229540465754124) (lf 15906218125) (lf 15906218125)) (lf 195720855199842) (lf 126452897726536) (lf 954868679756480570))) (node (node (node (lf 188423) (lf 1117004865827602504) (lf 188423) (lf 188423)) (lf 116561454579844) (lf 1933532) (lf 112161460944936)) (node (node (lf 10805715081) (lf 1117009263874310228) (lf 10805715081) (lf 10805715081)) (lf 1695823) (lf 3490125) (lf 136350985551916)) (node (node (lf 1417385) (lf 7231916385199915925512) (lf 1417385) (lf 1417385)) (lf 15101272277) (lf 10470121500) (lf 14227767368)) (node (node (lf 35737416605737) (lf 936859778536783892) (lf 35737416605737) (lf 35737416605737)) (lf 131957033582760) (lf 7084324429206577840156) (lf 136347495497786))) (node (node (node (lf 221195) (lf 1008926169741606984) (lf 221195) (lf 221195)) (lf 44535120453701) (lf 3244303) (lf 864783492264230952)) (node (node (lf 10805764233) (lf 1035951066443448416) (lf 10805764233) (lf 10805764233)) (lf 62128917192781) (lf 3490139) (lf 8486367059599694495788)) (node (node (lf 3288670217) (lf 1044949471886704648) (lf 3288670217) (lf 3288670217)) (lf 15101305045) (lf 1105978) (lf 119860995244116)) (node (node (lf 132504104607913) (lf 7305793446681575456800) (lf 132504104607913) (lf 132504104607913)) (lf 15906726093) (lf 128653330300956) (lf 119853479051322))) (node (node (node (lf 7526974222789667537028) (lf 1080990361923141704) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 129206509478091) (lf 3309863) (lf 918826689671823400)) (node (node (lf 18143888236557) (lf 127556503167044) (lf 18143888236557) (lf 18143888236557)) (lf 46734814781461) (lf 3441003) (lf 8634031084182186917932)) (node (node (lf 129204361732267) (lf 76973196083212) (lf 129204361732267) (lf 129204361732267)) (lf 1843297) (lf 15436144742) (lf 15033204832)) (node (node (lf 4094124077) (lf 1044949474168406058) (lf 4094124077) (lf 4094124077)) (lf 132507057856721) (lf 981870486714122268) (lf 105559827742784)))) (node (node (node (node (lf 872488965) (lf 1080969471202197568) (lf 872488965) (lf 872488965)) (lf 1613893) (lf 8121147479) (lf 9150638988642703196188)) (node (node (lf 1140957193) (lf 8265105231896812109908) (lf 1140957193) (lf 1140957193)) (lf 121509793849485) (lf 3227973) (lf 1116985074618499112)) (node (node (lf 10625756950164884652048) (lf 7305631303900850290696) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 53332287348809) (lf 3506553) (lf 16643981370)) (node (node (lf 3288719399) (lf 1044953870201716748) (lf 3288719399) (lf 3288719399)) (lf 128108608413863) (lf 1080981567373705302) (lf 1035933474257109050))) (node (node (node (lf 1237127) (lf 116554944118856) (lf 1237127) (lf 1237127)) (lf 98530627489893313900199942) (lf 3416479) (lf 11275108392)) (node (node (lf 14027071633) (lf 9150666041026793046100) (lf 14027071633) (lf 14027071633)) (lf 5302214727) (lf 3342673) (lf 954857684640153644)) (node (node (lf 10846892702916925472774) (lf 7969786148149640167432) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1794139) (lf 92368037019688) (lf 819272)) (node (node (lf 91880723694654925561987088) (lf 6272613645666841002010) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1925227) (lf 774704904525938716) (lf 1117004865827602490))) (node (node (node (lf 1269899) (lf 1080983764853276744) (lf 1269899) (lf 1269899)) (lf 48933166964745) (lf 3227927) (lf 9150449844055423057960)) (node (node (lf 10738647176) (lf 9150639026026098540640) (lf 10738647176) (lf 10738647176)) (lf 101553901350691461298454544) (lf 3440993) (lf 963864884029227052)) (node (node (lf 128104984289447) (lf 675616911396077580) (lf 128104984289447) (lf 128104984289447)) (lf 14832803997) (lf 1138760) (lf 128657088397396)) (node (node (lf 8855301943827497320592) (lf 7674638259462424887334) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906480301) (lf 954848888547131420) (lf 128649974808634))) (node (node (node (lf 253969) (lf 8265096220299510841420) (lf 253969) (lf 253969)) (lf 129206509461699) (lf 3522861) (lf 7896161319033439420456)) (node (node (lf 18143888187405) (lf 5534653800828964536328) (lf 18143888187405) (lf 18143888187405)) (lf 121510599237829) (lf 3285391) (lf 8634040091381441675308)) (node (node (lf 1417261) (lf 7453178237092054122508) (lf 1417261) (lf 1417261)) (lf 193520556703776) (lf 16107233392) (lf 136354475212896)) (node (node (lf 4094009373) (lf 1044949474571059248) (lf 4094009373) (lf 4094009373)) (lf 132506990739632) (lf 1053928081825792028) (lf 1116998268757803072))))))
set_option maxRecDepth 524288 in
private def p17335 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ad61eb83d095670e240994ab186ba10da235c1ad1555113e1ed8a30823f0084022406b823e01ac227846a954f00ac0284443888607ba527c2170499148e1ea83d087cf0fbc1f3447588ea148a299c3ed076d14c616382e68a5f085c186824c8a5b099c0254521842e0952223c4470091146e10882408937126c219447588ea144e24681e688b7133c1a04451815e01420b9c217046d01560c1819d00b20154002817281970f640cc40c5804a028c034c0fb00d2114422d80c50195142e1ac8132832f065c21b4503888e0112225ca8908960112280c0bf05cd120e25b850e82e706740b9405580aa120a23bc03908ed021e01c8086800f00ec00344ff80862a9a27dc267149d012601a8048808b00d40224047806a011a1e3c42d078d0f1621683c4878710b41e14345885e0d121a0c42f068104fe01c813e848700ec121424180760902034c05500d109c602d8270847f00ec11f4245807609120a0c0390281050e01c814281a300dc068426f80b609ba139c05b04e501ae02a806a89d70b5c14a42fd88360bf217dc41b05f505d602c817483df10c40f74347885e0d1a1a1c42f068507ce21881f283e310c40f842f988360be21ccc41907310e5620c8394872f10641cb44e58a3613aa245c5130915116e289845a88a7148422944ad8a4213ea24ec5210959126e24e849a892b127424a447f893a11fa233c49d08cd138e27284e289af139426b44c989ca132225bc4e5096d1196272846489f3142c27c44b58a1612d2276c50b09d91056299841489e714cc2794497892e140a25fc497097d136626c8500891f1364247448d89fe1232219c5310865143e2978432887714b421944158a1e1052007c43b001d148e01c85229523031c01b8a90953310bc54c4a5b80c2296a52ac38714a928d605d8a34948702fc521428380c60a0a03ec05d00f901e602e8078828f01040a3428580c60a120a6c041029905260208148829701040a5417d80c205f20bcc06102f1093e021824e81ab00fc06a407780ba01da03ac05d00e901ee02e807a81db017c076425180860942129c04304a50936021824c948f086c5234a1f817628fa23dc041143d05ce23d8172955f0f5c21b4a95818e044c0cf803902a22a5212ac04304a924ee0a881551275014601e805082c700ac0b14aad859e0ea2555c0c115530b2404d4aa782d20142542c3ef05b911be2508444809700d4025408788de021a291c1a31509128e25184af8a4612ba552c0610352026a143c063050d074e0e9809a954701040d5809a951b031c0694a87857200d410a825d0481114e229808688ef2a1c0a040cf87f60782005c035019e136423b813f0016001454640cf806a112c23180ce952b2a54542446f88de050a550c3fb03b9127e289849e8953125c254445588aa021a54cc2f3068529460208a50952f01740598191152d29460d581468a530bb41be44d18a52134228cc51b0a31116622c8086898714a4261447b88f629440df4491824a0432221c443092110e6057843888e7144c23944478a26111a069c037010e2a640694a9f8902070a227c523089d28ae20a84331456143a54eca49072d14ae2958432952f00bc03a447d8a4611f2237ca9708e510f601c8a9c887301740148074800f11bc23b8439087a1114253800688af115c0434007800e0122252c51309492a7609a8140952b2a5423a40cf808a000c0674a3f805628fa241c069037e113c29184829537018c162809a88bf144c22f4a9988be2a5e2898456952b11840674487887a121a003c00704811176290845c950701140438a8308892a4e092820c9523044c0674a8f8a4211ba250c521094103be02f80ee951b033c022845d0a421112545c037019d2a2621e847689eb14a427a4a8788ee021c21e8458950b04d409f4a838a42114a540c165041929fe02081b3028d14261f9844188821422519c02d146503c602f80f094fb04bc1064a7b867210aa53cc2d906f529de20e842494eb109420b8a73887e145a538c1230219110e22185258a4a10ca534ca6d06f5149e210823d06150dfe219837f14d2149a537c37d14db137421fc43f0a4e10ca535c37d08360bbc26f84c505f529a629484dc94cf0cbc532c35f0601298e1a9843694c30cd421544c58a36131228ac3ab0851124e26b84e50925133e29984ce8a23133c2998514884f0eac21344d3882a134c28d851094bf1304265c533099529760ec81cd0135296e0d8817885570f5c1a9827d05552966212837b05db146428d84de85cb0b9404782ec94af106c18d82ef05f105ee03081b102f529561678a549477086c51d4a55861a0dd2144c0630596086c1444a5388de29462908480949f096c4a7446189fe1182526c093012e006a525c4190732292621984eb0a3614aa523c04305960932522c3df086d290e1c48a4185920baa0b1c03d0172058c0284a3f807a059c0284a3d817a077a51dc06305960a0a51cc2c7146f010c10b824e946b0b1c1754a33807a02ec0284a3186c210da517c42f04da28b61a08433099e28ae29985249453145c274c52909d1289e1ef8a2586b210da511c42f04da0d1a37cc80f03f61be2510c1bb07e9287e0d7814c943b287439c832b0ec9287619083230e79286e50d81e50c7a0c8431d4a1b8e4e0c84395464583ca1912212c4170849223e16a82d9111d) (ReplayFast.packedGroup 6 0x28161eb827b079527661ad891093af008405280448b070e742c149c986c204324e1c35d0609262617882f880d70094035492194da0e0248fc34b01dd247650282631419142e04583610a1501ae07f806a81a724744908257123d000e0528153033e114c0698445000601124beca0504ca283a4a2c25904be282a48bc25f04ba285221ec13508ed068e0d1843c92230f7421b490f92a60a44486490393ae09744ec457f941a099c507454f86ba0c022a5c9630222257a2a4c549138603ec4c4454981fe03d44be454784fa0f2a2a2c1131519150e2a1891111fa03dc48745438a86240c07d89168a8703fc07a89008a7f157421489c90a7e0ec42a7856e8a7f10ac19c853f08560cd419c855d085227240218041007a005c008856f0aca15a416c857f075615dc2b98237047a089c59d89448a7f1574214842b062e27242a38543066a14fc2a485450a96089c1778a5f0a4d11be006800508dd2cfe08a80de967b0e3c1ca4b3b82aa278a29fc3af075614fa2a7c2d90afd14fe29f82d90a9d2cde17782f8939327242154b35808601041d34add86aa10da52fca5f05f1272619c83350852025c1ba808b13920bac1738a6987ee298a4e4c9c9085115ae2b58adc94070bbc293837b0996136a4e4c03d002e00442ae85690aca2724501823d0aee0ebc29d8573046e05541138948940715942ae8043002e00442b98237044e280a4e4c55d0086010401e80170022279c4958259046e27924bfc007028125e61aa810c8b07069c0a04447888e12f22bcc39f161915d61b780f0818f044c06380d089f30d2c51d4493881a0f2c1e6826b02da0d0424981ee89ab13e426a40e1807e00f409780e08ae3089c585456d844a0e522b5c3250acf089c57142f788260bdc1ca44eb83fe13aa25bc4b709dd13ae03384b5887612d414b4483890613aa2a9c33715c914de018807c891f003c24789850a6b0edc214448f8b0615e42ac848f0ae9141e2728506891f123c0fc89c8891f105c21882fb94922bd20f9c4e5072d003e007855883d30d64557416f862e10aa013c353004d032602e805f06be042a029c2d714d1009e049808900c6017400c8013046e0ab415983f705d5003e0f982050b06154c59a8571166e15b4597856714c215ac21881f70836143c264853500c60174029805f06320bbc537811505f20bec01381050a6e032407f80f512f225fc0f4816f0426123c0074b3794c20cfc0498374966b07cc2c18983867610aa198c331085507ce2a98983166a14dc2b881f3166e0d9c2b64b378ace07dc20b843101d2158e178855f8a4a133c1a141f3965e15b4074835703ee105c2188433092a10dc2af857d02e207ca2afc1f708620f5c2ba8563149608942af4b2183ae29f258cc229072929ce26482f89307260c4e4c05d00be2c6429b49838aa607dc20b843100c2017c53985670a4a2cbc267856d01d22a642b58b21065e260c4e481710af9260e02e805f065e260c033856306ba2aba539c553064e2cdc2648a73081a0be42ba82270abd2ce60fb8a7494e70c9c0fb8417086229ca592c3d516492cde0fb84170862143a59ac05d00be2c624d4c32f0601261602e806103a22c9a084c05d00be0422196c357065a0c024bcc06112f2261407b80fb135126164bc805d00c2259c07a898482130d6c0958108966709b41a04b3185e20bea597c06300be0d441a64b2d872205c413683c6803f007c0224b2b889212340f541f183e203545308582965310ec22083f0964f0f740cc498180ce26024dfc43b134313b41ca45098a1210ea4bcc05d00c2017c4bc89bf01fe268258dc391072d07c658d81f10a6d110e21881f7088507c606a855906de07e420b8431086612540f84b2580c601841e741f183e203a42b64b2382c60832590c32b0abd2c7e28b842485630bac1584b1d80c6017c1a64b1b8122017402f8203163304940824b1781fe03d44c04adb95b614aa58acae705f12c4e20b84250a2e2c46274843f081e0e5a341c1ab02b2052a339c6830ce60894331430b8816104c185444382e2110a587c059033a1162586c15d029509161ce824493c30fec16382e8928306a40c68178925b24b44a0815513c124b60a8815712592c2e1c8839485070f4c1eb8282961302fc0588970960f06b41014b0580c206c404d4b038132052a580c3ef03852bfe1868afd859e094a576c2cb15d92bee0d8820283c702cc03c41db83c602340ed4af986c201cc0864239825e0d5c11c4af78bbe07f43cb4a6b863229aa57ac38f072d2bce1ad823895e30d5c21b4aef87aa10da576c21b049d08e61c6846b041908ce119801504712bae16c8ae9887611041fa4ae78992143a572c35106012b8e26184e9072a104c17c4ae183ae0ffa56fc43b09f20f1a56ec4dd06f52b6e26282fa95b3075c1064ad7843e0e5256ac32705f2087c08682b5022a0b441c04ad3869e10da0e9c1c703a52b460e8820c94e729cc2124acf896a1352566c1d108012b2e0fe81038236040a171c2c905c6026a564c3d9086d2b1e02e80b101352b161a9834c958700c403b4ab3817e2aca4c6c0a7013e02944c6446f848211bc0244aa9817e2aa2560c35b02192afe1ef82b2954305945504169817200b40b44abd81aa0c3c0734abb86be10da0efc1ad03bd2ae61518436956f0b1c127416982d20142067c0c1019d)) (q (ReplayFast.packedGroup 6 0x51a607c061035e026a11fc2bf042a08fa05dc0bb070a2faa604c03f007a3022606c1f914e912ae26184aa981702940244c09824a037a603c0e91531301612c8a089807082c0b54529865614a453b497d834225f2588c3d507990abe20c8a6e855b0abc21a82ac808f098c01180468a8b015c2a247738056006a2bec419087d0e3620c8b10838b073c0e2809a86870d0c1c28c03071a0d0c2be857b06d62ff405d80e6871b0d0c3a183690ed60d9c1c28b8f18161cc420f83230e3a07d453a434398060da43b58c0d06860e3419b833b0ebe1e3c6048742868730341ab875f06d21dac1a7877305e61d0c60284c1099e0d6c2eb8c07068530361b48c03062e0e341ab88a1181710ac3c74c09883e2c7c26183670ee626241138782980b0d6417c82230ea1300e2be857b06d6300c09887309807300c3c7841706d21dac1b3877305e6049c2eb81fd180a301e074871c980b1dcc5c7855e98070e1c215413182622ff2600c337123908260fd81bb04112ffe21881f9087d2ff6100809a97f7046c1be4bf996a6210c19588ae97ef0f344fa83a8928b25144ad40af815e01e25fac0dd02192fce16282e6974704a410648cb91962e8a0c2c17103092016402831d06521fc25f7c0630432006a4fec9fd0f5a0ca43e249fd864e2fba068c09902f10026068800908a5232e465832b17e527ee167824e918b03c408348a9927a27ec12c89fc914b229446288a897e71cdc39e83270e8d2fc610b801a97df0cac3d34bed8dc60c9c36e47078dd61c1c19286fa97d70b2417340038072000a5f4c2e70801230617788c0821703c40854ba397461d8a403c8070ffe2044192881c900f201c19483270fe92f9e1ec8adc97cb048c04d4ae785a6088c1928a0691432b9c4218323114120163f7832310092f8e1c8856c97c30d6c21b4bdf94922c2a5eec21704a10f0e1c883c291870bc417788c297b7107c53a4bd984522f62567cacf13112f1e5e3818a97b3089c41b4bd78452089c41548a585e20bcc4524bd587c606025c5c42d17152f4e117830497a300cc09e4bcf8272006a235c3db05690ff61ff846b07f92eae2678bae96af2eac273418188322d5c0c0850509d22c6a5ddc2ef177528a62128a2916352f361148227106920b6114882c959f101c5854295959e0a525e5c45b09cd20b6113882c863f08a418c831e8ad70c942b5492186322d6a1e2c227162907ce16b892083030e441f9818103e60f125e4c419137d0f161c883c4978f11fc27845078a0e0fd22b5c2d90ad52f161928b749787133c2734bc188322d5a5dfc22913122ef62038398977708a45bc4bb98a1a0dea331c1e50cc514260dd85089757133c5d54bb794c2214a286c4e30a192ed616b82d310890a1616682849767088c52b4bb185a20dea5d7c2f106852eb6083810b016201e25d5c2f114452ea62068b14974f10743ae4ba5837206125d1c77f064a1d1a403c80706561fba465c75906521cf244fc1bb15d10ac602e80630112024c158431f85de2c52050c89f01422d3418f489f913e2e84465489f913e22c4191883c97430c74194884a973f00fc01e80e4919721ac18d88ca863f229418f8846973b0d7c19c830097370b341434b9987260f8c1e24b9781aa037a5cac08f06e92e4e02f805d02152e4620f8726971f10bc21687728ecb107c3b24b8d81320dd25c5c525099e288a5c4c21905092da62178b68970f0c5c5724b8586420cac4284b8386be0c125c0c2d306f52dfe514842496fb0f6c5584239866e08e2081c06702052dee1a8803306092b361ee8acc96f329cc5854b7785de2dd6113857114e729cc2774b7385e2231617788c496e30c5c58a4b6f87420ea41d68146906708a4113883296db08a458a4b6b864a089c17c4b6985e22c525b3c22915c52d961938776962b106c58a4b6383ae100252eca5d041901f6017807c96c30ec42144b5f845226fe1c8842d137d2d76017807696930c9c1148b4914ed2b9e18e832910a10bf657382fc96b708a459b4b5985e628aa5abc42d16ab0e4454e42ed86fa0bb42124ad586560c8c46444d588161092230c3610a2e147c26184e315a9074e0e98400880f1324277440588c2101420383c709aa0d1a230c52515be133c2304b53864e0ca443340bf817e0baa5a8c38f137d2d3e16c8920969b0c8419588389697089c5a4cae30a2d1446288842489b7133c26d449b893608225a3c22714ad2d1612683a896870c9418c885095bf10b456f44f7823624820f9c1f309ed2d06192832710e52cee192832710f52c0618f88a095ef0c9418c87f081430c94193831910a901ae050806a804f2cbc0134aa182aa002a4bec0ad160101560518054922f0b4448b4945928a25f2122c2c30489278606089e0951703045504a6d806629b252fc2b914bd13fe05c84fe88a300a422849f5835e05e24f7c033046914be4fa89ef04b224d2231c39d12fd1186209834688970b3c297428385ae0dea061c1b5041902161d78428810314141f9407f85060f32010c155018600840408a8b010a01fc2258142810300840aa846308c22a24224814301020112528c15914a102d605a807a92ff11bc4bf45ed95ee07d40fc85ec951b08a4585491d86ae0c0248bc25d123913ee2bf895709f6256a2bfc9170afd198611482270cc129b60b2818d0279297e109828d04dd) (ReplayFast.packedGroup 6 0x2644ba800911fa07744bb83fb12e202ac12e80db000e11bc2c180b881b702a405cca5112c902a60048574812f00ec04c89750152025c0ee40a9832610da04bc3f9086d015e04c809701262aaa01dc16512e900e61688263136e111c109804907c6111424e8270806f25d40b2803712ca0e6c4ba803912ee0e744b68aed007625c41fd89e114720b1c0ed8359157d00ee4bb803712ca0e744b6804300760b3c552403b815625d44bb803712ca0e744b6839b15da25bc00488fd12ce00ec4b5821713f500ee1608263042614cc25d4039806e25941cd803b039a25dc1ce896d059e00e201dc39b076e25d201cc043013600641274037805a096c4b6402d8356052a004c97512ee058c4b48c4b08be25c40558c4912c600b44af8111006e0af41f7803912da00ec4b98c3d0612002201dc96d08be25c401d8c42805b00b422f8970805b03546248963005a043c4b0831312da05a44b7834b01e100b601680b912d100b6016803912d900b6624896302d225bc02b802d12d5015e06d82571892258c055897306f2081c02b812112ca11b40a88a8512ed015e51f808d182100ee0b08c4912c605a44b7823b007612940b18969005a25ac02b839b160602a422c402d807a00b45f740578576095c28d403b9892258c0b4896f0076058c4b4403b88da31244b180db12be044415d803b015606841038457023a015c07981c088b325b422c8a5312c911664ba8c4912c605a44b7806307de068401e82bb007602ac0b08c0b090e036c4af8111040e11642a88a5d0a79302e6248c0a988725b40afc15f12c9302e4b1820712f9057e5298976829725d40af814a953f25ac011826702a609bc2238c468a27144c224435985d20d64175468381e225822c4c2c9070a0dd227cc0230156111c16e896f051613e22bac15511f91516166896e89ff14b44b942b982a6302a0c6c1ab02be077415d82cd04b625bc54384a709b206344b381a507820faa12dc39b08aa1a0c4b240a9947e0234586815112c900e6624825b042e086c4ba80390a8a15d40714039802a13fc4b48c4b1892258c054821b12de016c10b896b12e20ab44db82b9007225cc1bc826105b6162425c84530222257c2bac31301a900e66258c4912c602a457f8c43073e25dc4b283ef0072114c1038151153d1516167830d070a02ec1ba8a3507b60d4c159425b93f6096c622896484b70b3c126831312be0c1c22f897104b602ac4bb81a70a8a15d44b0425b88be096a055c0a70156314a62ac0a9014a314e4b18c4911f931460ae8974989f094c4b6414b873e052a613cc2712c531360c681dc984f0454066c0cd01bd293e527896a88ef11dc2298005184d079e242848b03cd31264ba80b7147d311e576896e988313f4174491f92ee026404682bd05860b044b8896d12de092c48f8b1100fe0d94175491f86de0a22240c09501220c54125801a88bf287c4ba4009897a12e422f800888d3097412f8971070a25ca12dc1c312e108fe58481c3857a25da0e0c91f12c105a601d82b900b602ac11f825704b625ac4b9802d02d225a46258c4308a611a42408c4905b2081c0e181c102a205fc62089649887044406d895e847f02ac01d82b900b602e44b48c4b047e12f422b811112be09bc61e8c4684df0fbc4bb40b9817228fa11fc4a5047e0c1c137811101aa257a22ac39d12ed09be62582b9042a1294120839b047e0c1c055803b00b6114c22a8469090212bc51f8c49011a023c1bb820718860dd44b2833f02a209bc16b81c2989706844bb4c49840e0482623c0db12e531161cf89749887056c0a5416182c225d2024c0a7009112b612e825b11fa03744b9443d84ba12b202cc0590879021e088895f061e0352000c143010e2a3c0008c2694a705445294a85873a0b0c2528473048200342c14a5392ea02b447e81a7073a28fc05b8963040e25f45298142815b02b40d3815313df097423142c585320b1227ec29912d512b615d8c4309fa12b425284b904822a141078211051627bc4b54c4383420fbc15d83e89883056c09e4c3f81360b2420049b7987e26dc1488970987f0a4c146896e888f029c2238c18987b0aec1bc825b05bd12ee1468c19078212ec2578270987705540254c19851a306261cc02d00a130de10c823689ef07f427b4c3583fa07d42ee4c3384ba095c4a5449b83ea126a065c05d00c2032a618c137001d2c9e031806107a5269602e8061164d15262a489a4925f024400782029247248c1e0892e958b03b45624c2f96fe2c2a616c3df146130ae1d48a47079530a61d483b2896f26140074297852e12dc1cc4c27888a0112612c12501cd2b564338ad511bd308e1de83a29843291c1d44c1f94fe0ea260ec30d148d06160fb818497972b8c58f450782ae141c1cc4a59883e2962057c435033100a601480ae97130bc41c88229072a09b45e54b338ae20ca45bf4a5f85e62cca231c2c308c527061638252880b10b42024987883610fa4bdc97b01f603d44c3497b92f603fc4e049a592da26b407b89a48b330f042cc419d830606740df43f1883e1ce2162c2c5171106be0d7814684ab0b2c10d8254850b086414243c387e2297c1e14c1b836a0fd260cc2b905b9305e12583a496271064589840b08122a7260acb7f0731304e0198bee8187030c574466f8cd619b41f1866e950b02b45424c1182b6))) (q (q (ReplayFast.packedGroup 6 0xa3c4a340ab815602b433b40b98366080a056c6730156088c33440ab8cc219ca054c133013b0234101409782e22e62043c3d70a8d020e502817a80bf0eac1fe405b864e29d202ccbc7072d015e1ed8a24809708c44e1404980560392023c063059a026a01dc26d052a297a01cc31d16b500de10f8398806b09f455a402d803600361178b82801710bc004c41b0ac5001e15683df05120d4c15a400387ae0f2a000c00d12be00240668003000202f4625896880070004001823f001a257c0048c26800b02340a340038006001c4b24003805a25a4054800d12be000400488fd0016000c0888963161200d422684bf000a00ec4b64005800200344af811112c62c2408989610152022c044800911fa001401b896b04de13e201bc03317e10016000800d12be04444b18b09001223f41318267000a25aa01ac001001a257c08889631612027400488fd008e012c4b584ad04ce25b4002c44b12e5000e0168969015200344af8001013a023c00488fd006a114c22b8a83000611142398005060e012c0a0823d0736313a005c00d12be000404e800911fa020c005402d801a257c000809d001223f405e896302222a82006c00d00722592006c001001a02f406a8009006e00b42508001001a03044b880d5060e002447e825d048a25da01cca51001900de073831112d900b600680b9088a002447e815500020034060897101aa027400488fd0a5a25cc188896d04ba012a006c0d500b625a40038965033e002447e815301aa0c1c016844509422a3c01b845502820034121403781aa002447e825f061e25ca016c00911fa25a4003896502a60354000809d061e25cc12f804a800f00040468c51028d0006000896d059e016401b897100ae00044b68007005a25940cf800911fa054c0248445151e04fc0a1800507360954290896f12d600e44bb404980b200dc4b8800112da002447e8007005a25940a98049149d016601b8971000225b4021800911fa001c016896502a631545828967010e0e6c0d18a8f088a016418884fe80b3002447e8007005a25940a9803712e200044b68043160a259c043839b03462a3c222804912d601644af811312c2017c186809b00661202043c03712e200044b6800911fa001c0168965061a25cc51b8a9e80b70c4c4b6405980b2259c000896d00862c1400082cf12d9016601b897100ae00044b68007005a25940cf800911fa054c62a803500b22c3c1cd84d915da25bc4bb83c107cd01260118263009100de000896d001223f4003802d12ca054c62a8087073628e44b58023006e140c2584037800225b416380870736093c10789c1006e25bc4bb804300b62c144b383c100ae09c4145853106260e242a54087806e25bc4bb800112da0b1c021805b160a259c1e0802d12ca04d402b8007033e002447e8153034611c423c847d095e125c0ba83e507da0ba41458273067e03ac341405b806e25bc02d8087000e00b44b2819f18aa00dc4b7805b001223f401a8057000225b40a9839b147225ac0118a82810f015c003802d12ca067c00488fd02a6315401a8476806f00044b682c70086002447e8007005a25940a98b0512ce2bb41cd8037034625ac5478023088a0ae41328c1d12e5015e000896d038625c402b89770582311a02bc00112da010c4bb82c112de2a6c15b8b05123e291a000c097005a259402b897108aa002447e800702a6067c0a18479092e000462a897712fe097c4b9808712c6290c1f683e8800300b44b28455000e067c00488fd02a631540004097857e25bc02b89710592002447e809704b211a427e82e6812f001c0168965033e002447e815318aa118c4bb4057800e00b40af403b815a25da016c1b3005900de0558b11058900b60208007001223f40168971153625bc01d896d02ae00da01dc02d12e20104163809b003225d41cf8ab6806f00b44b8804104d60b24607809b12ce25dc1e0803712ea0b2400488fd05d611a40ae8540806f25d41fb83cf02ba1532016c975000e15e44b68b0d073625dc004843d11f9001e4b48007006e00b44b24037801223f40aa8969000e010c02b803712de018c0d6809a806f00dc4b3896900ae00ec003804304d606b404d83d312ee0f042a6405792d20b3c0034037807600dc4b88969000e010c4ba800911fa2a9404b8a6d05960fb44b5896f0046098c223403b807625a201bc96912ea0fec00382c712ee010c5528967034a0d644f0828b006e10dc14e82a312de25ac16083c1042609c425984d907d5001e01b897512da001c02b83fb12ee0ba41ac80cf01b62a2c14582c3001223f40d48967086e0a74151896f12d60f0412c82710946090206dc215042231044b740cf85d20d6452240ab85320ba202bc00712da00dc4b8805712de033c4b380611546259400488fd150e12a4226825d015630ea067c16d00ae25bc4b6800911fa25c412e8007019e259455183d30b3225da067c037001223f454384a7151205540d140978352313202bc00700c62a8c4b2897101b625b2003c96d006e25d404c82b70076025c00380cf03c225c41f68545001223f412e80ab150e129425e82df18320b741bb896b051608cc17f835f12e604cc61e8962800f001c4b2805712e2036e4bb800911fa069c0aa800911fa02ac4f7400792ea25dc00381d1001223f402b818d12e1001e01b803b056e) (ReplayFast.packedGroup 6 0x85409b837700a20cdc19c86b70efe1d4c2ec8747044a0de214cc1f703f2171211cc137042a0ddc028832f066e001421884170472107c3b287670e721d2c35885d105a608942754239826e08541bb8051062e00142188a75047207dc0fc82970b7608942df40c583aa031211cc43114ea07dc0fc8c150b7d02c601d80b103e32f4418240b183e200ec028832f062e300453d843506ba0bfc09e801504820e840a482a314b603540a380df125a04541ff82e5079a0604338866f0161060614c8957180a2832058c0b1083a1902058c0b105da1a643bd81810c5507c601d809100a20cbc53d80d5028e2f441828435041a08040968c3f07790786179876e80770244028832f0276006c10a803b03c2086c1af843501aa051c106812d16ba0f2c0be80ae828f058c14e80de8077014401d8163065e03861058b96807729ec0288091026e0f3c1d0814902760cbc18b8c01041a04b409280b7125a006c10a8b5d022a00ec1ec83cb079a09fc582403b803608540be80af060a087c6098245007602c41cc84e709de133c271837d0d2e1a2433a8a5f0d210316096820c80771a6c352868f0ce21a4c01d867c81631a5433486770d160b4c52c409180a229ec00c80911862003c1208147091e26141de83a480a32e7c0288089186207c455380e480a30c0c01980cd06020d7421a8a6515ca03bc600800514f6304c06280e10472014409b80b080a30f2c0bd8033027a105c1ac83a102260d2c0b1820d01ae0c540288ad508860c4c38283e30e0508e621a8033019a038460980b1026e0f2c0bd823906b305746144239882e0e84089834b02c6083406b831504710d2e60180e6852f07dc0fc85b8847301441958321170a08e436f884f17aa214a11cc86f0383110c37240b1886a00cc09e83cb02fa02c40b1820b01cd02c610680b1033105f60d8817c81c300cc070813d15a2070456640e195b204b45f58b62818b304c01980cd01de1dfc06280e105ca2b640e0c12d17d5038609b853701de1dfc10f843103820384439861b11aa1c2416980e91301038621880e10b8a07dc52541c18de218241a58896818b00cc09e80c5111620dc30480e907ca2b341de889d05b2274a062c21f018a21cc0708602818b0b4c062861b11aa03a41f289cf13a609b41de821311cd0316169821f08620e6414b84e90a0a03140fc8a4a818b05fc1f28acd077a18844e989b9018a0fd2070c1f90862292a002c559000a08e419b80e0800b0014181832f062e1c6453d81c105a21c7c52c8714838300145c1830506a203bc4e1871914f60d6438789c303810d663f187b70f7e17a41698225052e272c07d89b28533245c619894e800b1c642ac8a7b043e00cc066835902fe04dc1c48215073e1f8c32a87b70f7e0b4c14b839909d214141f28acd0fd60ef428389b907ea255c0a880c5000a0a644e343e585ca07441ee83ff079f307c1dc439f8e1e1c642ac8033071208540e0c71103821c6a1c4c55700350d6601987190ab20d641c4858500350e2610f8a7b042a08643de83770d8a1ebc3f182d30bc614dc195841700ce13ac21788ef0fae0bfc12243598066087c38c855914f60d64365858700361edc10a83770f7e17a41bcc2d300ce0a5a1acc55906b21c3a1bbc35f14ce0494088c10d01aa04421acc0330aae006c10a81c10e210d2e0ff8a4a86271c0c37186fd17ba08f45084047808e0f2a187c30f01f603dc4d7430f800203d44c5418588fe06120adc02b02b60012184c163016e0832183c2f302c10bf6402881706362042174c419083622da173c63b0ede079439342df8e4a079431c42dd8f0e18fc0f2872c859716b42e481e50bb10b1618e83270d110b0e353862f0376197a160c31d03410afe3fe8601023621a215dc8311106089c44842b98c5a189c1138622856f2ec4155418386520c9c371405183062752002c00500a103ce079889485670a041e942a3805604f20c1c9bd140227e454a89ea814707fc35f406993ee26740c189fe804b0094051818300d10a761058b06852b0a540824299826e114455380ed01e20d54538429592f203c2060c0c105d50a3e31e8647064e18e2098c131041901660fd81b700b109a618d8a57095609a2144c38f0ad909ce18b80e284e310645ff426f875a083a12fcbaf09b62fea05bc0b7154d096e03282b284ab0b6427b409f806605ca00fc09f003d03fe4c384dd0836088c1698325017a0e0407f84b4849b2cec46f424581da0d32121c435079500ee169803a84830cbc167824c847f09e4562419d81460672118c3df14c508561ae8bd284270f541e54211807a1dca081c1fb0205083e59a83fc83c3085c18240b181622b0a0a5c38f063a052a0e6c229064e2f2a0e1c4170a5629d4272840b0ad907061958b8109ba137c274851909aa15b20d5cba900b506a61778460834f0e3c49084071631068e1ee8aba8343107453a414b82962cda0c6c41b15b505d60a58b4682d30cdc532416181d2157a0afcc1b0419054e20c838f149215b20a5c407072905060ff852a827f2dec09e413586e2026a090c3cb07a60f644fa411d8832106c41f411383660532088c02901bd040626b84d10a1e1374080837c821f106c218849a81e72f344228225110d03ae2168aea81b7036c2db81f50b69036e0fd81f70bb503360218bf0817b106c17e40ad9292)) (q (ReplayFast.packedGroup 6 0x1d1c01c873f03da083c1eb814a841f28940f7c8cb162507b6387803903a707e40fb86ad035730b42e5418f9462172a048c73701221c8202dc38b07be016a048c70f01221cfc0fa814b97821d0a048c73b023a00e438782f107ae016c04883ca80b707d40fc8a310bd500e639a873700b600e40a5873f05f61cea0a5c3d5164a08045888a5b15922b340a5836305920cc201cc0390e69061657a81b702f30614278414b80220dac17181d2807300e402d811d029620ec09088430f4e1fbc0f682f314c220e20a5c03900b6047439f81210296063c114885d02f21fca0c7c229045a0bc45c487fb03ea063c43a8b71084d063e0fa818e82971eac5c487b282432bec58840c394c2213201cc73500b600e439f80c30402048439d82fb0e6d04861098a3b16dd030e39f87370e8e1d04114841d0296073439e83690e7100e6387811d045a030c42c883b10c21fcc0fa852b098a00e44248bd7045a0da442b83270355030e387805b023a0c4c06181211086162c42387ef04da0e440fa8adf02e21b7412083dd1082083c1d6866282430b0414840c38e1e016c08e822d01861fbc0fa8433092a2c440b681ee8187016c0908213018628ec1d68c1e82430c4c11481210ffe1fe420e814b0fe207341b487f482431c3c08e81f5045208b42958b6909ca2c6459e840b10f2073418e812110c90c4e387805b023a20fc3fb82f103ea0c4c517886e862721cc0fa82f107aa0c4c109826b0682124c288431390e62d0418e8312866300445fe81c51745016e39a87370e76016c39f82fb97121d0a160c2f10452047411681f508762c542768229161621ec5a9836911410a465c487fa83db07d4517417983ea26fa02dc0f100b504861b4884e81870e841d18a3b0241016e02d8435018605e41e58a3b06f105e606181790f4a14d408e81ed105e0e9441841ed83ee04dc36d4179818604740bc883f108214d43d383a503ee04dc36e417981861cfc114817910b62cf427784c908560c5c59b83351091063e1168b5082f3030c39f842b062e2efa048c26b0121030e02d843501860f2c51d83a106b2307a061c7350766016c119811d045a05e441d87a7108a20fc42082410fde063c1358a3b03da149426780c30be603a41a241ed908221140fc85f306b60b9441e82d713a628340f689f7142e11ec1ce89e8831f211412087ef107608b40c7805101860d8c2f980e913a20a341c189d2818708b41ad883d05ae0494061418f908a07dc0fc86dd0be60d6c172883d05ae282450989d3052207b44ce818f13ed090611681f505f505e61d98233023a05e411489cd0482217c3da887d10ee03a420e8601039a0d6c4344241845208b412087ab10c2216c20e8051039a07e442b835b0bed090611489cd05e20d2c07482410bfa0d6c172886505ae2822120c38f167a139c1168415083a1d1a0bcc22d0f5e21cc436817906b617ec0fc82c106d221320bcc87110c60c9c1208a7680b704740bc826b1476016c1bc833110561e9441382f115921b6c0fb809086f30ea40428a7e86630044166806304d60474116837910761e9c42283c915921b7419887ef17fa10a41db813103aa20f410682d7022a0dfa198c845045a227c0488bb505e620f4198883886f3047411683790f56216442d8bd7167a1394564839f0dc10de6135873f04520bc421583171312116c260405b8e6a05e451d805b07420ef40088a3b0752018c16683790171016e0bc805b10b220ec430885b17ae052c20e8849039a0da442b405b823a08b402d87a7107e210417d83c983ee10dc1ec86dc80b70bc41e483b304d608cc08e805b045227344f9834b03da024202dcac900b50f261e48436874b08b417d439f83ee14aa1c5c1f703ea1b32098c01117fa0754098417982f20f4a1c4c4ed15e90de60628bfc869708a43db87b1083a07340a587ad06d21ea202dc22d0f5e20fc372887310da07dc20e82c100b60c4e426836910c50bfe0fa805082f306c421b83d902f1025608d8094856b211c5ec8872853b0cbc572429987aa0ffa116c4310e1d02b626e8bfa812b0e042868a20812310bc516404195ea08b201fc0ad120d00f612c89e4802302442c08041002204bc01e803f01bd01062b7803f007a157402080950aed090628f84e3050505860fc81608087055c021423984b2276a0dac23d07c625420bac227071e05d2045c3510609005e1c789a08023005c0088556802f15742b9821f044e08e42b240118ab607d421881b50aba2e7c18b81e50a7615cc20b80170472159412089bf038615ec2b083d7011600fc01e801101be04dc099850b00ea0e2c15a4241807e00f406f8127035615ba11ccb9f011600fc01e833701be2e0c0994017836a2e7c18b8573002e004411b832f05fe30520dac0910b01025659f8528812310ac19d853e808705444954041808601041d4405188322d42002c00500a2024409b8431062e0cdc19c832f04722f3c1088241007e0254604856f01be05e408a81b505320abc2d341b58082105c17f81b5053a075c0b583ad16220c4c2aa84430b450c4e212851709d228a457a85a8836b01041f683a903690bfe20f8568853b10c417f41b5808210c41d9816b036a0a7417fc59f0a720a8e20f8c0c853b15cc14e8a77084a107c2ce429d8a2e1474274844115ea0fd416c85968473014419c82390f0e) (ReplayFast.packedGroup 6 0xe445bc821f04621b340b88af509ce13c4279847f078e0624135825a816b08b429584e50186043c05a85fd1222046c0b086e6816b08b41c882ef0169043e57a8874818708b4177866d0cd60e4405ac421145501b608e80090e1e00d40208065022e01ac02d836700be145403680b390522d7c428406d86320bbc08e822d0a562c54272822915ea0aea02fc01116c21fd42c9886706260f6c02f88650cce061417d405b802201ac3878065006a002402083d5164a0d9c043805f022e0474116805a80d701040618011006a01042ca806b086a017c436811d0e1e019408b822d05de1084036886f072628aa036c03500d600241a48afb0a4501ae3fb80090e1e00d4020806506ce218c2fd811b16c2244433481610dc9019639b803500120d54488837100ca003c008812514b9019601a80090e1e047439f844f06ce0d54488836f071608b4035405b8a5613942628af500d90106004803504261cdc004836f05c2016c020870f023a028403280b305e220dc42a8bbb10f502ce0fc85ca80cb08b443985fb0546213202dc04103de08cc01a870f001204741ea8b2506de043c1b380a1067a1cfc02d829700ca0bc441b82b50dd6180c033899080cb02d403d80b30801016e0088b25159a140452e404180120dbc004803506ce1c3c08e80a100b6019402082f10e8d016e08c886f00b6070208cc35515dd045e0fa81f90bd501ae035852a821f004404c808f026901ae262806a80db20c44328921109d01ae39a873d12421ce2032c009006a016e1aa8910806b00d441f815f0e1e07b400480871782210a01ac009031e057c01a836700b608fc214802714c2004406a83710422037c0968bfc80b700440c7800902be0d4c01a83670852009c1b8806d17f901060fb86ac806b057c0c7870f023a08b402d828300ca00d443482bf08560c5c5374035850601940af870f031e016c004811d045a10ac214831700821fdc2f587f504e210cc26e847f04621b3401a8657075e1fe40288bd5043e0adc3fd4035974a2f040b680350ff501060c7842b062e0a0c032815f0e1e016c1458009023a08b40c5850f099201ac02081bb113e043c168811b06de17d459b821f0556110c2ff4041823a00240c7815f05161c3c02d828300ca10ac214818b00d60c5c0e9822d0b72046c27b810f07de06f431183af0dce0bfc110822b008101ae116843308fe10fc24c83170b1e164437185f90376227c28482bd06de212c10482ef0232045c56d82db00d612e40c381a508a5074e43185fb0dca046c0dd810e8317057c118800880cb1d140af8c2d0e1e047403286cd14620f5c1074065823a0024387815f00ca0dbc61686df14620f5c221885080cb0a0c0c7811d0e1e057c02d800903a610ac18b82ef045a2c5410f822d087613b4219847f087e137424c842b062e30b411d81bb041204544e48065031508ee371837b05a20aac58d86e88083087c08e822d087613b429284f3087e1414145833f165214241f982d1037a0aac15c86e9075e0f0c37384b1093e01020e9cc2d00b608b43fb88630dca06ec44f84330a1e0b4423f84c9058230b43728319166e043c10f811505562724437806502e2061a0afc18f0e1e04740e9828304762114413883d176a10ac18b837b09ba13845ff844102be17ca11dc28303a6063c387800906de0cc421583170e6a08a45b384cd0482214c5ad84c709da2c6459e830b047621da120cb6709ba133411482410682212c26384ed16322cf41858865047708ec1bc4331823a21c44178863109a0b5c18c837b09ba13845ff84410bf6057e092815e8507260c0c741d3831e1c3c004811d045a074c1418845106a1ff40fa836710d214ac2628921176d0a0e0e9818f0e1e002408e822d06ce0dbc198843f09ba0d14413883d02de0a0a1a2c70f031e074c004836706de04740b7822d066214ac262843f09ba1cd41a0cb5b0506212a198c1f50fde1fb43fa8af704810c4e41689bf10cd074e3878009023a08b441f8871105e1fdc0fa843f09ba0d9c1b78863109a0c64141418f8e8e063c39f870f00120b841b780a103a62c4a036c06d14e10bee11886e2831f1cdc119800905c20b940c7883710fa0ad443582d705f6232c50342fb86de0cf20c7c2e10e7e232c0c7873485e308b42958a7509ca102c58c8734831f08a40c7803883df1cfc17082f10e1e07d4004811d045a14ac26281ef106e21ac490836f10a90bc63f687ff100e06ac3fa42e3881629d2170c36700110b061b7884c8523055c492424184522b8c26e828284270f6c53141ab845207340c7c40b081a052e539839480732d9c58f40098e1e00e4004814b0e7e1cec21483ab0e82063c5308739180e2f0c57a418f87b6063a0b0c1b7021d040617081d9080103f652d8b108123046c53740098e6e047401c814b012203f400481010e760bc40b085ca80131ebc3d582f10d7608b42158317020217740ff898300121eb2080c361024a231207ec11d0072052c04880fd085206ac2c68a61026e04041db41ab823a0bc40d58161845a0582080c01101aa04ec00d8147041a04b45fe8249183d03f61ef8a250f5a1eac17887af185a1774116842b062e29843d480f90013002415780f5031903e607e8b3114d6130407c8baa81fb03f40808bae82f305e458d420f88861fea0f6c1f703f21b7461685f28297)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c08c871086472d943ad43138e461cb439581190e4a299c3938b91064230bc112872086171bbc37b86ff17661ba201cc31d007108ee1ae89a8826b08ec0fa813485f7049c57c421581920852178c423026e28a416e423b84761b4a174c34f12210b8e44082d711550b865e88b8285b722e4442828910850b06368880f1016025c3cb42b583ea07ec35e41ab8d9e07dc3ca418383fa07d42e3410187b6040208cc3270355038e20b82e88147028c3834041858a30c4033804081472fb40c1832b0de5010602082c51862001421181190141010616280a30082049454081391862006c12583a081470b14002842300820494051833d01aa038a051cc31023101061628041000a04dc0ff80a305820ad2051c2db03f2028a16dc5df03ee16f20ffc2db03fe07dc2f342db8d9207e42e142c5808204dc11642c180120afe599840d16e90af615c86d103ee1e5a15cc1fb03ea1afa151c70d03f21722020c1370081078e53a80eb80120ca41918754808303ac0f183ad1862075c0208ad883c7078c075404184020104201428d844e1d22107c227044a1ee20f1c3ad02bb02e41d14037806e2e0a075c0eb02ba078c6008283041229d400483290ec1078e1418209051a29d20aec36903c603ac151815c83c703ac104832f06060cb410f8a4b0012057419588da82bb0824171841704122a743c240eb81d630c409c80c50036026c12483a902ba0e82075c20f001203ac0f182bd082e29d4295841f09ca0d0c3b3857105710af6004832306520ae6600875481d7083c0048a1d01d5085610a804a81d7105c15c8517084a107c5c887650d6203ac3b5400d8192003403242b989d2105c15e843f081e045c5c78ad70115083e1078c3100cf0dcc033420f86d20ae4004820f057b105c15e852b14ea139420583970eee1cb43c186b301d706ec07542bd886210242168117084a2d2c3e442b98012105c196832f13520d441818b8f043e10fc52584dd0eee0cac53c404b8096006a15bc9f908ea27aa15ac2b50bc607fc36242b583ee07e42df41e3885a0d0a0c8c19103c50aae09780e685530aa45d0875885530c9c5a642a38efa0c9c3b042978eba0c743b4428d8efa0c843b6428b8eb60c743b34283883e1db20f7c41d0f0105361ee81a4825705340b5406b86e601aa094c12b03f607d4363406b80b204a4035418f83de063a12fc40d083a2e9c3a78b6d0f0108ae20e822a84b7096c2e081f90d8d096e0ff81f70bc909063bc83270eb908ee0fb879a845b08b40fd81f50d5108b638681f70d5508ae20f876884430f7c558421186ce03c2107c42311950826218842d0fcd00b6199802c83df07d40fd86c483db088c44a41d3825a01aa0e2c431085a1e820b4c2c502d107063e083210f8906965ae819881cb039405b80e2832b023c099418f8daa07dc3ce412b8dae07dc3cf40db81b604ac0fc81ff0d71062e00a813c822f10c408b41698cfe0c84340413583f61b0a095c1fd01b502462188090822f10b43ef410f81d2097a084c1d715c2100c1ed8500812307dc2be402d825604240874009801229ec00480050e8e1c84004813502d200b408b80090316105c116809106a20d74219873b0e6a1cf4356870f08ce03a40814091801226a411684170e7a2874048418b83ca04dc31a413580121cfc0168117082e172c116835f15de2e0c3a1821f17bd045e09a81a3022d05a66008008805b00b40048005800a02c2033c0c5013500b603387fd0fee1e4c01685eb022e05a4004818b0fea1064116850f09ae2b943f98c070fe226a42a78303086a1fb410f848304da09ac1e587fa831705a448e800880cf05a42158747001200b40b481e50b961cfc48e81170e1e2b9420c822d0a1e119439e873b0c6a03a409b8acb0d5a019c2a78734831303a41798b8a82d3002419c802d022e0c5c004822d065e06240b487fe831300241978189005a045c18b822d0e7e10640c5818f012221aa0c7c02d022e08b41f88a74831708b43018bdb0be9062619b800882db2e341014117986a045c3c94131811a04ca01fc03f121e0a34149890a805b00b4004816d0261061e497809a82db0d7c21b835f17060aa42484131805a00241bb802d00120d7c21b8125021a0654106411986d604c2016c009173a0024064800902320d7c1168b83043e00cc180802d062e26a439f8419073213b428e816d0f6e1ffc43e886b106e07d4029416d87e210920b4cbdb0fe100c6018810a82c30354072415f80e6042a09ac38b0f2607ec35d411d82ce2e5a08cc169001101661b9809a808f019c02c40118022011a01dc011007502c600880b0821f004457940c38022304a016c011005902d60088c3e816700440e2409b80222ff2036c01117c9006e008801a80d7004452e406580222f3a02fc0111609016e0088ac68083004455440358022026a004c009006a01041b884b700222ff40968a5c8083016c032883f0e1e045c0208035023a08b4214852b0756139457a884080b700241b7800900b60d4c035870f00ca045c08e806d01660474004870f006a0104032811700d6016c1a7835300da017c18c82ef045a2c54114873480db10d41a483ca80b700241b7806b0e1e019408b80350012010408e805b06ce2d8402f806d0a2a02d43f888510cca213c0c282310dbd02d618c82ef07b6045c05a87fb0ff2) (ReplayFast.packedGroup 6 0x82452588e4837f06fc21583bd0092039a0dfc1bf084607ce02d833c837f007c0df81e790f6234c45e81e311cd06fe2148009003e0edc1de833b037e2e5c100812d059e00d20dfc5a10b4a166c2b585aa833f03540a341579416256c4a2826313822852011c95b1416098c1898a14803f008c00f8157033b108c102816302b629f4050833d13d628040a88309026e05ec15b417f82ce0c22053ca7d014d055e0208022814b0f8c1f9401f8046108c1028041172e04b409780a1067a01240a78139026e01d4289801e809304bc19e80a112b6082c05280d5009204f2052ca01014a055c102817f14fe27ac0cf81e7037d066e0c080088083108c1d98041077902de20d81f28047008c53e816300b704bc5cb4023840a02dc0a781eb091a1124245848500b604dc09c802301420cf40cd812d00ea08640b1817b0339086619e80a1029e007a0acc1c902b200d412483a683372c8c0cd419d933e27e40ce8a008337016c053401f92b6007c4cf40b78046016c0cd80b7025e028419e895b041628040ab86870d1e19c45bb869e83370c245cb4143858e0302053c33d01cd008e02d80a707660e6c09b8167027205940a7820514fa07ac050833d0912122c24684a1090a11240a1820d025a01d40118173046e086412d801f1332266c54389968287029c0b280e194fa0c4a063c2a11571029e1de805b818e0c2402d842880ef01dc495405b81c2016a03bc92504ae249a02dc345018e05f4004842b041a04b41a4834b059e04ec0bf8a7f01da0aac5208317073608141a6807700b6065c0cd829f045e029c0ab8155058a277a053c1eb0912122c2468a8f090a11240a1827304c6029c0df89dc84e7277c4eb89b0845f09d415f822f04e6054449d8943078224c2139c27305b21a541138680869b10ac10680af183e291c1a68a54869708cc52282a7854e02ba1a4ca7f027a00545a282cf859e307a1a2c0c7076d0116022825d82aa00f601e826304ba278a01ec03d13cd0d06483890d04ae2422162c26313b90afe4918928853b044c0b5428b85560a2a063c0090556031a13ac933129a0f044a3404583d612342248045003e029c4ca8259131d047e595811e804b24f448c8935004a244a063c0c7035306a4215402384b6263400f8045004626420d4c137051609d41f08139026e021421b8363001e006c1a481a88517031452042758272031409b8075055a018c00d8275013505be47f8a911201031e0a7820503d61224246845d089210a40b780c6845f25644a983c11269031e0b38233045e0d4c15080c7085508be1198ab9045e10aa12dc955127e25f44ae422f827208dc10c8245018d06d616c82c4818f04e40768137018a01d40a78165041a045406c811f010a2f7410f822f04b60f8c0da8915018e246a12dc42d04b60a2c45682bf11ad0a2e16c88ed169d08be145829d0ef9047e4c6801f023e0002025c22f009509c650c8a0107de2852040c27101010cfe3e381710de90cce0b886fa855729f419d816305550c4e16480bf818202fc10642c597720fd215fcb75159e230214ec7851616139c267829d11862f1214ec8a30f96301c453428b8c3218445bb860c84e71a1434e8b770d1909a6134885110860c64433426984d22d0c18d88c884d32c04457422d85b2232445788d903c7089c5de8b4683532bfc10e41a3883610ec2768227072a104c58a4103844608f4134404782060d0c02381030e6201cc2eb877b023607f40d4875f064e079432182c50f12068c0d041a98ef608ec15f876b083e0bb2023c1030ea201cc2eb877b0e6207f43c181190ebe011c197829d06062e3c048c21f1495011e081873100e602443bd85d703fa1dac023832114ea068e218871c80e7040c1a181030ef601cc3b58a670ebe0c9c3988783012208b45894091826e0794321407382061dec190841f084a145c0d187510f0601cc35a80910e3901ce1ef8073042a06a43af41a38206068c3c6877b0e62078c139876a83c70b5c20f8321084a147428f844109c60fd410383808347040c0f181030ef6068c139ca670ebe04643c141a382061dac20f877b0642109428b84c30e86068c3af8bb303c7113c3a841a382061dac20f877b0642109428b81a30d6a1c7404887828207040c1b48313067e10b40f1872d051629d40fd83330d65078e189833f020610b40f18183024e03541398a28867f300408142bf84762872151c1e50c79040e216841702060a8c116843f0a56145c2728341057e0bc62b88008857f040c21682a3045a105c21f851708461c940f2833f11961092151c103057e108c15142bf85e20ccc3958327057d0cce0fa8332857f1cb415f872085e31c940f281370c71040e081842d082e08ec1898a1d084a0bc428b822d087d0cfe31c82c5174d0c4e20f842305ce0b14115425f84be29d2081c417085a0c4c0c1852b0a32040c19f834188460b7419182c514ee1e0219fc31303062f02081c417085a0c4c0c1852b0a32143c232842305460cfc5e085d30eee1d3416e86b30e360b14081878101d229dc5c38770867f10b420b843b09da1c8c3968be300110a8e09b8bc105b9060e0c182a2808f107c20586b104561d9c3a585d1008e0b1431d433782321c92189c41706260cdc0f28bc10e3618fc09b84430d650cde18981f5045a0cce09b833183ca18c2194c7130e32)) (q (ReplayFast.packedGroup 6 0x28e140821c813722c445f82d71111022620c85ed17922d4445c407780ee022445b4093883214ac5e08a4b09ca20cc16d408f80ee2bd458588ea8113088c113889680ef0894113888880c701dc0318281003501de121824480eb0c04181843501860f2a034cb2f00d20192015c01b010600aa035c419153901a61a88281048900fe12980d1007d018658d8af511d500f65b9818c806b0e6457a8229113100b621784310fb500ae009801a803310bc21887d6802b10bc21887d8802709ec55a40118832106c45a4005807a029c00280750021003e4f58151140100160088005026e0c22002c011061200440ad81630056003c21c8015040a053c0b384290012006c60b800501c6296c00c8a35016a2bb4156805f041a037415b80a3002601240344019841a035c06e83148023004400a802d0022005400c8035130a01aa01ac01514c200640088015024a0014612813701be2be41de831105ca02ca00cc0191526004200cc019002a003c035801080330024007803501122f445288061002a29841de8018804326cc4f289bb00422522037c1ed1169019e4558223111901860cd83a9076d00d600880150392075409c8125052a00d40c8836d06c2231202ec8b30446224a027c225044e21fa008c011007b0da400a4011802a2984008401397f2110c4fe4011802a01dc008801300ce26940074013817e00460088077002a004c02e803d15da013c05a82ad005e006c12380cb027a01bc04d403d80ee004c02e8011002a092c05a8065077a0024189830d00790176030805d001e02bc06240138022001403b814300262a5c05a82ad043601941de80090033039c01e4013802601740318173055900460028077002a0064008806782020162008c0050032031c03383bb002200cc09d8009030202240704011800a0064033808f01c2001400c80c700ce0eec03b813d07be023c004818106960834100817d025a0042047c13d039e016400a4089811e0302033c00500ce006600980190112024c618800f096e033c1de82370335031e03b80c707b609bc60f40c7818e019e0338014818b003c1ef82b080ef01dc530801480ef033403b8c31039207540628139002a006c123803481ef03fc47040f384960192062c077019a029c172800502ca02ce119819a80ef0334053800501e601dc2478015018a04ec00d8247016501de119807681e703340538a511845039e1868014818b023c06240cd814e033406580cd1862001405382e5002a04e411980090036092c1ac8180819b029c00283bd019a29fc49640cd85ca08cc00480ab00462822065c3b30539031e1de83a0818b062c12740a7814e02fe0ec81d1002a003c02c40b580660332053c20d025a005425b8058811f026404781dc800315242a1825912f6000405380f71345029e4d58259135901de1dc82e5033500f601e807704ca09844ab40779296099c504402380460b4c16c867a80471a6416a8674802b008c00a807582c62a4a027c2c7017d00f65058a1504c6256a012c35f06c208ca011c015024a2e5a00ac0050029007601e815104ba24e44548257126d005600e8023026e10e400a800902c629f401280a1067a059c03a899f009e0b941198a1514160a4c13880f2809f059c03a802502c629f4050833d009e04dc01580a7016a296c03b40b5942a282c1568257148e283a053c2eb012602d202fca5b07a500fe52383d2803b008c00a801d03ae00fc14c401d804604e400e805f02d603140538c31025a006c0d98113006a09241d040c5810a0a7202fc01d004604e400a80c5018e032c09780a11862006c02f800903aa13ec0ac8bdd02ad032e07380c783e6031600e842880bf2814172401d8046059453e805f003902d6502801a80bf005401181391862006c09b80c5010a2bf452d805f00ef08cc61b8ab480bf008c00a8c31043a09fc04d40238612008a024c88f113a22fc57388e080470054024802305562e5c0968aef07aa0f2c1e680451282100202dc28d0e9901265cb805b0852012202dcb9700b600541db812d059e0d2402f83d90276069406583d104f6006a02dc015128229441e98c21076d007e1ec83cc802b007c00a805b00eb058c1848a7d041a100c164810880b700542148022808b0a6c5f9401582fe007c00a803f96420ec400e4015802a008e0cf8a7d003b0cf40b040158012007c1d5802300b6067c106813d002a0944017801d14fe2f4425b812d0846081405a803d030e01dc16683db00ea011401f8678816b12dc106812d07ee01de10080b480eb05440aa8937127a24e44a1890505260e7415d405b803e0eac2118205004629fc09e817b17a2005400e802f04a2067c106812d0012061c16682c9055a00f4022827500b600fc055820f02a205e4357405b807e1d32011c01f03a22b441ee812d02fa24440a68199054a2b3200fc023003e058c53e401f803e008c1348025067a016c1848137033a038c473870b0c3e234c45e887b11f62d1c262814080b7008c0b383090045009618481670851008e02d801f04d201d419e81bf027200944ad8c31003600240118233042e031c2bf4075804a10a201ec03d00ed01061158a74804b010400f81e7085606fc0a78205003e01040f5848908ba059453e813702720cf414580c5041a01d406c817b023e07fc076816f004a00240d4822d043e) (ReplayFast.packedGroup 6 0x9c032401b9306005e09b8019002e001406080c70036038c3c3852b09ca018200bc017000204dc041402b805a00f2012c3d706c200ac1e5807104fa042a00dc001001a005e09b801b004a001400083db14c601140188019002d01160028afb00020da41ed82030a4602340e58401008a2bba00bc7870ec600b406d8009044e005a012c00500320094018800100ae021c3b180e30f0e08fc06d833d01420024113813902f608dc06389f1016602fa02bc031004a001406d80190ec600645b98787005a02841e280088063006c5be8000804b006c02b8000803704dc00080250476006400280db01c604e401f8353047e2c7400d40258032001406d805d004a00c421885e90f461f8c3e687d30fba0e3418c80ac8063038c06d8030804b01740008025047e006400280db15ca022c00483b304a20c5c080821f00be10c447885e90f46046c3ee405f9496208430d88e311d2233c46e823d11f2095202ec367004b0064012800501b601463c5802d00121e1c02882270ec500fe0168031887613b43c58af50f0d009600280db003200041ae802d060a087c01f4001826e0174530805d000200c45b083e1086e009456e8b9b17c22bf409c821d149a0dd202ec005003200c402e800901c61e1c06380c100e9017600080311706087c00c80c7000a030401fca4b0f0d00c609b800100620dbc02e843514b60f32018c137000204e403b8031000a08cc01f805f06aa05b202fcb9300be028c00d407780020d6c1b38be107b2017609c805e806300045c180c906be04dc09c823501ae00c200bc419002d000609b8000803f01ec00f400180020dbc02e40759492023a02ec075003203f45b0805c80eb0004530800106de006403a805d818e001406d80cf00b901d6044800501b6000400c800900ea298411982e5076601dc47b8a09111e026c31080f7113902261b4800080f705dc101406f8fca1f4c3df87e30fba069c3e6405d81b6225c47387e30c36235406680e904da1012000c001000a04dc06d807b00fa032c2148b61130610ac57e800904660b9418b817b02ca059c02e806f041e10c4049406f81b60e6427784c900de0714049406f81b62f24044830b041206ec479405d81b6045c06880eb00ba01bc03382d90a5e22a419f81bb04461bb2075c11701d603c608b8b1505de1d9a075c8b511560b8c30588f509ed02260d1808881a317bc404881901fe2002065c00100f601f40718019018e04dc00280db001208cc03b80cb01420cf40bd89f1017e02cc066c0cd11cd032e1b3807a818b1d8c5d9876e80fb0d44062808a80f7000400281370032042403d898302d901ee5c780db01c6018e29284f301a21d4a000c0630001015600280a8800303ec21583170012044c1198b6100fa10a41728afd077e04dc00c8005029e03bc5ca807b02ca059c52d812b0002032c075812d115214bc078811f00aa0d02096c2d905aa1812095c19506e904a621784310f3103ee03e8113003203ec02440638272018a08ec8211046200c40b881d034e2042024c2330012028419e82e5009101f61b38113130603ec09b801900fa002207dc13701f901f603b8233076601f44da8993023a03ec07789cc823b1874309860f02ea186a089c0690213001453d8019005a04dc06d80090f0e292c0358225071e226a080c0dd026228f409540f1840e077c45440eb8c2a18343038bbf0c31038611482fe819f033c00440d18e3e1e1c35b8775165a1e3a067c419087613b43a9856d05120e4447540c7886210b43f4407983fa07d42f4405f9726033a00cc1370032001407e804680530b04406401980320014023803300be07a403c8127018e04e4014405f8032300400c836901d6001402380190066036c02f832d06ce039c020405f800a011c00c803301b6017c06881ef14e9034600c8005008e00cc02f80db14ea2e9c053c1a30011017e1b380e6806702e41b483a90406291c0d883d280330014023803301e2020c053805f01a2006419184170a56139457a8240803310c400c836f01c1017e0028b27017201941d4821b00bd020e1b08b93010503c601980050846036c00480f11196105c29284cf008e29d420681010006021c135810903461cb42e9877704aa1e12084c7570e26173c0748346820304043a685d30eee03fc3ad410194ea102c20b852b09ca070c02d839481e3001402380330862039c043832881c3070418e83270fa100662178431081200643e187bb039a1f52068c25f08620ca204ac22b082e0ca4218843f0a2e0aa42124033800a011c070809506be2e0c064803301a10256002804701b6038403a8009000a039c50e8a75082e107c1418b910eca09542e84015885e10c400a86c10f7617843e787990faa0c8416b809480eb0cbc03a40e7885e10c438b40e1965e0014023806501af296c15940d387ae000c5238bf6814f04d40c782bd0232029a065c0d31206098c11c40318062033a024c04900ee281a062c2850489030606580c4802f10ec00b80c0819b1f8c0b88708817b09340d14079827204dc1ad8365019900a6560819100f200a405e40d1826e033e01580cd81e22eb2065c1f703f61e8a063c1270239031636581f50db103060948bc911d502fe45e83330f9902f6046812a816710ec05e8b1509da0bda041c0650027020c00940af80522fd2053c2b50355))) (q (q (ReplayFast.packedGroup 6 0x243bf803d0ec500fe1b9823b135210d45f4403d864a068a01dc121001500a61ea840080170014005401783721b62005c0150015003620c8b550f1d002e001800b00360dbc01f400b8016000c1b781290306105c29584e5002e1cb2005c1e500160004006865b0c9216c421881f9000219640d0832b0cad0036005841700060004014803b047618c4218852b0a32003201dc0010c6e00a431884310c8218fc0a98008805307d40fe85ae8033191c023805c802f2bd4397400d8c820a3c53b400b86d2000e00b80031222002c002820280170f7404681c7036206940cc82a50801000e0208065000a010403080030016000400680c700890036071808700321c7c2188029001a1e42014c81110422074401831f102d003621881bd15d21dfc16b87528007010403280170076000c00b80410016017c01e878f1792087c045400b80820194002804100c20034005802d0002038c29284cf05961dd40748028801b010400b800d0076006a006c0410006005c02f806900da10640168525099e08843a9878f001a1dd407481e1144501b600080b105b901a6020871e80c30d9c020806100cb001400d40618082005c513800301de01841b582870002019403484190006005c0308a270ede0d0c2ec877503121d4a034cbc10fd1019647387e30c36235444b80e904da0ef44e84061944e00041ec83cb15a628ec60f405f8002012e1ec83cd035e30aa00bc005002d00c620f863a802f012c00080db002e2bec588804700be1d8c0238787018e00c202fcafb1622011c1b387870c8e0d0c452800900be1adc0db8b1b02f213bc3e987cd09922d1a02fc81105fa2dd2022c78f008a1e1a028c17113d9006601980188097001400082030132300409f8374808b0e440354041808200140908017800600560ae80010779004e1de815c8007001400980150006011c00b80510ec61c7c3bf85d90e66011402f82310095017e02387630ede0bbc02280c700361d4c5b6878680a3011c51382e90ec601843c3871f0bb21d4c3ba80e916ae2a3200bc015008e031c00d80130002191c071843f0a0a005c3c5878f0f2206f40524013800a000c02f891106a201440098015018e006c030878708320e443b78b590ee9017e00a8051000600ec000806505ba1e2c38f85d90f1e1e4439983e300bd0196000864680bf06f40404051802a01060028046806b1d8c3c580410ea500ae31c863d0c6e2d243204015802a10c401a87870f1617641c781f900d5005600183d900562b4c00a8035046201ba015c01500a200d40154045808a1dba015c0e30016176401681f90ede0c1c3ba400b805a038c2f487db0fa61f8c3ee87cd063203e401582af01ea002a028c005006a07a400a80510ec61e1c016878b0e6603843a94051806a006c00a802d01c607a43f287e30f9a1efc020c22916a100d60028035086208ac00a8001030629d4173831d05bd00f600082dc806b0004198870c802b001400a8351048a030c1824015802a00b4009871f0f0e10643b787750f1617641798c07071e134a00ac00307b22bc40008015006a287401e40158002005201ec183007a10bc020403d83ca1ca201ac22b0c6616b431d811b06420bb200ac2a30e55000e002800280271dbc210878a8007000401e80150026000c13e827714b601fa00ac015008e031c06d80cf0f0d005602880db000203f400a8035000204fa00ac05101fa000406d8015007f1e1c20c803e802b036c1158015143629d2028c36701b6017c032805080bf0194000836700bd01961ab800103e101763c586b700ba1e3a030c0470f1d00f602387870c8e00f4399405f81c6036c16e80e7008210ec1c4829680bb06e41f183f30a0a13d404b871e807b1adc3c5871f030a1e3a01ac0e3012a04740378431087613b401e88bf006a23a202bc6870cfa1a6c350869f034e1a3a025c10f0ee9011618c877e807b00f43bf82e706321d8a01ec2cb0efe1c7c3b18753023610c405b403382d21a6c34783190d0d006634f868f0caa19f434382ef08622db200bc0470e65003630b861f14be184a000c001010a00341b7800d00320014016801714ce04dc1b4803d01821e1c07187630a5613940224017800a006400d802d002e00cc071852b09ca00f43c38763008b00242b880bc807b0034000800501722c9c07983a880670064002800d00360cbc3c380910605005e1b4800d8002021400b8001001a0cf40b0815b02ce0e8a018c0a1014d0036018800106a22cbc09b8ae5011600cc00680af016a035406f837100da05141d440338062022c5978033009601f2019c0690063005c002816c80532a643b74017802e00045138019000a300406080e301a6031c29584e50f0e1d8c1788342802f04dc00b401b80f217c40fc87a2802f006400280010066031c0608c0101c6143c2648753018a0022000c00114c2005a000c005002e2d84000801b06c22abc616842b042a0c5c214800915fa2e4c0328167006205b413c80d5043a037c10f8115007a0e6427384ef099613cc26484e3008a00a402b82ef0a4e2dac40d4057902615ac40a404580ae0ae40224057968e0df417c88c70fa2104417f404594960df421887c4807b063c08b803d103e202440c841b169d00f607888ab116a1bd40dd81b480630e1c013c211020d006e00b8001000a10a400d816d047e) (ReplayFast.packedGroup 5 0x1454004801915fe052418b80d5004e051c00e401b800610ac00080dd08a2009400d810d01d900960018429086a00ba00dc0030856000406e8451020a009400480190a2a0ce419a846b0ba217342e781030ba90066007800308560ce419a8233089e006c00c80d915790066001842b001e0ce419a8233089e006c0028018804f18e431e863b1406190200dc233000230e40268b95047e08da00cc23300022f441188b950062037a00bc0330d4e003c34c80050cba005c2d981fd001229ec342832500361a7200bc0330d4e2e74004800f0d32001432e8685064a194c0fa80190cf6088c00b869c803300cc35380090d0a0d840138335155e0062019c645000a197200cc0190d3900c61c38132804f10ac0014015802a10a41db804b14b6009a017ca1f02c61002016c02f032e04f2015c19303b5009e61083d2804b0c3c4e2830f162e269a00cc68d00321a8a00bc419002d006e20c8227002d0066177831b16e9005e059840f0822052a00ac00114fd004e53d8002801f260c001400d844a0022005c04f00cd000e005836f000600340008005001e0bec06a8215067a0392007c00f0006002c006844f000205ec00c813f008e076c050833d077a0054009400f801a021c005400d80160dbc001802500160d540068911001e005c023802d0091005e001802500560032007c00300160d54012800d12222b942a9831717ce011c063878708321c7c39981f50f221dfc0298752801b003c0238787018e003200ac04714021e440de80168027076c35280330c5e19541618050801f00b4005800306aa0004577801b004e004c0508001076a076c00a8149001d009e00d802d0679005602b8015004d00b61b3800a8057000c5f3800a802b00c42188b390029009e32686510c9e0464325400b800a002a012c125041a0a540178190802b18b43128627007218a2005c0030016113c00a83dd13b205b41b98203011a06b45f440158006002c227801500e600640b68a6701c603045c78062802b03f4005400d81820032005c0150015006e012800280330d6c09380268017002c001802b06c200043c8801b02be0062015c00b0e660004005802d000600ac07182dd0e3e07d401a402b800200b41af8305043e0b743c582ff0e3d009600082e08017000c023800b00370d845c9815f0049002e023800b01720ea451d8afb07a5002e00580030002006c01582dd0e460cdc395402b85ba0794015401b8002299c11582dd14362dfc01b400b808e000c1ad8be1024e07a41b483d90221000e001800b00760dbc00d403b86e612dc0e980588037002c001836900762e3c023801b040602340d6803f0f0e)) (q (ReplayFast.packedGroup 4 0x9400f88b511761be45e04025919a2344380842d072207ec035401f803e078c472401f85de2dd43c24015801a0004001842b066a005200ec80f102a078c40f4011800610ac0068009000a0cd418b8a7b0022203c40a82ef103e007c5ba88248023001400880a9002e006e00180050852027451f4011800a003400f8c2d0412004c0088017957a037a008c013000610ac53d8233001a10a400083b7000a02e40048017066a0c5c08a8aad06ea2b7401580110033002c0174011802229bc1be81f509ba1f842b387ca8027000c215800101ba114414a400d800a0004006809d154d0036009801b003200140128b07001a0b440018009000214540a4801d08560ce431c402580061454012842a8033000c21585150032009619a8afc80330bd400c801b801a0b440028b07005208cc0008bd1122205f41534019800614542158009066a006c001842b066a000428a800d05a200240a480188037000431f864102ea18ea00cc19f003900360068003003210ac19a8589042602ea006c003085200642158339066a16241fb8add000a2acc00d80010a2a05241c283fb062e00240128027005e016c00682230eb500be017893702aa2772017c151052100960018429003210ac19a8a690b11006e0008a33172d006600d800f000610ac19a83390002) (ReplayFast.packedGroup 2 0x1e006c0098017001a0004001842908560edc1cd801b002a002400280b90026004419a831714f603640918a41155a0dd456e8355005600b45a283a90316027c0038019004202ac00580430369006616c80190045006e00d8055002d00460088003085600340048005066a0c5c53d801d002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17335 : (runProg 6 (evenMask 217) (s17335,get4 s17335 0) p17335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h52 h54 h64 h74 h76 h90 h94 h100 h114 h119 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u89 := (R (R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94) u122 122)
  have u82 := (R (R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94) u122 122)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u81 := (R u89 (R u82 (R u65 Z845 65) 82) 89)
  have u18 := (R u82 Z864 82)
  have u25 := (R u89 Z1235 89)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u31 := (R u95 Z1553 95)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s17335 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5602 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z7728 u52 52),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,(R (R Z2928 u119 119) u128 128),(R Z4999 u100 100)⟩,⟨⟨(R u7 Z305 7),(R Z5711 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1914,Z3545,Z5150⟩,⟨⟨Z664,Z6715,Z664,Z664⟩,(R (R (R Z2185 u74 74) u105 105) u122 122),Z3824,Z5282⟩,⟨⟨Z1078,Z6927,Z1078,Z1078⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4362 u27 27) u91 91),(R (R (R Z5494 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5641 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1720,(R u57 Z3032 57),Z5054⟩,⟨⟨(R u7 Z336 7),Z5757,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1961,Z3642,Z5185⟩,⟨⟨(R Z783 u12 12),Z6788,(R Z783 u12 12),(R Z783 u12 12)⟩,Z2248,Z3866,(R (R (R Z5431 u27 27) u91 91) u100 100)⟩,⟨⟨(R u7 Z1139 7),(R Z7056 u74 74),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R Z2660 u113 113) u119 119) u123 123),Z4660,(R Z5517 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5667 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1788,Z3335,(R (R Z5097 u27 27) u91 91)⟩,⟨⟨(R u71 Z370 71),Z5789,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1993 7),Z3707,(R Z5227 u93 93)⟩,⟨⟨Z940,(R Z6837 u52 52),Z940,Z940⟩,(R (R Z2316 u46 46) u47 47),(R Z4144 u100 100),(R (R (R Z5449 u27 27) u91 91) u100 100)⟩,⟨⟨Z1206,Z7299,Z1206,Z1206⟩,Z2735,Z4932,(R Z5542 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5685 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1829,Z3427,(R Z5127 u100 100)⟩,⟨⟨(R u76 (R Z594 u74 74) 76),Z5850,(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,Z2072,Z3761,(R Z5250 u100 100)⟩,⟨⟨Z1006,(R Z6885 u74 74),Z1006,Z1006⟩,(R u126 Z2394 126),(R (R Z4326 u27 27) u91 91),(R (R Z5470 u27 27) u91 91)⟩,⟨⟨Z1233,(R Z7586 u52 52),Z1233,Z1233⟩,(R Z2821 u114 114),(R Z4971 u93 93),(R (R Z5574 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5611 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z7810 u52 52),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,(R u57 Z2938 57),Z5010⟩,⟨⟨(R u71 Z318 71),Z5715,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1923,Z3581,Z5158⟩,⟨⟨(R Z702 u94 94),Z6724,(R Z702 u94 94),(R Z702 u94 94)⟩,Z2198,Z3829,(R Z5301 u114 114)⟩,⟨⟨(R (R Z1101 u18 18) u54 54),Z6939,(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,(R u111 Z2489 111),(R Z4469 u100 100),(R (R Z5499 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5654 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1729,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),Z5064⟩,⟨⟨(R u7 Z342 7),Z5766,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1969,Z3651,(R (R (R Z5208 u27 27) u91 91) u93 93)⟩,⟨⟨Z798,Z6812,Z798,Z798⟩,Z2256,Z3875,(R (R Z5435 u27 27) u91 91)⟩,⟨⟨(R u71 Z1158 71),(R Z7070 u74 74),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2665 u113 113) u119 119) u123 123),Z4694,(R (R Z5523 u93 93) u100 100)⟩⟩,⟨⟨⟨Z164,(R Z5672 u100 100),Z164,Z164⟩,Z1803,Z3355,(R Z5102 u93 93)⟩,⟨⟨Z447,Z5798,Z447,Z447⟩,(R u111 (R u71 Z2012 71) 111),Z3713,(R Z5231 u93 93)⟩,⟨⟨(R (R Z967 u81 81) u91 91),Z6858,(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,(R u111 Z2323 111),(R Z4166 u114 114),(R (R Z5454 u27 27) u91 91)⟩,⟨⟨Z1213,Z7339,Z1213,Z1213⟩,Z2755,(R (R Z4953 u27 27) u91 91),(R Z5547 u93 93)⟩⟩,⟨⟨⟨Z268,(R Z5690 u100 100),Z268,Z268⟩,(R Z1839 u52 52),Z3469,(R (R Z5132 u100 100) u114 114)⟩,⟨⟨Z609,(R Z5860 u114 114),Z609,Z609⟩,(R Z2079 u100 100),Z3776,(R Z5254 u100 100)⟩,⟨⟨Z1015,(R Z6890 u74 74),Z1015,Z1015⟩,(R u127 (R u111 Z2433 111) 127),(R (R Z4334 u27 27) u91 91),(R (R Z5476 u27 27) u91 91)⟩,⟨⟨(R u28 (R (R (R Z1417 u12 12) u26 26) u27 27) 28),(R Z7625 u52 52),(R u28 (R (R (R Z1417 u12 12) u26 26) u27 27) 28),(R u28 (R (R (R Z1417 u12 12) u26 26) u27 27) 28)⟩,(R Z2850 u63 63),(R Z4977 u93 93),(R Z5582 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z1663 1),(R (R Z7832 u52 52) u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2943 57),Z5026⟩,⟨⟨(R u71 Z325 71),(R Z5738 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1931,Z3589,Z5165⟩,⟨⟨(R u7 Z710 7),(R Z6733 u74 74),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2224,Z3837,(R (R (R Z5420 u27 27) u91 91) u93 93)⟩,⟨⟨(R u82 Z1114 82),Z7012,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R u57 Z2512 57),(R Z4487 u100 100),(R (R Z5506 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5658 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1756,(R u62 (R u57 Z3131 57) 62),(R (R (R Z5088 u27 27) u91 91) u93 93)⟩,⟨⟨(R u71 Z362 71),Z5772,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1974,Z3665,(R (R Z5213 u27 27) u91 91)⟩,⟨⟨Z804,Z6818,Z804,Z804⟩,Z2274,Z3879,(R (R Z5439 u27 27) u91 91)⟩,⟨⟨(R u95 (R u71 Z1169 71) 95),(R Z7102 u74 74),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,Z2710,Z4908,(R (R Z5527 u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5676 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1815 u100 100),Z3375,(R (R Z5109 u93 93) u114 114)⟩,⟨⟨(R Z515 u12 12),Z5811,(R Z515 u12 12),(R Z515 u12 12)⟩,Z2030,Z3735,Z5237⟩,⟨⟨(R u28 Z975 28),(R Z6868 u119 119),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u126 Z2380 126),Z4179,(R (R Z5460 u27 27) u91 91)⟩,⟨⟨Z1223,(R Z7386 u52 52),Z1223,Z1223⟩,(R (R Z2770 u113 113) u125 125),(R (R Z4957 u27 27) u91 91),(R Z5552 u93 93)⟩⟩,⟨⟨⟨Z291,(R (R Z5695 u100 100) u114 114),Z291,Z291⟩,Z1894,Z3500,(R Z5136 u100 100)⟩,⟨⟨(R (R (R Z651 u73 73) u79 79) u93 93),(R Z6343 u52 52),(R (R (R Z651 u73 73) u79 79) u93 93),(R (R (R Z651 u73 73) u79 79) u93 93)⟩,(R u57 Z2089 57),Z3783,Z5266⟩,⟨⟨Z1032,(R Z6896 u74 74),Z1032,Z1032⟩,(R u127 (R u111 Z2441 111) 127),(R (R Z4344 u27 27) u91 91),(R (R (R Z5482 u27 27) u91 91) u114 114)⟩,⟨⟨(R (R Z1470 u25 25) u31 31),Z7663,(R (R Z1470 u25 25) u31 31),(R (R Z1470 u25 25) u31 31)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4989,(R Z5589 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5632 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z1692 65),(R (R Z7851 u52 52) u119 119),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u57 Z2970 57) 62),(R Z5044 u114 114)⟩,⟨⟨(R u71 Z332 71),Z5744,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1951,Z3615,Z5175⟩,⟨⟨Z772,Z6774,Z772,Z772⟩,Z2243,Z3860,(R (R (R Z5424 u27 27) u91 91) u93 93)⟩,⟨⟨(R Z1126 u94 94),Z7023,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R (R Z2586 u18 18) u52 52) u54 54),(R Z4500 u100 100),(R Z5513 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5663 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1764 u100 100) u114 114),Z3318,(R (R Z5092 u27 27) u91 91)⟩,⟨⟨(R u71 Z366 71),Z5779,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1981 7),Z3689,(R Z5222 u93 93)⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z6832,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,(R u76 Z2284 76),Z4110,(R (R (R Z5445 u27 27) u91 91) u100 100)⟩,⟨⟨Z1195,(R (R Z7165 u52 52) u74 74),Z1195,Z1195⟩,(R (R Z2716 u100 100) u114 114),(R Z4925 u100 100),(R Z5532 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5681 u100 100) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1822,Z3388,Z5120⟩,⟨⟨(R u76 Z579 76),(R Z5839 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,Z2047,Z3756,Z5245⟩,⟨⟨(R u82 Z997 82),(R Z6877 u119 119),(R u82 Z997 82),(R u82 Z997 82)⟩,(R u126 Z2388 126),(R (R (R Z4316 u27 27) u91 91) u93 93),(R (R Z5466 u27 27) u91 91)⟩,⟨⟨Z1228,Z7463,Z1228,Z1228⟩,(R u126 Z2807 126),(R (R Z4964 u27 27) u91 91),(R Z5563 u93 93)⟩⟩,⟨⟨⟨Z296,(R Z5700 u100 100),Z296,Z296⟩,Z1902,Z3506,Z5144⟩,⟨⟨Z655,(R Z6645 u52 52),Z655,Z655⟩,(R Z2157 u46 46),Z3806,Z5274⟩,⟨⟨(R (R Z1070 u81 81) u93 93),Z6920,(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,Z2472,(R (R Z4352 u27 27) u91 91),(R (R Z5489 u27 27) u91 91)⟩,⟨⟨(R u62 Z1510 62),(R Z7683 u52 52),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2917,(R Z4995 u100 100),(R Z5593 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5606,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u95 (R (R (R Z1600 u79 79) u91 91) u93 93) 95),Z7798,(R u95 (R (R (R Z1600 u79 79) u91 91) u93 93) 95),(R u95 (R (R (R Z1600 u79 79) u91 91) u93 93) 95)⟩,(R (R Z2929 u119 119) u128 128),(R Z5000 u100 100)⟩,⟨⟨(R u7 Z308 7),Z5712,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1919,Z3546,(R Z5151 u114 114)⟩,⟨⟨(R Z676 u46 46),Z6716,(R Z676 u46 46),(R Z676 u46 46)⟩,(R (R (R Z2186 u74 74) u105 105) u122 122),Z3825,Z5293⟩,⟨⟨Z1079,Z6928,Z1079,Z1079⟩,(R u111 Z2482 111),(R (R Z4364 u27 27) u91 91),(R (R (R Z5495 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5645,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1723,Z3071,(R Z5061 u100 100)⟩,⟨⟨(R u7 Z337 7),Z5758,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1962,Z3644,Z5187⟩,⟨⟨(R u76 Z795 76),Z6806,(R u76 Z795 76),(R u76 Z795 76)⟩,Z2250,Z3868,(R (R Z5432 u27 27) u91 91)⟩,⟨⟨(R u7 Z1141 7),(R Z7060 u74 74),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2661 u113 113) u119 119) u123 123),(R Z4678 u114 114),(R Z5519 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5668 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1789,Z3341,(R (R Z5098 u27 27) u91 91)⟩,⟨⟨(R u1 Z389 1),Z5793,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1996 7),Z3708,(R Z5228 u93 93)⟩,⟨⟨(R Z942 u27 27),(R Z6838 u119 119),(R Z942 u27 27),(R Z942 u27 27)⟩,(R (R Z2318 u46 46) u47 47),Z4150,(R (R (R Z5450 u27 27) u91 91) u100 100)⟩,⟨⟨Z1207,Z7300,Z1207,Z1207⟩,(R Z2740 u54 54),Z4933,(R Z5543 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5687 u100 100) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1831,Z3428,(R Z5128 u100 100)⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u92 92),(R Z5855 u114 114),(R (R u76 (R Z595 u74 74) 76) u92 92),(R (R u76 (R Z595 u74 74) 76) u92 92)⟩,Z2076,Z3762,(R Z5251 u100 100)⟩,⟨⟨(R u82 Z1008 82),(R Z6886 u74 74),(R u82 Z1008 82),(R u82 Z1008 82)⟩,Z2396,(R (R Z4328 u27 27) u91 91),(R (R Z5471 u27 27) u91 91)⟩,⟨⟨Z1234,Z7605,Z1234,Z1234⟩,Z2826,(R (R Z4973 u93 93) u114 114),(R (R Z5575 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5612,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u95 Z1640 95),(R Z7813 u52 52),(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R u57 Z2939 57),(R Z5015 u114 114)⟩,⟨⟨(R u71 Z319 71),Z5730,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1924,Z3583,(R Z5159 u114 114)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z6725,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R Z2210 u47 47),Z3830,Z5308⟩,⟨⟨(R (R Z1102 u18 18) u54 54),Z6941,(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,Z2498,(R Z4476 u100 100),(R (R Z5501 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5655 u100 100),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,Z1732,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z5066⟩,⟨⟨(R u7 Z343 7),(R Z5768 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1971,Z3653,(R (R Z5209 u27 27) u91 91)⟩,⟨⟨Z800,Z6813,Z800,Z800⟩,Z2259,Z3876,(R (R Z5436 u27 27) u91 91)⟩,⟨⟨(R u71 Z1161 71),(R Z7074 u74 74),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2697,Z4712,(R (R Z5524 u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5673 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,Z1805,Z3357,(R Z5104 u93 93)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5800,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R u71 Z2016 71),Z3716,(R Z5233 u93 93)⟩,⟨⟨(R Z968 u91 91),(R Z6861 u52 52),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u111 Z2336 111),Z4170,(R (R Z5455 u27 27) u91 91)⟩,⟨⟨Z1215,Z7372,Z1215,Z1215⟩,(R (R (R Z2766 u113 113) u119 119) u125 125),(R (R (R Z4954 u27 27) u91 91) u100 100),(R Z5548 u93 93)⟩⟩,⟨⟨⟨Z269,(R Z5691 u100 100),Z269,Z269⟩,Z1871,Z3470,(R Z5133 u100 100)⟩,⟨⟨Z615,Z5864,Z615,Z615⟩,(R Z2081 u100 100),Z3778,(R Z5256 u100 100)⟩,⟨⟨(R Z1021 u92 92),(R Z6893 u74 74),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u127 (R u111 Z2435 111) 127),(R (R Z4336 u27 27) u91 91),(R (R Z5477 u27 27) u91 91)⟩,⟨⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),(R Z7628 u52 52),(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,(R Z2851 u63 63),(R Z4979 u100 100),(R Z5584 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z1666 1),(R Z7835 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2945 57),Z5027⟩,⟨⟨(R u71 Z326 71),(R Z5739 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1937,Z3595,Z5170⟩,⟨⟨(R u7 Z716 7),(R Z6743 u74 74),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u111 Z2233 111),Z3854,(R (R (R Z5421 u27 27) u91 91) u93 93)⟩,⟨⟨(R u82 Z1115 82),(R Z7014 u52 52),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u57 Z2518 57),(R Z4488 u100 100),(R (R Z5509 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5659 u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R (R Z1759 u100 100) u114 114),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R Z5089 u27 27) u91 91)⟩,⟨⟨(R u71 Z363 71),(R Z5775 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1975,Z3668,(R (R (R Z5216 u27 27) u91 91) u114 114)⟩,⟨⟨(R Z808 u79 79),Z6821,(R Z808 u79 79),(R Z808 u79 79)⟩,(R u76 Z2275 76),Z3881,(R (R Z5441 u27 27) u91 91)⟩,⟨⟨(R u95 (R u71 Z1172 71) 95),(R Z7147 u74 74),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,(R (R Z2713 u100 100) u114 114),Z4918,(R (R Z5528 u93 93) u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5677 u100 100),Z194,Z194⟩,(R Z1816 u100 100),Z3382,(R Z5112 u93 93)⟩,⟨⟨(R Z519 u27 27),Z5812,(R Z519 u27 27),(R Z519 u27 27)⟩,Z2041,Z3737,Z5240⟩,⟨⟨Z976,Z6869,Z976,Z976⟩,(R u126 Z2382 126),(R (R Z4196 u27 27) u91 91),(R (R Z5462 u27 27) u91 91)⟩,⟨⟨Z1224,(R Z7390 u52 52),Z1224,Z1224⟩,(R (R (R Z2771 u113 113) u119 119) u125 125),(R (R (R Z4960 u27 27) u91 91) u114 114),(R Z5557 u93 93)⟩⟩,⟨⟨⟨Z293,(R (R Z5696 u100 100) u114 114),Z293,Z293⟩,Z1895,Z3501,Z5138⟩,⟨⟨Z652,Z6503,Z652,Z652⟩,(R u57 Z2095 57),Z3801,Z5270⟩,⟨⟨Z1046,(R Z6897 u74 74),Z1046,Z1046⟩,(R u127 (R u111 Z2444 111) 127),(R (R (R Z4346 u27 27) u91 91) u114 114),(R (R Z5484 u27 27) u91 91)⟩,⟨⟨(R Z1471 u31 31),(R Z7665 u52 52),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4992 u100 100),(R Z5590 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5633,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,(R u65 Z1698 65),(R u62 (R u57 Z2971 57) 62),(R Z5045 u114 114)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5745,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,Z1952,Z3619,Z5176⟩,⟨⟨Z774,(R Z6778 u119 119),Z774,Z774⟩,Z2244,Z3861,(R (R (R (R Z5425 u27 27) u91 91) u93 93) u114 114)⟩,⟨⟨Z1129,Z7027,Z1129,Z1129⟩,Z2613,Z4576,(R Z5514 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5664 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1765,Z3325,(R (R Z5093 u27 27) u91 91)⟩,⟨⟨(R u71 Z367 71),Z5783,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1984 7),Z3690,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z6833,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,(R u76 Z2287 76),(R (R Z4130 u27 27) u91 91),(R (R (R Z5446 u27 27) u91 91) u100 100)⟩,⟨⟨Z1197,Z7267,Z1197,Z1197⟩,(R Z2717 u100 100),Z4926,(R Z5534 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5682 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1823,Z3415,Z5122⟩,⟨⟨(R u76 Z581 76),(R Z5840 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,Z2052,Z3758,(R Z5247 u100 100)⟩,⟨⟨(R u82 Z999 82),(R Z6879 u52 52),(R u82 Z999 82),(R u82 Z999 82)⟩,(R u126 Z2390 126),(R (R Z4318 u27 27) u91 91),(R (R (R Z5467 u27 27) u91 91) u114 114)⟩,⟨⟨Z1230,Z7469,Z1230,Z1230⟩,(R u126 Z2812 126),(R Z4966 u93 93),(R Z5564 u93 93)⟩⟩,⟨⟨⟨Z297,(R Z5703 u100 100),Z297,Z297⟩,Z1903,Z3517,Z5145⟩,⟨⟨Z657,(R Z6695 u52 52),Z657,Z657⟩,(R Z2159 u46 46),Z3818,Z5275⟩,⟨⟨(R Z1072 u81 81),Z6924,(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z4354 u27 27) u91 91),(R (R Z5490 u27 27) u91 91)⟩,⟨⟨(R u62 Z1515 62),Z7707,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2923,(R (R Z4996 u100 100) u114 114),(R Z5594 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5608,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1606,(R Z7801 u52 52),Z1606,Z1606⟩,(R u57 Z2935 57),Z5005⟩,⟨⟨(R u7 Z314 7),Z5713,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1920,Z3547,Z5154⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z6720,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R (R (R Z2187 u74 74) u105 105) u122 122),Z3827,Z5295⟩,⟨⟨(R (R Z1098 u18 18) u54 54),Z6934,(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,(R u111 Z2485 111),(R (R Z4398 u93 93) u114 114),(R (R (R Z5496 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5647,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1724,(R (R Z3092 u52 52) u64 64),Z5062⟩,⟨⟨(R u7 Z340 7),Z5759,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1965,Z3645,Z5188⟩,⟨⟨(R u76 Z796 76),Z6810,(R u76 Z796 76),(R u76 Z796 76)⟩,Z2253,Z3873,(R (R Z5433 u27 27) u91 91)⟩,⟨⟨(R u7 Z1145 7),(R Z7061 u74 74),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2663 u113 113) u123 123),(R Z4680 u114 114),(R (R Z5521 u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5669 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1790,Z3351,(R (R Z5099 u27 27) u91 91)⟩,⟨⟨(R u1 Z392 1),Z5794,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z2007 71),Z3710,(R (R Z5229 u93 93) u114 114)⟩,⟨⟨Z950,Z6856,Z950,Z950⟩,(R (R Z2319 u46 46) u47 47),Z4154,(R (R (R Z5451 u27 27) u91 91) u100 100)⟩,⟨⟨Z1210,Z7302,Z1210,Z1210⟩,(R Z2741 u54 54),Z4935,(R Z5544 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5688 u100 100),Z247,Z247⟩,Z1833,Z3456,(R Z5129 u100 100)⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u92 92),(R Z5857 u114 114),(R (R u76 (R Z596 u74 74) 76) u92 92),(R (R u76 (R Z596 u74 74) 76) u92 92)⟩,(R Z2077 u100 100),Z3763,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨(R u82 Z1009 82),(R Z6888 u74 74),(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u111 Z2428 111),(R (R Z4330 u27 27) u91 91),(R (R Z5474 u27 27) u91 91)⟩,⟨⟨(R u28 Z1412 28),Z7607,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2848,(R Z4974 u93 93),(R Z5579 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z7825 u52 52),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u57 Z2940 57),Z5018⟩,⟨⟨(R u71 Z321 71),(R Z5732 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1925,Z3585,Z5162⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z6726,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,(R u111 Z2220 111),Z3831,(R (R (R Z5418 u27 27) u91 91) u93 93)⟩,⟨⟨(R u82 Z1103 82),Z6987,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R Z2506 u128 128),(R Z4484 u100 100),(R (R Z5503 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5656 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1735,(R u62 (R u57 Z3129 57) 62),(R Z5067 u114 114)⟩,⟨⟨(R u7 Z344 7),Z5769,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1972,Z3661,(R (R (R Z5210 u27 27) u91 91) u100 100)⟩,⟨⟨(R u76 Z801 76),(R Z6816 u52 52),(R u76 Z801 76),(R u76 Z801 76)⟩,Z2269,Z3877,(R (R (R Z5437 u27 27) u91 91) u114 114)⟩,⟨⟨(R u95 (R u71 Z1163 71) 95),(R Z7075 u74 74),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,Z2699,(R (R Z4906 u27 27) u91 91),(R (R Z5525 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5674 u100 100) u114 114),(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1813 u100 100),Z3359,(R Z5105 u93 93)⟩,⟨⟨Z493,(R Z5804 u114 114),Z493,Z493⟩,(R u111 (R u71 Z2018 71) 111),Z3718,(R Z5235 u100 100)⟩,⟨⟨(R (R Z969 u81 81) u91 91),(R Z6862 u119 119),(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,(R (R Z2346 u105 105) u125 125),Z4176,(R (R (R Z5458 u27 27) u91 91) u114 114)⟩,⟨⟨Z1217,(R Z7375 u52 52),Z1217,Z1217⟩,(R (R (R Z2767 u113 113) u119 119) u125 125),(R (R Z4955 u27 27) u91 91),(R Z5549 u93 93)⟩⟩,⟨⟨⟨Z288,(R (R Z5693 u100 100) u114 114),Z288,Z288⟩,Z1879,Z3471,(R Z5134 u100 100)⟩,⟨⟨(R (R (R Z646 u73 73) u79 79) u93 93),Z6009,(R (R (R Z646 u73 73) u79 79) u93 93),(R (R (R Z646 u73 73) u79 79) u93 93)⟩,(R Z2082 u100 100),Z3780,(R Z5262 u114 114)⟩,⟨⟨Z1023,(R Z6894 u74 74),Z1023,Z1023⟩,(R u111 Z2438 111),(R (R Z4340 u27 27) u91 91),(R (R Z5478 u27 27) u91 91)⟩,⟨⟨Z1455,Z7639,Z1455,Z1455⟩,Z2878,Z4981,(R Z5587 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5622,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z1672 1),(R Z7844 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 (R Z2948 u25 25) 57),Z5033⟩,⟨⟨(R u71 Z328 71),(R Z5740 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1945 u46 46) u54 54),Z3596,(R Z5172 u114 114)⟩,⟨⟨Z758,(R Z6763 u119 119),Z758,Z758⟩,(R (R Z2239 u105 105) u123 123),Z3858,(R (R (R Z5422 u27 27) u91 91) u93 93)⟩,⟨⟨Z1118,Z7017,Z1118,Z1118⟩,(R (R Z2581 u52 52) u54 54),(R (R Z4492 u100 100) u114 114),(R Z5510 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5660 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1761 u100 100) u114 114),(R u126 Z3207 126),(R (R (R Z5090 u27 27) u91 91) u100 100)⟩,⟨⟨(R u71 Z364 71),(R Z5776 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1976,Z3675,(R (R Z5218 u27 27) u91 91)⟩,⟨⟨(R u1 Z823 1),Z6824,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u76 Z2278 76),(R (R Z3914 u27 27) u91 91),(R (R (R Z5443 u27 27) u91 91) u100 100)⟩,⟨⟨Z1182,(R (R Z7150 u52 52) u74 74),Z1182,Z1182⟩,(R Z2714 u114 114),(R Z4923 u93 93),(R (R Z5529 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5678 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1817,Z3384,(R Z5113 u93 93)⟩,⟨⟨(R (R (R Z545 u73 73) u79 79) u91 91),(R Z5826 u114 114),(R (R (R Z545 u73 73) u79 79) u91 91),(R (R (R Z545 u73 73) u79 79) u91 91)⟩,Z2042,Z3738,(R Z5241 u114 114)⟩,⟨⟨(R u28 Z978 28),Z6874,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u126 Z2384 126),(R Z4230 u114 114),(R (R Z5464 u27 27) u91 91)⟩,⟨⟨Z1225,(R Z7393 u52 52),Z1225,Z1225⟩,(R u126 Z2800 126),(R (R Z4961 u27 27) u91 91),(R Z5559 u93 93)⟩⟩,⟨⟨⟨Z294,(R Z5698 u100 100),Z294,Z294⟩,Z1898,Z3503,Z5141⟩,⟨⟨Z653,Z6609,Z653,Z653⟩,Z2136,Z3803,(R Z5271 u114 114)⟩,⟨⟨Z1049,(R (R Z6899 u52 52) u74 74),Z1049,Z1049⟩,(R u111 (R Z2449 u79 79) 111),(R (R (R Z4348 u27 27) u91 91) u114 114),(R (R Z5486 u27 27) u91 91)⟩,⟨⟨(R u62 Z1504 62),Z7668,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4993 u100 100),(R Z5591 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5636,Z35,Z35⟩,(R (R Z1706 u105 105) u113 113),(R u57 Z3020 57),Z5049⟩,⟨⟨Z334,Z5750,Z334,Z334⟩,Z1953,Z3620,(R Z5180 u114 114)⟩,⟨⟨(R Z779 u12 12),Z6785,(R Z779 u12 12),(R Z779 u12 12)⟩,Z2245,Z3862,(R (R (R Z5427 u27 27) u91 91) u93 93)⟩,⟨⟨(R u7 Z1132 7),(R Z7029 u52 52),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2632,Z4602,(R (R Z5515 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5665 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1773,Z3326,(R (R Z5095 u27 27) u91 91)⟩,⟨⟨(R u71 Z368 71),Z5784,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1987 7),Z3691,(R Z5224 u93 93)⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u114 114),Z6834,(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,(R Z2289 u100 100),Z4139,(R (R (R Z5447 u27 27) u91 91) u100 100)⟩,⟨⟨Z1200,(R Z7288 u52 52),Z1200,Z1200⟩,(R (R Z2718 u100 100) u114 114),Z4927,(R (R Z5536 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5683 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1825,Z3422,Z5124⟩,⟨⟨(R u76 Z590 76),(R Z5841 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,Z2053,Z3759,(R Z5248 u100 100)⟩,⟨⟨(R u82 Z1000 82),(R Z6880 u119 119),(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u126 Z2391 126),(R (R (R Z4322 u27 27) u91 91) u100 100),(R (R Z5468 u27 27) u91 91)⟩,⟨⟨Z1231,Z7580,Z1231,Z1231⟩,(R u126 Z2813 126),(R (R Z4967 u93 93) u100 100),(R Z5570 u93 93)⟩⟩,⟨⟨⟨Z298,(R Z5705 u100 100),Z298,Z298⟩,Z1905,Z3519,Z5146⟩,⟨⟨Z658,(R Z6713 u74 74),Z658,Z658⟩,(R Z2162 u46 46),Z3821,Z5278⟩,⟨⟨(R (R Z1075 u81 81) u93 93),Z6925,(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z4356 u27 27) u91 91),(R (R Z5491 u27 27) u91 91)⟩,⟨⟨(R u62 Z1516 62),Z7713,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2925 u119 119) u128 128),(R Z4997 u100 100),(R Z5595 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5610,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z1623 28),Z7808,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u57 Z2936 57),Z5009⟩,⟨⟨(R u7 Z317 7),Z5714,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1921,Z3550,Z5155⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z6723,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,Z2189,Z3828,Z5296⟩,⟨⟨(R Z1100 u54 54),Z6938,(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R u111 Z2487 111),(R Z4414 u93 93),(R (R (R Z5497 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5653 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1726,(R (R (R Z3118 u122 122) u123 123) u128 128),Z5063⟩,⟨⟨(R u7 Z341 7),Z5765,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1968,Z3649,Z5190⟩,⟨⟨(R u76 Z797 76),Z6811,(R u76 Z797 76),(R u76 Z797 76)⟩,Z2254,Z3874,(R (R Z5434 u27 27) u91 91)⟩,⟨⟨(R u7 Z1148 7),(R Z7063 u74 74),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2664 u119 119) u123 123),(R Z4686 u114 114),(R (R Z5522 u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5670 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1802,Z3353,(R (R Z5100 u27 27) u91 91)⟩,⟨⟨(R u1 Z398 1),Z5797,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z2010 71),Z3712,(R Z5230 u93 93)⟩,⟨⟨(R (R Z964 u81 81) u91 91),Z6857,(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,(R Z2320 u46 46),Z4162,(R (R (R Z5452 u27 27) u91 91) u100 100)⟩,⟨⟨Z1212,(R Z7330 u52 52),Z1212,Z1212⟩,(R Z2744 u54 54),(R (R (R Z4952 u27 27) u91 91) u93 93),(R (R Z5545 u93 93) u114 114)⟩⟩,⟨⟨⟨Z267,(R Z5689 u100 100),Z267,Z267⟩,Z1836,Z3458,(R Z5131 u100 100)⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u92 92),(R Z5858 u114 114),(R (R u76 (R Z598 u74 74) 76) u92 92),(R (R u76 (R Z598 u74 74) 76) u92 92)⟩,(R Z2078 u100 100),Z3775,(R Z5253 u100 100)⟩,⟨⟨(R u82 Z1012 82),(R Z6889 u74 74),(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R u127 (R u111 Z2430 111) 127),(R (R Z4332 u27 27) u91 91),(R (R (R Z5475 u27 27) u91 91) u114 114)⟩,⟨⟨(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28),Z7613,(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28),(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28)⟩,(R Z2849 u63 63),(R Z4975 u93 93),(R Z5581 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1659,(R Z7828 u52 52),Z1659,Z1659⟩,(R u57 Z2942 57),Z5019⟩,⟨⟨(R u71 Z322 71),Z5736,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1928,Z3586,Z5163⟩,⟨⟨(R u7 Z707 7),(R Z6732 u74 74),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u111 Z2222 111),Z3833,(R (R (R (R Z5419 u27 27) u91 91) u93 93) u100 100)⟩,⟨⟨(R u82 Z1108 82),Z7011,(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u57 Z2509 57),(R Z4485 u100 100),(R (R Z5504 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5657 u100 100) u114 114),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z1743,(R u62 (R u57 Z3130 57) 62),Z5071⟩,⟨⟨(R u71 Z361 71),Z5770,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1973,Z3663,(R (R Z5211 u27 27) u91 91)⟩,⟨⟨(R u76 Z803 76),(R Z6817 u119 119),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u76 Z2272 76),Z3878,(R (R Z5438 u27 27) u91 91)⟩,⟨⟨(R u71 Z1167 71),(R Z7077 u74 74),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2701,(R Z4907 u93 93),(R (R (R Z5526 u93 93) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5675 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1814 u100 100),Z3373,(R Z5108 u93 93)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5805 u114 114),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,(R u111 (R u71 Z2021 71) 111),Z3733,Z5236⟩,⟨⟨Z970,(R Z6867 u52 52),Z970,Z970⟩,(R u126 Z2377 126),Z4178,(R (R Z5459 u27 27) u91 91)⟩,⟨⟨Z1222,Z7383,Z1222,Z1222⟩,(R (R Z2769 u119 119) u125 125),(R (R Z4956 u27 27) u91 91),(R Z5551 u93 93)⟩⟩,⟨⟨⟨Z289,(R (R Z5694 u100 100) u114 114),Z289,Z289⟩,Z1893,Z3498,(R Z5135 u100 100)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z6087,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,(R u57 Z2086 57),Z3782,Z5264⟩,⟨⟨Z1028,(R Z6895 u74 74),Z1028,Z1028⟩,(R u127 (R u111 Z2439 111) 127),(R (R Z4342 u27 27) u91 91),(R (R Z5479 u27 27) u91 91)⟩,⟨⟨(R (R Z1469 u25 25) u31 31),Z7662,(R (R Z1469 u25 25) u31 31),(R (R Z1469 u25 25) u31 31)⟩,Z2888,(R Z4985 u114 114),(R Z5588 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5623,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z1689 65),(R (R Z7848 u52 52) u119 119),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u57 Z2966 57) 62),Z5034⟩,⟨⟨(R u71 Z329 71),(R Z5741 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1950 u46 46) u54 54),Z3613,Z5174⟩,⟨⟨Z761,Z6764,Z761,Z761⟩,Z2242,Z3859,(R (R (R Z5423 u27 27) u91 91) u93 93)⟩,⟨⟨(R u82 Z1121 82),Z7018,(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R (R (R Z2582 u18 18) u52 52) u54 54),(R Z4494 u100 100),(R Z5511 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5661 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1762 u100 100) u114 114),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z5091 u27 27) u91 91)⟩,⟨⟨(R u71 Z365 71),(R Z5777 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1977,Z3677,(R (R Z5220 u27 27) u91 91)⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z6831,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,(R u76 Z2281 76),(R (R Z4064 u27 27) u91 91),(R (R (R Z5444 u27 27) u91 91) u100 100)⟩,⟨⟨Z1193,(R Z7158 u74 74),Z1193,Z1193⟩,(R (R Z2715 u100 100) u114 114),Z4924,(R (R Z5530 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5680 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1819,Z3385,(R Z5115 u100 100)⟩,⟨⟨(R u76 Z577 76),(R Z5838 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,Z2044,Z3739,Z5242⟩,⟨⟨(R u28 Z987 28),(R Z6876 u52 52),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u126 Z2386 126),(R (R (R Z4314 u27 27) u91 91) u93 93),(R (R Z5465 u27 27) u91 91)⟩,⟨⟨Z1226,Z7461,Z1226,Z1226⟩,(R u126 Z2806 126),(R (R Z4962 u27 27) u91 91),(R (R Z5560 u93 93) u114 114)⟩⟩,⟨⟨⟨Z295,(R Z5699 u100 100),Z295,Z295⟩,Z1900,Z3505,(R Z5142 u114 114)⟩,⟨⟨Z654,(R Z6623 u52 52),Z654,Z654⟩,Z2145,Z3805,Z5273⟩,⟨⟨Z1053,(R (R Z6900 u74 74) u119 119),Z1053,Z1053⟩,Z2454,(R (R Z4350 u27 27) u91 91),(R (R (R Z5488 u27 27) u91 91) u114 114)⟩,⟨⟨(R u62 Z1509 62),(R Z7680 u52 52),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2916,(R Z4994 u100 100),(R (R Z5592 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5640 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1712,(R u57 Z3021 57),Z5052⟩,⟨⟨(R u7 Z335 7),Z5754,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1959,Z3635,(R Z5181 u114 114)⟩,⟨⟨(R Z780 u12 12),Z6786,(R Z780 u12 12),(R Z780 u12 12)⟩,Z2247,Z3863,(R (R (R Z5429 u27 27) u91 91) u93 93)⟩,⟨⟨(R u7 Z1135 7),(R Z7032 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2649,Z4610,(R Z5516 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5666 u100 100) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1787,Z3331,(R (R (R Z5096 u27 27) u91 91) u114 114)⟩,⟨⟨(R u71 Z369 71),Z5786,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1990 7),Z3696,(R Z5225 u93 93)⟩,⟨⟨(R Z938 u27 27),Z6835,(R Z938 u27 27),(R Z938 u27 27)⟩,Z2295,(R Z4142 u100 100),(R (R (R (R Z5448 u27 27) u91 91) u100 100) u114 114)⟩,⟨⟨Z1203,Z7295,Z1203,Z1203⟩,Z2719,(R Z4931 u114 114),(R Z5540 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5684 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1827,Z3425,Z5125⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u92 92),Z5848,(R (R u76 (R Z593 u74 74) 76) u92 92),(R (R u76 (R Z593 u74 74) 76) u92 92)⟩,Z2055,Z3760,(R Z5249 u100 100)⟩,⟨⟨Z1003,(R Z6884 u74 74),Z1003,Z1003⟩,(R u126 Z2393 126),(R (R (R Z4324 u27 27) u91 91) u100 100),(R (R Z5469 u27 27) u91 91)⟩,⟨⟨Z1232,Z7583,Z1232,Z1232⟩,(R u126 Z2818 126),(R Z4969 u93 93),(R (R Z5573 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5710,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1909,Z3534,Z5148⟩,⟨⟨Z663,Z6714,Z663,Z663⟩,Z2173,Z3823,Z5281⟩,⟨⟨Z1076,Z6926,Z1076,Z1076⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z4358 u27 27) u91 91),(R (R Z5492 u27 27) u91 91)⟩,⟨⟨(R u62 Z1520 62),(R Z7725 u52 52),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2926 u119 119) u128 128),(R Z4998 u100 100),(R Z5596 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17335 ok17335)
