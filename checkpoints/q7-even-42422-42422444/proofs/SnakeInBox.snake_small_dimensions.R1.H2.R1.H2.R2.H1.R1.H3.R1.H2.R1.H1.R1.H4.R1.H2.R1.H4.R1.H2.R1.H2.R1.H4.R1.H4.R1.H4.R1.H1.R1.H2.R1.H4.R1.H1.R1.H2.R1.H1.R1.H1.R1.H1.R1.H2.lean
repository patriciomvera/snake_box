import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33259 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 90117) (lf 90117)) (node (lf 6644097059) (lf 126455380754476) (lf 6644097059) (lf 6644097059)) (node (lf 50032947060803) (lf 8634058128869695373398) (lf 50032947060803) (lf 50032947060803)) (lf 15638257893)) (node (node (lf 81000834017446539126980612) (lf 10201653272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 15436873830) (lf 24741897609229) (lf 24741897609229)) (node (lf 1974417) (lf 1130514566540247052) (lf 1974417) (lf 1974417)) (lf 132507192107185)) (node (node (lf 83418980732527781374738436) (lf 1117021358502264843) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 123157382348852) (lf 12550824083) (lf 12550824083)) (node (lf 14564384981) (lf 1130511269750145062) (lf 14564384981) (lf 14564384981)) (lf 1121531563521933528)) (node (node (lf 118757524668552) (lf 8412490002516081475612) (lf 118757524668552) (lf 118757524668552)) (node (lf 13624713411) (lf 125359358771254) (lf 13624713411) (lf 13624713411)) (node (lf 1004422578034032798) (lf 7969660049559096819724) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490077))) (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 13690830902) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 981897982156300482) (lf 8855473103149164445786) (lf 981897982156300482) (lf 981897982156300482)) (lf 131407411962059)) (node (node (lf 647199) (lf 15301640203) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 7527082324569524437036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 1130534358286712852) (lf 14698569923) (lf 14698569923)) (lf 2023669)) (node (node (lf 117110136283269) (lf 131951596797976) (lf 117110136283269) (lf 117110136283269)) (node (lf 7986405399) (lf 9150503893848021368884) (lf 7986405399) (lf 7986405399)) (node (lf 15101272217) (lf 1130522265537675312) (lf 15101272217) (lf 15101272217)) (lf 7986733119)) (node (node (lf 120407060603027) (lf 837755296490635292) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 1008922877246472250) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 6124994653782087483412) (lf 1876069) (lf 1876069)) (lf 3260715))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 126456320278586) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062962225558880396) (lf 137998105485324) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 15906676941)) (node (node (lf 2214731789) (lf 123157383012404) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 8043618180232095678508) (lf 11879702695) (lf 11879702695)) (node (lf 9002984002601856041108) (lf 1130493676758532122) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 991349)) (node (node (lf 118208171532435) (lf 7822338305145354944536) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276715) (lf 1080987067951743028) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765561280206010400794) (lf 1103500669518282826) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3252619)) (node (node (lf 86322065875085) (lf 1008918477186629660) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511622) (lf 8486457149184428113996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029942616103) (lf 7969786163542802956324) (lf 61029942616103) (lf 61029942616103)) (lf 3178809))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 1130522262853320712) (lf 16040714439) (lf 16040714439)) (lf 132507192058031)) (node (node (lf 10403094675) (lf 1053959967663112203) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 9150548925446248644652) (lf 16174686383) (lf 16174686383)) (node (lf 118211661586583) (lf 138002265882656) (lf 118211661586583) (lf 118211661586583)) (lf 7986798679)) (node (node (lf 18143619751945) (lf 10469425180) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732412989545260630046) (lf 963886874261880886) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 972852292208558088) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 6375858207) (lf 1080987066341130268) (lf 6375858207) (lf 6375858207)) (node (lf 15638143175) (lf 1008923978502946900) (lf 15638143175) (lf 15638143175)) (lf 9076870068535266394310) (lf 3342663)))) (node (node (node (node (lf 286727) (lf 3440987) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1053965472469172310) (lf 58829979607107) (lf 58829979607107)) (lf 136905372803301)) (node (node (lf 112710479093893) (lf 1053925882802143243) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538124849165) (lf 126459138850916) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 1130488178797658132) (lf 5839167571) (lf 5839167571)) (lf 16175177961)) (node (node (lf 99516339626131) (lf 94568200896536) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074901) (lf 1116991671687888948) (lf 4094074901) (lf 4094074901)) (node (lf 136904298930391) (lf 1130525563401519142) (lf 136904298930391) (lf 136904298930391)) (lf 2056379)) (node (node (lf 50029725442067) (lf 9150359765465805717532) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 136354475212854) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 6125012663782550487052) (lf 6913040483) (lf 6913040483)) (lf 3244321))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 1835062) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053962173398212802) (lf 1080989269927788644) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 9224444023324234498250)) (node (node (lf 1302673) (lf 16107044875) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 8412526040109193527340) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1130493676490096662) (lf 46734814781461) (lf 46734814781461)) (lf 2007219)) (node (node (lf 7822230218758660702340) (lf 8855211858086892765208) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120623157) (lf 8634031088580233429044) (lf 8120623157) (lf 8120623157)) (node (lf 1794139) (lf 1130514569895690302) (lf 1794139) (lf 1794139)) (lf 210014640521278)) (node (node (lf 120409073868947) (lf 981870486713974812) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369674949) (lf 8634058113476532584506) (lf 15369674949) (lf 15369674949)) (node (lf 13134604253569890156580) (lf 972859988789952534) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 116561923440716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 138002266234954) (lf 7449731147) (lf 7449731147)) (lf 1957999)) (node (node (lf 9731940489) (lf 1053944576446644282) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 1008918478260371500) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 1130507970409906202) (lf 52232775721031) (lf 52232775721031)) (lf 2040053)) (node (node (lf 963857191877664902) (lf 9150539907251877609496) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1126004372998078618) (lf 9150611980239078457396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 120410684874907) (lf 1130534361910591562) (lf 120410684874907) (lf 120410684874907)) (lf 3383707)) (node (node (lf 86321998758028) (lf 9150503880653881835548) (lf 86321998758028) (lf 86321998758028)) (node (lf 15503777987) (lf 9150548943038434689100) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 8781650069469870669862) (lf 61029808136231) (lf 61029808136231)) (lf 3473723))) (node (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (node (lf 129205167055019) (lf 125358687682646) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174932173) (lf 666609718516678668) (lf 16174932173) (lf 16174932173)) (lf 1080995317913796782)) (node (node (lf 12013723795) (lf 1053962166686400523) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 9150566939844758159404) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571270) (lf 1130494776941264932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130775)) (node (node (lf 2214797321) (lf 119857237147676) (lf 2214797321) (lf 2214797321)) (node (lf 1556656) (lf 1053958868151468086) (lf 1556656) (lf 1556656)) (node (lf 123710025195735) (lf 7453250292487068925960) (lf 123710025195735) (lf 123710025195735)) (lf 3326223)) (node (node (lf 12819095703) (lf 9150611967044938924060) (lf 12819095703) (lf 12819095703)) (node (lf 1908933) (lf 9150566961834990714964) (lf 1908933) (lf 1908933)) (lf 9076870068535266164902) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 119858847760436) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 9150621006130030886998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1117024664621465828)) (node (node (lf 918828891648401540) (lf 1053928081825431563) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292645) (lf 128658296356966) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1130496974890811412) (lf 6107619411) (lf 6107619411)) (lf 16175145137)) (node (node (lf 99516339658901) (lf 112160387203096) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 9150422829054728552500) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043033) (lf 1130512369530224682) (lf 136903762043033) (lf 136903762043033)) (lf 2105595)) (node (node (lf 85231410240267290920763402) (lf 7822230220953321111580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1117019159478976566) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 7453223273088327909388) (lf 15772459235) (lf 15772459235)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3441003) (lf 1409359877) (lf 1409359877)) (node (lf 810742502000967812) (lf 16107044918) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495245658989871116) (lf 1117019166458445926) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 9224444022773874507946)) (node (node (lf 1433735) (lf 954857684640038923) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 837764092583657516) (lf 7449485359) (lf 7449485359)) (node (lf 51132995510293) (lf 1130507970141470742) (lf 51132995510293) (lf 51132995510293)) (lf 2023603)) (node (node (lf 47832447000599) (lf 954846689523843096) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 8412679166894570913844) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 1130534361105285182) (lf 51133398212635) (lf 51133398212635)) (lf 2105593)) (node (node (lf 981886983818403986) (lf 1053928081825644572) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747289221) (lf 1117015865373425722) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229124) (lf 8781532967083465801750) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211569))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 126457528238156) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 1103464381204840456) (lf 1695947) (lf 1695947)) (lf 7449960551)) (node (node (lf 1187977) (lf 1053954470104891403) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 9150503889449974857772) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 1130534358689366042) (lf 52232641372183) (lf 52232641372183)) (lf 2023543)) (node (node (lf 13745439023113) (lf 8855419023669752184856) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124085) (lf 954875276826345526) (lf 4094124085) (lf 4094124085)) (node (lf 1126020317460381850) (lf 1130534363923857512) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260681)) (node (node (lf 2214846487) (lf 9150539909450900865052) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489704943750) (lf 1053965471798083660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643271) (lf 8781650089261079969866) (lf 128108608643271) (lf 128108608643271)) (lf 3350935))) (node (node (node (lf 221195) (lf 3539325) (lf 221195) (lf 221195)) (node (lf 1053944579064430763) (lf 136353804124246) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1843405) (lf 1130488178260787212) (lf 1843405) (lf 1843405)) (lf 1076488969238724782)) (node (node (lf 7748434236364146507923) (lf 128657893703691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1117015864433901612) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 1130507971080994852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8121147497)) (node (node (lf 84122774184073) (lf 128653330300956) (lf 84122774184073) (lf 84122774184073)) (node (lf 2097328) (lf 123159664312374) (lf 2097328) (lf 2097328)) (node (lf 123710025162911) (lf 6051198665889813790732) (lf 123710025162911) (lf 123710025162911)) (lf 3227927)) (node (node (lf 10625473221738958618640) (lf 98967589650476) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15637979273) (lf 1080987070099226708) (lf 15637979273) (lf 15637979273)) (lf 66527500755045) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 128654940913716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314784459) (lf 1053965472737607770) (lf 129207314784459) (lf 129207314784459)) (lf 1630363545429098570)) (node (node (lf 253969) (lf 12080021515) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 136355146301546) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1130512368053829652) (lf 14295916691) (lf 14295916691)) (lf 811091)) (node (node (lf 117110136316053) (lf 15033630744) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152566636692) (lf 8412634130898297126964) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711885013) (lf 1130534359763107882) (lf 16711885013) (lf 16711885013)) (lf 2007277)) (node (node (lf 87421711769747) (lf 8486313007608072929308) (lf 87421711769747) (lf 87421711769747)) (node (lf 14295802051) (lf 8486421110491804434490) (lf 14295802051) (lf 14295802051)) (node (lf 15504007363) (lf 7969759128750899150860) (lf 15504007363) (lf 15504007363)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 117660227125306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980237) (lf 9150639028225121796196) (lf 13758980237) (lf 13758980237)) (lf 15906726061)) (node (node (lf 1695919) (lf 1026915279751708683) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 123156845477932) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 1130525562327777302) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1859795)) (node (node (lf 84023517546408279848181766) (lf 1035911484024471576) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 32439015923739) (lf 9150566944242804670516) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 1130514570432561222) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 18143888236557) (lf 8043618171436002656284) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 8855491099955487916090) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 8781650062872800903194) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375413))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 119860995244116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 137997836353544) (lf 13893198023) (lf 13893198023)) (lf 132507192090855)) (node (node (lf 1812127763) (lf 1026937269984591883) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 8634031084182186917932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881943) (lf 138000520839200) (lf 122610110881943) (lf 122610110881943)) (lf 8121147447)) (node (node (lf 48930482233367) (lf 1117015863091724312) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094074909) (lf 1035940071326974006) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 675614713043927048) (lf 6241869853) (lf 6241869853)) (lf 3195149)) (node (node (lf 4228112411) (lf 9150566931048665137180) (lf 4228112411) (lf 4228112411)) (node (lf 13356277897) (lf 8634103159368411021388) (lf 13356277897) (lf 13356277897)) (lf 128108608413863) (lf 3211591))) (node (node (node (lf 42333143932933) (lf 3441023) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055131685) (lf 128657491050586) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101173905) (lf 1130496974353940492) (lf 15101173905) (lf 15101173905)) (lf 1657386792662138928)) (node (node (lf 46731190542357) (lf 1080989262411497483) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550840499) (lf 9150638997438796218412) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603545) (lf 1130534359360454692) (lf 48934106603545) (lf 48934106603545)) (lf 141303956185305)) (node (node (lf 972861642219094152) (lf 774704901438930972) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5033746499) (lf 123159932780598) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 7010429357724455305228) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195163)) (node (node (lf 2617548835) (lf 117659287601196) (lf 2617548835) (lf 2617548835)) (node (lf 15638143113) (lf 9150611997831264501844) (lf 15638143113) (lf 15638143113)) (lf 1621361843598311524) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 3422904355) (lf 131952938975276) (lf 3422904355) (lf 3422904355)) (node (lf 58829040083011) (lf 9150566962934502342742) (lf 58829040083011) (lf 58829040083011)) (lf 136905372803303)) (node (node (lf 95118293082253) (lf 83571943850008) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538124898317) (lf 15705309290) (lf 33538124898317) (lf 33538124898317)) (node (lf 16175079569) (lf 1130525561656688652) (lf 16175079569) (lf 16175079569)) (lf 16175194345)) (node (node (lf 86321931657363) (lf 85772107743256) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 1026919677798301748) (lf 1482805) (lf 1482805)) (node (lf 136903762043093) (lf 1130512369261789222) (lf 136903762043093) (lf 136903762043093)) (lf 1153058410180968664)) (node (node (lf 1269787) (lf 8486276978811053899804) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 126458870415414) (lf 14161584323) (lf 14161584323)) (node (lf 15101321433) (lf 8191020978444014092300) (lf 15101321433) (lf 15101321433)) (lf 3522845))) (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 14227767350) (lf 99517413499043) (lf 99517413499043)) (node (lf 1053955576194228418) (lf 8855491117547673960538) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 131407411962027)) (node (node (lf 647215) (lf 15435874315) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 7822230229749414133804) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 1130488178931875862) (lf 14698569875) (lf 14698569875)) (lf 2056437)) (node (node (lf 6641530511650192507012) (lf 136349643374616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638307680295) (lf 8043735278220454035508) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930329) (lf 1130525564072607792) (lf 136904298930329) (lf 136904298930329)) (lf 7449862207)) (node (node (lf 120409073885339) (lf 918820090991263772) (lf 120409073885339) (lf 120409073885339)) (node (lf 14295867589) (lf 9150539925943575281722) (lf 14295867589) (lf 14295867589)) (node (lf 57731139018789) (lf 8559964871516177481748) (lf 57731139018789) (lf 57731139018789)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 128655343566906) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 137998776573974) (lf 1695823) (lf 1695823)) (lf 15906676909)) (node (node (lf 2214731785) (lf 15033491510) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 9150422824656682041388) (lf 12819243183) (lf 12819243183)) (node (lf 1098995421161226388) (lf 1130494776270176282) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 958565)) (node (node (lf 711652314142883974) (lf 1008918476918194200) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911276699) (lf 1117015864970772532) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765570287405265141786) (lf 1130522267282505802) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293443)) (node (node (lf 86321998758028) (lf 8412634117704157593628) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768159698950) (lf 8634031101774372962380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65427989127207) (lf 7453340379872779288612) (lf 65427989127207) (lf 65427989127207)) (lf 3359035))) (node (node (node (lf 1188959098322862084) (lf 3219847) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102815948431523) (lf 131955623329876) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 1130525561388253192) (lf 16040845519) (lf 16040845519)) (lf 131407411994831)) (node (node (lf 12013707411) (lf 123159933149274) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 1008926174841880620) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 138003205521440) (lf 122609976533143) (lf 122609976533143)) (lf 7986798647)) (node (node (lf 2214797333) (lf 102265050841116) (lf 2214797333) (lf 2214797333)) (node (lf 12819325103) (lf 981901273039798326) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 999873890375434248) (lf 6376087639) (lf 6376087639)) (lf 3244303)) (node (node (lf 10671579287) (lf 1117015863360159772) (lf 10671579287) (lf 10671579287)) (node (lf 14564253833) (lf 9150548947436481200212) (lf 14564253833) (lf 14564253833)) (lf 9076870068535266394278) (lf 3162443)))) (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 112162266251316) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 1080987070233444438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175145189)) (node (node (lf 112711552966797) (lf 1080947482513244184) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316686594672508964) (lf 128658162139236) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6107603027) (lf 137998641659924) (lf 6107603027) (lf 6107603027)) (lf 132507057856689)) (node (node (lf 117108525670547) (lf 98966247473176) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557072917) (lf 7527109350565335220276) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509721) (lf 1130534359494672422) (lf 123709622509721) (lf 123709622509721)) (lf 958525)) (node (node (lf 50031738724379) (lf 810733698457960476) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 1053967664244621366) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 7305604284502109274124) (lf 7181475939) (lf 7181475939)) (lf 3277089))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 15301640246) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 1117018066946818148) (lf 1679437) (lf 1679437)) (lf 9224444023324234498218)) (node (node (lf 1433745) (lf 16644104312) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 8633886968994110799916) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076869) (lf 1130494776001740822) (lf 51133264076869) (lf 51133264076869)) (lf 2056439)) (node (node (lf 7822230220957683957892) (lf 1008905282778464280) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120623129) (lf 8855392017465150701620) (lf 8120623129) (lf 8120623129)) (node (lf 52233044189267) (lf 1130522266477199422) (lf 52233044189267) (lf 52233044189267)) (lf 210014103650366)) (node (node (lf 837756402579759250) (lf 123155771736092) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14295801989) (lf 8855419042361449857082) (lf 14295801989) (lf 14295801989)) (node (lf 13134604255219358924836) (lf 999881586956828694) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3506477))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (node (lf 126455045701766) (lf 119860458373196) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989319) (lf 138003608412254) (lf 6375989319) (lf 6375989319)) (lf 62129856929895)) (node (node (lf 11879456909) (lf 1053944574500093963) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 8412634126500250615852) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 1130512368456482842) (lf 52232775720983) (lf 52232775720983)) (lf 2007269)) (node (node (lf 963857191810515078) (lf 1008923974476415000) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1126004372998013082) (lf 9150639001836842729524) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126021967331868874) (lf 1130534362850115672) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178761)) (node (node (lf 10537304204) (lf 1008922875233206300) (lf 10537304204) (lf 10537304204)) (node (lf 15503843527) (lf 1008926176989364300) (lf 15503843527) (lf 15503843527)) (node (lf 65427854647335) (lf 7969786166841337839658) (lf 65427854647335) (lf 65427854647335)) (lf 3522875))) (node (node (node (lf 10268844169) (lf 3441021) (lf 10268844169) (lf 10268844169)) (node (lf 129205167022243) (lf 126458199326806) (lf 129205167022243) (lf 129205167022243)) (node (lf 1843407) (lf 1103463281961631756) (lf 1843407) (lf 1843407)) (lf 8855513644349823500462)) (node (node (lf 14161207443) (lf 125359358771211) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 1035951071141085228) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8191327264458147414166) (lf 1103475378200330276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577781975)) (node (node (lf 48930482233353) (lf 15033663516) (lf 48930482233353) (lf 48930482233353)) (node (lf 17181425840) (lf 1080980466318344246) (lf 17181425840) (lf 17181425840)) (node (lf 123710025195727) (lf 5534689831825006821388) (lf 123710025195727) (lf 123710025195727)) (lf 3178773)) (node (node (lf 14966579351) (lf 8634112140179386712092) (lf 14966579351) (lf 14966579351)) (node (lf 1613961) (lf 1026943874570682452) (lf 1613961) (lf 1613961)) (lf 9076870067985174806694) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 15033860148) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 9150639020528540401750) (lf 120410416455883) (lf 120410416455883)) (lf 1925227)) (node (node (lf 918828892453732493) (lf 11543085067) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292621) (lf 131956831289446) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 1103486372243030036) (lf 14430150867) (lf 14430150867)) (lf 17248952497)) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152566751396) (lf 7822338320538517733428) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101272277) (lf 1130514568553513002) (lf 15101272277) (lf 15101272277)) (lf 2056429)) (node (node (lf 85232590831888008332066826) (lf 8043591149838238384156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 1080992560946430006) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 7969732107153134878732) (lf 15369789635) (lf 15369789635)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3457387) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682631049378) (lf 16643981366) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12249052438445024641036) (lf 1080992568462671978) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16175177963)) (node (node (lf 1695879) (lf 981879282806915083) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 918828887084285996) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 1130512368188047382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056419)) (node (node (lf 84022336846697872777953286) (lf 963853888912801816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638710399003) (lf 9150548929844295155764) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909905995) (lf 1130514570298343492) (lf 52232909905995) (lf 52232909905995)) (lf 17248952545)) (node (node (lf 981886983952621714) (lf 1080949679992520732) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125907840311429) (lf 9150611983537613340730) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 8191264178321450680342) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244337))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 32438747504683) (lf 128656551526476) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695943) (lf 1130485978969063432) (lf 1695943) (lf 1695943)) (lf 7449960527)) (node (node (lf 1450129) (lf 1080976068271767563) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 1008922876306948140) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 137999715434528) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 991351)) (node (node (lf 1677910037) (lf 1035951069798907928) (lf 1677910037) (lf 1677910037)) (node (lf 4094124077) (lf 981896874993221686) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956382669815962) (lf 5460866824533992112136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293449)) (node (node (lf 4228128799) (lf 1008923974744850460) (lf 4228128799) (lf 4228128799)) (node (lf 1630405) (lf 1080987069562355788) (lf 1630405) (lf 1630405)) (node (lf 131407277777095) (lf 8781695136252470034526) (lf 131407277777095) (lf 131407277777095)) (lf 3547567))) (node (node (node (lf 352267) (lf 3359103) (lf 352267) (lf 352267)) (node (lf 1053944578930204834) (lf 15034171482) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1974477) (lf 137998104789004) (lf 1974477) (lf 1974477)) (lf 1974385)) (node (node (lf 1220629) (lf 136354475335800) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 8486529189186280128556) (lf 3557187603) (lf 3557187603)) (node (lf 9076798001593970114710) (lf 1130512369127571492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121147481)) (node (node (lf 119307280507017) (lf 131951865233436) (lf 119307280507017) (lf 119307280507017)) (node (lf 1597507) (lf 1035945568885194806) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 6124985642184786214924) (lf 122610245099727) (lf 122610245099727)) (lf 3277079)) (node (node (lf 10625473221738958618640) (lf 11543167020) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1908953) (lf 1117015867118256212) (lf 1908953) (lf 1908953)) (lf 66528037642343) (lf 3539277)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 1080987070501879898) (lf 120410416439491) (lf 120410416439491)) (lf 1630363545429098538)) (node (node (lf 385041) (lf 1105974) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 136355548954736) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 1130514567077117972) (lf 14698602707) (lf 14698602707)) (lf 811059)) (node (node (lf 99516339626117) (lf 125354526933016) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309031) (lf 8486421107193269551156) (lf 4228309031) (lf 4228309031)) (node (lf 14564368537) (lf 1130507971886301232) (lf 14564368537) (lf 14564368537)) (lf 140754267570412)) (node (node (lf 102815008792731) (lf 8633886960198017777692) (lf 102815008792731) (lf 102815008792731)) (node (lf 15369543875) (lf 8633995063081749282874) (lf 15369543875) (lf 15369543875)) (node (lf 15504007331) (lf 8560054939110678544396) (lf 15504007331) (lf 15504007331)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049348) (lf 119859250413626) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713566560397) (lf 9150639029324633423974) (lf 112713566560397) (lf 112713566560397)) (lf 16175177957)) (node (node (lf 927837191354318982) (lf 1035922479140667399) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 1026915279751790636) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 1130531059885998102) (lf 117112149942421) (lf 117112149942421)) (lf 1859763)) (node (node (lf 84023517546408279781031942) (lf 1053925882802389016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834534455804051498) (lf 1026943872423198772) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287955625001034) (lf 1130522267014070342) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3195139)) (node (node (lf 51129505521691) (lf 8633913981795782049820) (lf 51129505521691) (lf 51129505521691)) (node (lf 12027664488512300269574) (lf 9150639005135377612858) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 909817289648668704) (lf 1892455) (lf 1892455)) (lf 3424565))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 15034122324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 1130493675550572552) (lf 14966972619) (lf 14966972619)) (lf 132507192090831)) (node (node (lf 3422773267) (lf 1053958868151468043) (lf 3422773267) (lf 3422773267)) (node (lf 1369155862660497424) (lf 9150539918246993887276) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311441649815) (lf 138001460477984) (lf 119311441649815) (lf 119311441649815)) (lf 974951)) (node (node (lf 1677910025) (lf 9150611964845915668504) (lf 1677910025) (lf 1677910025)) (node (lf 4094009373) (lf 1053954470104891446) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 7969669054559328321544) (lf 6241820749) (lf 6241820749)) (lf 3260685)) (node (node (lf 6375596059) (lf 1026943870812586012) (lf 6375596059) (lf 6375596059)) (node (lf 1777863) (lf 9150611993433217990732) (lf 1777863) (lf 1777863)) (lf 131407143526599) (lf 3227975))) (node (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350187) (lf 131956025983066) (lf 33538393350187) (lf 33538393350187)) (node (lf 16174915729) (lf 1130500272888872972) (lf 16174915729) (lf 16174915729)) (lf 202317723713584)) (node (node (lf 46732801155093) (lf 1117018059967332363) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 837768490630168628) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 1130496976098770982) (lf 66526426882073) (lf 66526426882073)) (lf 9445854497302812360920)) (node (node (lf 118757524684948) (lf 7527046286976412385308) (lf 118757524684948) (lf 118757524684948)) (node (lf 5570617411) (lf 1035947767908483126) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926708973726) (lf 7231790286609372577804) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244315)) (node (node (lf 2885984291) (lf 119858310889516) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874094915720) (lf 8634112170965712289876) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1621361844068098150) (lf 3473749))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 136350985551916) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 1026943874704900182) (lf 58829979623499) (lf 58829979623499)) (lf 16175145191)) (node (node (lf 112710479126669) (lf 123155503054859) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538393350181) (lf 16107962480) (lf 33538393350181) (lf 33538393350181)) (node (lf 1080987069697327248) (lf 1130534357749841932) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 132507192074417)) (node (node (lf 99516071190675) (lf 702645108377616408) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187605) (lf 1035926877187260468) (lf 3557187605) (lf 3557187605)) (node (lf 119311441764505) (lf 1130514568285077542) (lf 119311441764505) (lf 119311441764505)) (lf 2056427)) (node (node (lf 50029859676187) (lf 8633850931400998748188) (lf 50029859676187) (lf 50029859676187)) (node (lf 15235326147) (lf 128657893703734) (lf 15235326147) (lf 15235326147)) (node (lf 140752589668568) (lf 8559955859918876213260) (lf 140752589668568) (lf 140752589668568)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 14362001462) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053962173398221003) (lf 9150639022727563657306) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 131407411765419)) (node (node (lf 81605370723245044590002182) (lf 15704342535) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 8043591158634331406380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8043744303020015894674) (lf 134700240994326) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007267)) (node (node (lf 7822122132367603810436) (lf 7822194189957278826520) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307581975) (lf 1008922876843819060) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711884953) (lf 1130534360165761072) (lf 16711884953) (lf 16711884953)) (lf 210014640652382)) (node (node (lf 102815008776339) (lf 954848888547098652) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369609413) (lf 9150548933142830039098) (lf 15369609413) (lf 15369609413)) (node (lf 13134604255219359170628) (lf 7453223277486374420500) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3375405))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 131953878499386) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 137999716098084) (lf 5302214727) (lf 5302214727)) (lf 15906480301)) (node (node (lf 3288473609) (lf 131950455947318) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 7822338316140471222316) (lf 16040468655) (lf 16040468655)) (node (lf 1098997070629994644) (lf 1130496975293464602) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 958549)) (node (node (lf 7895918115861830975622) (lf 9150503878454858579992) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911211163) (lf 8486529193584326639668) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1130525565817438282) (lf 122610245066907) (lf 122610245066907)) (lf 3318163)) (node (node (lf 10537353364) (lf 8633995046589074866204) (lf 10537353364) (lf 10537353364)) (node (lf 13893165251) (lf 9150539935839179931724) (lf 13893165251) (lf 13893165251)) (node (lf 57731273252903) (lf 8191246172719034187814) (lf 57731273252903) (lf 57731273252903)) (lf 3391803))) (node (node (node (lf 1188963496369373188) (lf 3375485) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129204227498147) (lf 136353669906516) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695949) (lf 1130531058946473992) (lf 1695949) (lf 1695949)) (lf 131407411994799)) (node (node (lf 14161191059) (lf 123159932780555) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 8486484153190006341676) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068439) (lf 138003608223776) (lf 135804653068439) (lf 135804653068439)) (lf 7986667575)) (node (node (lf 1677893641) (lf 112160655638556) (lf 1677893641) (lf 1677893641)) (node (lf 12819325087) (lf 123159530078262) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 1044909887320227848) (lf 6376087631) (lf 6376087631)) (lf 3260687)) (node (node (lf 12819095707) (lf 8486529180390187106332) (lf 12819095707) (lf 12819095707)) (node (lf 15637995657) (lf 1008926177526235220) (lf 15637995657) (lf 15637995657)) (lf 8781695141208057757862) (lf 3195211)))) (node (node (node (node (lf 286731) (lf 3490139) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 116560312827956) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1117015867252473942) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712016101)) (node (node (lf 774704907479523460) (lf 774704900767711243) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11068316684945203691532) (lf 131956697071716) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5704933443) (lf 1103473178103300116) (lf 5704933443) (lf 5704933443)) (lf 16175177905)) (node (node (lf 117110136283283) (lf 10200989720) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 7822257255745224917044) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885015) (lf 1130500274902138922) (lf 16711885015) (lf 16711885015)) (lf 761917)) (node (node (lf 50031738740763) (lf 6862999529118679597084) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 1117018059967332406) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 8781343810401557757964) (lf 7181492323) (lf 7181492323)) (lf 3227941))) (node (node (node (lf 873787397950718084) (lf 3359083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565637) (lf 15435874358) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132458639373) (lf 1053968771675144294) (lf 51132458639373) (lf 51132458639373)) (lf 9224444023324234301610)) (node (node (lf 1695889) (lf 837764092583575563) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8855247897879028072492) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076821) (lf 1130496975025029142) (lf 51133264076821) (lf 51133264076821)) (lf 2023651)) (node (node (lf 7822230220957885309060) (lf 8412526029114077249560) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120606745) (lf 9150539922645040398388) (lf 8120606745) (lf 8120606745)) (node (lf 52233044189259) (lf 1130525565012131902) (lf 52233044189259) (lf 52233044189259)) (lf 17249018097)) (node (node (lf 981871590655615122) (lf 1026906483658768412) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 15369543813) (lf 9150566947541339553850) (lf 15369543813) (lf 15369543813)) (node (lf 130307766132901) (lf 1044917583901622294) (lf 130307766132901) (lf 130307766132901)) (lf 3522861))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (node (lf 126455515504774) (lf 15034056780) (lf 126455515504774) (lf 126455515504774)) (node (lf 7449731143) (lf 138004682154094) (lf 7449731143) (lf 7449731143)) (lf 7584211051)) (node (node (lf 1187981) (lf 123158993625164) (lf 1187981) (lf 1187981)) (node (lf 12819226791) (lf 8486421102795223040044) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 1130514567479771162) (lf 48934106488855) (lf 48934106488855)) (lf 2007253)) (node (node (lf 1253401) (lf 1008926173499703320) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 9150666023434607001652) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126021967331868826) (lf 1130531064717836382) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211529)) (node (node (lf 1302559) (lf 8412670146501176623132) (lf 1302559) (lf 1302559)) (node (lf 15503909063) (lf 9150566957436944203852) (lf 15503909063) (lf 15503909063)) (node (lf 108203214782563847118798918) (lf 8560289158177139441734) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244351))) (node (node (node (lf 684626317392527492) (lf 3473789) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1974479) (lf 1130484879725854732) (lf 1974479) (lf 1974479)) (lf 1080995317913600174)) (node (node (lf 12013756563) (lf 126458870685798) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1053965469650599980) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1130496975964553252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136356019618006)) (node (node (lf 5972959257) (lf 125354795368476) (lf 5972959257) (lf 5972959257)) (node (lf 2097342) (lf 1117009263874179126) (lf 2097342) (lf 2097342)) (node (lf 123710025195679) (lf 5682263784414951669772) (lf 123710025195679) (lf 123710025195679)) (lf 3162391)) (node (node (lf 14966841503) (lf 8855491083462813499420) (lf 14966841503) (lf 14966841503)) (node (lf 15638143173) (lf 1035951073825439828) (lf 15638143173) (lf 15638143173)) (lf 1908841) (lf 3440973)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 125356405981236) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 1026943874973335642) (lf 120410282221763) (lf 120410282221763)) (lf 61030076604459)) (node (node (lf 918828892453707908) (lf 12080021511) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 95119232770189) (lf 136354877866086) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 1130507970007253012) (lf 14698586323) (lf 14698586323)) (lf 9445818464107210014896)) (node (node (lf 99516071190661) (lf 117657945423896) (lf 99516071190661) (lf 99516071190661)) (node (lf 134152566751380) (lf 8043699249423435006004) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930389) (lf 1130522265135022122) (lf 136904298930389) (lf 136904298930389)) (lf 2105589)) (node (node (lf 85232590957989897477251082) (lf 1008905283046899740) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11953940565911115702276) (lf 1117021358502264886) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15369789603) (lf 7231889365801174908940) (lf 15369789603) (lf 15369789603)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3506539) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 112162668904506) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495245658989821964) (lf 1117021365481701482) (lf 1495245658989821964) (lf 1495245658989821964)) (lf 15906726117)) (node (node (lf 1433759) (lf 123156846141484) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 954857684640120876) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632852) (lf 1130514567211335702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056403)) (node (node (lf 84023517438318590189256710) (lf 123155503300632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064422427) (lf 1008926175378751540) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909905947) (lf 1130525565414785092) (lf 52232909905947) (lf 52232909905947)) (lf 2105585)) (node (node (lf 1286173) (lf 1116978477548355612) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 8634112156672061128762) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003056068993060733092) (lf 8781695096670051434518) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260721))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 131955086458956) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 1130488177992351752) (lf 1827023) (lf 1827023)) (lf 7449960495)) (node (node (lf 1204243) (lf 123159530496084) (lf 1204243) (lf 1204243)) (node (lf 1369121227842879504) (lf 8412670155297269645356) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 103367511405016791359471638) (lf 137999849668640) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121147495)) (node (node (lf 18143619768329) (lf 1053965468308422680) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094124061) (lf 123158993141814) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 5534689829625983565832) (lf 6241869909) (lf 6241869909)) (lf 3326217)) (node (node (lf 6375612447) (lf 8634040082585348653084) (lf 6375612447) (lf 6375612447)) (node (lf 14564253893) (lf 1117015866581385292) (lf 14564253893) (lf 14564253893)) (lf 131407277777063) (lf 3195205))) (node (node (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411)) (node (lf 1053944579064422562) (lf 125358956118106) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1679505) (lf 1130493675819008012) (lf 1679505) (lf 1679505)) (lf 62129856913457)) (node (node (lf 46731190509587) (lf 136354475212811) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959873587) (lf 8634103141776224976940) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1130514568150859812) (lf 1777753) (lf 1777753)) (lf 8121032793)) (node (node (lf 119307280490633) (lf 136349911810076) (lf 119307280490633) (lf 119307280490633)) (node (lf 4765294659) (lf 1053959967663112246) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 6272559594774731063308) (lf 122610245099679) (lf 122610245099679)) (lf 3293463)) (node (node (lf 1297054836638023696) (lf 102266124582956) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1777801) (lf 8486529211176512684116) (lf 1777801) (lf 1777801)) (lf 66528037642341) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 136351522422836) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314800843) (lf 1117015867520909402) (lf 129207314800843) (lf 129207314800843)) (lf 1630363545428901930)) (node (node (lf 647185) (lf 13690830859) (lf 647185) (lf 647185)) (node (lf 130304007577741) (lf 810742494550982700) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 1103503964429336596) (lf 14430134467) (lf 14430134467)) (lf 679987)) (node (node (lf 117108525670533) (lf 126454038577176) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309015) (lf 8633995059783214399540) (lf 4228309015) (lf 4228309015)) (node (lf 136903762026649) (lf 1130512369932877872) (lf 136903762026649) (lf 136903762026649)) (lf 7986864223)) (node (node (lf 120407194837147) (lf 8855247889082935050268) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 8855355991966666555450) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 7969786150348663422988) (lf 15772442819) (lf 15772442819)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 15033909306) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906480325) (lf 9150666050922397696102) (lf 15906480325) (lf 15906480325)) (lf 16175177933)) (node (node (lf 1187857) (lf 1053936877918584843) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 1053936877918666796) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109380) (lf 1130534358420930582) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1728691)) (node (node (lf 118207768879251) (lf 1116976278525100056) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834534455804051482) (lf 1035951071677956148) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765570287955625000986) (lf 1130525565549002822) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3219847)) (node (node (lf 85837127663781805736280084) (lf 9150422815860589019164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736546106338197510) (lf 1008922878454431820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273482279) (lf 909820588183601184) (lf 57731273482279) (lf 57731273482279)) (lf 3473717))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 125358553464916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 1130496974085505032) (lf 16040714443) (lf 16040714443)) (lf 132507192090799)) (node (node (lf 5570256915) (lf 1080980467862077524) (lf 5570256915) (lf 5570256915)) (node (lf 11879702701) (lf 1008923975818592300) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 138001863180320) (lf 122609976631495) (lf 122609976631495)) (lf 974935)) (node (node (lf 48929945346057) (lf 94568469331996) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 1080976068271767606) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 8191029983444245594120) (lf 6241820701) (lf 6241820701)) (lf 3293453)) (node (node (lf 4228112407) (lf 1035951070067343388) (lf 4228112407) (lf 4228112407)) (node (lf 1908935) (lf 8634112166567665778764) (lf 1908935) (lf 1908935)) (lf 135805726941383) (lf 3260743))) (node (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 136354072559706) (lf 26941055131661) (lf 26941055131661)) (node (lf 1974497) (lf 1130507969470382092) (lf 1974497) (lf 1974497)) (lf 202317723664432)) (node (node (lf 46731190509573) (lf 1080992560946429963) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170899) (lf 954862082686631988) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865689) (lf 1130500274633703462) (lf 66526426865689) (lf 66526426865689)) (lf 1153058410315284712)) (node (node (lf 972861642219094152) (lf 7822194192156302082076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5570650179) (lf 1053962166686400566) (lf 5570650179) (lf 5570650179)) (node (lf 1008928926708908190) (lf 7305577262904345001996) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277083)) (node (node (lf 2886000675) (lf 15033794604) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 9150639019429028773972) (lf 1663051) (lf 1663051)) (lf 132506789404901) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 12080037940) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 1035951073959657558) (lf 58829979639883) (lf 58829979639883)) (lf 16712016103)) (node (node (lf 112711552868493) (lf 1026904284635267083) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 16644833400) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1130485979774369812) (lf 1728595) (lf 1728595)) (lf 16175194289)) (node (node (lf 117108257235091) (lf 6862891440528599253016) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094074917) (lf 1080962874132054068) (lf 4094074917) (lf 4094074917)) (node (lf 15101272279) (lf 1130522264866586662) (lf 15101272279) (lf 15101272279)) (lf 2056411)) (node (node (lf 32437539397651) (lf 8855211860285916020764) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624729795) (lf 131956428636214) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683)) (lf 3211553))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 14630469686) (lf 125906229436579) (lf 125906229436579)) (node (lf 1053962173263995074) (lf 1053967672163516516) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 129207851638955)) (node (node (lf 1187975) (lf 15704580202) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 1008905284120641580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 137998775877654) (lf 1744981) (lf 1744981)) (lf 2007251)) (node (node (lf 7822230220957885309074) (lf 8043555118842196099096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691421721) (lf 8412670159695316156468) (lf 3691421721) (lf 3691421721)) (node (lf 9150593986187843240088) (lf 1130512370872401982) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 210014640652350)) (node (node (lf 120409073901723) (lf 963856087936057372) (lf 120409073901723) (lf 120409073901723)) (node (lf 13758931077) (lf 8486484160886587736122) (lf 13758931077) (lf 13758931077)) (node (lf 13134604255219359170596) (lf 7453250299084138692628) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3440941))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 95668720124038) (lf 136351925076026) (lf 95668720124038) (lf 95668720124038)) (node (lf 6375989323) (lf 138001460928574) (lf 6375989323) (lf 6375989323)) (lf 8855504637150434525356)) (node (node (lf 3288604689) (lf 1035930177937129530) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 8043699245025388494892) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 1130500273828397082) (lf 1761367) (lf 1761367)) (lf 958517)) (node (node (lf 963853893275631750) (lf 1008922874964770840) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078634) (lf 8634103146174271488052) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245001371) (lf 1130531063375659082) (lf 122610245001371) (lf 122610245001371)) (lf 3482023)) (node (node (lf 10537353356) (lf 8855355975473992138780) (lf 10537353356) (lf 10537353356)) (node (lf 14430036163) (lf 1008923977966075980) (lf 14430036163) (lf 14430036163)) (node (lf 56631493189671) (lf 8560289140584953397286) (lf 56631493189671) (lf 56631493189671)) (lf 3440955))) (node (node (node (lf 1188963496839159814) (lf 3391869) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 129205167038635) (lf 15034138710) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101190349) (lf 1130534357481406472) (lf 15101190349) (lf 15101190349)) (lf 1080995317913796814)) (node (node (lf 10403111059) (lf 1035947770123173978) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 8855419034664868462636) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804116066455) (lf 138004682096672) (lf 135804116066455) (lf 135804116066455)) (lf 16712130791)) (node (node (lf 5972893717) (lf 116558702215196) (lf 5972893717) (lf 5972893717)) (node (lf 105015844126878) (lf 1035944469373550646) (lf 105015844126878) (lf 105015844126878)) (node (lf 6376087583) (lf 7453223270889304653832) (lf 6376087583) (lf 6376087583)) (lf 3293455)) (node (node (lf 14966579355) (lf 8634103132980131954716) (lf 14966579355) (lf 14966579355)) (node (lf 1777861) (lf 8855419056655101018196) (lf 1777861) (lf 1777861)) (lf 9076843046387410583718) (lf 3260747)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 117659824472116) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 8634112172065223917654) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16712081641)) (node (node (lf 918820095555379332) (lf 1026906483658555403) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11068316686594672459788) (lf 136354743648356) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5704933395) (lf 1130494775867523092) (lf 5704933395) (lf 5704933395)) (lf 17248952553)) (node (node (lf 86321931657349) (lf 102264782405656) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025196665124454420) (lf 1008908583192444980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384921) (lf 1130507971483648042) (lf 14564384921) (lf 14564384921)) (lf 208914994659388)) (node (node (lf 50031738707987) (lf 7527082315773431414812) (lf 50031738707987) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 1053968763756265526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 6272631652368769122316) (lf 15504023779) (lf 15504023779)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3391851) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 15704342582) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495245658989871172) (lf 1080990369439416422) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 9224435015574619766954)) (node (node (lf 1302663) (lf 918828887084204043) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 9150395803058917769260) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 1130500273559961622) (lf 48933972254741) (lf 48933972254741)) (lf 2023635)) (node (node (lf 1237015) (lf 9150395792063801491480) (lf 1237015) (lf 1237015)) (node (lf 171527438237720) (lf 1008923976355463220) (lf 171527438237720) (lf 171527438237720)) (node (lf 52233044189211) (lf 1130531062570352702) (lf 52233044189211) (lf 52233044189211)) (lf 17249018081)) (node (node (lf 981886983952629915) (lf 1035913683047727132) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125908377247941) (lf 1026943872825851962) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474179749) (lf 8191093041535610290198) (lf 128108474179749) (lf 128108474179749)) (lf 3178801))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 125358016593996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1130480481410842632) (lf 7449862223) (lf 7449862223)) (lf 7584211047)) (node (node (lf 11879456905) (lf 1026932871938015243) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 8633995055385167888428) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 1130525562596212762) (lf 52232641470535) (lf 52232641470535)) (lf 2007221)) (node (node (lf 18143619768341) (lf 8634058094784834912280) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227823600260169882) (lf 1053944574500094006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126021967331803290) (lf 1130534363252768862) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3227913)) (node (node (lf 2214846491) (lf 8634031075386093895708) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 1035951073288568908) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 8781650087062056714310) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309887))) (node (node (node (lf 106507) (lf 3506557) (lf 106507) (lf 106507)) (node (lf 1053937981860438178) (lf 131955757547606) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16175079631) (lf 1130485979237498892) (lf 16175079631) (lf 16175079631)) (lf 1080995317645164718)) (node (node (lf 14161240211) (lf 128657893941354) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 1080987067414872108) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1130500274499485732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2039929)) (node (node (lf 5972893705) (lf 126454307012636) (lf 5972893705) (lf 5972893705)) (node (lf 17181425840) (lf 981902372551442486) (lf 17181425840) (lf 17181425840)) (node (lf 123710025162959) (lf 666609712812425228) (lf 123710025162959) (lf 123710025162959)) (lf 3211543)) (node (node (lf 999903581552459926) (lf 9150638988642703196188) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564237449) (lf 1053965472334954580) (lf 14564237449) (lf 14564237449)) (lf 62129454243941) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 126455917625396) (lf 15235113123) (lf 15235113123)) (node (lf 129206375243971) (lf 1035951074228093018) (lf 129206375243971) (lf 129206375243971)) (lf 58830516477995)) (node (node (lf 139275) (lf 12080701492) (lf 139275) (lf 139275)) (node (lf 130303739125925) (lf 131957099724906) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916739) (lf 1103490770289606676) (lf 14295916739) (lf 14295916739)) (lf 974947)) (node (node (lf 117108257235077) (lf 119856968712216) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098977826827436180) (lf 1008918478797242420) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622493337) (lf 1130525563669954602) (lf 123709622493337) (lf 123709622493337)) (lf 2105581)) (node (node (lf 85232590957989897410068490) (lf 8412526031313100505116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13758931139) (lf 1008918479199895610) (lf 13758931139) (lf 13758931139)) (node (lf 15772475619) (lf 7453250294686092181516) (lf 15772475619) (lf 15772475619)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3539307) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 116560715481146) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758980293) (lf 1117024664016584816) (lf 13758980293) (lf 13758980293)) (lf 15906726093)) (node (node (lf 1695903) (lf 123156845395979) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 981879282806997036) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 1130522263792844822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056371)) (node (node (lf 84023517546404981246148614) (lf 1026904284635512856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576050203) (lf 8855419039062914973748) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130534361507938372) (lf 52232909840411) (lf 52232909840411)) (lf 2105569)) (node (node (lf 18143888236565) (lf 7896044218846057807900) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172895966150788) (lf 8855473085556978401338) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 8781559990880253329434) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309873))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 136353133035596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 134699301470216) (lf 1958095) (lf 1958095)) (lf 110620845065368920025317422)) (node (node (lf 1543675923) (lf 123159530078219) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 8486457131592242069548) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881991) (lf 138000118136864) (lf 122610110881991) (lf 122610110881991)) (lf 8121147479)) (node (node (lf 2214797335) (lf 1080987066072694808) (lf 2214797335) (lf 2214797335)) (node (lf 4094074925) (lf 1026932871938015286) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 7969660047360073564168) (lf 6241869901) (lf 6241869901)) (lf 3178765)) (node (node (lf 2080595991) (lf 1008926173768138780) (lf 2080595991) (lf 2080595991)) (node (lf 15637995717) (lf 8486529206778466173004) (lf 15637995717) (lf 15637995717)) (lf 135805324288199) (lf 3162439))) (node (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (node (lf 16175079629) (lf 1130494775330652172) (lf 16175079629) (lf 16175079629)) (lf 202317723713640)) (node (node (lf 29139004497941) (lf 1053967664244621323) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840787) (lf 9150611975841031946284) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882133) (lf 1130525563267301412) (lf 66526426882133) (lf 66526426882133)) (lf 13872496543863466164312)) (node (node (lf 84122707067016) (lf 6641602571436743295004) (lf 84122707067016) (lf 84122707067016)) (node (lf 5033730115) (lf 1117010363385823286) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 6493920523659648335884) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162395)) (node (node (lf 1335331) (lf 116559775957036) (lf 1335331) (lf 1335331)) (node (lf 1908873) (lf 8634103163766457532500) (lf 1908873) (lf 1908873)) (lf 1621357445551800420) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 12482723894) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314768067) (lf 8634112174264247173210) (lf 129207314768067) (lf 129207314768067)) (lf 1630361895557480490)) (node (node (lf 253963) (lf 1835143) (lf 253963) (lf 253963)) (node (lf 792728653582860428) (lf 6862999537914772619308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 1130525562193559572) (lf 14430134419) (lf 14430134419)) (lf 13651122103079349665842)) (node (node (lf 117110136348821) (lf 128653061865496) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691307031) (lf 8855355988668131672116) (lf 3691307031) (lf 3691307031)) (node (lf 16711950553) (lf 1130514568956166192) (lf 16711950553) (lf 16711950553)) (lf 7986864191)) (node (node (lf 102814874558611) (lf 9150395794262824747036) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840311491) (lf 9150503897146556252218) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 675621310113693716) (lf 15772442787) (lf 15772442787)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 125356808634426) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758931085) (lf 9150666053121420951658) (lf 13758931085) (lf 13758931085)) (lf 16175177901)) (node (node (lf 1140957193) (lf 1080958476085461003) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 1080958476085542956) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070630109332) (lf 137999044313114) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 9224480056518695862450)) (node (node (lf 118208171548823) (lf 7527109335172172431384) (lf 118208171548823) (lf 118208171548823)) (node (lf 11584825526706189451290) (lf 1053965470187470900) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287955624935450) (lf 1130534361642156102) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3227907)) (node (node (lf 85837127663780156267462668) (lf 7822338307344378200092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504384708614) (lf 8412670172889455689804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029942616135) (lf 7969759141945038684196) (lf 61029942616135) (lf 61029942616135)) (lf 3522869))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 126458065109076) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 1130514566271811592) (lf 14966972615) (lf 14966972615)) (lf 132507192058063)) (node (node (lf 10134659219) (lf 123159664713814) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 8634040091381441675308) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631447) (lf 138001997414432) (lf 122609976631447) (lf 122609976631447)) (lf 974903)) (node (node (lf 5972893719) (lf 98966515908636) (lf 5972893719) (lf 5972893719)) (node (lf 4228341815) (lf 1117004865827602486) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 8559964864919107715080) (lf 6241755165) (lf 6241755165)) (lf 3162383)) (node (node (lf 6375596055) (lf 1053965468576858140) (lf 6375596055) (lf 6375596055)) (node (lf 1630345) (lf 9150639015030982262860) (lf 1630345) (lf 1630345)) (lf 131407143297191) (lf 3293511))) (node (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124898341) (lf 15302656100) (lf 33538124898341) (lf 33538124898341)) (node (lf 1843345) (lf 1130512367516958732) (lf 1843345) (lf 1843345)) (lf 16175194349)) (node (node (lf 46732801187861) (lf 1117021359509012586) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 963869282075590708) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509781) (lf 1130507971215212582) (lf 123709622509781) (lf 123709622509781)) (lf 1153058410315284696)) (node (node (lf 118757524684936) (lf 8043555121041219354652) (lf 118757524684936) (lf 118757524684936)) (node (lf 6644392003) (lf 1080983764853276726) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926440472734) (lf 7453151215494289850380) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293467)) (node (node (lf 3422871587) (lf 125355869110316) (lf 3422871587) (lf 3422871587)) (node (lf 50033081294923) (lf 1008926177660452950) (lf 50033081294923) (lf 50033081294923)) (lf 136904835916005) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p33259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a5e38387051d2d3b7e1bc84d107853b5e3838ed69dbb17241de4edb9cbe0b2476cc02704e93b5e27185809dab1c1c3828449089a347c7138d1c9da718541bc853708213b460ad877c9d9f389c69e4ecd81aa03647538cc49d97332c7138ccc9d93017c001813285b30b640524ec788a202ea75dcebb01493b1642987709d871dc4760c8530ec53aee3b28e1d02653ad62688c0085b31d9c16c8eb18e8a1eda756c00707793a1630a8a789cfb185465a47c180e201cc662432f865e04cc3e08e7990c21db26a8c04f1d591e1e0278033018605543bec05f0643029473c874a862720ec3be42538e261c2438282530f0e053c16683130542083c13a4313829e0b3402c878704a61c4438487070e0a1adc35586a306ba0b4c189836705ca02dc0f681e903ca091c6a78cbd19a200ac2148d490a6e289c5088a7b06420ca43938a7d10e61bf43a485ed108219e201cc1fb00e610fc21c8d371a9200e41bb8016829f3a1468587091cfa34941618d5106ce094c0a782931a320acc039805103da07a46a78cbd1ce602943b187410f260c7c7404d519a1639f469287870d66339c67c87130d46030c6338e8b03d232f41f58d370b6e0fdc18f8a2b0b46354273ec7871a16094c13b87130e121c1416982a1059209d40138ea719a201c47588e7d018e339a758c70905921c1413a80231d76110c73980bb03da353a73ec2ad00a239f274ece9d0f1d3aae0eb81329d0721843c74787829e094c14c8eb88e7b0154036414f990a094c75f8ce701820b0c03787130e7a346415287871d6a02bc0f681e903ca353c65e8cd103723a0c0a68155029e3ac2741c04f1ce63a0c75580a50566091c6854eb584a63a2c75f4eb19942319c0238e2a8f0f1c4c129873d054a34646428ebf19ce030474182c300de3aec00e8023004e081c7538d0b19a2014415981b90f0e3ac40a6806d02d2319a3c3cc8504a6339c0138ea719a206e439e8d190e260a941038d0b0566014401580c11d0601bc3838705016e07b40f484291a9e32f46a48e7301b214dc75a475990c61de239ec2531d7e0b0c3848705052209d400e80271d4e33e412982770d6e1a8c1898c85006e339c0608e8300de33440e381b900fa257c3ac830b0e7a32843c38123029a07c275fc7130e121c1415182a705923af610482749d77094c1718eb98e220dc275bc8610fad3ad60c989f9814a1de43f3c8630ec1094e4fc8e991a3201cc6738e831d2202a40f681e903ca353c65e8cd11ce6055c73b80d904a603040618c8518ce00ec048842b087210fc6a48d370a6e0ddc0c9840b0efa20ec3f3425381b2013c0398eab014a094c759c1911d533aa43bb4e67807a01b43888e669d6302ec2218eac9d5f1c2438381ae9d5b0294755c75f1d531ce43c281f29d4f079472f4ea58e821d3c0334ea38ee620ec3ca4ea18266017c74fc76d1d3b21843a54e9b90ea212a74cc7090e0a08ea74bc43908493a563ba81fd047a3a363a2879693f31c1c38286b50d5627ec7468e9103da07946a78cd10ac614dc4fc8d491c4e13ca749c877105f21a44174e918e121c44747ce8906e13a36388837103d23a2e3848e8985860d9a743c797014a1d143b34e7f8e121c1c73f423b859209c2119c233003a08ea742cce71d0707343848707039e07446688e7f19793a060fe823c9cff039c0d94e7d85aa029473dc7af1cf321843af4e77836a06dc0dc8ca1190a39d6020808c9ce71c1c382844b088e39c669f8e271a9139be38480af01620d9a736c7091cd702a405583669cd301641668847840e091a3a3c747108d399e06783709ccb1b4c3938ddd9bba1bda731c01f005608c2730c6b50d460ea425e4e5f8e121c1c0d94e5d8d9a0e8c25e4e5b8d9a140c37f42138422084c35f4e598da61ca2722c6c90e5a391272bce110059395602182349ca71b7c3944e5182221b2417c83149c271b342498505022612fa3ddc70f1c261eea727c6e90a1a39363988e4b8d921bfa427c84f0d3d1fe642d87f89c931b2430186e70df9391e3fa880590ea2012722c6030df5390e364860f0df539063fa87ff90ea1ffa71fc70906920d2c17f826e9c7b216c3dd42e985d20b8405d4e3b810a071a71cc13109a538de35986a50e3538d6164826c9c670b1c1374e318e4a19dc43988751081082e1058209069938be1a4834d041238b6164826e89bb138c26e80f09c570154067806c9c530c4407181229c4f11641c384289c4b1b3c1894e2381be048a381c72f0e050b5e16b8e218f1e21843d7434d8e120d3270fc7dd1c3b20ec3b945d18ba2175c35f4e1b85f20c4a70cc0b30059385e36185ab1c2b1c3c40b8e1390b621aa708c20b041a1afa707c45b0851383623180ba9c171cc43814e098dce1c02703c0df0249381628f87029c071b243814e01820a088c01644f1858a19ba275c4f10d5e13aa6ffcc5f0a6e318a2bdc3811bfd15de2bd80b70aed37fe21b8dfd88a210826fdc49d093e1af435383131bf308bc113802c9bef1ad46fac6a70e3537ce2ab84051be314ec6f7c70f100a37b643a88649bd7101430e4de990ae205643488149bcf1c3c3d4884910d93796322871a9bc7155c20285409bc3177c1274ddf88d611fc05d4ddd90aa376e43a88729bb303bc0d64dd78d721abc2f385e1059e091a6eac497093200b2127c20f058e093a37bc6c10ded) (ReplayFast.packedGroup 6 0x13406c812f039a01747c28797101e1dd47b0813b191213441ed8cde9db709dc12b4c8f99aa07c67cd81cd016e02d402687070e0a1c24061815503e207b46478cc31a123c6c75c8ec91a163b6c67d82751ee200ac63b81c7085206e4682853712d13b6e76d82b7014a1d7c4308f9f8f0a07d2764c0b7016a33be38288a6991f0c7c0aa80c31f3607347d38cef1d92331c6608f65191e3312677c1cd1f4e0554061804d00e203647b08f550eda1dcc0dc886110761d2c3b287951f523e7c6774fa9809a3e927cfc155018607347cf8c751eca31e4647c2b31d4107c60aa80c31f3607340268fa903e23e9c6478cc91a3603647b08f550eda06d40dc886118fa1d2c0308e59006633c2647c1cd1f5207c40aa80c305723a820f8cfa91f36055406181cd016a01346618cff01b23d840f88f550ee231dc0da81b710a6323c3e68f351f5633ec15a8fad866e0d827d4c31f1f513eae13b804d1ee20a5467e8ce9055e00cc16a805f0eb73c843d941f19f36330c03881550186073405a87050e1206e40f88eb30f160cdc41d8cfb0eb609c413b802f00f93ace06c80711d650c8619080669f530c7467f4fa58066017a7d0c02f1f413b260aa80c31f36073405b80b5009a1c140fc8ea11d920aec4078cd10f2e3e927d3c15501860ab47504fa584823e8e2dd86709f4306e403e4ed59a323d9467c4cef839a02dc05a870519de07f415980a5048a3b542dd86711a493e7e0aa80c3039a02dc05a804d0e0a3a8402f82ad05660aec002803319de09047b885bb0ce234627cec04d00c13e6e0f28f4e9f3302dc05a8705088a112469e8d4f1f2f177c3384f958c2a35127c9c04d006a018278dc7070e0a3c6a7c8c2bd1a313e3e7ab87110e2619cc34a85df1a22347469382b5018a0b6a7c6c0b7009a1c1c3828cf51c4e10a4679837309a20eea7c5c31d1a1d3e2618e8d309f0f16ec1244f85816a1c143848e81047a3b8c66b4ea1809a3b244078797047a00440028ea09d9301343a987751d913e0e2278e729d833b041214f8199c2389c66f4f7f8d220baa7becf7118dd3dee3838705088e112c65a8e2719653de668d8325195d3dde38482c31e8d3af6762877a99df1c143848cef1d7a34327b2c2091ec93dd63ed83ba9edf07640388f6e9ee7082415147e18fa21f827b8c7050e120a4c1384f6f86c206443e78f6d901e1dfa77ccef901493dae10482309ed31d840524f67873637e27b2c7050e120a441394c8b9e4607c2644cc8b19113d8e19b81909ec303640994f5f866e095a7aec059108d3d6e03982569eb30afc13a4f578e0a1c243d147c590d21f127aac04d018607440f881331d8a1e227a9c70705ed3c0e4298e678fb60ef272cc0cb05323c0a3d1c20f058e09d23a1c7a3002e203c3a14ce38582091a65bc70f10ae21a44334c8b9916329c0b58c52991705740ac8c58991332dc671815518c129b61bc83ba914f1a1c33648a58c9217aa423c2c1108d216643b880790d2201a37fc85b10b11a8e3b380a482c71c440b1832f86ba0db20b1c7050e12290c35187070d6e3d3c0b18cbf1cfe3cdc0f28ea7035e329c645801b03960cbc37f831510ee2864434835105e21f1419e432f8e0a229c48f8f3102a231620b1cf4f0e0a058c48f832f1d210bde22a858082c70bdc7a78705114e05340b18169114a39fc6448e6718a922966518f37190d1fde43487f6865f1c1c3828a790e2207940f68a6d199d0bde0e887050e12290c35186b702ae247c37f887710d21f1417b835506a225c450c811106290bde3828709148622947a0833d05ee0bc419746ff8e0e1c1453c87110dfe2a6472c856114db158c5418a6d1ea3142c2c246ff8e0a1a8c35587110dfe148c5414f4f8e220db27a6c4291a513d2e12e879f0f3a214c43187930f623b842dd82db0ce6199a7a4cd29089234c27a3c1e506cd3d1601a80629e871c441b54e7f83c639fa7a0c2f506be0cf2439c87510e6396279fccc50c2a33326ffcdff18a9159e0c68567199d3cf616983709e77115c05d4f3988c615f278dc44b088e3c6a79bc0e11d4d3cd60548e748fcf02943f3879c9e6721843cd4f31819201b2797c58309dd1d0638387051a26389c688473980a20ac405287630e821e4c3af87390f5e3b8432782da9e5b1c1c38284251e2a10ac017807e9e5707f42e482449e53214c3c94f27995a324462e8f2582a204ca791c7891e43214c3a74edb8e121c140388073198633ec0f28eda9e3f05540f84f1d8e0e1c14224844d1e3734147138d029e33013c0528ec302751f0e43a87c29e2f02dc1b34f158e0e1c147138425087231fa789c7051726193c5c74f119a0a172469c4f0f8e0e1c146618ccd0b92389c6654ded8d3e1c3c6f6884a9e1b3c243944f0b8d823964784c70f1bda21ca3a4c8130e9221cc3944f079bb6204a782c5a71d371a7c74d88129e07010c0464f0180e601440fe8ee104b21e4477fc8630f393b0676087929dfb01447704ed788be3b5a77dc1cf0372029403f8ef98ebe21843ab4ef7808a024277ac03b01193bce38487050c9a2ed274bc4511d2d3ab6224844d1a711d163c787970e721d143a587df1d593bc63a08eef8ec60292776c0a50ebe1d8c39c87410e961f6c756cead00c53bae05283bd0ec63ba642987da9dcf0a541384ee58f2e203c3ef4ee383ee09d2770c1fd047d)) (q (ReplayFast.packedGroup 6 0x3f1c68c4fe39f823b240dd80b7016a02bc38387051faa3f0e7e184289fc310ac2124fdf99ae06dc6484fcd995a31bc6548f351db707ec76d4fcb809a055409a4fc59f3606ec7ab87c11f8207340268ec91f2202943af88610f0a3f1468c8cd71f963f343af88610e963ae40dd8f57009a06d472c8ced1fb700cc0314fc59d923f147ea8f9b03763d5c3e08fc1039a01347c880a50ec2218c3ce8779066e3f7c12b82771fb6004c1bc819119c206d40db81b919363cd46404fdf837602d405781f7048d3f6e7cd81bb1eae1f047e081cd009a3b247c880a50ec6214c3ed80b5015e3f6a7eec04d014a1d8c42987db06ea3f6e1de8fd98b7609327ebc205040637b27eac1bb1eae3e6c7e9c1631e7e33427e8c61508213f3e3918d489f9b3f247e34333866637b27e4c1bb1eae07347e44fcb83763d5c66b8f9b198a073463c81b90e46345c7e4c1eb1e3e32b27e3c7231a2d3e4615a8f909f8b3f047648f9b03763d5c3e081cd016e02d4057804d0e0e1c142148fc71a320af47e24fc79f823e6c0dd8f570f82073405a80af009a0ad47e2c0a51f871d8c42987db06e600ac0268f8707793f0676483b903763d5c7cd81cd089a112c7568cd11a32094c6a78e971a6207ac642833719ce32f40dc8eb382aa3aca764cec91d713efe2148d129f7b056c09a4fbb9f5633927dcc35b1bd93e5e3828f9688130ad419b8013002a065c204825c9ddb01347764fb79c4e35127a6c1bb1eae343c7cd87c1016e01343838705006607ec00b825906e618547a64f5582aa3d52756cead1a7e11146a44fb59a5a07ac6584faf8ebe02927d6c74f10a61ecc16d4fa19d2e34a20f8c04d00cd06ee38881f103d20dbc05b8705016a229c0dd4f7d8f8233140fe8e869d971c1c382844708963b2a7bdc0c50d0e336273dc0a51cf60b6a739c7070e0a111c2258d291977389c69341bb83e207a40dd875d8eba0aec15e8cfe8ebb342c15c8d30837732ec0f881e90eba3e6c0e680b5009a1c1438481bb1a1633446738d311a9e39cc03880a50ebe21843a58f7b1a3209d41048cf902d23ea27bdcf9b19a201c40e6804d1ce602943b088630f3a1de405b80a90e0e1c1419b81fd04ae09dc73b8191032a000c29b8d49084a10ac77d8c8f9d2e32120ddccbb03e207a43ae8f9b0e0e1c140dd8d091a5a333c6478d17066e3dec224844d1d9f3b3c6a24f7b991e345c0fe8f9b199e01c40e680b7009a1c1c38280a50ec21d8c43188530f3a1f6c12e86151a8a389c2148d3d06e63b72647cf9b199e01c40e680b7016a013438387050e1209d40158209085233dc6a2803308923cb20ddc1f103d21c441b7844f19763e6c0e680b7009a1c1c38281bb02c63dec3e08cc51e7e029430a8e2708521d8c7878c8f19953dee7cd81cd016a01347b88c7100de00bc796c0a50ebe21843a58062837707c40f481bb0e46336a0ddc44f197607340268071014a06ec3af88610eae07c40f4872300e202d438287091a1e09c47b882771f4231f20ddc44f197607340268071014a1d8c42987db0ec2218c3f287790ebe21843ab81f103d202dc38387050376389c212842908560dcc1c08e971ef63eb47be8c7f03723cb27d6c0711a0231dc01a81b900fd3df60268edc9ef7013466a8edd19bd06ee038844f039a1c1c382870918861c8c6238d290a6e18545d48411066a0ce438e81ba98871c1c38287091886336a78dc615175132ee0f881e90eba3e6c05a87070e0a1c2406180c5017e32fc66d8ce519ce33646398f711d2e335c621cce1066e185429b8ba883e31d740f88f9b039a02d402687050e12328c6558cb900e23c6c7bd8c43195a09d40158fad197a0aec65d8e87018a02fc7be8cae997702dc05786ab0d6a16ec2e485c1196632ec1e883e109d93eb60f88f9b19461d7465c80b70e0a02d46558f7b1e3601c40e6804d0ce219b42dd8faf1d0e0ab47d64e879d0e08fa621c1f10eba32e47bd8cab1e363e6c6518071039a02dc05a804d0e0a0acc6218cbd0ce219b42dd823f0f2e203c3b380a51f5f03147d6c687195d310e0f88cab05661d7465c8f7b1f36328c0388c43039a013438387050e123eb465a85370c2a2ea438e83350672329c06180a50ec2218c3bc87e5082206ee009837d06fe37b40dd81929f5b3c6c05b804d0e0e1c14713842919660dcc2e483bd0fbe3c0e4078797047d323e1b98f028ebb07c40f58cab1e363e6c651807103da32c415c8ca70186073405b80b5009a1c1c382875d047e16ec7d68671195e32f42e48cb31c4e32d422480a50ebe1d8443088630eae1e746478cad066e185412e4fad8e223e16169836e9e3702d4382870903ee07f413a8cac8ebb07b4388836f03d607c465380c31f36328c0388cab03da32c415c81cd009a1e5c4078767014a1e4c429879f0eba02dc05a8705191e32b40fe833704ba194c4538cbc991f3e6c0f58ca300e2329c06180b50e0a1c241388f7104ee3e8463741f1839a02d402681f1191e3c6c15c83251f5e3ed405f8fb11f0a31cc3c98f7110a6335c3e68fac9f6b0c9415c81cd1f67056c7504f818e0e1c14224844d1f013ec61ae8f429f5f3e6c65f4f1b9e3607c466d4e219c420b6a78dc0b503e23eac6728c8f016e1c1478d82ad05660aec66c8cd719ce3a64172866c9e373e6c65f831f1e353eae0f68cda909b21a4426869e9e37) (ReplayFast.packedGroup 6 0x34c47138fd11a5132560e680a90e0e1c140da8f351cee3d8c6938cdb1c4e06dc0dc8d29192a31f430a8041081e10ac0474f638e0e1c14384833719322ea47138f4d8e463e5273bcce71a6239dc19b8277032e004412b4f359f8e343a76dc7231a311da63b480a49cfb156419b86150a6e14e412d825d18961c7c1ad8fd68e7f32e429b8cb483df34fc3918d3c8073061c0dd81cd016e02d4383870503de07b40f580391d4a39f476d874f1c4e3e5c7a483371e3e3acc39f4f1f997a112465a474f83d607b40c38f9b03763d5c3e081cd19be32cc3a781551d513b6e7ab8d111f2e39c2752cea5056a0adc6938f971a613a967ab8d0f1a223e5c7c84e7d807207bc0f581ed030e3e6c0dd8f570f82073405b80b5009a1c1c38280a50ec2218c3bc879d0e9e389c7cb8c6f1d4a064400880d904ba39f465e4ea583de00e4637875f10c21e140f68561039a0cdc7da4c6f8ebe21843c281bb1eae3f2466b474f9966344469380d91ec500e60f781eb031631bc0518cf700721cfe7c08ce6807306ec7ab81871ce2028c0c581b51d723e6c3e080b7015201340db81b90072112478a8cb5193632040aa8e591e6a33d413b803303f6095c3cf88530e9e018201cc1b9014606240c587050e1233c473b8c85080e0ffc13b82991736096c67c80390f3e214c39f4e718e82112468c4cf7830e3ae47cd81bb1eae1f0405b80b5009a3e5c66f8cb31a22055464c8ea50f3d31be0f781eb03da06ec7ab8cf718de321e7c88fe698df07bc0f681eb19ee062c0da81871d723e6c0dd8f570f820734054804d0e0e1c14052875f0ec2218443187850ef21e743f28d511932389c6378ce71f5633842048615081a096c215807b04ee024c6394c6f831606d40f58eb91f3606ec7ab87c1039a06dc0dc8c6f02aa07d2637cc8718de39647e64c99836a337c0db81b9193231fc72c8f351db633ca6a8cf9b03763d5c3e081cd009a02943b188530ee2335c65681551f163d8267bc1b5030e3ae47cd81bb1eae1f040e680b7016a3e5c66f8cb31a22349c0dc82b5193f31fc72c878719e507be0c38eb91f3606ec7ab87c1039a01340c78ed319ee07bc7648253056e02943af88610f0a327c6a88cb91e3e33926a8cc9f03763d5c0c3818f1f3633dc0f78ec904a60adc75c8ed30f82073438387050a6e39c47138ce11aa232d2738c1871f3606ec7ab87c1039a337c6598d5182aa354264fcf9b03763d5c3e08eb9030e3b4c0e6804d031e33dc0f78ec904a60adc052876110c61e743838705036a062c7388c9f1a7939c60c581b51f3606ec7ab87c11d72061c76981cd009a063c67b81ef1d92094c15b80a50ec6214c3b887db0ec2218c3ce87070e0a14dc7388e2719c232d40db81b91936320472c8f3504ee3e32738c189039a337c65985631f9533de0dd8eb9030e3b4c7ab818f1f361f040e6804d0e0e1c140f48bab066e0ad40528e710ec2218c3bc879d1d920644008825d19ee34f46a78e271f2933de0c38cf69da702dc05a87070e0a33bc7c18d3d1f323eda738c1b503763d5c0c3818f03d22eac15a83371f361f040e6804d0e0e1c14052876110c61e747648e711a7a353c64fcce51c4e06dc0dc8d45193e320c30a8f3504ee096a738cbab19ef14dc3918cf18e0e1c147384bab8e0e1c146938d2d1c4e14dc694418f8e8214dc68b41879f3606ec7ab87c1039a01347648fc1030e33446628fe3056e02920c3cfc51d9206ec7ab87070e0a1c240c3818f17522eac0f68d0f1a623ef430a8d2897571c1c0c387050e12063c5d48ed31d920ee47cd86b30d5607bc12986510c9a2e9c5d58c018c0a17820c7c1871da63f140e6818f180207b47d58eb3196130067698fc11d923e6c0dd8f570f82073402681ef04a6300405282b71fca03646564c01831e3d3406c8fc2831f3b4c7e08ec9031233c40f68fe519ed061e0c38ed31f8a3f047648f9b03763d5c3e081cd009a063c7f580a51fd20ee438386ab0e0a1ad427981ef1802094a7f5ced31f3606ec7ab87c1039a01343af876110c2218c3a587790326000c06c8ca702d201820c7c1871da63f147e08ec91f3606ec7ab87c1039a01340c78f4d014a3f947f4c1ed1fcf343c15b8d309fcb06ec7ab8f9b039a02dc02687070e0a07bc12982b719ae32b468b84d10a6e3f2c6898773085220ec1b987dd07753d367e281cd0ebe21843c28f4d0ac207b47dacfab1e3e3ed27a6c76310a61dc43af88610f0a3b4c7e281cd1e9a3c7c7e1ced31f8206ec05b80b5015e1c1c3828cb90a6e3f0c65a4ed39f8a3f047648f9b03763d5c3e081cd009a04bc0f48fb51a1e34c415b80a50ec2218c3f28fbd1da634a27decf9b03763d5c3e08fc1039a01347e28ec91a62343c15b80a5016e02d405787070e0a3f0a0c3c18b030e33c40f68ec919e2094c0f483b903763d5c38386ab0e0a1ad42798cf718030adc6568d1709a219546004cf799e207a475c81bb036a3f147e08f9b1eae1f040e6804d014a1d7c3b1886110a61d2c3b88f4d03723e947e584d1190639643c38cf69f4b013463781691cb23e946544f4d839a01347dd8ca709a23ef2678c1b51f8a3f047648eb91f3606ec7ab87c1039a01346878d3119b60adc0db81b9014a325463e87611cb23cd44318cf104ee1cec3ce8f4c9f1b3e6c0dd8f570f82095c12d81fb19f233dc30a8f8c9f8f))) (q (q (ReplayFast.packedGroup 6 0x9f40fe825700c63c843cf479b88ba1c1c3828429004a325433647678646063c038804d0e0a351422b876705520b1416782d10596348c6848d2d1a2e03140fe81d90f3634f43db84071e951ede02680a50ebe21841e9874b1e8a34d23cdc4570e0a111474385bb0b8a199c3418d4c8ecf115c1918d45031e01c401c87050cda1a1c6918c6f1a2e14d415580c50e0a19c42dd804d0ece34f47cb8d0903fa3b847438793080e214c3cf825c8ecf03142228eec8acb01341de4535839e3392191c0710e0e1c140ed85370ece02e415482c5059e0b441918bab1a52346c67f8429018a1edc1b9878f1a5e16ec341866686471d9c16582cf058a0aa405c852f0a6a14dc0ed818f00e21c1c38283231c4e109474b842906e616f43a08473009a1c1433385bb0f1e1594681478f809a112c77885c28e83031405f8c7a8b87013473345bd8a6e076c038804d087e1d0405f802f08963cb2191c2cb059e0b1415480b9009a31246898d1f1a0a03140fe85650d06351c3db8d3907a634cc01a80630e9621843c7879b1dc208f412b85c30b7a0c8c13d8dec8f6f031422585c51dd915960fe87050cce16ec2b28e868ecf14dc0ed80710072013438284570cda19c433986870b7631bc6698d131a3e031415582db0f661edc429880f0f261d9c77080a51a0a112c7cb8d3899a71c1c3828429004a325264fc4570e0a327a637c7050e1209d40118c6e993f19b43438fb0992b1c1c3828847084931be38987050e1209c413a80bb041231ba640c04d03ee00540fe83bd1f0e34120dbc1b5015a06dc0dc8c9b1cea32020c7c18f193e02c41688c951a59327e01c8709193e0d9c6964c9f8e0a1c2419b8c951a2e008c13a418f83160634038804d031e327c15482c505a20b2c3a78d0f1ce6346c05f802f04fa3be403e4c9f88ae00e438387050cda327c212842908f6331e01280ba993f063c29b80390e1232661b38d28831f14dc38387050e120cdc0c78023004a02c405982751f7d325601c87130e0a1c2419b8d17059609c413a820908ae3252423c47b0175063e29b80390e261c143848337108e063c165827104ea08246218d3908a6325633680bb0d0e31be06682a698871c2438282cb04ea00ac383845d0851253e2dd8e86908f0cdc22583b90a6e01c402687070e0a115c3f18d1319ae10fc21280c3005e10ac77d82a9055e06ec33647e388ae1acc35587051eae0b2c33686710d06179a0c3c2cb04e900e638280b5016e3e6c01c80c5017e061c6638c711d2e229c7ea47c18e0a19b47cb86871a391e1e6a784d119791dee74b8c828e9f34b463e85371f4110fe68b8c790a6e3a5c68941bb8d0e34320c3c039017e030c0dd8f5700ba1c1c3828cd718e63a5c670818719ce18543bd8cdf087e0d740f48fbb194e14dc0ad894f07b605fa21fc039018602fc6398e9719c206ec7ab8cd7030e339c30a87070e0a1c2466d874f066e0ddc5d48cdd080210fc5cd477b8072030c05f8c731d2e33840dd8f5719ae061c67386150e0e1aac38286b507720de43a7835d03d207b47dd8ca709e614dc75a474f8072030c05f8c731d2e33840dd8f5719ae061c6738615018a336404d8f9b0f8202bc66d8c43066e33940f58ca701b21d3c4238cd28e9f013401981fb0e8609720c3c039018602dc05a87051ef619b201cc1bb1f3602dc05a87070e0a061c01c8ccb1c4e3e5c7ea40398072061c7cd81bb1eae1f040e680b7016a013438387050e121e1c0f681eb1d4a1f8c3bd874f1c4e31bc64a877910c61d840528f1f1e920cdc5d48eb30ca6339a64ac193032a036419b8cb098df02d405b81bb030e07b47528f9b1eae1f040e6804d1ce231bc052477b8fc61e1c0f581ed0072061c7cd81bb1eae1f040e680b7009a1c1c3828709192a326464f8e271e3e3d2406c83371752065c329877b19ce214c0aa87711f123d8264fccdf1d5a06e478a4c99992a1f8c05a80b70376061c3c381ed1d4a07ac01c8eb91f363d5c3e081cd015201343838705014a1d7c3b0886110c61d2c3bc879d0fca39dc64c8e27193e03640cb833719b634a40aa8f631fa1327e6588cb508123f4264ccd27066e326264ac7e3016a02dc0dd81870f0e07b475281eb1eae39c46a847e3816a02dc0dd81870f0e07b475281eb1eae3e5c688874f1a4e0cdc67b47878072061c7cd81bb1eae1f040e680b7016a3b243c38ea503d2094c15b8cd7195a3b340aa87e31d52064a3f1c1bb1eae1e1c76480b5016e061c7528253056e335c0f48cad02aa3ae43a08ed300723e6c3e080a9009a06d47ef81b918f239640208ced011e00cc215805f0e9621843f18655081d1e1e76481bb1d72061c76980391f363d5c3e081cd009a1c1c38280a50ec2218c3bc87e5192a07a412987870326004c06c8cb3195a389c7e88cb48f0f1c143838c9f1c4e3ae479a8f9b03763d5c3e081cd009a02943b088630fca1d7c430874b00721e1c6538ce102b63e047e847878e0a1c1c71381b51f3606ec7ab87c1039a0134052876110c61f943af88610e9600e475c81b91f4a05547c08fd1190239643c38cf49f0301347b1c00700c1327e0da81871d723e6c0dd8f570f82073466f8cb30372327a79ac1b51f3606ec7ab87c1039a335c65681b918f239643c38cec992b1d8443187e50f3a1de43e081cd0e0e1c1464a81950326004c79a83371a4e) (ReplayFast.packedGroup 6 0x2940c780390e0a1c2415f8f650ace09c413a8277004607dc0c488a7010234e2453c45f0f37034c05d40818ec2218c39d875f10c21d5c038804d19e631fc0198080831301c402680a50ec2218c39d875f10c21d5c3cd80330ef6341463b837903111dee026877a8f371d84431873b0ebe21843ab8071009a33d463a8379005e06260c4807c8f1f0af403881d9009a02943b188530fb600e43838d1319f61e6c6888ed708be1e3c656479b8072013438383790b920f0c26382f68b87063c0dd80390e0a1c2468c8d491eae342c2e18ead080e3b5c65e80d9064a339c5a7818b1ea9170e68c8f571a160d743ae81d900e200e40268707014a1d7c3b1886110a61d2c3ed85c31a7e3b5c22f8cbd0f1f160406c8325098e3c622e1c3790072013438387050e120eec03184c7005e00cc2c08c8519f202e477345358ec6214c3c9875f10c21d2c68c8f571a160d743ae8039009a1c143848ed5057e07e47d48275047a05340118027064a050c65e41bb83b201c4026870508c61e3c7ab82cf1f2e19b468885350b861f6c4298763014a0abc0dd478f8e0e00e4231858103b210e4453878f0a6a3b5c26b879b19f63454656815d0fc70c9475045358a6a1f8c68845358772111429a48a7855e0ae467e478f807210e423181d900e2013438280a50ec6214c3ed87930b86229c688878f05963e8a453c70708c6160426381d900e23b5c3cd8cfb064632b23cdc2cb18dd1e3e02687050e12340c68882cb04ea07dc11f45c38e0e00e42318581098e013453683b90a6b1f8c689443988c60cce38282c5114d0c8e06c81ff864a3c620c7c7070e0a063c19181ff1c4e34f4199843900c234b429a8d4f00721c242e182b7089a01c402681fd0ef717247434061887201c40ec833700c110e605f877a80c3353c15b87050e0e389c69e844d009a02943af88610eae01846918e9708a210e464140618e0a1c1c7138d4f1a7a113415b804d014a1d7c430874b0ec6214c3ed87930f1e353c15b8d3d089a00e402686b30d561c2468485eb03fa172412288c7077a0f041928007098e32e4030843f829a0522199c18f0646353c382870703fe389c69e844d00e2345c7ab8d090576172421f83331a5a07643cd443f8646345c0ff80c5087e0afc691479b8e0a1c1c7138eed1a7907fe19181ff0186339239cc5c91769159e15f8f7083ff063c1918d4f1a8a112401c870903fe34b41998d170c2a159c2e1cc7b1a11159e0c783231a9e0ccc68b807103061c1438484011a461ce42b38a42880300e4745433380721c24100c2c906cd07fe0c783231a9e1124038804d03b20af4052876110c61de43ce81ff1eae345c30a83371cfa0974008819083ff063c1918d4f089201c40ec804d057a02943b088630f3a34240ff8d170c2a0cdc0fe825c83ff0c8c684818f1a9e112403881d9009a0af405285310a72312c2008d230b8619d46a681ff07ba34f20ffc44900e2076415e80a50ec6214c3c987db0d661aac1dc83790b9217ac74383c304863bcc0ff82010dca0cca2e1c2bd1cf510063b088630e761d7c4308757064601c402687050e120afc7b8827104ea320c13b81f7005e0206040807d080206260c4801686470c8c75c443984fa170a191c32308721e3e01c874f858216f23a0c4750175170e7f0808088730c8c0c785c30f3610e405f874f05861d0221cc18f064610e42e1879b0ece1c1c38280b908520e041b982a91c4e3e0c0ed8071009a02943af876310c2214c3a587db17560b0c669878f0b923d146804bab831e1d9c0268bab1dba33fa3cdc7070e0a02e421483730552389c7c181db00e201343cd80a5017e1c8c647479b8e461d8c42987db1f06013469f85630775170e19180390b8616f43a045c38872063c3cd8767056e1c1438383231c4e3e0c0ed8071009a02943b18853192a334c01c87070e0a11446638425085200941b980bb0b8611e4328864f1865334e3b38d030e72347264acc95064516f638387050b791e6e0c783230872076c03883370e461e6a663c45119a51e6e3cd80bf191d1e6e68581fd056a1c143838f83009a02943af876110c2218c3a5879d04ae3254692879b04fa0e04642843b084d32563828707007216f622880d3198e10a221cc0390e1210e42de8f571a1e31ee16683668b7b063c21c87671f06076c03885bd18f60aa416482bf175633fc68d85c9018a3bb263dc5bd06461c1c382870904ea00ac621c45108511ede382864d0c9e3bcc0c589ea8ecf094c69845bd831e346467d82bb0b7910e6191843901720aa43b382bf0f6e1d0674b87408f6f063c3828707064610a41c08f8303b601c402680a50ebe21843a587230f3701347a28d368ecf063c76d44398646063c21f84391eae3b6a21fc0390e0a1c2405e80bf087e09d40118ec68873063c1ae875d06463e0c0ed8071009a02943af88610eae1c8c21c4081805e020221cc0710e0e1c143848d1904e209d413b802b0412109c67c842b087200cc0408c84864714dc0c78f8303b601c46a4879b0646344c6218d29059a0b0c3db8766988714dc0c78fce86471e6c0c7853706451ede0618ce08f37063c29b80390e123f3c64c47679a0a1ce468f43239a920b243918d28831f01c401c804d0e0e1c140c783230ece117462184291a2e0e0469a80351d2e320c05f879b05520b141678d231a12)) (q (ReplayFast.packedGroup 6 0x6540cb82570816185c390855f01ba036c7dc45658fb214e643187e487ff0afc05d42e7863609120c7c2bf031d081602680a50ebe21843a58063000a3a1a0c7c7050e1209c417380ba830b34243918d0a81030114047407f809a01fa033c3b907760f041b983790b863c446a4402f8072063c033802f017a030c0628cdb19b20b0c22a8538805f3ae410280390e120b041b382d3010200bc10282c10f8200e43a780671e920612102c2051d710c8e06c8fca840b10041918649005e019c38387051a4e08147138f4886470204033876706663ae20c2cea503090c8628384ee840b1d740c2418d814a3b0c09a4185805e063c3838039010216040338071009a349c76b84d7196234ac0eb815d064101fe0038062805f3ae41dc8707031e00e4040858100ce01c40268709005e1d3c16083230ece3ab403f82b7031202940c28c9883131c240e7836719b506161bc84c7009a1d8c4298f7480ff3d5c38483fe805f0ee40408067031e01c401c804d03121d9c226856502721f6c4298763014a073c0178ce119b60b0c2de402f80ce0ee404081890ece113403880390aca01340c781390fb6214c3b180a5030a06340e787d710c21d5c0c187050e120ff4102820300ee00bc03f8405038e26ea09cc44d07721c1c01c8581098e013409c837306f2170c78883c08b871c1c38284288acb0aa43ae80d30a7339bc05d4139889a04e2206ca930ca22a5a203c4070c9e2ee2203c7091de62eda1ffc3671a1d06463828709173619445cc4067831e00e4382870900ce02f406180c5017e3364101833707fe115415e8f1519c2337c66a805b1dae06446538ce7064a18545a743ff80ce030c05f8c73018a33641018337017a00e404082bd1d2e081215ec059058202ea102c3b90d661aac3828709031217ac6708ce719aa185439c420399ae159c63941898d661aac3828684810311540c7406780ce1c1c38282bd031d019e0ec818f007201343838189088616042638067010234e476b84d7196a350c06c815d026a1db4430878503ea3382040c18f0102062403387070072110c2be8581066e076402e87050e1211241ff8407173608141018ead06f63b5c26b825b8eda21846738c891f3d080e1678202840b1c1438488c90072110c7d88191040a342c1928b4e84071c1423b866c83231acc3558705058a19b433888a70b85019e3838039088615f40ec804d088a160c6708d4302d6019c79181f48313020415a81d9031e01c401c804d0e0e02943b0876310c6214c3bc879d0fca1dc40c48191040634e476b845f196a160406c84c709ae04d40ae8d428323062404082b500e2076402680a50ec6214c3b8875f10c21ebc1ae818f03220dec12d8705059e19b433883230baa3e3a1bdc707007206442c084c7009a34fc10284d701b204d40ae8d4a86470b04677425b8e0e063c01c81910afa16042638081056a01c40ec804d014a1d8c42987710e0a10fc0fe81b7040a096c23e866684b701344a742059a7e3b5c65e41b783b201c4191419188be118c69f418981020ad403881d9009a02943b188530fb61d8443187e50f3a1de419b818f0ac200e43838189040631240db8581098e0eec3ce877900e2004c00a837b0322095c2ac835b1be106de04082b500e2076402680a50ec2218c3bc879d0fca0624101878f00b21d8c42987db066e02e4640825704ee02e402c807103b20134052876310a61f6c3b088630ef206dc7ec8564836f01c40098191036e3382101c337056a076403885390a62102430a840d04ba096c215801103f6081410182770e3e06440da835b00f637b46208c45008602520c4c78f031235241678c9e8f1f020415a807103b20134052876310a61e4c0c48d0506363a02342c2c50cda19c42e1c6850bcd062604082b500e2076402680a50ec6214c3ed876110c61e743bc818f08120622040c18f01021c1c38282bd88b600e42be81bb88e21092040c1d9031e00e40dd85c30102113475684491ce2016c76b8f571e3e3c741928ce11f4e347c15f88a68103170c15e81d9031e01c401c804d0e0e02943b188530fb61dc40408f571a261e3c6888ed708be32b42c080d9098e135c09a815d1a291e3e1bc818988aa04e601c804d0e0e29b2040c5c3057a07640c7878f010206240c781d9057a01c402680a50ec6214c3b88139087f00e402687071a063b5c22f8cab0b02036426384d7026a05746834139857a0134052876310a61dc43af88610f5e0d7401c87070e0a1c2421f80b10172160426388c71dae135c09c8bab04e609dc16a4bab8ec6214c3c9875f10c21d2c02681f7041208f41928fdb195104e60268f791a4232bc0ae8138918f1d8c42987930ebe21843d7874b057a00e402687050e123474463827704e6009c0fb8209047a33cc1928fa9196605340a148c7857a0b5221fc0390e0a1c241388277087e117c637443f8ebe21843d782bd05aa34720c4c2bd00e2076402680a50ec6214c3c987db0ebe21843a580390e0a1c241dc81891a0a3c4411f824303ee0054002832504ea0f0c02f8cb50162131c21f418980e20134052876310a61f6c01c870706f2062446380b914db160426383ba918f1d7c430874b009a1c14384827504123f6c674418986f20134052876310a61f6c01c87070e0a1c242e483c3098e160405c827503ee3a1a040c071009a) (q (ReplayFast.packedGroup 6 0x1842c084c7032a0b7c30a8d051a7232d464d81fd09ae0c9401881511a8604dc3b6877310c220ec3b587950202091425785c11a660f5c6a342df9cfe344c65681dd064506560268cbd1a32342c0ee83251d2a1022030c2bf005e018416f83230e460652191c7070e1200e40d980e101aa39fc0178163009a01d4224861519f632446568151064a04cc3b9883b0eca02940618cd685bf00bc03087070e1200e40d980e101aa39fc0268d191a9e10240398f830ee620ec3b282df014907be0178039199633440f7805b057e229c191432184061d7405f802f0072013438387050e120ccc2c084c706420ff4214802b00520dcc72f8cd119863c3c22683c30fbe203c3cb8f59005e01347708cc4864302fc383803906661604263857d0772080c3ae86ab0d6a0dec73f832086f70ee4756802f009a33446618ccd03de17241bc8f65078633043ef81f91e050cce10180bf005e00e4383870506f610a40148e5f06650dee10183b90eba02fc017816300723ab41bd825b057e3f1c0398f4d0e0e1c2401c81b301aa39fc0178061197a1e1c68583251e320b7e0618ce684b71c1c384825a83df00bc7e940bf817e02e405982031eae0b7c06d40dd80e63c6206dc02f02c600e466885bd1e7d02fe01784550172058c01c87070e0a1c2405f80dd03de06cc013827501b618542de84531a7107be2298cca817f02e401c85bd005e0184101875d0172058c01c87070e0a1c2405f8e7f0366009c06a80e104ea07bc0618fc719ce185467040bf888602e401781630e0a1c246688cc3199a3cfc03a856704ea31c40fb80bf0ef507be221802f02c601340f78073014a1d8c4298771081218546828cb506fa326a204c04d197a32841be8d0a83df110c05c804d00ba07bc67d8cad00ea0c940528ec31e4d0b7e383870900720b7a1bfc61519590df61928f2486f700bc199ccd106471c8c667425b9d5e06cc01080e104b602ea16fc1b3004e338a12dc0cb0395095e75b874a8407115c1994067805e00e438387050e1233240338d0e83df00bc01c87070e0a1c246668d1300cf3b640d9406183ba078465c8e7f199d00be75c8401040600bc03080bf03de1c1c382806718fa1d9c74b8e851a51019e3848707005e019c101c061018a030c66c8061017e030c10141ef88ae0ccc7a141958e0e1c14767406180c23ae20c4c7070e0a308c3288c2080cf0cdc51d40618072019c02c82c100c2110c3cd406180ce0b0401c818900ce0b0401c870906ce018403382c11eae016401780390f36115422b80dd032a1c8c12d419588a6349a06ec45708a634fa06dc4531a21018603382c100721c241b380670582018402c80390f3501860338f5700e2013406d8457190e029403084551a5901863b088630fca115c0338f5708aa018206dc06705823d5c01780710072013422b8c87014a1d8443187e501b6343c3b385bd03e634a206dc071009a02943b088630fca1e743bc80670582016401787070e0a1c240f7833717523f740cb81950e461c8469b80130022037406d8c4d0af6095c7e7835b0c2e063c205425b8e0e1c143848d3d1a2e353c71383371e363512030c02f00e2353c68b80611a8a07ce1bc8fd0831307640c441ef8e4614d2033c0390e123a2403341bb837225a20c2cec1014904e61598e8080cf00bc01c87070e0a019c069813908860ccc7a48185197504e603380d3005e01c401c804d0e0e04e46968cdb08aa073c19985810eba061426380a51a4e1d8c76b885319621dc4191413980ce034c623802f00e200e402687070e0a1c240ed813906661d743b380a50ec2218c3bc87e5030a349c02d8e271a5202ec15f8d0f0c2a3f445d4840f00260df41bf8339066a1c740c9818f8abe37b20c2c76719fe1c1c35986ab0e0a1c241dc85c90bd6239c60f8ba70176193415f8c211a1e0b7c12a8ae48273019c67f8071009a114422984571a52349c3ae876706f217247754067805e00e4383870503b2019c22181390b0210e40c781851c4e3b5c26b8f1f03763c74192865316f906ee02e825b06f506163838443007215f43828184831f1c1c22180390afa1c141dc818583763ab209cc7070e0a04e47c18d4f089a11247db81ee8273110c199406783b201c4026818508aa10e43ae80a50ec6214c3ed877100ce04e421f818508aa0764038804d007210e43ae80a50ec6214c3ed877100ce04e43af88610f0a1d2c383857d0b02131c02e81b70b06063c76b8ca7191207d20c7ccdf1a7605ac0f98fa9036a06e46798e5918fd019e38380390b02131c026806706f506163428333030a0764038804d0d0a0ccc3ae80a5005e1c1c3828709031e0ee471384090e720cdc7a68ba88e73016c01c87231a2e1c7e06983fe88130764038804d014a1d8443187e50f3a1de4017853519e2034c19b81fd0812102c0ca8257085601ec0da8277012632120c7c75d005e00e438386b30d561c1438485eb03de1c7c2e488e7183e2e9c19b87230c9a345c0c78c208e3f1d84431879d0ef2076401780710a6a034c19b8e7703291a1622b875d0d0a114c0f746858d661aac1dc85eb030a0764038804d014a1d8c4298793017200bc38387050e121a142e48ba7066e0d7c3918d171dc60912342c1d900e20134052876110c61f943ce8779005e1c1c38287091a9e313429a84511f9e0cdc0fe84091752) (ReplayFast.packedGroup 6 0x124c72e48518cb602ea427c0df029510060f480570801212e2ad870e909300541de483f88c620aa41ec2ad0b8219d432b483b85a2383241cc5910c5d1c8618f87208d1f0bc419d46898d1e1a2438d48338f1e14ea16bc2ad0b8219d416b823e905b134409d482b85a219ba414c71706e1208e1058230903f114c0c4481983d2037c0a1481785a2204623080ba901f18dc38d478d9c2a16a21c2cf2103e10e0e1c283830d7d0886110878d0f3d20363c38760900705340f847fd9dca0ef23f8c0511d0d061602881848e8b014c3a247ef822a38023f4c0731ebd1f9e15782da83e701d40f941b7857206da3f2c0531e551f6e2238ede8faf1cd472447d58e1238ba080c05b02011f4e0e88fca8fa307447d347cf85663c02017c02f1bfd1f363648e0480c701340314065809a01922d4c6c30b5108f6028823c84b301cc12c419380e2064a0cbc071032d0efe02983be877b014c1de43bb80a60eea1e1c05307850f0602983c084830144120424580a2091211fc051047d090e02882428277013c09d4135809e04d2099c04f0265102e03a840a861f1b1c18744b98d8a12e225bc6c5096d12d636284b484bb01cc12e441180ea1042259c6c5096516ae36185aa8b4b1b0c2d245a78d86169a16fc6c905bd018602b80608f97216c42747c190b6208a3dfc85b10051ede42d88168ebf21a43af47ad90a620a23c6c8530f191ea64308fae8f3b218441c479b8fa61f2a3cbc7d30f7d1e4e3e987ac8f071f4c3c1478f902220323c5c8110ff91e1e40887f08f0320443c0477b909220ca3bcc8490fdd1dde42488188e7721d439d477390ea20b23b8c875103d1db63e8883e8ed7203c41e4767901e20aa3b2c83b0f15005e43180168ec7218c3ea470f90e21c3a3b0c86f0e1d1d7e433870e8ebb2194387475790da1c3a3a7c86b0e1d1a7e428869e8e77212c34f40178e76005a39fc0c300bf013402f4739866e076415a83608273014409c472181b2013c755471d80b2338a381c6e91cb51c063968e428dfb1b2438146fb8d92382235ac0471c511a163648e0a8b671b2c2d943178d9e0c5a329c0591bc1091e02c82468c571c14315424b80b2092a124c0590491093602c824c86931c241a446318d921bea25fc6cd097d1536383854c8c5f1c14317454f8e0e153a2a8c7070aa1152e383854a8287015c0a1414980ae05220a5c0570295051e02b8146828b015c0a245b18d9616c22dcc6cb0b7116d636585b48b6f1b2c2db44c58d9a1312260c6cd098112f636684bc89871b34261462d8e0a18b2314c7050c61185e3828628862b1b3c18a43198d9e0c622dec6c90df9159e3648700869f1c241a7434b8e120d2a1a3c709068d154e3838552806f0ff401b45358dce391226bc6cf1c35093e02c824e895f00bc631443f805e318221cc02f18bd103e0178c5a881300bc6294407805e3192200c2d11e750f46320871a80bf322c02f437f8b3a00b21b9c8490f510c8e39b871a85bf143437486fa83770abc06382d4832b1cdc1b5419180760154798418980b60f420b1cec50f99053e2be857f0936154209bc80f0f9d02fe0628fb280fb3db43cb4039863e3a8201bcf4f1eee3d3c16180750e0a1c241b380b7039a07a40f680391eca159c74c81c704ee0b943368253006e053c03e818902c501f67a782c30e120d9c05b870500723a64172866d00ea07340f481ed1eca159c13b8037029e094c03e81ba806f00bc01b8c5280fb3d3c161870906ce02dc38280391d320b9433682530ace071c0f681e9005e37fc2028137029e064405f807d19860c7c651407d83160dfa01cc03900fa1c1c3828a78829f1acc35585e307ca17aa03ec03902c63d3c161870906ce07a419181ed039a1cfc29b8ce51a12345c0ab82b3063e3a547b040399e9e0b0c384836703da00e420082031fa500e67a782c30e120d9c0f4837300fa00ec0f68e6f0e0e1aac35a8f31029e07140ba84ed0406094c01c81950c2a33ec68a831f09962dba0a7c2c30e120d9c0f48373016e39b438387051dea0b9433682530072185467d831f144d01f67a782c30e120d9c0f4832303da073405b870500fa330c65f8ccf198a3f4c63882b31d9619c406082de80fb3d3c0e3840700fa1854101814e80fb01f466b44079e9e0b0c384836703da100629b820303290dfe202896483131c1c382818906fe1c140c587b713d90dfe3828709080d06260c4864f183d0df63e887e8837719340c441b9807e38aa030c03d00c101f638381bb18f100de0178c5518b237fc62d8c4f01b200dc0dc80c100fa064c3ab837b90c21dda1b9c02f18ba18541018c66826f1c4c09b4195832a345a199c1e700d90c8e027805119550c861e684ee85cf1f9c12e42df8b763df212dc6df1bd907be1658670832b18546a7415180a20b9a09bc3eb088102963b280a4817f02fc3288f128203034c06dc453017502fe383870516f62e3c2028b5880db034c033c455017501860b8806c805f3ae4200802e80730dfc65e402f9e8600bc0b180390e0e1c14384820300c233243b381b30052019c30a8c431a51019e0308067057e343a030c203007202fc0308f570582096c06d4061817e00bc01c87070e0a1c2419080611c4e10a466580290365018619082030eba02fc017816300720134383870903de39fc75781b304b606d406a80e1057e))))) (q (q (q (ReplayFast.packedGroup 6 0x7f43f84ef985663bf221cc63f0e3500de01b84389a9f15546a74ef58b1e16ca779c6b90d5a13ba778c5390f213bae15c87e28bd31cd475c45e58bd21ab42f24c9b8926326a773c6d30e493b9620c86169ba702cc0128dcf8c7a18cc2114257802a001412b4dcd8c7616c26e4c6e91d01367e24484b29ab3057c6ac416582d205940ad8d9e9b8f0914751813a9b8b37346e38dc50b7e37226e6cdd31b9a17046e74dd38b8a17246e94cb78c8608ac65b8e24912f226c4408327112d3b8e32185b89dc3163c2f3436183a60d8276fc2ad0fe100e60ad80388e8b1d1411f4edd857608fa76dc4bd02513b662ec8d208a8b15140d94ed78426091a76ac537032d3b4e0eb80d902753b3e1c686be9d9b0acc1224ecb88ba18841c684229d931d5c3bd86189d871dec4054ec180b202ea75cc7090e35207e40f83fa9d6b146472e4eb38b161692757c71706dd3ab630c8e930e493aae382825305a219a2254c699095216a2754c1c7038a01040484ea58832110273dc58f1cf53a863c3881a886b1d5c3bc84349d3b0bf408683169d331934685858b10261dcc30c4e978c96163430c4e958c8a022c151409587360eb40164045808a0252745c6430e353a1e1b582d30cf121163db88449d0b1b9c740c7310b7939fe398851d1c95232646480629cfb157407c8d4c9cf718042d84e778dc616346f64e7581e612d2739c6e70b7939c6398836c9cdf04c46d581691ab9399e2868cb29cb714246594e5985ea0d7c6944e4d86ce0db2722cddb0e4d390e18c80f3096d390634f8e2f8f1612ca715c78b0d3d38a631d871a99ab335470fc1190d7a146c25f4e1b8ebe215c706c6d30ded382e35d8e249c131ddc3de43218dd60c82702c4ff192138063878783037d37fe2c585a69bc30d9c7a74d51880a14ea6a7c48b0969353624484f90969352e2ae86e5026213e407c84d31c8212d26a4c7570e8e19da19fc255067e186c6a3c77b0f9135162888cb29a871d5c3bb85a49a7f1dec30d4bab888a2eaa69ec58d1a77095469ccc5f0c3534de78487269a530d4c6944d3589361542699c7cb10f1319e633874e9a6332d42594d2f8d0e0dc2626c6c1189934b637485111c9934ae328875f10ee3442694c2550eba1f0c19d4d27842a085c35f4d258d7e085c1a64d2380e60aac3514d21840e092268fc57f015212122b2c44506f20f0c2b284109a3b034c2424d1b88920de42e483c29a3317241e04cd199a210a268bc2b903c23bba68ac0410527032c14980909a2707941a281aa9a231b6c3934d0f857e0a44104826c90e721cc42a4d0d893631c2685c58b0b51342633c874710b905766c0815d1ad5216642c853c9a0f011c0944d058bbe0922681c2c90175340631b862a81af035c06c8d6c831b013c0c64cff809600b267ec1fb05023d6a043c2e30c8a021c1514cfb855607ec13c825899f311342df83bc99ef078c073814a99eb0d1471a4cf38c3633c61ae8251068d21f63c7887d10161dec32686190d2e1c92677c29d19db032c0484ce98a421612673ca1b143a17d450a4ce590c20dc2671c5250d091bf629186fc99c31cc41974cdf8b12169a66ec5cf0ee2204a385c70b0b123c1266dc5230b093366088831499af0e640164cd582320c52669c72d0b79334624d854c825b03840d54127825a006c0934ccf8c9a1c9a666c3a30989332e35c85b09993125472e4cc7892a12f2662c7310e35330e319871a998316141b8886106d932fe3db8830997b1cb438d4c7398e610ca65dc7570e8e19f265cc0cd012132de35d85b6996b1e2c3b04cb38dd2392a658c779086532be24a84be995b068c17c834c99571fdc40a85a50d3212ca654c4950985329e30585b099470be418b4ca18116072a64fc2f90629326e1d784c28c3b1d743b9861c99330ea42624c958eae1dec30f4c91892612fa647c7730f49322e28984bc99130ebc2db4c878456135a642c73719071b3c38d4c8184ce0d3263fc64d0c3931f6399871a98f7164430b4c798e6e0db263bc4190a9531d63c0876098e71dcc3f54c7183461532637c5950059319e3fc84b498cb1cd438d4c63823a130a630c5950b2600b262fc7730eb9317624a854a98b71a8438d4c1f8aaa307a62cc0ff037d31563c9828c98a70b941b84c4f84ce18aa626ccb70ded312e13383469893099c623c2f9068d311628c8700988308241374c2380ea01cc610c58b0c3d307e2458540977301443ef8ee91d1a3bbc006823e976f01d422487a8976b006c1184bab86f2095e1de825700c51f6e02784d10fb6387c09d4361855e0d825d4c035174f03140314b9b8b2e185a5ccc6a3026e0d825bdc03b011d19ae162868708ae19aa5b7c5730936152a5acc64508812d3e2a28dd8876f012c11a82330056047c1db4ae5863a04ca39fc1d30e7d29b60ee8325026527b624d85690a9526ee0a1814b09b206024a7c233046a0bec18a48398dea17ea2eec635107106be0d581af01de152a1bfc59f06fd176e2ed85dd0d7d239e192873885cf01cc15a833705cd232674e823e918f202429d48a785d61cd41b6487588be0622438c7bb061d21be02b81e9017521b63a58e830d2521ae0f5814290d318dc31748678b2216c2349c31b02711a36349868d0e352196294819690c70d9405d4861858607b4036483b83da20ea42dc125025a038c71248538a02) (ReplayFast.packedGroup 6 0x347e30385e29a3319347324d178ef621ec3934cdd876632d611685b698f71f2c4184c558d821b145964c238b1e18042d94b4f8c9e3442572cc3713770ca45c34901874a16da47ecc3511f70ca45c248f9997e169a47bc8570ded23d665a84b891e30ca4475c32d121923a65938b2911cb1b0c46948e1865226b246dc2e506d523661f983db0bc9235e4e883291349234e2c58c94919f1b141ac80ff1c0122fe165866c91671bfc70648a983d626ea173c1d905cd227622e8f30913317bc66e45cd8db6173219fc353067d224e0288d169123115468f47db83be1f6a05fc2ad017d223e31c8f1c911b076c76a4889889a3462443c4891a9520360698f7e9017077457247e9856a1fa23f3c0c70fcd07ce22281f28fcb0adc3f247eb83ce3c923e6c73518a51c662f78cde8d130b3c682467f8e5e1f32057c709016202bc6f045458c6a31ea186c1e70a8908e63978e5a80bf079c5a740318c6618f4458830d0c7e18cc31e889900621c3431d87eb0abe017c33f87190e2601bc039802b003e0e0411c8d951b1e1a246cd85a308fa23aa33fc8a302c219fc22d84250846151c015838d070e203202fc06f00e62244446805f111d1fae31d863d0ce63e04467430d88a218fc319863d0846007c65c41619112228c0484031806218cc186863511f2226431c88bf043e01bc03988bf06ae0a343c986c70e1d00c618688a90062058403780750c7e18ec44c87eb046636423f5c63b0c7e221a0b0c30d02c222a23d2c425084612541c084c28cff01c40378e330cfe02e422e845904de09c40158217084e068c2a68d891b1a362c357880a8cff1094211802b071631c4139416182c200c4037807311320c34449863b0466221c6c7416191320c3444987a5113a10ac38c871300ea01bc0398e330cfe1a24228843108461fac1c381609147007400f87ab84de02e421141618bca1dcc451809f8b1a187a04bc5c904ad00c644c830d11660334018405f9846087c62a40318f4a1eac454889d0c7610ac04880410076024c0da80970002027c03a8073006235a46d38dbd02c2017a018c42b01220104021803b003a024c13782c9110e06d403a8d671b4a370c0188dba917b068c2a748b391320c34066889d0856224c048801f1163114421148af834622b62a688a18d7a0d32449c7a50f57227403a806f0c8618fc47c8f8318451e9644e807500de01cc47e87a50c760d5c3d588f6911302ac056826f0056108a443c8a1043e224a442c58d19292036038806f1c6609cc13780ab05920b2c04883491b1a362c6c486b1101717242f588a28f4b23f431f88bc861b226403880751f0e0c342b0880d101614fc47488b10fd6376c4438357110a222445e81a30f4a15842b488e1038e1b7414e872906ba3aba443c8b10ef2221a405c89d00ea01bc457880a901b0c3444c880d0c7215847c3807100ea0d441ab8885115a22c43f588050a7e22cc0d1889d085622de0e380cd1d51203644c86c7101a22da465c5f51bb922de44c88b180ea01bc218889c91131de4444430d91323e1c18687a4911322c44448639119522c636383510ead2226443835106ae22b2443c6c70ead22161ac8357112218e4446430d91321c5c2c28f870a26222418688870c6a147c2908884910f147c29088fb065a221a186c4f5113a1b1c03a806f072610cc3f687790f6e1fe425c84b309520c343ab4889913a01d4037807311b618e431a88b111b20d5c3d5c21f051a3dd43d5488592020cb444447a5913a01d4037807311e218e431a88b711d60d5c10f828d0f4a1eac402878708660e441c988d711ca12f4469851b11ea0cb444248e580e201d44724f879f0e2272472c487092a15044724f8780ea01bc0398c7f1f0720d47bac7870861317e0d18f4891a7147c47583930a32235a468c757115f1de4218489d8d8e01d4039889d0c6a190c31d864111a2234c45783571173317c63f489d913a1b1c46786450c7a18dc45c88f911ee0d5c62f8f7498ab315441b4f819f0201bc03988d3115e18cc10f835711a20a346478c229f0318fc32288d2913b3e04449864511393e06363806f00e6087c1ab8f7d9bce0a327bdc6dd0e493de628084bc9eeb01d40398c7e9ee3143c2754f6d858209327b2c027003608da7b1c20704953d862c886350b653d7e0aa8eea9eab0dd401a831f1eaa1d2c75b8e83077a028c121473f9d3e3e72018c16100621cfa7acc2f906913d5e1ba83be909f052442781808e8b033404941bb84f206ea12bc2570e893d560ad80649d9b118c0f6857c9aaf07f47664d55808e04aa0b3c3931a1505961ac835b155d054e0b28d5b02a6355a0afc16502be059c6aa454581de15125bdc0c916f53d364bd8981072625f27a5c20904693d2624a854c9e8b079c0964f438d7e0e0c79fc59b005937763698ddd0e493cd61a683669e6318946684e33841e38ca795c2b906360612793c16901863e72792c45b0a8e15f2791c6370b3a105c30b4f1f92ba25b410f895e88731ccc21c46698bc21bac0a546678cce02e43344f1d84ce0a8266ec58919be193c66e4f1b8582092275ecebd032d237e46a84f711bd3b762e48edc9e2b155424584b29e27160c29485789e23077c787c4d102693c2635c84c29e0b016c02c86eb0bcd3c0e19287d09e03163c2d845cd8c9e173277ec05b00ae1ae435684f29df7)) (q (ReplayFast.packedGroup 6 0x6f43f9c42d116118763ab877b042d06f60de80c10f9a18723f6c0ff06b210cc3f687f30ff21e0c25b8c59090e060c2a6461d8c3a22b41ac80ff0e6a2214474c6c50eae1dec3b0878b0e1e1e5c1fe821711ca087c7dc830f0bda1a7417784b509ea380c5af48e597b639245eb48ad86b21cd436287570ef60ff445688e515ee085c7248af291cb1b1459848ad8eae1dec7de83fd15962b4476482170c922b346dd88a3871a22c230ec6c506b21c3c3cb80ff06521d843c583fd0c3a1a845ab8885915a01ec7e947ab89ee3012350c6c5043e3ee4187869d0dea12d230ec6c506b20ca455d8b31156506f67c481bc885b00ac00f8fe2842f16343288618837b06f43e68709042e1b141fe87610f0e32f45a48b21155e0e4c03d8432842f32f40b241bd9f7a1f3419883fd037a1cd475c842d0d4a1a8430e821706b627c230ec6c515420d6c58d8ec90c923002216c6c516322aa4146c35b044301ec468421787261b143b0874f1d921e1c3db82b70866059c03d807903f6088467e41bd8e6a3ae44f886a70d421a941ad86c51cde396c7e040c18f9a0ff412887ab042e03040de88850c3a058414689ce82c305846c4428d8e1a25f44df89cd043e308441888370f6e1e4c685842d0519221623e8fda837b0304451855b0aba06f444248a38d921cb475c48858e1227245ea81a30e6637d42a641bd8f9a0584060855b0aba06f4377873511463f220decd89131d03063e687ab042e058406081bd0c3a22146c489ce910b09441fe8735114625f44e6835711c918763e681611b1226420dec0c10f9a1eac10b8251037a1b1c1ac88850d8e38cc1288fbd07fa18720dec3fd0f9a09443d58217018206f2442cad917863fac5fb461d86b22394442861d17ea19247e741bd95460d6c47440c18f9a1eac10b8e3304a23ef41fe86c50e6a030445181bd168a27bc4cd8985138a279c1ab821f07261d843ab8e170f161ddc2f68f8d191b13d43424b458e6a228c5a28c8d0d8a324c61088e510620d5c3db897b192b3c7c0b34c9393020d5c64a861d110a161c3248dbb13c932364e489e9197e26225adc7b702cd2d16362898f12ee265c1c98c21106220d43db878702ce10cc1448fee837b1cd445180c10d8a1f343d582171c663ef41fe81bd133626144e289e706ae2cc61c987610f0e10ba451c1a31d721a9c2a641bd84a20ff445181bc93330d5c452c32912f1228e3628eb90d4e1a84352854d0346228c4728c2106ae20c47a687b71d6617b42f885e71305228e4c08357110a187445289e4837b094475c86a70d421a942a681a3132e359c2f685f10bce2662060c7cd0f56085c451816104a21c240da812b018206f459883590d8a1c246628fec90e32b3c5ad821f05de21c2598c25107fa03fc1ac87350d8a234c3848cc51d722bdc5ed807b18d506f61fe8e1b0d8a3ef41fe81bd198a05920dec61d192a234c3248587168a36ec5a440c18e6a38cc1288fbd07fa2cc407f86c502c238cc7de835906623ae43538c97191a3274635854d0e1e014c225806f03060d143c181bd19260ca40ea80c105722e62598cb311c372aac1ad8fe8966327c41ad86c50c3a325446986490b0e2d147d885e5166217b427b8e1a9fdf187464a88d30c92161c4cb8b45034617ac357854c997f162c1c98c21043e32fc2d44fed95f22f7c61c8feb843e01ec7be4fe98d8a3fa23d5c02700521eaa7f4caab168e2c741c98fe780f63f963b087870865085e451821700563f8e1c683811fc308c42db42178846386410b82091fbf182c2d94fdd9fb2272c7edc55f17793f662ad855d13813f5e021808e93a327442af8bc49fab2f0c2af89ce9c1338241874fd38306233a7e8c0cd011d3a860b38ea108653f3e30285e496372c6458d8fcd8ca23b227e5c58f0bfa16ca7c3c0950b61275627a84f71f0e27527e4c9c91f8f0ca44d14f8789363e1a5a2cb47110a2d126ddc6031b753f163968fc38c1e380a7e0cfc10bda386a6b3c98f132e0e4c6b34e6f8d8a234c30e8c950ebe2cc432486510d2e215c27b8b451cde1bda7e0c61d192a234c32485870b1a2d147dfc6eb0bc13ef61c3845908453eee1a381e503593ee62c58e159c2a169a764c58b1d913ede1c580ef1c3210a27dac6e70bd53ece05684289f631bac2f54faf9baa12f425f8381021600b27d5c32912c13e9e1948a309f4b0ca45174fa38ac614ea7d0c6dd0ac63c326eec5631bb9318e1d88c629f3720c43db8eb29f331b043618b489f2f00a400f81289f2b007c11b40b3804a02ca7c8c6c90e5e1c6a7c7c49d00593e3625c84b3061612a27c5c19b038d3e263848c658d963192059c0b308513e1e37584e89f071ba42744c7b8b1a1b6c63d4f81896e3dfe3c5881a9eeb37bc60f4f318d721ab42744e7b874a39ea792c3910b613c760f180e703593c061c88e7a9dab17d433c4e6f8bda1782732c45d0cd9396e27a84e89c8f17fc7804e018e121b2438d4de1908619da6e1c5ff1d0936f636d864f0e4936ee37385e09b4f19343288c2e9b4b0d941b54d9b893e1afa6cac48b183e391c2594d678b16359c2d24cbd8d9232f26c8c5631cdd236e39a88da909f213c0bf4d8f804602c413a4d8d85c60a9a662c6c91989362e0458d898346071a6b4c73506d5359e65f861e98f731ec04f48cb8c9a232a42fc78b10be38326a5c7070e35) (ReplayFast.packedGroup 6 0x18ec2c785fd0b612b2e37586be8f031d8403d87810f0e2b2a566c07b159710cc0df8ac5872203cc2614abb93c6157c5ea49e7842e30c24f2c31b139f20c43e085ce93972c5c2af8994885b18ec21649c58ca2085c7498d10937f183c66949838d9618ec2f4494184de24b61b2834691cb2f942ac89ca91c3085c74988a291a738bc40d45358aba14d2468c32b125922ee12385ea915b0e4c70b48a58aaa306229ac55513ad027e24586c50b1a194436d8217013e20c443b87cb0a6a1c9a141c7331d71027e2c6848b0d8a201c417884d183e0a0c04f43058ec237b43c583050969228e32886db0e49221624589d48fdb0ca455c47ad86522de23cfc329156d1d0e1c98caa851b0d5c146461d86ae2ca229ac35d05da0d1a247c555166912362aa855b17950a0e1288282851b087c7dc4009801211cc060428383060bb41a640c188a21092004c009018218f431d863f0e2e2d24141828d17863f544e78ad900f62fdc10f83570d8e1d5c1b98f3d051d0a36060863f0c7a2d240048967051a0a0c1ac86c7018218f4004863b0e2e0ff429a861d091e087c1ac863d178a2d443a18fdb091a0c9c4a047438b161b1c3a78ec90c0619443738bc08c3b0d64363863d0c7618fc38b83fd158a2b6c2af8e4915a914d61ac86c7177e2fe42af875d0ee6085c451428d8506002406083590d8e18f41fe828d110a123e2af8220851b18fc14642838012283212dc251184108761778b5e8013030431e8fbd0c7618fc1fe8b49001208744f3899b130a271410f83570ab614d210ec63d0c7618fc38b855d0d8a087414180ff06b2123c10f825b0eae1d843a787770f1638f4187869b0d3a169c25a85ed09ea1bd47018bde84b70d642ae825a891f0d6407f855d115a26fa141c55d1c3508762ae86c517b22d1c57a807980f60d64468400987fa0a0c004835700f2156c438821c891b1c5c66d421d818218ec31f863d1692087403c855b050600241ab86c50e2e0ff43ab877b042e27944708e4913d1087603c8283001201ec2ad83570d8a0ff44684079818218fc31e8b4900f218f44b2407985060024060863d0c761c5c03c821f01fe15741ab86c50ec21d3c7dc878b1c7a17b4350830f0d3a12d427a8e030b0a2f5203cc55d06ae1b141fe87570ef6085c472832916ad00c634e830e80130a0c060863f0c7a2d242468009018218fc38b80311c922622018c0c10c7e2292004c48f0c3a0e4c2ad80c10c7e18f45a48283091a16ec018867306620ff407f83590fda01e41c9855b0b161b14764875711a61d8410e86550eee1e2c0048f5b0b4a12e43cf87ad107108761c9855b0d8a3b243ab88d30ec20adc3bb878b04391876060863f0c7a2d24141848d0e2e2acc1948e4915a1123e060863f0c7a2d24141848d0c761c5c55d83291c922bda246c63b006218fc1fe861d159612344c1821710621edc64a448d8726156c31f833107fa03fc1ac87ed00f20e4c2ad86c51d921d5c46987610caa19443bb878b117608760b384b7043a33f4246848f0e852b2e362863d0c7e2b344bd86510aba0d64764461d8d8a18f431d863f15962604579855b06b21872141c0c10c760ff45c58a15168a156c1c9887105123084141827f1d410a261c9855b106220d43db878702ce0a242194b8b964e03025a4c161115d2d1631e8a0a9663156c3ab4b298ab621c2593c63f13e12c6e17786e30e752c6636a8b0495af16e42d983b318dd2b5656a8fcd15ad2b7e1948b64959f068c2a686b90d7a1f542db843b038d27ae35d87d493ab1b1469849c389ea18c24bec3291355030623980c091d30ba41b848d799e21c9a3f9c6eb079a13a2380c6511679096e03d8ace837b147c38040c1818222bc3f981bd04b626443848cc511ad1fce0de80c104b63f6c399855f162622147008bc484b722bc2ad855d131e22bc7ec87330aba156c12d8e011391096e2ae855b1f8d06f606088af037a259c3e681bd04b62b645e1807b16520ff4363835711a1096e3e687f3037a1f3412d46038f6e169c2f68e8084b70ff47de825b11d21b1c1ac870f0eae1e4c3bd82170c061cd44be821f1d923ee432485ed0d2a11441698423051e00ac03d871d0bca2f024bec73517f2228e7248bf48c073ef41fe8ad515b62b5c76486e70c06192445185e091d32a8c5898b2706b601ec36188d084b71b0412d83590ec21e1c1468885086301ec218488586522d42146c3291569096e3608aa3051a2c4a0dec0c1115e3ef43e681bd12be096c4e28985110a1fcc4f3488586ae087c29ac393110a27bc36287610e9e1e2c3db85a90d32162425989eb09ea14d2442c6c50ec21d3c70b878b0f6e17c42d489eb0d322754259425b9f121f3406088af037a257c1fe888512be1b141fe897d06ae1d5c3bd873504b621c44f482170fae279212dc6c506ae1d3c3db89c311d2268c2c5821f09520bbc12d497d8e1232f44c44885915e22141ab8fc710e22382442c8af114921c61c986c50ec21d3c46987870f6e10cc1408166837b1f343f987cd037a22141fe897d01fe0d643628fbd07fa26fc1108870959f1b141c98fe4939b0e2c76749bf8d8a2b3c57a8af907261d843c584b9096e13d424384891f062b7a4bec0ff06b21b14456887100f61d843c3832908660e4c5c5487190e22f62456c329157922161fe8aab06b63e247f441bd8f9a))) (q (q (ReplayFast.packedGroup 6 0xd2c0c18de28a5f1934363855716ae22bc5e385630dba1244392887916aa0bbc3e5858d1b862f3a288cbd3186e10142ab88af0eba302c40285108a5b1b1c10e852d06ae1cc4578452d8c821104298821d15ca193429681c119361be429786dd181914b629687570e8e19dc2f689eb8b6227ac2dc453189e6199a297c6410986326c35c8b290b6217b4718452d8a5a37442978db68a5b14b42988db895cb30dc4578e471816199c6d38c2f0ac6238445188770ebe14c46dc81c10df3131426186f91995277e1ab87ec93371c5c1b648558c9a215c42a882f1bb631fc2968ee6930b0ca45144955930630cc60c88fb186a0ea457683570d8e22bc60485630dba12443988b85043a0bbc5e885570eba3c346f68ddb100a0d742c38dbd0e4a14f46168649030617fc37385e31c660d2a457c4930a0612f2452c3a90bf902ce059845b0fd615f43d6c0b503da38fa059c303016513ce3208e7a843b1b2c3208eb88167317c713821d00f20ff40598ab915c62bbc279832915e22bd434ecadd0a8312442b1887d0a7513ce57187090aae2b243208329198a2bc2059c07918be087471386c707fa0d5c05987570eba1dec6ed88050a822bd46e1821709e6369c60b8c070dbe158c39245418d8e1d744028ddb0eae1dec1fe854109e5150e19389588a830ca454344f3970e15045bc40b398be02cc38484f3198a1904213802b003e14647d7452b96f2155c5aa44f380f2317c34e85430f5a384c249821d18be389c36383fd0aae2294212842716ae2d5405b80290da60bbc0a1852b09e61bac5e748a59c26124c36586c70e120ff432083af1336318c2db88a505de1b7c194852b18621bac7088230914b2e2419689348a87317c2a187ad8f5a30722a1c21d00f2317c34e83fd0aae22941ae88af084a2f1c05c84910ac638fc43e81830a8522be10e807918be1a743268641075e22bc36f899b0b620ca42f68b291c6114ae74b858d11c220c429587ca915f19041fe8b710ac6238473d8b82914b155c4528ad516ad22963208e7b138a2d141948b828d3b1c2460d855717a619046628ae48a83193463f838b0c3209441ae86990696060c2a0451189223e8a218c64d0dba1c9a1c5c64d0c321a5c393421d886201e41c5821d14c226143638c3315da277c61388fb0aba03fc10f8c350e9e38f43db87f9061e1c6434d869d185a169c25a85ed0a2120ce07981c48a1b181c742443180f20e2c10e8bef18662bb46138357043e23ec61a843117a2156c1c98e170bda17bc7428c2c88632bb410f835718661b1c1fe843118322294419874f18121edc2868719185a1bee30386fa886330cc0d18d0d086215346048c2d0d7a1b7432787190692204c1ae8e448a2313d437d44318dce068c45784130a9a38cc45f86b91a3d0e2e218838b07020e945a4842687170e2c218c985043a1b1c1fe8bef15da277c2ae87610f0e14442188bd08a231c2432088fb198a30d21c5c38b02c322bc0b08641159d0e2e10e8e270d8e0ff45f78c1915da2294245835710661d3c3ae8c090ff2201460f8183071623ec61a86e909d213d428884b501f625521c5c6b90d7a0e2c3ea84270c8216da555c709005a0bfc7a1421d9556317c24a854d11f626140c184950d8e0ff461a8eb504392aae1fe8e271f4a2e2c213838b0d8e30645768c3517a20d5c5554b8b87463e9471386c707fa30645768c3506ae2e345c58c09177e20cc2ac89de977f2e34261811313952e367d28c350d5e39fc4e54b1d8702109a57ac49317151efe3df88089557155c5c58c09106712443b085631065266e1c68c428f03050c279407995ea002623e800900f21e044cd8b3f13972e141938954933714747e24781801212542a6818318be01e436683fd08e617a431f863b171a266c58e89cb15563e641ad8780971b1b342f4863f18be2e344c2c35906ae26125c6c6c7092a153436685e90c7e060c62f83fd043b2f444ef821d15d92b161ab821f158901e600480790e5a14647e14b8b8a063e0a5abcc1d0aae2f525a3c35713112d164e28c309653158c6064b27983a15644f14af7962e155c59a407980f22bd606089e9001122ee57986b10bd622ec71982cd06952bce1a68e2d069124de196893693030d641ab898095b30ca45164acd865228aa4f4c6cd136b18f42f4497d8d620d224adc563180901e600486cd07fa125462f854d030617a431f863b0c7a25f403c8f99133e2c845578165043b157c3c0407992fa002424a86cd0bd218f431d863f18be1b1c03c898913d20d5c10f858b08fa2aec3a785a905de26d203cc97d00121b342f4863f140a00244be86cd0bd218f44ad8acd06b21b1c1fe821f00f2162c36384950e9e08742d44ac58e9e16a671e87b7061e2b142d4495b959a0d6436384950d9a17a431e863b0c7e0ff457b8bdb00f62e34193895b0a3612f43ab839119612b3636685e90c7a317c23e8aba92fb002462f8ad912be2b644be80090d9a2c9c2f4497d87fa002424a854d03061b342f4863d12fa1b041ad87570e1e1de43c18a0b06b62b3256cc00915b2317c7d54ad992fa002436086cd0bd218f431f83fd0652288403c89f292fb002436685e90c7a317c4be847d139525f623e897c920b0cb4482497d95b2002462f897c95b3002436685e90c7a2b6424a8c8b11630e044584ad98abe2b561948b548bfb) (ReplayFast.packedGroup 6 0x2c044958b2f0a8215dc2b181310182270c4c149eb8166296c30689eb113e208a4f5c48b05f21834059848d0e6216f418a86850da21b9c07984f51b4e0db425a835d1c8a1fd24e1ccf71b65208e17c88e1104618ec6218c590b66067c7b348b98ff222e425a49bb85f225f63ea84d691c3046c1178316917303cc18a48a38846007c419c12903890cbe181832e8f1f20cc25a45ff875a16d2197c085065e260c398821d0d8e02cc4dd8adf0bfe0d5c5648ad315de2ae417786df11462b8c0b0856113be21e43c7858d11c21f2c1fe8af691471cc43638405180e1e3e7398aea8bff02cc042832f0e6208744c189bb15be1b1c451875f0ec21d7443b878f0ee6270c32685ff071622e40b0856113d522e6363875f10ee2de436f87271d020d744be45ff816602141978731043a260c4dd8adf1386193436388a30ebe21dc5de8b550dbe277c393856106ba05841a58bcb04a217fc29b88b893871b1c0428731043a228c3ae87730ebe21dc059832f130626ec56f8e731385228e0598085065e1cc410e898313762b7c24681610ac239cc24686c715da156c5f68b650db6163445188e105de21dc1fe884d15ef121c2a84aed979e238474083fd0d5e154256fc6c715da30cc56a83570ebe21dc74086b10dce0d24616835d169d270e4e18c2f15ee058256acbef0ab62f424f5c7250e561a5c1ae8c7e9397156c5e949c398362f4c6178405042d26ee3068084930718ec396860916921ac42de48fb8c1a19041d289ea865f1b1c04280b30306068c0cd8731043a12344e588fb065e0d5c5648ae3157210141778c071b862baa197c73103061b1c3af88770bfe2de436f89831836193419749838e620cbc304863b0e6219243288695182e0b842c781011b7517fe36387610f1e1d3c3fc87310916378c4c1853d05de158c73b8bc7179e1ba46a285ff138626ea47dc48d0d8e2b4c1ab875f0ec21d7443b878f0ee623ea4e5c7310d8e2fbc60c8aed09160d5c3b0878f0a7a158c6048d45139526ee2458de3096a03ec4a148fb97ca2ef46f1838b09222fc45f0872d0c120b7a042ca13010a02cc0af8c9302c2158447d89ba93bf193436f872493771b1c5f98bd515e230d461b8b890ab60d5c36f864d0ebe21dc39248fb93be057c0428c9315aa26ec36381610ac231bc47d4ad595be02142ad8ad495bf02cc56f4c938346324a64ac45b0845324e5fa863b0c1631645a483ad07361af417f83011c32108c2a84161834605842a74c7f8696094430d4c7b8b1e30320afc15f1425317e0798c5e98df19343ae8ddb1dcd316631d8ca69887182c31d8b4913d60bfc180809482bf02144c2815f14f922867df8885859e091a0afc15f06ae2bc20afcc43110a30d427a848b0d8e02cc246875d0ee61d843c78bd502be10146f9818313ce15844508b28910b310c059848d0d8e1d8444283910eba1dcc6ed878f18b230d262fc183038931665ea84050716279c2fe8c36988702cc5f94c318652289a572c20915c9307e2c785b4981b0f347df4c078916027c1288c7a91432fd430083cd0dd6179c2748e331141301631d8fca97ef18ec2dc448d891a2fda0afcbd502be30746f18c349803122c6f14bf7977a155c5f24b4997ea1f542d94af78ac2228a411c5950b262d22042c08517ea19041d285b71046022402381c8894b1b7c393408583460214320801f01120ecc57a4085894a2bdc04283a50c8216dc7b5823105fe0d1a042c3a5094a021457bc19f0336068c2ca85931c322bdc5a4408586c6066c0d186410b6e08c4011802b15ea021423280ba97eb1aec2ca8af2959f155460e415f983a122c5f9415382be054a252c4a503462b3c3d68bdb88aa15fa567c641159e22f2004c00917b3116c2bf44a5874a1292461c5551b2923065a28346915f2f645a444a58c8222bc27988c301661bb446084a49187190405984f3115e1bb425288f30652230a457c02b003e164c7f044a58c822bd42528089115e2d22252c6b90d7a12942db819f0fa902ce1d480b297af23045a44bbf8b1a192c30d4b8b8db21b5c57f40b38166125462f81a3097a15443d6845b0a0215fa059c6f901652bde2be8efc816702cc5c58bbf17ae047c2a0cb35165e2c5c59f8af7168210142a04bd9816209ba5ebc4c30d7a07140c1831501662e2c2618487177e2cd45978b17167e2d045eb84050ac621f25ebcb35162e378c59f4bc385a60da25e0c0cb05d52efe3208bbf178616c42dc86bb0b262f025e1cbbf17860fcc25e4bc38c821ae435e849719122f063ea81c115e92efe32084c509861ae41f985b0971b33dc0bb4b8b816618ec30585b10d7216542c984c30216047408f88c100592e165a2834896932d14016819f15e52d1617f830100592bd6621844095cb0afc137498396f214ac5aa875d100a378a059c0b3092a317c0d1855108b61eb42bf89831ef124a6195892892770cb449d4983875e0e0421149558c9a3b9a059c3a9016522be365870905fe165435f40b3816615dc37cc4931ef11a762c6865119e63442298c2d30a5f0d741b4452d8226146c26240b3816629ca197c32f0e4d1446193894c81670ea44aa8985130602cc29685110e1a0d5c5778af1159222bc202869c8a231b1c288864d0a5e1d5c3ae877b1bb620141c58bd5115e2f1c2b18f7a871719342028deb07161864128835d0d32)) (q (ReplayFast.packedGroup 6 0x26d45c3428d8b161b0c10f835706520a343b087570eba1d3c5b286f10f161ddc39d8e3d09521a82247c6810b16251c17c86a905da1b0c5538b01164a1b643808b35091e122c13d8e410a660e4c4da8b168e031a044a382f916021b642c582ff0d761aa435e81a318e215442b083fd11963ab45a086490e521c0245dc21f06ae382468547bd843e0d5c18787bd0eee342c1c88f788d171cd4474443b8d862b121e7c7350d5217a418082ff0d761ac408e802d079e22ec2f083430d160dba0e4c4c3039210ec3d2494d8dd61afc2cc8f3e928f1a044c289471425252e0d18348928f1a0466c894392320cac514492b8ac62b72493c5f50db21caa492c39d098523b636188ec91f324941958ab484f7193413d48ef8656242a476c6f50519238e195892691a730c450848c78a023242438c32b12a120ce66c8a270656245a3ebccd90f7f288c3dcc32b12251cae14284308e5326d47de88ba8d0300245434655893a16645654533970e0ca45a0427b8bea1b0c13d875f0eba3ee442187730cf2147613c88cc84ff2ad41948aa284f709ec4218815105e37fc13f88cc8a233e6c46644b18be22a021c5c6c3071510c637b8de91bfd104e37b8857102a1fdc6ff88e309690ede31e8eb885e71b9409887bf0a790a26469816680130024012c02514fd058672288408013002454140799c5612da004ce4f0012162c36180250aee0bcc1db8413086201e40b0828915ba2dc45978bc7043e1b7c1778557080a1d3c6f68871090e16a45f042898b161b0c36e84910ac637cc58b8b5505de37b4246851d064e250a0b0c16115ba0d5c59741618b161b0c248856309622c5c14484050a3a23e40b044b189221c341ab8ac9157210143e588c685131c345538b17164a10141c9853b0512202461087b704fe342a218c7310d92191c75c44138b162cd45718bff16f220cc10f86dd11da144424643b785e6002439886c9004a0be472889bb11f2389418a8183023e123475c837106da191c345868106ba1f5c34283b709ea104c3948bc704b62f82209cbff16f22f2c4a68be5182e04c41c986511b610bce004858b0d861c2446a8431128e12c4179872b154d0bce004870911aa10c44a384b1066206d4179855508262dc45978be10a3a0c9c4a5441380121c2446a84310b16251c2588331036a0bcc2aa85770d86009436e84910ac6104c10f85330a3a23e432a872510f21f2c51446558c9a2e1c47789568a672fc44958b64882710c450942f38b161b0c3ae8ddb05e62dc45978c0b0dbe0bbc32689df1bda14cc76442f38eba20146ed86dd0922158c7d08ded08261c9429e82f305de19547b744b18b162cd45718bff16f2087c36e82ef11da12c45f285118a3a1442258c58b0d86122439d88130f72342c258830e91db0bbc361874f1bda23b42448be4928f162c361883314260d5c395cadd15721cac577492b8f9621e44ef4833966a0d5c57144318e12235400485770e620be472889bb11f2389418a8183043603cc08f837106da0b4c0dc835d125610c42aa8be116ca36444a34431886220cc60d492b92561ca45b88c0b17c21b7c326848b0e4e21dc40a87f71bfe12d44bec5ed19191ca636e84910ac62164394492b97fe10c44a68be510ee1fdc6a648338c9a21ec3a3867a8e571b742488563106510c65ff84311835140e04481ca80131b2438481a300121ba4686849b118615cc2ba814f05f20c0444f87311a5a140a209cb0113be2d02004c1a30d92009439889bb1d72002445986470d721af471d8349069a2bcc1ae836506c6094471980230176104c45e856108c6117c7da8da70e5523ee3db87188e071cc438148ef826208cc6d748ed85de1b0c3e584870b5100260d188b30d7a0d241b287090012235445e88ed0afd1f2e17786e50f9520ce17788ee8a07050c2818e3b01760d8c1a583ff06d5140e3748fbd084613bc00f8503106523e667b8147004e0c0457948ef9a66277a28ece7f0d5e1472476c0ad1d511cae4668e930e55238e079821b062d0a1610d8e2484f7162c33c827b050a23e4466451d8226147425f48df9a2e233246ac63d197923362c5861a91871c246928af29167068c63885510f5a2f62457c7570b1634fa451c1a312f91efe3df84d28e8311943a048239d861862408c05b10211a761ab8dee8a831014217438b96b61d3a197c21b09ad096e20283931e2a230c3fd81830ef6096c1a642df8d863ee20b0cb01165e24ac09885631b65057e0e281c7008204a2059c2cf1dad0216056857e804b00940d1815f010a23ec0af80250166058404281a317ea1b2c38482df0dd234b424d85730d7e154418088a285bf1cc40d187ad0afe116c2a886af0c1a16f20afc025034626ea060c0eb028d027e1ae8251188d00960128473004a190473d80c10dde057c17c80b319b20b7c60c8be51836305c4a6809f0be613f445942df950602cc52d855509160be466c832f013f20c443c869d1501009606086ef02be0be447080b3091a0b7c305863b10462d24011802511aa233447188ef030622bc24584051802027c40488ed1172163c78288de85bf29cc54180b314b60304059848d0dde057c17c848b19b22a1416f832f917213f448c42df901220c443c838b1499087617c8cd881832a0c53980c1150e1cc410e40c1950e0cbc30689eb162e10143988ce305be) (q (ReplayFast.packedGroup 6 0x3a9c7a748b580ae07a40758f8f029522ce35e83148a5702a429548a38d8e3152445c477197121c6168867090c7128c0d08863192a1542431c54b0a9a108c0d08e1890b306742a648339bf21fb441948558ca234f2419c1090629202670585b2900316cc35d85930b2a0c5c3fdc10900591fb617d82fd00591f5e0f5817e8f970b3c12447bd834215423d6ce9d062e0bec016479f8206070a0ccc19903851e3e6ea802d021612fa395c11106311c0627b8a0e8d4306742a840e381c6039435f461d8da61872173c1fd05cd1a7e251854c8d030d8c431461f8c721c14191453d86ba333a21ecc41188d1096193892284731c2400482390d9a1cdc38d84250c8e002439b87090d1a0dc2212c0090a261c2400486cd0e6e1c6c2c2843d0d3e12f424a849308491476277886b09d10ede12883b688cf068c2a844258e2e119c2c2441396662c244978d9116710ede1fe861e85e7087c502425b8d62392a11cc2f304b608e47d28a1885e7096c11c82f919b20a16517832b123d09fe2b182f284b7162c004873704721b0c384825b0d7a0bb435482f90e36104c1db8285084a09fc369853d0aaa122c720839315660ca4550427f876e162c361851d0aaa122c13f848b0aaa162c36186d31c820e4c505451d94220d5c10f83290d022d4a212c2f90a39104e38480090e6e096c354871b08e2191a13fc3570da637b212dc23908261c0421286a104fe14f44f9832904b51a86380858b0d861474469855509161b4c12d83570609096e12d8a0b08ee002228eca2309a70ca4506442588261c04004873704721094269851d04b61a84194847115651a862388aa089a71c0421280090e6e134c12d85550d4209ec2388b5c8d43155412d832904f611c458f44d38f1e0ca43958b36884b09fc350842516d6134c57e44258db20ca459585f5084a09ea350cb2317ce134e10f85f50da610c2209c0090472228c20987d70d9e1cdc1db883304b628843678737076e336423cc32b1221104e4518cd900121c2439b8c830472191c35084790a3a155420984d3157d104e24585550db2104c494451d8e562b9a23cc6a100121cdc28e878f0aaa09ec46284788f1f2dfc395c5f51a3212ac394c35d1f0914763508cd900121cdc36c851d0aaa122c209832b111611e228ec6d90e5217d437b84310956215c326851c8e53336443846a199b223e4394872b0d422dac2fa86d3084b3834255842508611cae5f3892716c51ca6350827b16d51a8600487370db21a8446e84799c4a1f541b6819b06c611e2350c5f50e551a762aa855b16a51a062ad838a8a7b1e7c55244d3956e1b4c24584138bea104a255c64d1a123832212c27910a90bce2488e3884730bcc11c4285834615446e9828485e711f4004428598e215b42b5868a847308e435480090e1216a4323832284731b0c0048709050a16a411c82f3095a109425588ff17be30941c98f150ff21cdc2698af90c8e320c3a783571695134e23784830e4a066c17480bb06c60dba255c009050a16a411c82f3095a109439b86c30e12141c23e85850c8e15846418725030612ac245825b0a7a2b4434e8b2089572ba45e68b3906ae087c1c54425850a16a411c800905e61c245fe8bc517d2101439b850708fa11ac32384251a821c6a179c5691a190a2640a8de0847308e400442858b521a841798701095a0a146098bdf184a12241c9856309661fd4402853d03061c92142c4ad0d86162c14284ab04b60e4c5748c0305122ce2255c4ad179a2f2459084ab0ac61b743408b5e850b3364269825b0726300c24484b30ff61ddc142816689a72f345e4894516be158c2694701801216a439b81a30e010bce2d486a10d862f8c5fe8bc50b161c940c181a3095a2fa425585631bc620245b682f30f96252466c8b2c8e4b002439b870195e60d340e3801d05260dc2144c489043e0a22350c0090e123e44323860f0cfd1a7e0cd87ac8d031f2c17788090d3e14f43c581830f1d134e2aa84890dca04c417984d3030620040e287f71ce9187636e86df16ed16a623880088ae73cf433c451d905e14722a1c6e70a85119e23385808a871cbc28f86070c6114ce36e856309222164392452b815a1602256c4ad0aaa155c5e244ad97d2156c5e644ab891612445f1447988f2119c05d448f86522cea012cec31bc5002600480248877082472a43cf94560a361948a148393072449b8b0283930ca446840098012251c17c81c911fa2cfa0e4c94706020bfc17686bd051a072427a84bf097a03cc08e8391079e22ec45a8cd6879f0a344a386bd039213d425f811d097a0be417f839917ad072624783cf051a251c17686bd03921fb42c5821f08760ca429586d313d210c42fa8b868393123c1e7828d128e0bb435e81a318e222cc2a8857303921fb407987bc879f00244a382f916861af41468af105da162c5c488f306020bfc21d83cf16ae318c016839d0986044c2a143cf8012251c5c486bd05da162c14682f916862bc436f8357043e16a443c883111e6068c63888b30aa215842b983fd03923ab44ef89e70c920f3c61b428d891e0a34340894705da14cc476832916ca12ac25688ba8a67123c3f68680891f251c17c8a12851b1a044a382ed091e14cc3f6828d06522d942aa8b788a67123c34089470d521af40d18c710aa215841fe87ed06522d9430e88cb16aa) (ReplayFast.packedGroup 6 0x5ac0f84e2383da1894710c5510b01386e01c8d729c33184c13a40138026005409a8ea3047d382e3ee87df1c3a3a3409a8011047d382602a80cf017538060e982af0f510ad603982b51ddd04e609c8d748e3f0ab41598d770e3e35d26fac4571be7160c2bf4cff870633fa6f0cd751ae235dc14f827913fd2d0e2258b431b0522c63918d8290731d9c41c483d80a21da43f8837d002a1042412c0731df517ee1fb8d850cea172422683f51b021bd42fd88251d6e3a0c1de876d802a3b7221bc43711610d0604c85c11df21e643b682d70c2618546bf8df31c4d0b661ef8d7c85af19d4156883d089e360c16b800503fa35d41648b431bc2354a16bc6750b820ab4710823e84e319d42e082ad05b201cc038800d1aea35b416b823f068a0b2413b879904e21db4309865685b30ab402887f10d460b640fb81fd0ed609dc6ba865719ea38d4309834115e5370e2e088c91b8537ce6f685471b0637be0ea8d6e9193000400688c8817f02fc6b547e39ad605743f14ded9ada37a60e78d6e9bc7301c6ba407f8fbe1d4c03f8cf89bc33eb40314dd383fa0f9476e8d7c9b5319d46bb82c3020132962e48375089a0f0a041c0830395315e023812498a3314462b815b194931460b4815718a1358627e8bea9ab305bc6b0815b1b5105be0b78d589ba3139c35f4dcb866e0972095c0490255370e15d82049b831d440324dbf834e3d626ddc6bb0c463cd26dcc3810c5d36de31988f30cba1a526d9c3d30b61325e1d28c96896b122427b84b499970ea46658c8a9b630ea437c48238a26326229dc405104614ea6d7c6b10d7617826cecd710b4635ea56bc64115ad366e32085b09b3318fc65e4d95875e3c2456f4d8f854a0a9c6c783fe9837154460d854a9b23364413188c09b2300b40d48b84996b190c1da8cb4911f099c4478d8d854a032c0474d898b2a089456f4d0d89ae327c0238d0c9acf06e41b84d5b921623c44914d5184be0d1a6a2c63106dd350674d85a49a7f0b341b54d3d8b12350a258c4b114fd34ce33086949a631b7c1af83551a6d34966678f071bfd347e31c8d178b2e18aa686c26704d608d2685c64b0ced2bde1698af69a131b3438d4d078aa233f67a2854a99e70d7419d492f86a624ba109c21318dd337617d8e2499b7190c1158ef499af190c1534cd38c8616ca660c3af097922f620c88bc997f118c22d8b9a8503079c14042d585aa3ea2064c03b019132c60218cb89957012425e4ca786be0bd419d4c9d8922354264dc463185d325e32085b899270384072854c991b17bc32786db1c61322632c8b9a98ff0c6c15c824298df0b341234097889a025a631c6c50aba1d7a62acd7b1ae635f422681f906ea1ff2627cc43151e2a6c2f78a9485e72a3c1798a1c9887310c54685f31511310e2f885f5152530be168866c9843055c0b4816d1ab506be0f28345035d1d6e29481ac85ab1d6c16a4c1d8a2612fa19ec2f50679306e0f381aa983307ac0a44c1385560b6a605c03f046e08c432185b0981318e47c84c07841e0b1c1234c03807a388a5ffc459070e06225facbb9077a003e00780150fe12f465e885510a9a16d41c08c94966b18d459a4bef8c7e0a825f4c4190aa12f9e06f814697cb0b3c1264be385a619f25f0c6eb079a17aa284c72f0a112f7e3f6802d020a0c5242fc48909ee217c25a4bd78d86313434b8e1497a7046428d84c097a31ae42a68551071a32525e7c45b084113b635e86b109d9277e3268ee713be2e225e4c7050c6e33125e3c64d051237fa5e2c64f19be1c6440a8bbd86ba210c7434bb58d6238925c6c729199d226644c831b0e312e1e20f854a96bf127c2774719969e3c1c38c4b5d86aa1d7a5adcad9142d2bde2c587770ef62bdc2d345738c9a1b4c1b6835d199e21ec3a38572915f1b0c4574b5986921aa475c86370c8a38fa5abc26904be00225a5c04d1e592d2610382469687034402a81ed00cd2cfe222837907752cee0eb8134905b077c4164b398c4a22fa59ac5910c552cb63a88f9c9653165c5754b23889a07e43fe4afd8752316257cc05700aa05fa439c56110e512e62ae84b895ef233410d825105412bbe31f873505ca1a52576c6431e1216da575c639189d2ba60f685e906cd226636d8898817f0c7c05f45098dd21422472c08b16b114d629a88e495cf191466e4adf8c82322256ec6371d49260e321898295a71b1c7cc4ac9809e3aea562c73719811ff62e487fd1db92ae61418008956f1b0c3af463185c60b7405d45098a1218c255ac5130b092ace17e8314954b145c25f4aa38a2e1612439c8731c192a8615382a505ba09d24f5c0831b19279e35786b101e1032606480908743164c1d085b083872e340e149c3891612da4ddc5610b09260e2ca82250b65255e0e581c701c2341a4a8c049025125265948c1c928f00b40cf8b84928b12741c749379a52304a419c22f106524be12a828a92530e8424b84c2924f1bac6cd48ff97e6156c5ea42878c763f7a140c1ed069109f613e8dcb1b3a0a046e0427d84fa09e41438d9884fb364c13e8dbe91fb28d42ad8a368d3f068434f48f9857e09c2216c42d084523ce15f82c50c5523b6104827291d3078c0738142836707940d948dd804e2ed2468c1c703963cdc7a74427884e164c1c085b691970b94153468f86a21a3a462c6d31899096630a82589177)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc6b98051109202940108011088602ec4368d830f6a1e541ae802700da35dc16d86731c5a35f42228d7f0cde16ec77c8d750c4a2032436c44b1c5a35f2424c021002202f479d4151804200446c38151017a02ec22a88b08ecb184c4068d7482a3361c0738d6d03b21cfc6b9805100e21c7c3b287a10d463bbc7468ee91092131c4328d7d0b920f0c00a815090cb138c458484991621cfc6b9805101ce35b4038871f03b21e847778ee90d463a3401488751afa172418d8245909209123d0c0e901ce113c22684491b0635f46bf84dd17fd1d966c3873f1ae60144073802100221e8437581490eca110c2278d831bbe15fa3b2cd6d03b201c438f80a50eca05340ec81f51add1e866c380e71ada07641ae873f1ae6014403880eb01d21c7c06a8029004e31b463586bf0b2e20346ba81fd066e1e8412e86151afe21940528313032e14a470788b090cb00a4010801108861d0421147a180e21c7c06a87a11dfe0c4c7b48197089a11242948d7d1c4e35fa406c34904e91ce635181370e711eae20883311c311d9e75881ba8e3f0aa401382470e3d1d8e1a781328e9b009c124473f804e091a390ce230946160238fcd7300420aec6c3801108ae1c7a310c45d0c423342335c2bb09a2172471a45f9889a0dee0808d7c868335d44368d7884230afc10842b79eda35ca12cc2c51e7509063cc8e830fc21d2c1de800700c907e66ba81f7039b0adc12c41b99d1a355a0b9cf931af505660ac8d80818f07c43a58e790e41030e1eb8d7a8023030c1a08d850022354c0b98d73018e35ac0f48d7906f631fa063c1cd0022354c06180c71aee0d046c281731ae604bc18f817b037235c40fc837b0481073600883f51aa5030e3cc87e1068236140088d5302e635cc1fa83df07d636046be8d7b0b8a3d5c26484cd0186360a063c3411b0a00446a98d6f02e635cc0e682ad018e0fd41ef83eb1b0235f46bd85c506ea2fd4432844b0f32360c3f081eb077e13346b5437b8b8a0b621a0c01107ee354a061c1eb1ad500460088d8506f635e40f68d83068207a46b581e501ae35bc06183e907ba35ec6be80350e7e3c421bdc0111b0a05cc6b981cd05720dec6b581e303d635b46c18d6f00e2030c7398f9f02e635cc02881cd0f52112c215c3dd1af90dee0b98d73057207346b780c300710846148880c8023004406cc0c31add004600881731ae6073406c8d7d0b8a2fd415c8d79068239fc10840d99ce603621a0c1e91ce9036606c8d7f00ea3a4c6c1801106f636042158f93068110ae03a81731ae61d2c7908e79112635e40f481e51ad61c846b6437b82e635cc7498d8303e21d2c7908e79112635e40f481e51ad635b426580d7167503660b98d731d2600440e683db07a639dc6bd81f1006a1d2c3a6875306f61d8c3b383951b0e10ac15982ad1aea35dc31280d90cd510ae73b81731ae601440e6877d00e235b40f181e511390e5615d8dc281b30f342dd83d31af60f6c6c08fbd1c4e10ac23884f301b208246ce85f90f560e5206cc529039a02d413a8331034e35b42a681970d7a03641a481e91ad5372e69382748023372c6c3809d1d26360c2258d7d00221d2c0f883db1ced3a4e0b98d73039a07ac0f68d6b1d2635e26e5c09d014605cc6b981cd089e39bc6c181eb03da22763f18d7890cb028c0b98d730b8a112c1218d8303d607b46b583251af10046741837b1cf2028c0b98d73113a16ec77c823f048635d40fb801110ca35ac1928d7903da35bc6c187d309960f6c6c04865839a02dc05a81e303d635b46c184471afe0e1c312827508520cc4432489d9cf23ccc04e81731ae607346e58d79113a360c0f58d6b1d273d7c6b74dcb83d207940f68d6f1ad6035c6c187d3088e131c5ff8d7e913b027405181731ae6073405b8561088e35fc1c38bff07b61f8c0f18d6d19a222743098d7503fa372a743c0c71add396e6c287e98376361a108c1cd03d207940f68d6b01ae3c3c6c141bb8562396a0b9c1bb02e6354a0ddcd6f02d23a1c1088d6f018601340f58d8303c635b40f48d79039a02a405a8f9d0e961d4c7908f331d62091c60381f7040e35d46b881bb056a1fa46bb844f04ee0bac3438d869d0f02d40198b49969235c273fce1d0ea207c2108c2111cfd39ee0ad8d52869f055c6b7421182e635bc6a98d6b02aa39ea0b9c0a9016a091c603801d04220f7c39e8d7d02e60fd40bd41739aea07a40f181eb027e05cc6bc8d6d069e360c6c08337099228e273fc0b5048d39ee6b78d53040e35c401980c31f3a1d443b281cd03e939de6c0816b1add39d60ad8d6a9ce705a46b74e6f889a205e1ed8d7c85ab13441e042af9aa635e415780c3102e35c401982d504ee09e46ba820f0ca6093c1378d7d0b7618945d58d7e9cb719d416d4e5587a635ea40bcf5d06d10d061ea8d7a818b016c05d8d03059a0b0c6ba8d731aee01cc0fe8817018a0d0476f4e5188c20622155c2ab01a635da724c1e902950f961f28d849c8f1c746bb4e4586f20ef2720c31d1ad51c8e3918d86902f17142e08d7d102e361a71fc0b9016a1c8c6c1857f0b0635bc6c0815903e938ee19b81969b8f07740278325001a3bbc78c8f2900220912006c00b001a371a71cc2a905820b0c6b98d7903fa0c9471ac2451d463b4a719c1431ad538be155827905a938b605e80d107b638ae6b78d531b02) (ReplayFast.packedGroup 6 0x361c1678d7300a2039c6b682d11af20b2c6ba833703fa0b146bb8e87031e02e4038871f01aa00a43c88f291dfe1d64777825d032e111430980c480fb05440618d87059e35cc1658d7503fa0b146bb8e8705a235e405c80e71ada03ac074871f18da31ac2dd85db1afa19c403e823e818705440618d7705860afc1608d791aea35cc0a48791039e16ec18d8d56839f05243c88151018635dc1608d73058635e415f8d75039e35f418d87e4839f05440618d7701ce0b0c6bc80e9017200a40c484dd116105260738d6d02a2030c6bb82c31af20afc6ba8337058235cc0fe818f01721c7c06a80291dfe1d6412e81970c261854062c529085235fa061c151018635cc1668bc281873a1c0c7815101ce35b4038871f018a360c22780c31aa617ec6be81490b820f920a4ce87104a35d41648f2b1af1030e0c7805101ce35b4038871f1dde3ba43518e8d0022030c6be85c91dba005400283c30efa131c0a681488187063c0738d6d00e21c7c5a58395006a030c6c240c5818a39bc22687a11b0235f42dd83d307be0f746bd8d531b0a19d45d488390ea503160288e87031e05440738d6d00e203ac074871f00521a8c7588e8d018a35e40e78d531ade1f9c33a83f71b09073e0c780e71ada01c438f8151017200a40e78d7d0b923caa0e7c4e3031216ec10240c59d0e02e405582c904e235d46c281fd1ba63b746a980c51af9063e0738dec818b00446368c6b018a138c6c285d1031105466b781db1afa0b6c6c380210022063c05d8151089e360c2718ddf0e821204448415181ce35b40e7873f1ae6076c6be82db1b0e05442e0819387ba36120a8c73f1ae601440738d6d00e21c7c0108011031e02ec05e86a30ed6029418981db1afa064c6bf82db1b0e05446bc80eb01d203540148c6d18d620946ba83670662065c29484290c26189c32b86bf1b52139c6c285d70311076e16d8d87004200440c780bb017a1cfc6b980e71ada1c7c2e4844d0671064e16d8d8708920084008818f017602f40a88d790e7e35cc02880e71ada01c4074871f01aa0ddc6be819309ba0d9c6c1833103b627e4446419385b6361c22483fd004200440c780bb017a05446bc873f1ae6039c6b680eb0e3e03540c98e211b050dde16d8d870e7e35cc2e4837685b700440a88d7901ce03ac0748c6d18d6102c16d8dbb0d7d0b6e0c7845f0cde19cc00880e701d205446bc840b08b235fc01080bb017a35b438f80d51e6a0d9c19882e91aee0b6c3d88759111a360c272872088bf31ac636801101ce03a407581511af2102c22c8d7f0b76176c1bb8d7c88b3189479a440b831e05446bc80eb01d2039c0148c6d18d621c433685bb0bb635f41bb8d7f1126373c5744377804200440c780bb017a1cfc6b980e71ada1c7c22283399bd22fd20c9c05100e2076c052831306ce0cc4446418f8e7e35cc3b6847b1aea110c02880e71ada01c438f818f1afa117c22c84611b0635fc6c381db0a6e2edc30a87690e960df41bb418f8e7e35cc3b6847b1aea07f4221805101ce35b4038871f01aa31a43b28d8708c611746c18d7f03b614dc1bc80a51dde1da43f883131dd20df42e385cb111a064c59f840b066a0ce4267818e8ecb07f422180e71ada1c7c76e85c90f3220943f081db0eca360c1bc845b1afd1db639f80e701d6212422a84510aa61db406cc0d91aa51db66b684511afe11546c1853708a6361c3b683f70bc91db66b984531afa17242358c1688f7039c6b68de908861cfc6b9805101ce35b4038871f014a1a8c777876906263a34774837d03b2361c23d84591afa17243b6876588860ef223dc0e71ada01c438f84430e7e35cc02880a506261da41be81d91b0e3bbc77480d5004e35fc3b282750662223423d47659afe361c22180710e3e01443b4837d1dde3c84774861306ee14dc23dcd8308be35f42e48e4486ef110c208837906ee35f46bd83d907aa38aa173ce7703e1076622180d5004e1184231845d1afa360c6bf8537111a0de43d541518e7e35cc02880e71ada01c4074871f01aa009c1ae81d902a221243da831305ce110c230846308ba1da46be8d831afe0df429b888d06f20cdc3b2841085cf1ed418981511092039c6b681d906ba1cfc6b9807101d603a438f8027002231b463582e70b76176c6be86711aea203423d86130c4a360c6bf844b0a6e20f2338c1d90e3e035401481fd066e209477c8197088a1e442948d7f1dfe10a4309825c88f7203431186250d7e154459d42e78042004405d87b50626054442480e71ada07641ae873f1ae603ac07480d50052009c23d889d05ce35fc43a880d1c1e35d42948e3a85cf00a40a8889d10da35f442480e71ada01c438f81d90e7e35cc02880e901d6008400880bb08f61da41be83790ce201440088c6d18d6184c208852916761afc31182e6967713942c0489d82a221240738d6d00e21c7c0ec873f1ae6014401480e901d6008400880bb08f61da41be87b506260d7406a802718da31ac6c1889d1afe14dc44683371aea203431186130d7e10441bc8d7d09ce394244ecd6d10ea224e2a6842890eb0144309862505cf0b9c6ba447b98da31ac23d8d830896111c6be8d7f0c4339443108dd088f700446368c6b10da35f423d84451afd11ee337847b09063b2c35f84e50afd21b62718e508f6b03a40a8875101ce35b40ec80710e3e)) (q (ReplayFast.packedGroup 6 0x346c1807d1ada004405c813900ea35fc2a38580827304d46b980511ad6013c38f8eef1e5205246c382cb027105260028d7d0e3e17241214135801a360c39f82c71aea0b3c6c380730e3e0b046bb8e8700a235ac02782cd1af207743b4837d018a02e406a80111ade06142638580818b01f46b680051afa14a42a381f31afd030e0108011017a019a006c027001a35cc637800d1ae6009c6bc80c3018a3a1c6bb82c1031216ec12440c59af200146be80d500a235ac061882d1d8a00346b981df09a2013c38f8f19056a35d416380a50e45003606281351aee00146be81731b0e17240a480511ad6077c268871f01aa06240068f18829300146be80511ad6035415f82c31aea35e41928149105905ce09a8d77058a02940b98d6e814b01f46b68029004e01cc03a8d75014a35fa0b9c1351aee0b1442480511ad6077c0028d7d09a21c7c06a8184826b01446b581df000a35f4268871f01aa3a1c6b781731b0e04d40c2c157031904d6013807300ea35d46bf81350c4a061a0b9ce8700a235ac0ef80051afa134438f81638b92003a09ac07d1ada00146be80511ad6035419883451af20c94416816306c1029622e862504ea06a4214400f9772003c1e1407d80fa04d46c380a51ae601446b581d70e3e0044162884902e6382401c8d5282e704d46c380511ad6075c03880051afa013c38f844308ba118c3b48d7f1b061f841bc84d1077501f60288d6b014a35cc18f8d7700fa02946b980051afa01446b581731af206145a18d530fa235ba0c2cd771d0e04d46c380511ad6075c03880051afa1c7c06a80111e32131c26884cd1b0637d46c0417380fa3a1c09a8d87014a35cc0288d6b03ae01c40028d7d009e1c7c01080270022063c7b481b702e606143ac8539098e13446ba83311b06076413a80bb0c2618946bf8379082214a4295418f80a235ac0108011088602ec0688d531e0635ba03ece87026a361c0528d7300a2060c4f38d6b03ae00146be80d5002202e416882cb1af235d4192833700fa05cc0cb844b0a52360c2c08f39093e3cba09ac0a51ae601446b581d7000a35f438f85c9089a073c0ed8d771d0e063c19281351af1076e0e780b9000a35f40528d730b9201446b581d701aa004415f82c31aea35e40fe8e39066e0c9433584c7099a1f946c18d810f221d647898196839f00146be80a51ae617240288d6b039e0c7c0c441cf80a235ac0528d73063e063e0028d7d089a01446b581d70e3e01c402787690fc21a8c74680a51ae617241224189800a35f40288d6b01aa008400880bd017611542288d830fb635fa052c027014a06247438f1b1aed0626052818900a235ac0c782c7059a35d46bc831d02e5063e052874c831300146be8027089a1f2c6c340a5804e31bc05240eb869e2b22052c027014a3a1c72340a580a235ac6bc80a51b0a17546c380c3009e00146be844d03ae1c7c03887a90f0a035478c84c701d613346c084d11b06009c0b98d75030a0cc413687a30c7232fc0088df2830b01446b5807103ae1c7c0278b9882e701446b5807103ae1c7c027873881d7075c71f40a59af2060c00280511ad6008400885ed01d60b3c05284430176034c0688d6f1aee354c078c155055d02960288005030617b407582cf109235ac0eb8071009e1c7c06a80a51c3a030c3b140eb93ce36bc2f086b901e10316028831f1ad5001600280511ad603ac062413585860b246bb8d751d0e2092075c13501d601446b5804f004e177c2ec871d180e091c6c38d851aee35d416686751d0e35e40ee8d23026f3ac46094135826a0f7c6a9413580a235ac0ad8135013a07c209ac44301aa02840288d6b0e9639e409a84c7000a00441ed83dd1b0236142658d83026635dc09b847f0afd04de3a98eb10e963a0c04e844301d604dc6b985df0fd104de07585bb000a01446b5802100220c9477c8d791a0635d2099c0511ad60084008817281d701446b580d5005204cc0c484c707b60f7c6a9815d01d6028404e81351d3e04da075c02902660f7c6a983d31af600d41ed805102ba06242638d6b01aa03ac6c181df026a38746e040eb826600140288d6b004200440758d7702e721840698d79057a0c946b940eb87be354c0288d6b1d0e054401481330312131c0288d6b0e3e03540b9813501d606320b9c0511ce904ce00280511ad6009c05c8249018b0c7c6b9400588a601440998e1d0ea20f7c6a980051ae603146bb817302ba0f545d48d7a82e73a1c0f8413787b60f4c0b940c5804e004409b82c10bf20312002c3df1aa604cc70e87510eea3a3438f8185000a35dc04e8136800b1c7c002417382ba05ca002c00500c506165d38005800a08f2099c0511ad604cc0a8c1d11add04ce0288d6b01aa04cc0a88e7a82b323240c2415187c605646b7413780a235ac06a8137058a0b0416182bf1b0e35cc6bc8d7507b60f746c285c11aae3a341ef87751aa6057453641499d46355a09bc0511ad61c7c06a8021002202ec70480bd1aa635bc0aa81d102662b24075ce1d00022cb2062cd051b0d030e0288e4080fb1dfc09b88e680a31c7c06a802918da31ac07380e901d635b40388151031e030c6c382c505a20b2c1678d771af235d46b98e87066e014403e80c51afa21b46c186211afe223422389f8818b05440618d87059e35cc1688d79059635d434981510186) (ReplayFast.packedGroup 6 0x200a010c0031d0e014c6a980110176115c6c3876700fd000e6bb8063000636146be80131b0e00846b983e91af60dd422687fd164607f46b882111ae900860108011057900866be8003004202e46c280531aa6004c34884511b0e0bac6bf8065006a0fa46bd406584ee03146b980651ae208446ba86150f9d0316061874b1e661c7460381f88187014c6a98f271add01961bc8b2280c7000c0c94021804235cc0018d850026361c2e4842a804316ec7b64003800616ec15b8003002217042e28d871afa0b144084003800601640298d531ae6015c6b5815b063e05dc44140038042361c2f680531aa6004403180031ae6179415d80d907fe02ec6ba80c305863be46bc8e830e9607c40a680c51ad605740ee83251cde0562001c0630042361c0298d53000a004415e83cb1afa11446bf837919f21f843aa8f5d1ae200cc06e8065000605340a1406380c60ada06ec0531aa600cc5d584511afd018e0108d8700a6354c00882bb01b20ffc05d8d7501860b0c77c8d791d061d2c0318d7d089a095a031c0531aa607c4031814d006a03146bd83d502b9036615d80531aa6004405c844301b2095c1bd40d980a6036202ac4c70295014e06880531b0e015400880dd08ae02ec168836881bb014c6c3805500430044010405387ee361402985bf05b1014e1ef83eb00a6037462a8d7081bb0f7c6be844d07d635ec1ba83bd0fbe3a340298d7301a2015400885fb1aee037477c8d7481bb0ffc15f829108da0baa029c053049e35d47b68f631aee0a7c6b882791401014e1ef8d7d089a0fdc1f58d7b06ea0ef477480530c9235bc02a80050022179406e803f040e00b42cc86691ad63d746038e6903a235dc6ba8d791d0e0ad206ec64907ee0f7c2f283eb183e301c1fb8d8507d636746b883df1afa11346bd8375077a1f6477f80d1002235d46f081fb057a0b04228846d1afe0bac13b81cc81af3a1c0fa40d58baa2f9205fc3850f6502966908d70813b38bc6ba409b9d0e00140088f2103e205340a1815c813335ac0ee87e280bb16442db40139b0a1a0c22b80131ae6026402e40139b0a0fcc1fb81811ade004c6bb8d53000a0044719831f0fa1026605585d50cdd01b605f8d5280bb00441678ec08027361400985d31afa17546b983f71aa616ec1f48d7b00223d546b580570041004e22b8d850d0613c2001ce871aee004402e80c3020235f404e809b1ad639d400184d11b0601b402c8d730b8a0c7c1208242800739d46b58e871aee004402e80c3020235f404e80990136000c6c1806d00b235cc2e280131c160ef2001ce751ad63a1c6bb801100ba030c0808d7d013a000c05282d500b217146b940038fba1f8470e875500063c42061cd531d0e35dc04e800500220b1416082bf1b0e35cc6ba85c11df21e643f080c31afa33e4444824106ea131c0a68d7b028a0f9c0ae40c39aa63a1c6bb82c11ae60b146c385c1057e35d477c8e830e960b0c6bc80c3018a053403280351ca90316002801110ca0512061cd6b1d0e35dc1608d73058a361c2e082bf1aea3be4741874b0f2a38741618d7902b6202c001c00300c9029600880bd1d0e35dc12c8d87020202ec6be845119f20de46bf40a39e66004416680a51aea18540518d7d1db235c467d81011aed0296224824f1d6e16ec2ec8e451af9028e7998615014633ec7348d70814711241bc8eb71aee3db42dd83bc80fb38046b7405187a635ec01a83dd1b0a114c02d8011017604043a080bd1aee3ef40318d6f0cea184c3a587530f3a3ac416b87e71af1013e0068d83089635f41ed8d6f1aa605540978179123100860698258801b354c04e80a101460084008800d058a01b2010c0591c3500366b78d531aee013c6b980211aa6003407840219ade354c0278d730886004400680bb00a200843f58d7f088a35f42ef848110550086008800d01ae35b4010833106cd01460088dde809f027405080a30071008605084430afe3b3426385291d7a1f4a006c2cf05a235cc7818d78800b00a40028d7d00fa35b40068443089611146c18d7f0a8e108423887ea801b013c0068d83018a361c05280c3004201446b5871f01aa35bc0e88184818b00146be81351ae617240068d83009e030c01080511ad61c7c0a8800e809f008409a8d73000a35f40288d6b0e3e013c06e80c51b0e17246e38d79059235d477c87990fc2346c6528d7f0af635ea06ec0b9004204d46b9800d1b0600146be80511ad6035404c8e871aee04cc16282bf0276361c6ba87750b9206e2062c021026a35cc0288d6b0e3e035416882cb1af235d40ee832501b9013e01081351ae600346c1807d1ada01446b5871f01aa151c6bf8075009e03146c382d11af207740ff40c5809e01f46b6800d1b06151c6bf8529004204d46b980051afa01446b5871f0b92371c2b28d790c2a0b246ba404f817200840068d8300a235ac06a80991d0e35dc09982c5057e04ec6c38d750ede14e40624021826a35cc0068d83000a35f40288d6b0022131c2668d8100423a1c0618d770172160c09982c5057e15e46c38d750b92355c77880c4804301446b5815100a235ac09a8d73063e01446b584c70e3e035409c80211b0e02940754021827204d46b980051afa01446b5804f0e3e17240108eef1dd23ca41224021801a360c03e8d6d0042004403a8d7f08b6151c29580ba8273))) (q (q (ReplayFast.packedGroup 6 0x146c64c42058d5e31120ffc3d30bc907f63658e2882b318fc1728159119507560ea8d9e83f7045c1d584c083f31b1463341f58e6e339463c41f3873212f20f8c55b0e8507861e686eb092613a20efcbe306e10776663843718b9076e3228eb883b30d6c3a741d78d963a2a0eacf7f0b49074e07f84b883a3074461e8651187d0746326864f1875073e37584ee839b15d442c41bb86b601ec2af8de7051d06e623e8526836f0e9462c41b18c5e185c165866e82c3058433b41ab8c9e0192036c55700d9065e46e8d548327163c565418f89de037c28e418d85e20d44187418983462bca0c3c25b1c49009620280250c310616064817682e718dc75c405d8c6a01720b5c2f51099058e00a86b917d105761748d6882b308cc11b863f1ee505561ad83551585054636288f4829706ac0d881e70a95052600e80270249051639b8eb8827719344664139838e01040e2413784aa2efa09ac0e51f1d04ce3998c52825f186c6a3833a820316c4433859315e903c667e8d3481d73184115805481bb03840d640db80823f4206cc041011d035e25184a11bf1031e39980a0818b18dc77240c3805609b413982cb1e4502fe2cf8014817b009c00d8234814b18e413382a4814708bc65140a18e0a330a04ec65d10a1026e2da86bb062d02661c985a4812f163c30085fe81070f34770407f8052007c091407d80fa36ac0ad8d6280fb05a40ab8d5c80e3085c2c689ce80db101443e853e80cf1c1464d825280cb17bc2c48677108a1692031cc211ab1016e2828c9080b30d6c7f3405786b601ec2af8f7c80ab190c2db40538e6a320a028cf6117a1013e12a82f506be0d4c19d404d8206328201cc4890726156c259403598e2119c1408bd8806707b42bf40218c72099c3174015883221a2009c22902420c5a008c6370c8a0022007cacf17e5003638b800b8882001e066808c800b199c337845d0c5d000e31b8b9a800300146b9800100060aac6f140058002001415c82b31af235d40038d6d0396344a003c0071ad6000c0298d531ade055405e80c6800300040298003001635fc6b7800d1afa001c6b580ab1aa6003c6b9847f00a2013c6c3400b800e35ac0298449088e002a007c0071ad6014c6a98155002235dc000800d1afa000c05e80ab002635c41038ed90d1236146c380bf001d004e0038d6b00a6354c0aa80111aee000c05e8fa9013a1d4c75880111aee00040068d7d000602f412786530bb2396a008c0d30005003e00180bd037500360038d6b00a61134225800b9b0e00346c14001800e35ac0298d5302b6001c6b581510002003c6b98011000602f40298d53009a002c3be40118006001403980711aea35b41078d13010633d2007c0071ad6000c05e80531aa635bc0e880388003001c6b58003017a014c6a98d7903ba35bc0aa80011dd635ca000c0531aa60004005c0331ae2081c00180ab048d00060038d6b1af207740298d53009a000c05e8ed11af2001c6b580531aa6000400580c30e9639e40ad880a800f000c0698007001e35f426d80531aa635dc04d8789000e003c6be84e31b06136c6c08d7700a6354c6b7816b03aa035a007cd77002235cc1568007098e003c3a58eb71d06004c11f8015077d003e0298d531aee00446b98007098e000c05e800f1b061364173400f855a112c6f78003017a003a008c0050022050c0038003015631b463580211afa13842738ed68043053400180bd0156014c6a980210e963ea45a44021800e131c0108d83000602ac01a85bb049900d62258eb70781008602980051151001e00280110295000e01a80071afa016c00180211ae60ab40298d531d0e0134008845300aa02ec1658d7500e601647778f2100ad016602a80071afa016c229801101760b440318d7880ab361c0038d7d0006014c6a98e8707ba0f6c04d8d850f6606ea01ac0071afa016c00180211ae60ab40298d531d0e0044221805500b202640ae8d791a0635d40328d8707a635ec01a8f9d07ba1d2c6c28e830b823be2032c0651b06000c0108d73055a3a1c0298d5300aa016404c8d79000e35f402d883a80cb000c0108d73055a3a1c0298d5300aa016404c8d79000e35f402d8011089e111c6c38d7f05a23b1a02cc007102d0156002801100aa050a02bcba91ca901560038d7d00b6014c6a98003004235cc7438005002205340a584e31b06113c2238d871afe3b1c0f8840105960d02003c0050022015c050805900aa001a02bc0211ae6004c00182ad00a6354c743825680271724009400780b2015c0328445000e35fa032c003004235cc1568e87001f003c0b180138b8a004c6c3400780223b1c00180211ae60ab40298d531d0e025c6c38013059617146ba8ef90f323a0c3f0874b077e001c5d34059800600846b9805300d900860108003058e35d403982cd1af20b3c6c382a91d0e014c6a980590cea36141ee83e91afa35ec22680351696018e0e98d6e80b30b1c6ba82cd1af23a1c02c80630f5e304a031c0731d0e014c6a9804d00f901661678d87058e35d40298d531d0e11346be83d31af62ea409b8752804301640088ec71afe018c0108d7c80c7016400880da80430164008802100ce360a010c44500ea01640018e8700a6354c0108d850026361c15880631dda2d2c2dd80330149018e0298d53000a00440f081df1af235ac05181430e96) (ReplayFast.packedGroup 6 0xeea3cac51303e90c1624484f7060a27542c38f24860b1b0418247938c860c8a3c8c9cb17e11e3e58f8a19080a2cda3a0c4690e811e263838c848f0b297c2f98a628eff029c3bec36d098e16123baca490abe259a3b9c55b12c91dbe50b85f314351db62da86b909791dae2f685b501361da62c985950c611d9e32182b68ecb02d43b1c0a905d51d6648e85f312411d5605580b909091d061548aa48cd3006c1da86690e811d4e31884c28cd317b41d086cb0b621ae435986ad0cd11d4608584c28e9b17b404a85490b61028639a80a08d231a4452d474b866e3b823a1cfd705451d062f685b90b660ed42a4473f8726054239cc35901fe07e2313c51b195e189c66342358056007c11a472392b6305222dcf4908b61c72390c19d1d51073624d81cc8e3f358448d468b8d160d5c1a889f48e3b125468346a38e6a0dc2349c7350bda0ba469980ba8d23156c526468b94120d4c4f8408581520212344c46d090202ea19cc33914b518c609086308d0319d425f84bd073a0aa233ac49708d20aa41d884c48ce3157c488466b995612fa334c2170985199632f83cb0bc9198e0f680ba82bf1a7c0af46579a3a0dc2329c50703e918c6086802c8adb16142b6847a8c4f0e6415446258a4207d2310c55d13b5186e25d8e24893b12742c1461581c20492006c4170019184e20f802089ff13f429f418d8d8223143a781511c7a168c0c642b389fe0aca2ffc4ff0b0917ee0538c790f9a3a240f28477116d0b5e08883190f9a0b5c0c0417782220c643e682d702ed17e604581c68baf095446f433d86be376c3e18e530ac20cf40c18f488317062c2ac85d68bbf095409d45db980e178a2ecc64d08a5175e3ae87c31e8117562cb8d0083eb07d413c45d38cc6199405d45d18d86350a2e5c0e30fa9172640987731199171e24985828b83130c0118499092e08a4111802c8b7f07940e2414982920c5a071c1ad01ba02f465140198032038a1b0c01906c10df600c837c868300641a042178032085a154c01905510ade00c82b68423006410841f5803207d206bc01901ad03ae00c80ea826b006409a4583803225320aec01902b9027600c809c8af700647634579803233fa2bac0191a89159600c8d908a930064630453f8032230229cc0190c6114de00c8bde8a5700644a3452780322002282c019106513f600c868089df00643c744e780321fb2271c0190f59138600c874089bb006434544db80322d1226cc0191709134600c8aaa899b006456b409580320252265c0191a05092600c8248898f0064430433380320cca174c01905d112ee00c87ee897300646fc44b3803237ea05dc019017511ee00c8dde805b0064016446980323752231c0191bad11863228c8283b7122427b88b882e7076c0b985a883ab0e4c0ea445f8d9e028222ec645198907c60f888f686ef0ddc6ff44598c8a022c15244538e8e2bdc33c437786ee2072227c07b037d0d16225834517d11136231814e889718dc20c80150c5a165c41f41af98ee22f435c8419002a06bc2a7444980320d045c3802c888f1afc1bfc01906fd111604c8f7f0071110e31c871a8857067c3cf4411873a12f2057c01902361fea00cc0af0032227c208851f030d104644f80af0822225a214c5ef1789006644f80af0a3e00620b4c1250629006657c8897015e1cc400c415b9abe05a46d6415782b6055c6b243ff8456190c40440af9156227c21480ae816318dc64240af91360cac44040a78e6e0dc2011c3ff062d006605780b1014e00640118c8306e20a6c21582ea887718e431544358c7a014a215c1fd046910a62908af88823148c57c440b89f2367a200c52908410ffe35e84c287cb022c32282a687c70be44a543dd823e22cc26143d58c7e320a1e1c5890bde16921e0c26b06990efe4c08aa906b6265a1dec4951bb10eee4c3835915590e561a98355131102ce35d86b10d6e1af42f380b31b5d061667b8184870b2ac41ad89a086fb11a442340e38d9a038c25d821686f7165410385b286f3275c2b189d2851f158c14743778f2624ba03ac55f05bd01ce36186c517f101be039806f00ea365a1bac51309890d866ea84c2869f156c1c984348683128c250802c867313dc53343379eba39a41b442b9857206c2033c0671e9d0c962ab858d0c9614ea18fc02108ba2baa18ec35506a2267a189c55f12d50c3631c859f04ca18aa173cda718650b6e4e8855d0ab6272216cc59d083e18a216bc03f129d0b5616a82d7127a13dc49942d789f213f45bb42d592622d8427d8b6c859b02d405481e9114d0b2e1868f45097d0b1e35886bb0bc501fe0ee8c5d0a36108c03f87a48007106400142c599821ae456f42bf8a36333215ec51b19910aee22e8420857319945cd42b793063e1a15ac3dd1b650ace24984bc8563376c68842af8d8a1b1c50642ad87ce0f4c77942ab8ad21612074c0e91c910aa6083811700590a3e2ab8c9c848b009c12242398b4208e20fdc51b03f509fe39b8aa284f31cdc2c24275852a10ea0b8c171180509c63828c0884bb0b945f7425b88ba2ce212cc63f1195095e31a886684a718cc644424f9b9e32f2126c55d119d092628b8ac4848b006c43142438dba09fa120c329084908fe2a48fb6847b124c709854b0359085e0238e568423079468141878e62061a0eac5890be213dc0ea420f8226)) (q (ReplayFast.packedGroup 6 0x286a3bacfa7160d19964b6855f149d069635186650bda190c665846b08e211fc3b985f301ea06943ba867116b506962f986430d8217b450c8a1712be281c2c7864d056e34c450484fd03491dd62f683290da625845128a2306b20c123b9c0170d26286a3a8c35503151d163b787391f4d199600b86a30cca13cc54287398be62d6a332c0170d4617b43aa86610cca1dbc36a85f315b11b5600b8a848ccb190c4c1858f0cc91a8e35186d5002e1bbc67346d58bea2b32351c0170dde339c349c0171f4d1a1e5f8855d13c1176e35c86af117e176a338c3cd1306163c45080828cdb060406f817e8cd3354405d4665848e0ad42f2407f98ba114403f466188ae19b2310c3a917ed186e1d58047098907ce28d84bf0a3607cc15442818bda0ffa0d3c1a70c36153c35e82808c37069c2a841a58052006c29f84d904be069405d45fd8452045465145f785f2186c64f40178f9a005a2e5c6a9016514761ed838e871717c41c5433f85ea0cfa1c5c91d065628b21b9c6d91631014e36a87e2802f014c1b980170c762bf41d486690d721d442a4401788fa0dcc029863b0bda005c2dd88e10a4e089c3a680290a09005e1b9851d0d96014c31d8ab9002e0e2a2ddc6bb05f60bf42d1c09518b10e2e348838a8a3b0dcc0db86b3062d0dce23e83728963246c1958a2a891b28fc2f88a4087433ef421b83fa80a711f42f6837300a60ea45fb8afd0b2a1aec35c863b0bda0e843e9823103f61f6a029c0530e6a1c2400b81fd096110fe4b0835b13e510b626b82f90b95014e37a801708e60dcc21684810c7617b4404822f044e1d3401485370e7a014c359843f07ce3162216cfdd07171b043f3838b145a28bc50f885513e50dce00b84b0869f258c1ad89f481d3384c1b94017802e03a41a783dd823e0f74201c31507560e64273438b87160d4c1a88a9c87172ac41ab8afa869f005c0748473069d0dce37583cd0a02124c0c788c6869f06143ed43178c763192189cb250ab62c5a074c47d01d10b865aa855b16c905760e6849b0d3e1e02074c473002e00240ae80e9091a1c8439a82e101723932170c3130e6a17b417480bb05c215fc3308fbd0a961abc35c8d3f0bc50c4e1e6846d05c31cd42f682e90176198469f85e481d311f407442d78d7a0bf428e411b9c4a0c6408d84e6858f02bc18b417783da07a427540e988e6005c004815d01d211b431d86930bda17f4602839b1dee05dc0ccc227097202bc0cc41778b1e18ec15a8c050bfa0eb439a823106f634bc2f240e9802e00240bb868b01d20a2c0c6c9f306a6287a0bbc01702ee06320aec0ab015202b41b3815c81d31cd407441778e6a250c074ccd902ee0b5c1b6850f01d10a2e1958918831b11cc00b80090dea1f9c5178a1f144628845038a2b031a0c2c1c541d389ce02bc18a40fd8626293200bc01701fa0a2c66a847303a60cac3388902851703f423980f481fb03f42fe80170c76301411385ed0e6a1eb40ff87351a5d07de7128315017a315a07ec6a3002e03f417081f70f52258a0fbc0fd12c21b043ae87c312e22574027896281fb005c0fb80fd06b60d544fa8735069e0b1c1b840fd8d46005c0fb847301fa0d3c1698cd504360b1c360875d0eae0dcc14589f5067a062c471428b8d8206ec145840304aa294a201c32b127d0d3e36785ed1c4a0c6417d80b3079218c2170c2f9058e3892137c0b504de059a163c2e10bda3d74620866502ce0ba20a4c2fb029107de35180170bda07dc05e8f5d0cca0ba4166868711b20b1c2f2831507be011c0bf812483ef0b8436785ed1c4a1af435b86b11dae1a1c163416786ca311a07ec47d145101be1ad8355153d011619480fc806303fc1ac874f0e7238f401840178b76059c45284f308da17f4602842d07220eb4022819704623dac0fb806f002e06fe07e81bf069e0ca44c8434f8abe0ca458941bf8aba156c194898e81fb03f45a8855f134903f62ae855b134503d63ba855d0ee5005e0df85a10ce6005a041c6eb0105005e2fb8827069e1b041948a1912be22545058a0d00f60164000840301ea03f400b434f92c2281c51187b51441059e1a7816689a718845f5434f83a611cc194895f0abe282a146c7b114b5074e4b0855f08e628820b3c167037f27cc19489f082cf1bd40b387d90fd2059c23981d30a361d143f482330d820a341948a1912be282c03d870f0ec2364c3c187870b4610cc1fe8405142212540df8cae83a7134c3608329142a257c505807b069d059e2398a2f0dea1f4436087e90e9e1fe43db823302ce288c28d874512c2281c5158a21043e01ec6c9416783a63c7c4d681671345074e5038a2b14420e4c0e947eb920a262a3f4c35706b6257a3f3c32914251f961ab835b13151f8e36b86d916e51f86500835b12dd17fe2b485fe865b0cb449c47438e860a820dfc55101e6060c0df47df8e3a32ba0c2ce130226072c0c281c48b8f1b342e3405b8552016a3eec55f0ab22d4a3edc7d10fb30ca447747d38c620c523e8c8eb140d1f3e36987268f9725cc1ad8a028f33142c0fa43bb87761e641ad899c8f6b01ec07f80008f672d8c2ab8b508f6315744b547af93aa054424480ff15fd10f605a836508791eb67ae8d33048d1eae1ad835713191ea61aa835312b91e96195891a8f470e7c6cd47a18086011c0e5479d875e366a3ccc30306ae) (q (ReplayFast.packedGroup 6 0x126c078419f8aae14ea0cac639111d06363638b1a82d3170c12741498a0a046a0a3c459076e2392096c5591629040e5f38ab3028d03be1aa89788193047c64840b3920e13ec4db40978e3a108c05b812d08b500c60188c8a80d31c1c24d8582808b19344218877171a19e2018c3ab073218c42348c1c802f005c059806900620a043a24031816601a432185ed0b1e336c77a82b7006201140cf8301069a0a5421587da808b17b4059806919b619c4321858f056e00c404b80ef0089025e39b809702060322077ca1306a228f2034c0b3008a005c2f6806900621a2c077876f06ae0652077c0090c4a025e3ca809680d302cc022801700d206541ad83bb0f0204a400b80b300d201140ca835b07761e042f98a2d06561d62034c0b30a62134c279858f008a005c2f6814900d21e0471281c3062a089c3ea843d020a1d3404a802d01de037438b83c9071e106c32b41498166005c2f681490e6e0e220a4c045029200240c6832b12120d4c4874149816614c426980450386072419b814915e609bc0d4816884df01140e180b30a62134c0e483370292076e579826f01ba0c520e4c045051610fa0e1c7a9069d065650185f3140102ce00b86ef016628c40e180b30dde005c62784ff00d204a209ac4fd032902ce27f8625016617d427f80170dde28ac39c8c4e808b072431285db0be601140ed832d03b600c402281c9026a17b423c809683b701142ed85f3145a17b40228135002e072423c853109e61b045118a2109a6156c3a7852f03b6289223cc3370fa10cb61968b048393011451441358bb617d45158045826a005c37781c3008a33543c14045808a04d400b86ef038502ce2fa81c8808b1dac23c8783016601123c1c5db0bea04d43d2428f8a0e0a3a3b5c479026a176c2fa80170e730cac034891a88f304d400b8c42826b04d4110873908f217b41d48c1f026a14c4113846917a60a2a0a4c22702911c8605487208e7304d411084790a62134c09a828b19b2011229ec083110a31ea23cc5db0be62a0409ac7950c4a11e409a80310bda025a23cc1350e72176a09ac135066f0ea44118c8b0ed6073e0868497097104d600b81350f02176c0e7833709e61ee42ad8478866f17cc00b87850aaa156c53b8a510c821e220e7c6d90bb61b043ae8ddb0656073c48f41358db2176c2f98017026a0cdc1dd878518c621dc54881cf8a7a31e209ac017026a03d427983bb0aba1e1209ac6c10e9e0cac3ac89130a62134c0ed8e25062a24541138125026a141c1e680df039d070e1948ce68167044436785ed19b20c6405984d3079a00fc02181c28f0317b40888cd906320ffc17d82fd045e1d3438b836d06e2072c1618bc08bb7005c2ed8a848ee7046470245db8c4a176a064c5210b0a11c40e581c519ee079c0bc8f5303ae032236ac1ed1d1104a6518832b1241025e27980a70daa3bd404b8cef0396071c07081288dab255c3d086a3853233b21c4ccdb0d4503be077838909711a8e1b8846398f20b0c06982ea871300ac1c484628d270f9c13c4687874a366c32086b31905176e00b8a310656005c49044bb828e2f9c24c84be83c314040f04337802e00c402280698a4231e405382c300d205fc123813f08f501a663c80a7058617b403484d3062a389419b85db00d60f2425d82ea8bb719842f24247909e07a40bf4045806217b427f853109a6011463d82470105011601884ff0a62134c02286c1062a03cc3a787f914ce12d452d44d38d9e17b426942cf8db22892123c2cf048e089c7124531845e025a27fc6d50bea29fa269c0b30792139a1ddc9730be625ba147c49b0ad21fca037c06f12ee0d4c4c64221930a284a022c0171fba011434384f30bea134a03fcf3d0375011634385f317da15744ee40318d4600c400b84f30e8900c635180170062011403f81a5834a25942ab8968834b157c2ac8a4a808b00c402281a51322156c4c741a58aba157c5894045808a00c60d280170d4600c403f82210be60a3c3d681a50d460ea400b85ed08fe11ac2898c8b0eda186c34587e11cc6176c27f428f87521b043ae8ddb100a0a3c1948a190df22554507856314210a3e1d486f9144a289c510828f145d088600b86a3006201fc0d286c107761a4c5568b1f133a1e3c110407f8752125403f8c8b1b622242018c1a50f0611fc23580310a621cdc3b9897706a61e043d547738e6e0d6c1aa8781153d14c61ac899880631b043b980310eae1d1c3ae8ddb14321b4c298430585a63aba018c3290bda005c35180310a5e1dcc2f98305171d14be63d8083059e1982182c6c10eae1d1c326867b05a61b4c360875d1bb614bc667403186521b4c3c187730d461b042f6875d1bb600c44d289a713620c144aa87eb0e2e158467440318da617cc2f687af16d22dd427b80308f5f1b043ab87470eba376c298c64d199e14c433d4783834a1e0c3d6c7ad154e0d6c4ca47ad86b225aa3c1c783002e1d5433087730be61a8c2f6832914321eb463d8b3c8f5b1b6459287ad09ee2cba3d6c6c10eae1d1c3b0878b0eba376c3268ccf0cf60d741698b2f167a367c7578f008f070694580878306b21f944bc4783802e1d5433087730be61a8c2f6878318f62e0a3c1cb6513561b043b0878b01fe12d45b840318d821d843c587af01fe00c41c884b50436307c5b9478189fa0db23bac7750652) (ReplayFast.packedGroup 6 0xd7c6538d3704a219243f0862b0c66313a254c0f30d821d3c25487b70ff21f4c511853114411f4e46284f50d820cac1af8f0b0ac21fcc27483c7020a244c488880f1239177618c8cd502421772254c83d14790b660e186c10cca28fc51589ff12da12c4387835f1a52062c69881050f360cec5458a750c92094416c438b802e17b424687e314890cf62f68f61002d0b6e712838b0b760cf403982db0c3a055417d82ed0e1e1d843cd878b107e0c640798833107a041461589e3171234c41af8ca70c923c34128894905b212a43e984890ffa12da419c07305b61d843c58832907f0b6c5d98ba3174a2e7c1c984891c850cf62dd838b1c4a0bec35e803115760554523833d0d862a3a19ec61d0eba2e2419e835f12923c3225ac35f1a6d0e2e71286cf0da60e2c2dd84b5063204543b7883d100a070c626801709a60284621483d88fa20ee39b86748edf18947ee44b58716387c712438b8b760e2c258883b063203cc07a80398d821d3c3fc84b506561e9451182d50072289225ac913096a24521c5c6d30d82389417d86bd00620e2c07e883b06321d7c090885709a613ec37b438b9c4a16ec35e82fb006212c407e883b07161dba41dc81101de0d5436b476f89f61dba2ddc5bb1c4920e62db87170ce916ee35d82fd05f602542db87170b7619d2419c97514e2299473e8922888f1c14223482d8c162fda10cc2190d7d20ae01e880a8433086423443b5876a13a227dc4fb150d01ee4ba8a5700f62812227c0fd13fa25ac526835b089d209e5bd8178904b1fac6514105820a045401645c98b9237fa40ccaf30fae3762071c2f9069a24b40714335900e20bc3af833518011a8e088831906e2072c02186a283ab2a340ea8a54900323f44004335866a37aa36bc32b12050e164b58355147903be1c2835301dd15662ac89d90aae27222acc55f0ab22f32167c6d7059d205e2c5858d151120064008a3e8497092c7b18cdc9023287c195890e8d3b005c37b885d0e8e215c360875f16ba1a744b78d0b12e5203e1c98d3c901b0b54626880d06aa268a406c1f1189a0d544d241d594c629bc0ea8a92900328dc5208a3903aa28d2370c80116ee1b845c848018dc61b94608442b802e2002003c42b000d168e11385a28f1318d4125878906f513ee53384fb1231195e32b85590aba2962405c47f0e79201619c8a868b4715242d148038bda095c00b480183861dba3fecbf307262f520aec6eb079a05723fdc26707751fc64e684408fdf23ec3a7478d8d861e32201c5010926100c26047ed878a00b23f5c195008202923f4c6f710ae1fdc40a843119be303c5ee803917f506e60dc83fa813b027431543c586820f12061c37f018600b22e7c5890b9d1f962ad8ba0801b0484318863700191f8e32c87e18b2e30320b1c2510306058a3eec6c31a791f6657980dd0faf02d44a0439f873e00b23dac3931f020262298c3930a62026216bc6b1079a0b5a3d8c3990c611d1609087d08cdf1f5c42742e785ce369c3da44a997fa1d145d141518eae05444ea87770951107e2ce80c381861ec2056c0ab015a19ba1e2c41f071d0e1e1c383c503610a866c682a08fa72e9449b8ae08fa311a401847b98e0a203a1cec6c31c290036382839d001a34221a4c8e910320d223dac64f18591ece0e88eaa8f63105c43447af8a020e643d6c3c707f51eae1c980588bbb389418c83010a02216a0e9c29f054e18e46e5411b8236088c11481d2872b105c2ee4155872a05544de47858f0a2e52160c2c11dad1ea605c80ad05d50ba62b8856f05d102be26b8366813716d404d85950b2602ba3d2c32b14411e8e7a78ebf1cda3f5a098c923026228ca3c7c63708811e2660380d516691e1661c89ef17761e14612443d887a10b23c2c6c30ea10016002862a8f071cc41b84781976a3a020adc6b103ed055e0ab815a8edf014c626476b848e0db23b4cf5d1cd20daa3b1c029003e04922f2c85b063116662cc85e51cca0e3a3acc29115c90126024804b063105863268160826304c4538474d94ae101453e440b8dba333c43b87f708151d1612a8ada8e7302e478b403383da00cc05c83668e3b389418a80471c0d1a764b88355148519d61b8836d1d120b0c3b14007800e3652266c5570abe275a003c3af0c8224a457a804306c23624003412d899a157c09646718ce2157c2ab897e8ce325ec2ac8ac68caf25a42aa89668c4315642ab89c08be71f744d185571351176e34e87b28b8726ac2ac8b78828f051c75945a586be2d3a29ec8150fee14ee2d285318d3212da27bc4f703e1149e11583b28a0b180429e43b5916a13aa1d9c6411c4a1aec17e82fb0b6e0e7c1d9802c804724a401183b509c513fe60a855913b513364c785571325044e089841b055111e61158cb71c4a0e6c1d684e688b7362433a8cc088570ebc654441b85fe098c1ddc34d125a03721dbc35f1a31073e1628cc1075e073c262401384560ea4009438989ce38921a7c11d0216152219bce69180e311a196c6b105ad0c0635882d7078e139a15bc6430b661aec15b414784360e440a342b791c2149a075cadf0ed23652009ce9d01d6015435d801285171c1c4074281849e1332137c60b0c41020e300808281631c14058424580520912127c5930f4501ce36080728393125c49240718ca201c202cc55f00b10406320810081e3))))) (q (q (q (ReplayFast.packedGroup 6 0x65609980310436067c1a78194833f00c401d82350e6e031c10d8bd709ea065430d894f1e96139c70b8391198e0eec33a41959c2e0e4c5114181993e343417c83ba818f00ec01881330436031c09f87cd087d04e666f82b1102504ce2af8960818f1b3c0634041907a3434071403b807601042fa813300623e9c3e68232826701042f8801700621bbc2f68ce704ba08ca020c1390abe00c410d804102660d64194813f85be28ba099c04114320884018821b1bfe20543698737008a04ca020c1390abe00c410d86c100820d641948bd71c2e0e743a784f507220e4c34d8e3d061e03cc2628a2280830884018819503021cdc018819f142e165c7b287db00821da46aa80a70a1605ec171813f0ba62f820cfc2330061065639b8031043610a4099c031046604cc3ba4181869e08ca09ccfab12bd04ae1fe82510c5d02962b1819e80bf0e4c25b4031805e017c0188a7e80bf017c26b80a500620e12052c05f05b20cf40524115825233545b540af8252335453140a58062017c71282fb0d621af426b831901fa250c66a86ef145228f446287d31009017e01882208077282c1948a20807336f426485cc806300bc377847d006200e4627811505b20cf42584039806211f401783cf0bea1dd2018c039049200e4018802f0076017c3678e25014e31e429086bd0d6e1ac435d824705820f7c1fb85e680bf0f3c020c04106520b3c5108a2509ee288a020ca0d14162e2c38081f080771cdc01c836d0a1600c41e68177014e1cdc1b682c308f500e6018802f0fb612c4712831909ae0bec079881102561d1437786d301ea00e41aa86d7101900c623e802f0d8200ec71284d705b21af417d80310082029c63c85210ede0b4c16e835d015e07b40f484ed03aa19f465d88411bb620045a7835512dd010671286bd09ae0bec01886bb0da60b6418c86cf08fa1cdc2f287631022010407a805f15421a7441484f50ef9017e31c8d4b1bfa185c22b81b0807711f439b86c10fb61dd401d805f04fe029409c8329145a258451785f30c960d646a441398e6e11f401d818080bf00ec23e802f0d8206fc02f8138830307bc3ba403b8fb6092401d40a58a2e17fc66383eb0cdd00ee01786c1037e00ec02fc329144628845168a2b0952258201dc4ab0fb6029c16e82e30e6e0db40df847d0eea00bc3608a1506e613d401d873700be210c0ef403b8fd60654052803b0301017e02f83810e7221bc1c9817b01e614f21b9c47d0eea1cdc1b986f710ba1d1c0ef44ab88fa06fc39b84ab0386029c1b6847f8f5211fc27e44ab8eea029c16986c1197512a61ac880e85b31bbc26b82d889331c1c21a44918c0a1f8a15bc22b056d104624b8410891b1b0c6a0442b8c0214ba213c6010e95108639b8686868b0d140d740718db601c21f6c1c7039603840d94381931e2d74585419f8922067a010c021063e10821a7c6cd0c3d0cf601785f10bea005c2f686cf0d82209413e80fd150a2bbc3248659091a25bc6988a2c84fb005c31c86c108fa0bb45188973148a1d4453d4273938e2d745ce425d95de196450b42198c72099c575892d0ba6001208ac3191c4a045426941758d9e0282096c9ff0bea280a095c50705ad036e39b8f50812f1f7c6578cc70702025a037c6cb0b661acc38d40538d821b4c69b402f843200bc0378a28805f01bc029812b01b6190c1d9833d0d96029c39b8c7903ea0c8c176814505a63ddc74484f5084e1dd40e281ed04ba04b40ba802e843301bc09586430d961c141918a2880df0ecc3f3832907660cf4037826f0273286463c81f506ba13d468c8774825704e40958a2882730ecc3f3812b8f2a04aa096c1ef095624ea095c26f067a0ecc029806f025604b40fa84f50e6e20ec09c85db04fa086413981ee84fb2c1c55f827386ae2312096c79506521b640fa84f50e6e20ec09c86f710ae1fdc40381ef025909be36587050c6a0c8a12ec57316f908662b98abc81b7301406d825c83df15cc50c412d966e2c7c595812d1431015602a834f15d904e600481a3038e04e467780a6825b300462f8d4e82571b2c19186b30b6e3d3c4688e6d1ded036e3058aef08ae07ba037c63b0d9631f4359828680a704ac1d9833d00de014c3ba8a2f01b628a2095c3b3067a0ca403780530eea286411080db8e6e15ca037c3b308fa0882029c3b300a601747b087db07e20fb40c0866d0255017e4c88b5d1619014e1d982210d96014c1d4826f1046144c6d88e6100ba322c663876d0d72180402a806f1eda04a424b86bd0d721abc13f811700be131c10c84d911f101be094873704fe1154037405380a609fc28b83a91b621db4059c3f70cdd01be1b781ed0b01014e39b83b3067a1b0406d84f50752208c6d8805d19161db466386b90d7a126430080550246014c00e87d900de23c450c812d0ebe0112037c06f06b20d4405940db87660cf41d488230a2636c402e8c8b01b61db466386b90d7a126430080550246014c00e86f7103209cc42e874717c609f4338842a876711e4163c4d7058d0e2e1f9827885b7180460f42c7871620b416d83b30d76164c2ca82c6876720e41c5c2db0736052216dc4d705b50bb639b8d4a85b71bbc1d982d985b616ec71283190d7a0bb435886bb05f6177407981c30d820b6407a84a9002e1bc437a85f5071614c4511873f144114c6387879b0bda) (ReplayFast.packedGroup 6 0x208443b8038834f11a40f94175811632840ba81c681db105c01640c781da1ae40634111804206bc0888735034e1a8c0d9c47d1285069e08881af00421b3c2d089b5037617ec4a14111835e00841ee86cf02221cdc63c81f506ba13d429081290f7e1b4c2fa8d1903e20a143dc8114822306bc01085a1037e04442fa801703aa04a2088c5a1035e06fc377802107ba1b3c4a181110e5608743518cd9038607540e5821b0e221af435886bb05f608a408d81b3053213d4379880506d20f1c1ae8739042630bc1da8be10ac21d240d341d582221cac3518cd90386072c38b86bb02360a546dc81d48367250c0df81af00420f742d081110e5633640e181b30a1e072c35e86b102360a641e3836909d20d7443941bf835e00842d081bb128506ce0d786d30452088c10d86cf0042044410e86a319b2072c38886bd0d621aec17e8299038a0da467b85bf00660d9c0d9821302f60b440ef81bf0fd1077e34f844883ab18e411482230222087466c811b03960bf40ca81c505320f140d98368838704443d0894e837f17ac1f085e28377044439580f11942253a0d7c7db0c4a08820d6c3f10ed5069e66f8dff1859067e747836c832b0f241c3417581c22542057c0af042d057e7cb895115e904fe31e87351c6d043e0f681e502bd03d63558c5a81e3043c28140ed8832119a063c7050832031445e81a3034e113205fc6370832031405f85d3036102fe20c819d0a9d02f60f6836705920b4468040af80563e5201dc13f0a55008601d8021035a02bc00b80b10bea2a12057c473004100ee0cf803b018e06b201dc03b0dde02bc0cf80bd100a08840d78a8312861b3c36185a112d629cc3a88a3d0e120be426b8c9f087a17f42fb821b077606541288a810ca2172205ec03b033e14d405786d30042383442e81ad150610c4626821b09ae070c32284730bb22a12057c03b0d8616840cf8221030206bc1c28a7312d6062c51e407592d20d5451d403b815e008401d89e900ea02f466a8cc9050a04a427a80ec817b008401d82bd0fb500ee05787070da600843778175007602fc26b8c9f0436011c23880f1100a2a1424d80f504360be436785a1017a3d2c2c18c4706ba349438c8a9081e31b4c2188a82817f1dd405f822081db383442e87470c9a19da05fc73703de15cc7d2403b82ea02bc01085a101da0be401d84d7193e34340fb8235017e0412076c175015e008411086370e6e0bb41b686a7068902be0ba8021035e06b407684a719aa01d466480af050a204427a83b681db067c0ba80ed070a0a3401086c30eae03c43228a850bb22a0a078c9fd150a09ec54140ed833e0a340d680210dde10640768805070a2312076c49b01e234d460d80ed062906be0cf8a28835b08840cfc471004105d6010849908ee088207ec73501f9054628d868080eb33242898074827f09ac29f412d84d60eea07ec41905161a9c352854b0aa203140f3865d06f903d617c846508ea13f46df8668810f099c625831f010e13f203ac419092a214c62e8be903ce2f6a01dc2671892112c0d740218b4200ec0108a4c807701d42fa802100761f34542403b807601d42fa801701ea129c0ba80ae81eb01d437a803b004203f42fa803104361b0407a8a6307261f2c0a840f582ea005a03ac021007601d4063ccd5128501d601d8031004203f40638075025a0d6c4fe821b0f9a2a0c5e38a8480eb00c410d8075027d031e01d802101ea00c407e821b1286031c1c282f904ce17dc64f859d0c260eea07ac12d0076008407a82f9193e3434079834d030603f436089fd089e0d6c63a412d804225aa07ac02101fa00c410d81c3018f385c1c98a5a8083197c1e58fce8043031c01085f508fa2952010c0c700761b3c0188737022a335463c80a706ba0b4c02080f50f9a0a4414d82ed0042294c2b98a548043067c32487cf0062086c360887710f620543a385a71daa161c01082728083148463c8737107a0d8c1b2856d008210b208ac7a51221031e377803b0d9e00c410d80c7002e17d423e8c4f0b2e045431c827d05da008208ac5f508fa25cc3608115025903be16980a6818f031c01d87370062086c360832b01de335428986d70c361f44111813380fe2422077c47d00761cdc0778133035a06ec057857314c106ee07a803104360e4c2d5881b102a1e1c42187370d9e029c14d82ed085e077c53d8405152d06b601d803108fa031c07781330452088c19581ad1226259c05383550a6e0b8c16e8a370b3a0be410c41ad84360e4c2d588131bb61b3c31c82ed0db231e4053835d05221c9c324819e8267070c63c847f014d03be01d80f5018e1b3c018821b0d8201d4099863905da03bc70b8597072600844b38a590ea228da099c03104361b04456896713ee045605382d30375008617c8267190200844968029035901d619580310436045466a86d700ea247a08ac031043603d416f8e1707262982077c39d1c2e16241c98a5e818f031c01d803104360454099813f01de088c11487d10e6e1b3c10d80a705a60a6c17681bf07262dac2b98b68837f16ac40d88150f0e210c33e842f16fe10145c9419580521272077c6cf0c8e03bc176843c822b031c01d8031032a10fc367863905da086c3698c79014e0d741698291033e1924393887710f620543a385ab1daa0e4c08a419f8c7218ac316859d1bf9)) (q (ReplayFast.packedGroup 6 0x9dc0ba8b41161e0d7c10882f5017e2862044c0bd009604445c08089009d02f6025811117020ca41428707086a284a044c28d01120a12027c28d050a003c13b8175175e0d7c02587cf01ee21dc61387c5009d022632482e703420222025ca870d2202f402540bf84aa015205ecbc915060a1438388d5150a003c12a850d050a1c1c66286410e1a28a4540881705ea192c670812e8097012c142828d001e09dc05f80bd02ea28f205ec28d050a1c1c662800f04ee1c840b183130012068c1f182f906c618d46868f3480970a14383828d001e09dc02586cb017a02fc3988cc507a218d40048162817f003c13b828d11fe05d45d840bd850a1c1c0258317017a23fc61b80bf186a084451940bf801e095402580bd05e202fc02a40bd85e20a1438383170d96003c3988cc507a218d43c88ad504aa01541af82e08097012c53f40558c9a1c3419d812f0f361a5c43f8cce80970a14383828d001e09dc0258cc511fe05d402a80bd1762003c61a82550e1a031441b879b194e2e22062cc351762003c2ef8c36817f0d7c5c440bd80960a341428707198a23fc0d080bd0113031435c86bb0d4a1ab40448446817b192414682850e0e331447f800f04ee05d45d880f71465015614682850e0e012c662800f04ee23fc0ba8bb1043e0c0c3868735027e01542f68085186a1a0c062408585e2087c6ff825506ee204c16987c319e60daa02ac285051a1c1c66288ff0e6a37dc6a5800f04ee05d45d88055010a30d411d82550179021609f873501090156142828d0e0e331447f87351bee04fc02a8085810a36dc0e6837c80ab0a341428707198a1cd447f8d4b001e09dc0ba8bb1186a095402a869511f202f61198cea80ab0a34142800f04ee23fc0ba8bb1186a19247c283c480972a1c348800f043e0a1413b828d0e1a05d431b863d147a0bc4541858b04aa01541ae868f025e012c3e340558c7a18dc182800f043e162c1e2892f0f4e012e30186e705cd003e34889fd051a003c0a38419018e015422b804b0d4e1c543528c770d4202f42ba404b8832031c02a845701162b740d0870703a6005413280bf00960e5c0f140bf8c8a03f420c82b901160f944f581c7066602fa0e9c6bb0d5a167c311857908b101560458add034210643838645018a0c3431686b90d761a94356826117d201542bc81d2801f0a3434889fd009a07bc007811114fd051e4fe81ef0e1a08940888b890dbe30d41168bb106be051c2f6823f03063d043cd887f0e4e333c3248aef186d08b64fe86911b160a320a3c28d0d2227f40a381ef02222e24386822c828f162c3e387c90f6e1dec0a38dfe847f0a3434885f913f90896146869113fa01340f7870d18562e0400b86d3044a1c7c37b88570f8a08b46c58bae845b3d040c185f8844b07bc146869113fa013461581bb091d0846168864901ed07be4fe869103de0a120f1c3410f7a00b20d0c1a109462fa20bac0c70011058e3f28b9682bf1b7c1af85d681ef1b7c386835f0e4e21dc3e28ca702c63d02078c4b9076503864b38a0d01ee244a02ac3330a95013602a825d0b5e2394112822d0a4e013465085f901c208fc07883f31db503c602a85f904ba16bc47283f708a20fcc23a80f10a72078c0bf40f18bf23a54108836880ab149c026864300aa32842fc80e102be03c41a2415f994217e4070808b0c8605d40af831d03460c7a12ec24f0502328407085f8809b022c2c8852704ba1e74669804d12ad09762c88ae7194217e4070825d08b20174132839e84bb16bc12e826c886323cc3a1442d815a13c43a1433d8dbe0d7c19e403b89fa00ea212c547179d101e22a866287e315246cd43e18a5215da1b7c11d08d10ac63b2836e82cb0ac40b2899e872b193c36f8ddb0ee22d3c18d85ce810f16445738267072a136c04343cf84560eca1e5c35f025d0a0e5198425143909b611682250059066623981990f423d2a0ccc6cb0c76182c0cc8733050609b20ccc60b04120f2c12b804b073632c41e78b570d12066411843cf8c161cd413643cb801223b2136c20904da343c476865d0c661a521e2c255125e323c46641b78a0e09e20d8c591036e13cc32081b108ae15121dbc6c516610ed636583d087632c241938a32874f0f34375818e873b137c2728e10870f240c2ae8912870b1b0c3628a5c870311a426043738c22313c2034195832a1fb21a2c5491201079e18e81e719150cf60e88d36809b093c0268280863f190c18f4281930600b41168280863f0174550431d8c86165411285b683cf1ae465a8468803b0af43138495003a38440f342df8ac238c202ac3af00a9010e046801b00860a02002c59100090b662c68d3885a3164406242cf814e14843be42c98b3a184c3fd42a390520a8a160c97506aa291a158c165168d0a5607f8a6485170ff46f8428594b6155453942138726084a13ec9d50d32174213dc6db0dba29aa139c9110726244a09cc651027233c42e44089874e022456e425d882e239210cc41109de0ec408e84c4842f16243c642138d86385c3a7830b0f6e1fe429d41f3863a2c441ac89bc83e307c45578353162107c61ab8351158507be383845c83db193c6a441e79a4e0a820efc4cd03bd02160628be918ee196c32e819d010a02ea0efc6211795075606980bb08de0baa04ec6330139070e35b86a91bc906fe38284428073) (q (ReplayFast.packedGroup 6 0x134c03440ef8c8a135c10d82971d3232b43a64045829a1c5c0318713007a0f5454d86cf037e2a64326864514ae006454786c314661b7c05b855f1a62291c17c84d7193e0cdc10d822904460a6c14b88991d5e059c1a683bb152a0d741b181a90c2a0ef40b0802d0f6217b41e48598807b1c5c00c8a8f0d8628cc0a680630d9e28140228a9b0c7a028452b8a9901de02dc2af803d1cb2291a01ec63d14ae281438b8a8f0d8600f426b40ef80322a3c0a6806301de291c17c84d7193e0d2411c8d6701ed03be19885fb150d011638b86730cea05340318a3300322a3c50280fd0bda011454c86370ce618442cb82f909ae343411a8c47069a0d7407786490c5210941c58a8681df28cc36f872710f62a1c3a380ef0cf1011638b86df0b161934022815f102a291c19785a681fb053401a4019829a018c00c863b153628cc01a8635153211e450285ed0c0216b454a84d701fa291a00cc14d00c611e43678a8700321cdc6a5860b0c0228cc5028a7d021e2994362855506461c243828a4706a60cf2087c5131cc2321207ec35304aa0bd4371858d0c9604dc4f2812e806b034c02a803501f20cac54340f99286256201ac0d3006a0c9c02a8918806b00d402a8a12806b015448c80d300aa3a1474087310d0a1e0472786df15021abc35586b109ea146410d8a67062a000c52d80f30d8a12246a687f50ff2376c3ff824314e603e453f858911321cec54282f50f9a28f401a81f681f30ffc4fe81fd150a16940ec8a3d006a25aa069c055145102f608884b080df174c594403f804a089c01f80950f5a12e202ac055003219fc4914055803201bc36080210e6e0154258842107fe0ecc08a821b017a04cc36b40bd8032243202ac6ef0032356a024c25500aa34a200cc0190a120124031c7db0505012600c87370a0e012418a831905fa0cb46b383c702a6139c0a18229059a0dc2024c0190a0e1cdc03780bd1ace1ad40248062817b1424283806f0e6e389426b802505f60b5c15587450cae0e1423e8471189e00c41608a9503da2a6a024c0df0e3a21ac55a401981f213d4024867f00de034c05e8019016e28cc538813114ca1b942448e7d110e1fd42b085630ffe29f426a83b90b960c547128c9318ad03e6024867f00de02f405b8737146629c453289bb110d012606981030a260124090880b00c503de0b6816e81a702f433f80d3064e2872069c0bd0cfe0ec205ec7db065602f200cc0190cfe034c3ed83b081a719fc00c8a33017b19fc03780b70e6e1b040108a2b08420ffc0178a2113e600f610d807e803319fc193832b152a1b8450e81310206092c376803d003201264598c1c8033144c0908745101600ac204881f0712083400c403d8cfe0cac0378327143a040c5388131016e299424480f91cfa13e444387f50ac2158c6ed87ff14fa13541dc80d31926049405e8049148e169454d803d0371034e6d185c51b4102de4b0832b12e901be63c80a7058607d439b80b701a6101c1fa886f09fa02ec2fd867503ca071c14c829d00de03d41ed85130cfe141c07b86b306e6080c2f040f78e36320c62887db021e104c120893c816f02e405b847a81cf1b2c3c9408d95ea02347d9800a818f031c20640d19c9205ea060c60d0f0102fe5a787290cf101462c6865100a1026e4748c190182153203bc1af05e5014612a82f507950096012882d07ce00947b0882d075a11f414385490d660f4c21b82ad08da3cc40a080e7029d009664b802f1ec23724365807715322a6c52b8a05017e2a542c6864b01a216d435c86bb0d5a36c4532805114fa1d3424580251d2e060c3bd88c3148e0d4c1db4051992e00bc6e48a5701a236c4532855b0d8a16d42ca86bb0d723d8454c8a9b017e2a54325858d00ee2814028818301ee026c0c4868b1a76291a07bc02f0b6a1aec03d8975049a389450e40d19b92325c0178f6115322a6c05f8a950c96163403b8a0514ae0e441d48a650d8a03dc07e897500b20ff406840fd893600bc7b08a9900a2060c0d18a33067e291a07bca5715322a6c53e848b064a15843498a86817f3d8421540779b92325c0178f6113063b8c669864307220eb41d480950b0e163c54a80bf00ee03dc1508245095a2a6454d8a570e9a192c639861881ef01dc1288a991536295c5328bbf0ab620d43c3843307fa1d34068c9ed150d02fe3218cd30b1e00bc54a8f6119ae0a94169825115322a6c5df864b105e210c33d403f817e00fc1f585b91dc60344072c71710520db416182ea81a3033c41440bf807e20b414383d9075a0fbc7798549027a120439e403f817e034401f854907d6373205fc3eb017d035e1918a86817f02fc068803f0a920fc43b385b100d6143c38b80d70efe121206bc7a9105103461f580bf027a009c287803f018a302c1ef8ef2818f193c3268a90818b00a40138536817f00fc068873c817b049c092804709ad0226093812301ca12f2027c37b1109012e361875c801f126c3f9850f02b9000e348808909e60a14044800f000619240258111009d003e0258111017a003c027c04f170102f602580bd0e6a044404484f31852193461340bd8096044404482850e0e0ed45c0804f0c92000c613864d08e630a2044c089001f28a4146800f04ee0a1402580bf0e0e0c5c19480bc817f19041638149074a035c2c98415056a0e3a05ec28d001e) (ReplayFast.packedGroup 6 0x61c10d80b30e6203542148e030c1a29fa01cc0bf0e6232cc50780d5019e02cc2c480bf00721cc470185ed01a228342448125142611c450540d18236284466383910355033e05f87311c06183450a40bf8e62380c30780d5017e038406740bf8e62380c3068a2b0e6202cc70180d10c9e0e442f683c3102620546ed8843017d038606887311c0632cc0d640d18e62380c05980e10c1a1b1c0688307085207d45c040d18166193c3988e030bda392c36886af01de07d406840ef9a6e1d7c5de40e18e62380c30680b30bda392c35783270032043c0688a7f11320c1c1ca804a81a312f400140cf864e0062059c1f50df62a0201cc7311c961ac4079831501661bec50b87311c06183c07c80e1007202cc07986fb019e0342070c10f0071034607789dc807302cc37d81f500720c9c4a940b381a21cc472586b101e60c547018cb301ea06d407c80e1055e2834184830b0166000c307860d14c61fbc52e40f581ea03443988e4b01e61abc25f896681eb034401c87311c961ac407983150d5e12fc07a8a0d064e244a068c1f501a103d67e280ce81a31cc470180d10c1e0352068c7311c961ac40798315142619cc07980ff01f625ac06780188073034409c813f01fe26ac7e2813901a204fc07f89b30e6232cc4d381371c961ac407983151c0600e430680f4807300e423889a2827f03e4511413981f207d452d81f501e63f1406780d101f624d209bc0f901a23f1407986fb16ce03fc07d89af019e24e207cc7311c961abc07984be81a31cc472586b101e60c5450340cf8e62392c3588cb31ce2091c1b8817b01a20b0c0678cf703d2006c3cf82eb0bf20a4c79a40f5960603fc4d640d18e6203441b640ad88c6029a04bc097015a0882058c411000e0ebc3208117198e0232056c0ad19aa0ce2056c6ef09f6025e27a81f4811f023c0ef80030dde04442e1872306520cac0038a13023203e2047c01706f2023c1ad88c4811f24ac57140899a1e34343ac40858926063a03cc8db02b239ac04740058b2210ec00280ad086101961d78007058a011c0324067892a397404b406581121312028c35f0949006600c80b1018d006606386c900320144485807900d2246c48983870006156c2aa872f1222245c0b98707121e37944848055179217b4042891e8033014403180691236019407a801900f2244c48880510426242a032c97d00ce01a448d80f500f20064489827304f900660638065003203cc28c8205097d019e2f6803480cb01a448d86c300f20354063875d0e9e1f043af887700ca0144485806912361b9c374891d122a24342c4818d0bde36f426785cc80cb031c398807900d2246c361874f0f6e0064028890b0616019c2de401980a201a448d80630e62399c2868915123a006428c8fc500c90066034891b00a2018c286891d0b121cc473389151216243417780f50d86244c139801880cf01a448d85ed19be019a07ac4711231019e303891c80a3031c02880d5027e2462028c0c7026e1b3c034891b0e5a246422f891f0b1604e435786ab0d621b9c37480f511aa10e448e891500a21944487806718e206242b58467005605a209cc1bd123104de034891b028204dc09c80690c1e3a043e6815a826f246406a813f026d05060108922827f1cdc034891b0a1a147c48e8187043610a209cc0b1026f248c0348021123501e6034891b026e01e448980b1814a01a448d8e4f122a1434342891d0c1e019203cc0790162248c2f6867f123104de088892280f301e4063c923016301a4088891a80f3129c03c80691236393c398850d122a243448e827b09121624058890f06a60bd4484870b091a086c13981c31c4902c6034891b0b12122403c82f909ae327c10d80f30272049448f89190162244203cc91912160d44487870906ae242403180691236150c28f82711b32247448680d5018e1b8c2f7807880d3246423e80d500d2248c1378737123e005c2b9406980d22462032c51901aa193c08d8917198e0e44032411b8ac63232028c63f121218cc48f80511219035608d8a84809f035402741338752079a02fc55b00bd04be2ab8540825b15544e1412b8eea2d32094c6bd1031049e11785a2824b156c3da4123884e0b6a087c72f021d046e0fa81151536148409441158a3e07d2087cd2d01671bf429180b30b0901461a9805080b3015c095805881fb0ebc234875281ef1b1c1ab8760801b047c00640ef81fe296a06bcce3006902de25e84c50d7a125c09682a8814b144c28c851b01f101e616f827880d3183433f4039872616242f783c3088a205401c40679222245c052891e808b1b2c0c9403d89fa0d1a00cc6dd091201e2007c00f153611f4543400f807a05340318673001e011441d8a86801f0064547803d0d8628cc0a680630d9e003c05b8067148e0b040c58a7d05da2a1a033c03d029a018c022c6cf0089003e01e814d00c61b3c0078a47008b1c2406b400f829a018c367800f1532187c543400f94660d7c0a6806307ba299408d801f005200645478673007a1b0c36f86cf0b161934667887710f605ac22984870916122462784d314fa29c400780670b0500f600c8a8f0d8628cc36f814d00c61b3c3898717007a0f540df864515362a6452b864d008a046c1ee8029003e29941c9855b01de291c1af8ccf081621dc5388815066a0f0c7598a7d152a)))) (q (q (ReplayFast.packedGroup 6 0xf2003c3a3000a11c401b810b023a001c10c836f005a00440458009082e0dfc28e4011800a0e8c2388011006e001c10c811d021611041f980ed0202002400a8f8b09c100565ab823708b1001e08e83a3002211d4015800715ea0036232803a800f022c0e0813700110016238803710a6001432086450c6e001c0888097002e13fc4628065077d001e002863d0c6e1914320803710a62c9c4a48c2b0d8602143af8877186e277c61a4005800e00dc429800512922c9c0068ad30046018a006c13b0bd2001c01b8853000a25241d18577001a131426185c11946038c19b820904ea04a43c7825b00cd003609d82f90bd2001c01b88530e120e8c1dd8c07002a00ac208800d0592097c04681350cc22364376408d84ea135a033c3db07e62364033400d85f200343ec4015824218c400a841b0119008e1d180370042146c15f811702a212f420d848702ca0a2c0054007806e001401181130746146c05b80a2800b27a442986d302221b0401b8005012e005c37b86ff000e13fc03280bd057e054420d83bf0e9d019666a84b0800f04ec1d1870910a613cc00386ed0146019400980eb01360be411789cd0015028e28d80b080cb04940324005874600540a880bd09e60174002825701c2028c11883f30c35028e07e809b014502164ba835b15e100de15e803709e602f40428cc8806f00dc1f98cc8813704340788022806f33240528037199211cc1fa83a31952048408683f110a6332415e809b189e055c05240c18cce04c40e88db48163116c05840bf84fe07ac28b817a809f18d4027813c809304ec17640218092008203ac64d1431008653e8111004229d45138c310656284403483cf043a03bc33a873714e5015e324864f021d00860248a7d0042234a024c0390a3e29ca010ca73022a29f40248021144e29d419580ef00d1012602b80ff01821b0401080bf144e28ec06a89fb14ea0bd419583b3045e089c024806914f2031406140578062086c07f80c10d8201d409f802114ea25a44fd80bf034a292c02980570c92094412a8b3514f104fe0608a3a81a70cac06940ff879e008453a40c1804229d406082f9028103060c08a270766089c10d83cf05f21b044b489fb0656327c03483bb020a09440708057149501d60608a7500ea008453e407580ea1c2409f89690e62050c07f8370818304fc0a38149079e08ac0a68355018227620a6c0c1175905260a4897f06aa2b020a4c35306b626e20a3c9690286321c09f414386b627ea0a0c3b3079e089c0ed413f92d20d6450840158b3e009c13582ff026e00547dd413d980e345a09dc6c90d9e018c38a82cf02761b24543413b8d9e06ba09cc64d106221e446b813a826f0bfc1e0413587061fc2092c0370149046e30480d6822700dc00c410f9a2e2a5207fc4d70536331207dc6d519d103e63b2836881eb1cc43c080611acd036606c836a81df182c31d80d1024e2022070c4170361036626b8089188d01be2e9806f0402347a068c01b0189033e28a8038817f289c1af8a3a817706bc51940af852a2872043c0b506ca066c6d281c5038e2d6468a834a810309e423582e9090604d2011c02302420434040849709720e22011c3a9004608bc1138381010b003c052408187522f4c03cc00f018d01ae362884a80cf371454a400584ce021c00240618a4a00e201bc037064e0cac00781151425016e28c8038806f28a408a814d00c5007602d8037003a018a02dc6f9003a140424986e9118e063c1eb8566806f00dc11186f9073218c420140378df20eac1cc84e3003a140409083011c49007637c805b0d9a028402d8399092607ec463810706fe00b402d86390732384c01b88530d9a0994186862f019e107400e86eb0859016e02d806101b61cdc2b8856f0ae901864298e13092607ec030806b0752016c01885010072335403381f3034e009c2ac803711b601e412882150b8e30ac3c281d1115d01e64cd82a080d7140401c8e1310a60184018805b07320ea41c8849303f6136429f85651e3a0944131811306421d0441382591856074462785111531018602d83990752124c0fd80610a7e082466a823680c300dc1cc849303f6140436680611c2200b4154813d017e05f2030ce130a02018409e810713ce0b2c7b883d902f101863748e130a02019c10d8399092607ec0168223035e07cc37586e9152a384c429855907520e4412482171855016e709850110a60f4c0bb806100d61ce402d406b87a60184463850102ee0e6424981fb1c26214c154826308360a841b1882900d60b8c2bd8b6e80d714e4414406187d2231c28083d302ee0e641d4849303f6384c4298119046e082403c806b16f601842758c9501020b0c151408186ce02ec5b7811280f30ea408c84930a02041c3668037015e1ac442983a102fe04641d4849303f608dc10481070a020f4c0bb83991c2600dc42986cd073a077411e81131e6a01e413f875480b739ac744808109960a7a01bc50110a6124c38487050e261c1c25f86f90cd60e6458e8f4f0e7239b40428e1300b6034406c82a1054e363c603803681a31c143838b1d1e9e1c243d182071d1200de01b83d902ed021628087090e0a1be47a780390e721aac24984bf1cc20e9c042887107ae0f645778372819f18ac15d862e817f0f641f78b5e8167125417b40398e62380c30781f50072) (ReplayFast.packedGroup 6 0x3c0f084930a020c840f580110c0a12441e686eb01d21c0c01886c3000a00741d380df02e207ec23e87af07f611b421b8391011e030c00a814a802f003c4638501092604641d3400f8e060074280800f019202043818501001e032404b8031017a162403d85d10bda005c3b9803480f71c0c1c882b30109005e3818084801f1c0c01886c3000a007400880770e6a003c03a806900fe022a007c703003a0014007401180221bac1e680170752048a00bc8c70a02124c00883a7023203a41908171020e045c1e6801d0e0601dc119840f00f617b42e5801680f7124c00888c70a020e9c08c801d0e0601dc018801101d21c0c00e88c70a02124c1d381190162025c37c83911c2d0046381801d0a02124c05e8db10062313c2c480110192025c03d808180d20d6c045407b80621f741c884bc80231c0c01886c300ee004401f85a71c261ddc04b875680db0c3c1778064802302dc00880b0809324b43ad834c8047004431a8012803f008c008807b012600440098635001202bc00f863b009202fc0e340498022004c31d80930c6a00244518053015e02640c180d300ea155c040812b009214cc036809b0ac206da040c40506ae020402a40138e12004c042400f801e06140634023843a00fa008c0110109007e054819b1d51004601180af0022024c63c8343116d00460498023015e007c38b80870022075441440b38c9e02f2040c5551ee9007e049808101a602ec35e802101c6325400f80b28177034c39240b39972071a040c093006208e427a870900261cdc32382790102021c23580ea815f024c31b85a8813301a4049c02f010901ee10781128003065c03d80008037006c39b81d7007a3d3c0518eaa812311e4033401b88e200c43088c4f003601d4017808b01aa025c36180bd03da0d6403381ab072601541a7801d19aa144c25d80c08037313c30880bd0062162404880d5003601d414483c301320e4402a837519aa322c37c8513092e20ac40f4091989e02f4018800b00ee337c40e879700ee01a40338357061e0bbc05d401b8c9e0352005c0b300160454006811501e600fc64f8521014e31e474481e902f50036057808a801703cc39b81cb005e071400680cd0126002c72f801b08e20242005c0f3001a1cdc00581ca817f1cdc63c8e910015003607981c5005e072c445801b014e22ec00640b3819e03b407980cf007e381455280bf0165002e1b8800b01960a74072401581b20052047c40104a6014c2c580b1012e1e343ab808f0ef204ba076c27f007d03ae29485808043153401040e78a9e0082071c551004103862a9802081bb15a401040d983520082069c1a3004103462508020818b126c01040ab8e0e0082008c0ab0021013e0278788818715fc69a857c8127079415840438086024a02bc0570e4d02863ca808480831cd417c8e250902036419b804109f9025e04b855f0115025e03a847100060014050408f811e087c04b403180622a3a060c0310181015e0188056815f00c405740bd80622a5203dc03100f502e601882c0816f00c40f840b180620592052c03102a9028e01881d0814300c455d409b80622cca04bc03115a1023e0188b20811b00c45ea408b806225d2042c031150d020e0188b8880f300c452340758062295a038c03114e101a60188a0480cf00c450e4065806228ca02ac03114c9003e018800e80a700c454c404980ea04aa01fc03100f100a601481270469004605c8010806f1414103808280631bbc0d7803700a6035403383b3045e089c01f8031128601a402a87d1065616b43008a2505aa012451680210c9e3772018c067007e06bc1d98227045e014c01b80310dde3354056806514b6201453389fd10be03cc4628c9f06a628f2033c053006204440568a7e80a70444029847d14fd014e0d780ef036500fe0d783b3044e08bc2f68803073614dc0698068806f06bc0188037076608bc11385050ca6250c0328a2913fa2a0406880ef0a1e14dc04a8549007e03541e38803128a16b432783fd00ce2a0c0ca807100a60d6c1a9896b043a28f2038c35d06be03e451e8c9f043a03747ac4067938a0c6c0384037822200dc05e4031835e04441e780bd006200de28781f514fd00c60d783cf022229fc0d783cf022229a405e8cd514ba034451586c108e200bc39b8c79014e148423e80310cca25b41618e49052215b40bd802101e60c443a8885f077600da032c1a70005018e1478020806f29142fa8a3e805f018c02680e70f9a190c01b811500ca308c01787b31e9d019603181330c4a08ac4ab8299014d018e3128063032220ac0e54063814e045401b82dd05ca018c35586b306e607d4032838b07b619842f040658e121b547a7406385ba004c14e81c700c60a6c3128c7907da135c0894063833a11ea02dc63d0e6a002a01ec13b037d00ee09d80a0806f04ec30f402d82761952015c13b124d008e09d8144802f04ec2c1401582761342009c13b0645003609d868c801704ec38d400782761afa002c05b002a003400b80bd027611c401b88530aee003400b8007000a0e8c2798641039e004c07586ed09ea089c11780fd08d20d84005841f071a093c35a808f07f212bc35f4017857e046400ac471044200362388a86800f0f741d1852d00c500160028471001a047c003400d88ea072428181cb01160034004401184d2)) (q (ReplayFast.packedGroup 5 0xff40398031002e002c034805501161eac03a4005801a02f400a8601000a19243268053009e07fc12b4005801a02f4007861d0009003600a864f0019003e01b86010049003636d80058002000c005806900aa01941a986c509690006000801f00f1000602a8079001600543398001015a20140388005193e03cc001848903f2002c0404003800611c40064005800a019a005c00500ce002c23c80308017007403286df001e01d402a80150ce60044002806707260214005802f0036018c0458751025a01e43fa87f91bb6004a00ec071004600c400e800b0109008e0028090803b015424480650dbe003c03a8015001a0044002806700be1fd43c587f91bb61d8400980930171004e17c813900a63124133863906ba015a007c00f00231b1402a400f801e004c04b80790116019400a835506be0042009c6450025003e0028067009a06ec01f4005810a005c0028023001e005c04b86c70ebe21dc03c80150ce6006c0538c7900ca0b8c1ae836500de1b7c00e4023802a19cc056400f807e003c39b833106e203ec63c400f86a2005c04b86c70ebe21dc00a8a5b01061b7c1af8ccf0022014c007808c803b333c02940178126007c00b87370109005e00a86730ce90056042847d01a9004636f8007016634da007c6c70ab601ac1db8d370f361de4324864f0d1e02f41288597166a18a401883fd072610ba003c6df0eba34dc3e186490c9a001c653400d80aa156c03a400780a609442ea400586b2022a000c001004600243cc803e800300140038303001a001c181809701621b1c0078015000a001c00883030c16120401280430001003e03b800e802b1c2402d801181aa005c003830301621b1c04b800500d203dc3a7878b1c7a0054008805300da086c10f803100ba0e440968054802b005404240118c9a004200bc007000a0c0c006401180221b7c0324011800e0c0c05886c7012e34dc1ae8c790109001e0028067002e001c00e809700aa02043628010803b02040348005002e001c06a80bd012e015404586c503da17b462782571ec2164431a8391074a086c02c8074802302f402980a31a56027c16c400780ce1c2417c800709660112003c01d0e12019c17c802d0dd60044003859b004e041464f4011893e031400884d6804f019c17c800503ed0076384806705f21bac2cb802b000e031468682f90091005e01d801680230be43ea80110fae1d6a00bc06700a6001439a801700e6007405e86db0ca2025c013835d188e094404082d8804f025c0408d36803b1cd402080178e1207f200ac0dd01b600fa008c02705fe082c104892d0eb5003e3dd806c800b36c42808c91002e) (q (ReplayFast.packedGroup 3 0x327c26b8047000618541a687830112183406b40038002018439884d71ace006472780070006034c1f0800a8007327c08482f909ae001c1a6820b0006000426b80890f05002600080390a320184003811b137e183c24087cd0d621ab43c081f7033200341b2809d0011003639c800d016a1372006c0010c1e1e043e68029137e018439c81691c9e001c01980f50d5e00640818f4701c2002e002807c8007000404a860d0005001e08a8000800b158c533400384ae0adc00440018142019400a80010662002c00b80a500060014018804b0f862adc43b8073001a02f436f835f00a2001c6538ccf0c92094402985970c52) (ReplayFast.packedGroup 2 0x400180610225000e000873106da00043988e4f00c2040c0048003001a001c0058005015600cc39c86750042039c230803d01a2108a006c0010e6207940cf400b8002393c00380610206000c0198019001603d403e400b8002393c03081030006001c019801900720fe403e400380020be401c851900c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33259 : (runProg 6 (evenMask 217) (s33259,get4 s33259 0) p33259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h48 h54 h63 h64 h69 h80 h84 h91 h94 h96 h100 h104 h110 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33259 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R (R Z5068 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1876,Z5792,Z1876,Z1876⟩,(R u100 Z2695 100)⟩,⟨⟨Z270,(R (R Z3978 u20 20) u84 84),Z270,Z270⟩,⟨Z1082,(R (R (R Z5173 u20 20) u48 48) u84 84),Z1082,Z1082⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6080,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z2908⟩,⟨⟨Z462,Z4715,Z462,Z462⟩,⟨(R u121 Z1280 121),(R (R Z5320 u48 48) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2270 100),Z6420,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R Z3121 u92 92)⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4931,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1692 65),(R (R Z5488 u48 48) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u127 127),Z6897,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1919 u69 69),Z5829,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2757⟩,⟨⟨(R u7 Z315 7),(R (R Z4167 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),Z5197,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z6168,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2949 121)⟩,⟨⟨Z486,(R (R Z4765 u20 20) u84 84),Z486,Z486⟩,⟨(R u28 Z1351 28),Z5371,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u100 Z2286 100),Z6520,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u63 Z3230 63)⟩,⟨⟨Z632,(R Z4952 u91 91),Z632,Z632⟩,⟨Z1746,(R Z5544 u48 48),Z1746,Z1746⟩,⟨Z2560,Z7040,Z2560,Z2560⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R (R Z5110 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1975 u110 110),Z5878,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z336 7),(R Z4286 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5227,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2186,Z6240,Z2186,Z2186⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z532,Z4849,Z532,Z532⟩,⟨Z1484,(R Z5400 u48 48),Z1484,Z1484⟩,⟨(R Z2320 u61 61),Z6658,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3322⟩,⟨⟨Z683,(R Z5005 u48 48),Z683,Z683⟩,⟨(R Z1790 u36 36),Z5712,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2620,Z7518,Z2620,Z2620⟩,Z3581⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3866,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1053,(R (R Z5153 u20 20) u84 84),Z1053,Z1053⟩,⟨(R u71 Z2022 71),Z6016,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2858⟩,⟨⟨(R u65 Z418 65),Z4607,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1217 96),Z5283,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2230,(R Z6328 u80 80),Z2230,Z2230⟩,(R u57 Z3032 57)⟩,⟨⟨Z557,(R (R (R Z4906 u20 20) u84 84) u91 91),Z557,Z557⟩,⟨(R Z1574 u32 32),(R Z5464 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2401,(R Z6789 u80 80),Z2401,Z2401⟩,Z3384⟩,⟨⟨(R u7 Z725 7),(R Z5039 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1852 100),(R Z5754 u48 48),(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2660,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3737,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R (R Z5074 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R Z5798 u48 48),Z1888,Z1888⟩,Z2703⟩,⟨⟨Z291,Z4035,Z291,Z291⟩,⟨Z1093,(R (R Z5178 u20 20) u84 84),Z1093,Z1093⟩,⟨(R u57 Z2086 57),Z6108,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u104 Z2916 104)⟩,⟨⟨Z472,(R (R Z4751 u20 20) u84 84),Z472,Z472⟩,⟨(R u28 Z1300 28),(R Z5325 u91 91),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2274,Z6440,Z2274,Z2274⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z606,Z4935,Z606,Z606⟩,⟨(R u65 Z1700 65),(R (R Z5492 u48 48) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6919,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R (R (R (R Z5095 u20 20) u48 48) u84 84) u91 91),Z907,Z907⟩,⟨(R Z1923 u69 69),(R Z5840 u48 48),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2766⟩,⟨⟨(R u71 Z320 71),(R (R Z4179 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨Z2145,Z6180,Z2145,Z2145⟩,(R u121 Z2953 121)⟩,⟨⟨Z490,Z4781,Z490,Z490⟩,⟨(R u28 Z1398 28),Z5378,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2295,Z6580,Z2295,Z2295⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z644,(R Z4958 u91 91),Z644,Z644⟩,⟨(R u100 Z1752 100),Z5562,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2585 u54 54),(R Z7198 u80 80),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z5138 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z5930,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2825⟩,⟨⟨(R u71 Z361 71),Z4406,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5261 u48 48),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z6260,Z2194,Z2194⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z544 u91 91),Z4866,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1496 u94 94),Z5406,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2339,Z6672,Z2339,Z2339⟩,Z3341⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5010,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1794 100),Z5723,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2632,Z7631,Z2632,Z2632⟩,Z3594⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3875,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1064,(R (R Z5159 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u104 Z2059 104),Z6029,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u65 Z427 65),Z4635,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1228 96),Z5290,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2236,Z6352,Z2236,Z2236⟩,(R u121 Z3047 121)⟩,⟨⟨(R u28 Z563 28),(R (R Z4913 u20 20) u84 84),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R Z5469 u91 91),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨Z2428,Z6823,Z2428,Z2428⟩,Z3390⟩,⟨⟨(R u71 Z748 71),Z5045,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5766,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,Z2664,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z5080 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5809,Z1897,Z1897⟩,(R Z2714 u84 84)⟩,⟨⟨(R Z296 u69 69),Z4107,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1103,(R (R Z5183 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z6124,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u104 Z2923 104)⟩,⟨⟨Z478,(R (R Z4757 u20 20) u84 84),Z478,Z478⟩,⟨Z1322,Z5338,Z1322,Z1322⟩,⟨Z2278,Z6468,Z2278,Z2278⟩,(R u126 Z3195 126)⟩,⟨⟨Z620,Z4942,Z620,Z620⟩,⟨Z1712,(R Z5501 u91 91),Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z6953,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z911 u84 84),(R (R (R Z5099 u20 20) u84 84) u91 91),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5845 u48 48),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,Z2771⟩,⟨⟨(R u71 Z328 71),Z4215,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z5208 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2154,Z6200,Z2154,Z2154⟩,(R u121 Z2957 121)⟩,⟨⟨Z503,(R Z4803 u91 91),Z503,Z503⟩,⟨Z1447,Z5384,Z1447,Z1447⟩,⟨Z2304,Z6600,Z2304,Z2304⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R Z650 u69 69),(R Z4962 u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1756,(R Z5570 u48 48),Z1756,Z1756⟩,⟨Z2607,Z7271,Z2607,Z2607⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5143 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5962,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4539,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1175 71),Z5266,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z6292,Z2207,Z2207⟩,Z3018⟩,⟨⟨Z548,Z4880,Z548,Z548⟩,⟨(R u62 Z1507 62),(R Z5454 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2346 u110 110),Z6712,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3355⟩,⟨⟨(R u7 Z710 7),Z5019,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1817,(R Z5734 u48 48),Z1817,Z1817⟩,⟨Z2642,Z7841,Z2642,Z2642⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3879,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u69 69),(R (R Z5163 u20 20) u84 84),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6040,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R Z2877 u127 127)⟩,⟨⟨Z436,(R Z4659 u48 48),Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5296 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,Z6368,Z2240,Z2240⟩,(R u28 Z3080 28)⟩,⟨⟨Z574,(R (R Z4917 u20 20) u84 84),Z574,Z574⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R (R Z5474 u48 48) u91 91),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨Z2434,Z6887,Z2434,Z2434⟩,Z3425⟩,⟨⟨(R Z779 u32 32),(R (R Z5057 u20 20) u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1860 100),(R Z5771 u48 48),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2668,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R (R Z5084 u20 20) u84 84),Z859,Z859⟩,⟨Z1905,(R Z5819 u48 48),Z1905,Z1905⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z304 7),(R (R Z4127 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5188 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6144,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2945 57)⟩,⟨⟨Z482,(R (R (R Z4761 u20 20) u48 48) u84 84),Z482,Z482⟩,⟨(R (R Z1340 u92 92) u94 94),Z5367,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2282 100),Z6492,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3204 126)⟩,⟨⟨Z626,Z4947,Z626,Z626⟩,⟨(R u100 Z1740 100),Z5537,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2547 121),Z6978,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,(R (R Z5106 u20 20) u84 84),Z915,Z915⟩,⟨(R u104 Z1954 104),Z5858,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z332 71),Z4231,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z5215 u48 48) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,Z6224,Z2162,Z2162⟩,(R u121 Z2961 121)⟩,⟨⟨Z518,(R Z4808 u91 91),Z518,Z518⟩,⟨Z1464,Z5395,Z1464,Z1464⟩,⟨Z2313,Z6632,Z2313,Z2313⟩,Z3318⟩,⟨⟨Z654,Z4971,Z654,Z654⟩,⟨Z1765,Z5581,Z1765,Z1765⟩,⟨Z2612,Z7396,Z2612,Z2612⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z5149 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z5972 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2852⟩,⟨⟨(R u1 Z398 1),Z4567,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u32 32),Z5273,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2222,(R Z6308 u80 80),Z2222,Z2222⟩,(R u57 Z3022 57)⟩,⟨⟨Z553,(R Z4887 u48 48),Z553,Z553⟩,⟨(R u62 Z1519 62),(R Z5459 u91 91),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2358 62),(R Z6749 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3373⟩,⟨⟨(R u7 Z719 7),Z5034,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1848 100),Z5739,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2649,Z3644⟩⟩,⟨⟨⟨Z265,Z3883,Z265,Z265⟩,⟨Z1077,(R (R Z5168 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u104 Z2071 104),Z6056,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z453,Z4683,Z453,Z453⟩,⟨(R u121 Z1268 121),Z5308,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2246,Z6400,Z2246,Z2246⟩,Z3114⟩,⟨⟨(R Z594 u80 80),(R Z4922 u91 91),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5481 u48 48) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,Z6892,Z2449,Z2449⟩,Z3443⟩,⟨⟨(R u1 Z814 1),(R (R Z5064 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1864 100),Z5777,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R (R Z2690 u20 20) u36 36),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),(R (R Z5070 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1877,Z5794,Z1877,Z1877⟩,Z2697⟩,⟨⟨Z287,(R Z3990 u91 91),Z287,Z287⟩,⟨Z1084,(R (R (R Z5174 u20 20) u48 48) u84 84),Z1084,Z1084⟩,⟨(R u104 Z2076 104),Z6092,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u104 Z2910 104)⟩,⟨⟨Z467,(R (R Z4733 u20 20) u84 84),Z467,Z467⟩,⟨Z1288,(R Z5321 u91 91),Z1288,Z1288⟩,⟨Z2271,Z6424,Z2271,Z2271⟩,(R Z3123 u92 92)⟩,⟨⟨Z599,Z4932,Z599,Z599⟩,⟨(R u65 Z1694 65),(R (R Z5489 u48 48) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2485 104),Z6898,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,(R (R (R Z5092 u20 20) u84 84) u91 91),Z895,Z895⟩,⟨(R Z1920 u69 69),Z5832,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2758⟩,⟨⟨(R u7 Z316 7),(R (R Z4171 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),Z5198,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),Z6172,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2950 121)⟩,⟨⟨Z487,(R (R Z4766 u20 20) u84 84),Z487,Z487⟩,⟨Z1352,Z5374,Z1352,Z1352⟩,⟨Z2287,Z6524,Z2287,Z2287⟩,(R u63 Z3231 63)⟩,⟨⟨Z635,(R Z4955 u91 91),Z635,Z635⟩,⟨(R u100 Z1749 100),Z5549,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2576,Z7051,Z2576,Z2576⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R (R Z5111 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,Z5886,Z1977,Z1977⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z4342 u48 48) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5233,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2187 u110 110),Z6244,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z540 u91 91),(R Z4852 u48 48),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1485,(R Z5401 u48 48),Z1485,Z1485⟩,⟨(R Z2321 u61 61),Z6660,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3325⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5006,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1791,Z5713,Z1791,Z1791⟩,⟨Z2622,Z7533,Z2622,Z2622⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3868,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1054,(R (R Z5154 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z6020,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2863⟩,⟨⟨(R u65 Z421 65),(R Z4622 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1222 96),(R Z5285 u48 48),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2233,(R Z6336 u80 80),Z2233,Z2233⟩,(R u57 Z3033 57)⟩,⟨⟨(R u28 Z558 28),(R (R Z4907 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 Z1581 96),(R Z5465 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u63 Z2413 63),(R Z6790 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3385⟩,⟨⟨(R u71 Z742 71),(R Z5040 u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1853 100),Z5759,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2661,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z5077 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z5799 u48 48),Z1893,Z1893⟩,(R u100 Z2704 100)⟩,⟨⟨Z293,Z4038,Z293,Z293⟩,⟨(R Z1098 u54 54),(R (R Z5179 u20 20) u84 84),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2089 57),(R Z6112 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2917⟩,⟨⟨Z473,(R (R Z4752 u20 20) u84 84),Z473,Z473⟩,⟨(R u28 Z1302 28),Z5329,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2275,Z6448,Z2275,Z2275⟩,(R u62 Z3190 62)⟩,⟨⟨Z609,(R Z4937 u91 91),Z609,Z609⟩,⟨(R u65 Z1703 65),(R Z5495 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6925,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,(R (R (R Z5096 u20 20) u84 84) u91 91),Z908,Z908⟩,⟨Z1924,(R Z5841 u48 48),Z1924,Z1924⟩,Z2767⟩,⟨⟨(R u71 Z321 71),(R (R Z4182 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5204,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2147,Z6184,Z2147,Z2147⟩,(R u121 Z2954 121)⟩,⟨⟨Z491,(R Z4792 u48 48),Z491,Z491⟩,⟨(R u28 Z1404 28),Z5379,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2296,Z6588,Z2296,Z2296⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z646 u69 69),(R (R Z4959 u48 48) u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1753 100),Z5563,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2586 u54 54),(R Z7199 u80 80),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5140 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1995 7),Z5942,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2826⟩,⟨⟨(R u71 Z363 71),Z4407,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5262,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z6268,Z2196,Z2196⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z545 u91 91),(R Z4869 u48 48),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1497 u94 94),Z5413,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2342 u110 110),Z6700,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3351⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5014 u48 48),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1797 100),(R Z5725 u48 48),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2633,Z7639,Z2633,Z2633⟩,Z3596⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3876,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1067,(R (R Z5160 u20 20) u84 84),Z1067,Z1067⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6030,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z2874⟩,⟨⟨(R u65 Z428 65),(R Z4651 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1231 u84 84),(R Z5293 u48 48),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2237,Z6354,Z2237,Z2237⟩,(R u121 Z3058 121)⟩,⟨⟨Z564,(R (R (R Z4914 u20 20) u48 48) u84 84),Z564,Z564⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5470 u91 91),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2429,Z6884,Z2429,Z2429⟩,Z3412⟩,⟨⟨(R u71 Z749 71),Z5047,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5768 u48 48),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z2665,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5081 u20 20) u48 48) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z5812,Z1899,Z1899⟩,Z2719⟩,⟨⟨(R Z297 u69 69),(R (R Z4123 u20 20) u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1105,(R (R Z5184 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u121 Z2112 121),Z6134,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u104 Z2924 104)⟩,⟨⟨Z479,(R (R Z4758 u20 20) u84 84),Z479,Z479⟩,⟨(R (R Z1336 u92 92) u94 94),Z5363,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2279 100),Z6472,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3197 126)⟩,⟨⟨Z621,Z4944,Z621,Z621⟩,⟨Z1729,(R Z5503 u91 91),Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6955,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z912 u84 84),(R (R (R Z5100 u20 20) u84 84) u91 91),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1949 u54 54),(R Z5847 u48 48),(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z329 71),Z4223,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R Z5211 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,Z6208,Z2157,Z2157⟩,(R u121 Z2958 121)⟩,⟨⟨Z514,(R Z4804 u91 91),Z514,Z514⟩,⟨Z1450,Z5388,Z1450,Z1450⟩,⟨Z2306,Z6608,Z2306,Z2306⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z651 u69 69),(R Z4963 u91 91),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1757,Z5575,Z1757,Z1757⟩,⟨Z2608,Z7280,Z2608,Z2608⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,(R (R Z5144 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5964,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u63 Z2839 63)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4543,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1182,(R Z5270 u48 48),Z1182,Z1182⟩,⟨Z2212,(R Z6296 u80 80),Z2212,Z2212⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u28 Z549 28),(R Z4884 u48 48),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1509 62),(R Z5456 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2347,Z6713,Z2347,Z2347⟩,Z3357⟩,⟨⟨(R u7 Z713 7),(R Z5022 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5735 u48 48),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2645,Z7852,Z2645,Z2645⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u69 69),(R (R (R Z5165 u20 20) u48 48) u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6044 u80 80),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z2878⟩,⟨⟨Z440,(R Z4666 u48 48),Z440,Z440⟩,⟨(R u57 Z1245 57),Z5298,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2241,Z6376,Z2241,Z2241⟩,(R u28 Z3081 28)⟩,⟨⟨Z581,(R (R Z4918 u20 20) u84 84),Z581,Z581⟩,⟨Z1659,(R Z5476 u91 91),Z1659,Z1659⟩,⟨Z2438,Z6888,Z2438,Z2438⟩,Z3427⟩,⟨⟨(R Z780 u48 48),(R (R (R Z5058 u20 20) u84 84) u91 91),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5772 u48 48),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,Z2671,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R Z5085 u20 20) u84 84),Z864,Z864⟩,⟨Z1908,(R Z5820 u48 48),Z1908,Z1908⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,(R (R Z5190 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u121 Z2121 121),Z6148,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2946 57)⟩,⟨⟨Z483,(R (R Z4762 u20 20) u84 84),Z483,Z483⟩,⟨(R u28 Z1346 28),Z5368,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2283 100),Z6500,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z628,Z4948,Z628,Z628⟩,⟨(R u100 Z1741 100),Z5538,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2548 121),Z6980,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z916 u84 84),(R (R Z5107 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4233,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1148 7),(R Z5216 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z6228,Z2171,Z2171⟩,(R u121 Z2962 121)⟩,⟨⟨Z519,(R Z4809 u91 91),Z519,Z519⟩,⟨(R Z1469 u61 61),(R Z5397 u48 48),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2316 u61 61),Z6640,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3319⟩,⟨⟨Z656,Z4975,Z656,Z656⟩,⟨(R Z1787 u36 36),Z5582,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2613,(R Z7405 u80 80),Z2613,Z2613⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R (R (R Z5150 u20 20) u48 48) u84 84),Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z5976,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2854⟩,⟨⟨(R u1 Z404 1),Z4575,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5275,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2224,(R Z6316 u80 80),Z2224,Z2224⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u28 Z554 28),Z4892,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1520 62),(R Z5460 u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2365 62),Z6760,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3376⟩,⟨⟨(R u7 Z720 7),(R Z5036 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5741,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z2651,Z3645⟩⟩,⟨⟨⟨Z267,Z3884,Z267,Z267⟩,⟨Z1078,(R (R Z5169 u20 20) u84 84),Z1078,Z1078⟩,⟨(R u104 Z2072 104),Z6060,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨⟨Z456,Z4687,Z456,Z456⟩,⟨(R u121 Z1270 121),(R Z5313 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,Z6404,Z2252,Z2252⟩,Z3118⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4926,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u1 Z1674 1),(R Z5483 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2450 u127 127),Z6893,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3445⟩,⟨⟨(R u1 Z817 1),(R (R Z5065 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1868 100),Z5779,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R Z2691 u20 20) u36 36),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z830 1),(R (R Z5071 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,(R Z5796 u48 48),Z1879,Z1879⟩,(R u100 Z2698 100)⟩,⟨⟨Z288,(R Z4023 u48 48),Z288,Z288⟩,⟨Z1087,(R (R (R Z5175 u20 20) u48 48) u84 84),Z1087,Z1087⟩,⟨(R u104 Z2080 104),Z6100,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z2911⟩,⟨⟨Z469,(R Z4736 u91 91),Z469,Z469⟩,⟨(R u28 Z1291 28),(R Z5322 u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2272,Z6428,Z2272,Z2272⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z603,Z4933,Z603,Z603⟩,⟨(R u65 Z1695 65),(R (R Z5490 u48 48) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6899,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R (R (R Z5093 u20 20) u84 84) u91 91),Z897,Z897⟩,⟨(R Z1921 u69 69),Z5833,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2761⟩,⟨⟨(R u7 Z317 7),(R (R Z4173 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),Z5200,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2131,(R Z6174 u80 80),Z2131,Z2131⟩,(R u121 Z2951 121)⟩,⟨⟨Z488,Z4774,Z488,Z488⟩,⟨Z1358,(R Z5375 u48 48),Z1358,Z1358⟩,⟨(R u100 Z2288 100),Z6532,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z637,(R Z4956 u91 91),Z637,Z637⟩,⟨(R u100 Z1750 100),Z5557,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2581 u54 54),Z7089,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R Z5112 u20 20) u84 84),Z943,Z943⟩,⟨(R u7 Z1990 7),Z5898,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z340 7),(R Z4358 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5258,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u110 110),Z6248,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z541,Z4857,Z541,Z541⟩,⟨Z1487,Z5403,Z1487,Z1487⟩,⟨Z2334,Z6664,Z2334,Z2334⟩,Z3326⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5008,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1792 100),Z5715,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2623,Z7615,Z2623,Z2623⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3873,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1056,(R (R Z5155 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6024,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,Z2864⟩,⟨⟨(R u65 Z422 65),(R Z4623 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1223 96),Z5287,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2234,(R Z6340 u80 80),Z2234,Z2234⟩,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z560 28),(R (R Z4910 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1582 96),(R (R Z5466 u48 48) u91 91),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u63 Z2415 63),(R Z6791 u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3386⟩,⟨⟨(R u71 Z745 71),Z5042,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1854 100),(R Z5761 u48 48),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2662,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5078 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z5800 u48 48),Z1894,Z1894⟩,(R u100 Z2706 100)⟩,⟨⟨(R Z294 u69 69),Z4055,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1101 u54 54),(R (R Z5180 u20 20) u84 84),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2091 57),Z6118,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u104 Z2920 104)⟩,⟨⟨Z476,(R (R (R Z4753 u20 20) u84 84) u91 91),Z476,Z476⟩,⟨Z1305,Z5330,Z1305,Z1305⟩,⟨(R u100 Z2276 100),Z6452,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u62 Z3193 62)⟩,⟨⟨Z615,Z4938,Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z5497 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6931,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3491⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,(R (R (R Z5097 u20 20) u84 84) u91 91),Z909,Z909⟩,⟨Z1942,(R Z5843 u48 48),Z1942,Z1942⟩,Z2769⟩,⟨⟨(R u71 Z322 71),Z4199,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5205,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2149,Z6188,Z2149,Z2149⟩,(R u121 Z2955 121)⟩,⟨⟨Z492,Z4793,Z492,Z492⟩,⟨(R u28 Z1410 28),Z5380,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2297,Z6592,Z2297,Z2297⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z647 u69 69),(R Z4960 u91 91),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u100 Z1754 100),Z5564,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2599,(R Z7200 u80 80),Z2599,Z2599⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5141 u20 20) u48 48) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1996 7),Z5950,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z2827 63)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4526 u48 48),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1172 71),Z5263,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z6272,Z2198,Z2198⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z546,(R Z4876 u48 48),Z546,Z546⟩,⟨(R Z1498 u94 94),Z5415,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2344 u110 110),Z6704,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3352⟩,⟨⟨Z705,Z5015,Z705,Z705⟩,⟨(R u100 Z1799 100),Z5730,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2634,Z7830,Z2634,Z2634⟩,Z3609⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3877,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1070 u69 69),(R (R Z5161 u20 20) u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6032,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u65 Z430 65),(R Z4654 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5294 u48 48),Z1235,Z1235⟩,⟨Z2238,Z6356,Z2238,Z2238⟩,(R (R Z3069 u91 91) u127 127)⟩,⟨⟨(R u28 Z565 28),(R (R Z4915 u20 20) u84 84),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R Z5471 u91 91),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨Z2431,Z6885,Z2431,Z2431⟩,Z3422⟩,⟨⟨(R u71 Z751 71),Z5051,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1858 100),(R Z5769 u48 48),(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2666,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z5082 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,(R Z5817 u48 48),Z1902,Z1902⟩,Z2735⟩,⟨⟨(R Z298 u69 69),(R (R Z4125 u20 20) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1108,(R (R Z5185 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z6136,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2926⟩,⟨⟨Z480,(R (R Z4759 u20 20) u84 84),Z480,Z480⟩,⟨(R (R Z1337 u92 92) u94 94),Z5365,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2280,Z6480,Z2280,Z2280⟩,(R u126 Z3200 126)⟩,⟨⟨Z623,(R Z4945 u48 48),Z623,Z623⟩,⟨(R Z1738 u36 36),(R Z5504 u91 91),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2542 121),Z6974,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R (R Z5104 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z5848 u48 48),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z330 71),(R Z4226 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z5212 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2159,Z6212,Z2159,Z2159⟩,(R u121 Z2959 121)⟩,⟨⟨Z515,(R (R Z4806 u48 48) u91 91),Z515,Z515⟩,⟨Z1455,(R Z5390 u48 48),Z1455,Z1455⟩,⟨Z2308,Z6620,Z2308,Z2308⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z652,(R Z4964 u91 91),Z652,Z652⟩,⟨Z1758,Z5577,Z1758,Z1758⟩,⟨Z2610,Z7292,Z2610,Z2610⟩,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z5145 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5968,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u63 Z2840 63)⟩,⟨⟨Z387,(R Z4562 u48 48),Z387,Z387⟩,⟨(R (R Z1203 u20 20) u32 32),Z5271,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2213,(R Z6300 u80 80),Z2213,Z2213⟩,(R u57 Z3020 57)⟩,⟨⟨Z551,(R Z4885 u48 48),Z551,Z551⟩,⟨(R u62 Z1510 62),(R (R Z5457 u48 48) u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2354 62),Z6731,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3359⟩,⟨⟨(R u7 Z714 7),Z5025,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1846 100),(R Z5736 u48 48),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2646,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u69 69),(R (R Z5166 u20 20) u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6048,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z2885⟩,⟨⟨Z447,(R Z4667 u48 48),Z447,Z447⟩,⟨(R u57 Z1248 57),Z5299,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6380,Z2242,Z2242⟩,(R u28 Z3091 28)⟩,⟨⟨Z587,(R (R Z4919 u20 20) u84 84),Z587,Z587⟩,⟨(R u1 Z1663 1),(R Z5477 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,Z6889,Z2440,Z2440⟩,Z3428⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5059 u20 20) u84 84),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5774,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z2677,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R (R Z5086 u20 20) u84 84),Z873,Z873⟩,⟨Z1911,(R Z5821 u48 48),Z1911,Z1911⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z306 7),(R (R Z4147 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1118,(R Z5193 u91 91),Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z6158,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z484,(R (R Z4763 u20 20) u84 84),Z484,Z484⟩,⟨(R u28 Z1347 28),Z5369,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2284,Z6508,Z2284,Z2284⟩,(R u63 Z3228 63)⟩,⟨⟨Z629,Z4949,Z629,Z629⟩,⟨Z1743,Z5539,Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z6988,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5108 u20 20) u48 48) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1962 104),Z5866,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u126 Z2812 126)⟩,⟨⟨Z334,Z4239,Z334,Z334⟩,⟨(R u7 Z1149 7),(R Z5218 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u110 110),Z6232,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u121 Z2963 121)⟩,⟨⟨Z523,(R Z4811 u91 91),Z523,Z523⟩,⟨(R Z1470 u61 61),(R Z5398 u48 48),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2318 u61 61),Z6644,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3320⟩,⟨⟨Z675,Z4977,Z675,Z675⟩,⟨(R Z1788 u36 36),(R Z5710 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2617,(R Z7428 u80 80),Z2617,Z2617⟩,Z3568⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨Z1049,(R (R Z5151 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z5984,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2855⟩,⟨⟨(R u1 Z405 1),Z4578,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1210 96),(R Z5278 u48 48),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2226,(R Z6320 u80 80),Z2226,Z2226⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z555,(R (R Z4904 u20 20) u84 84),Z555,Z555⟩,⟨Z1553,(R Z5461 u91 91),Z1553,Z1553⟩,⟨(R u62 Z2367 62),Z6761,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3378⟩,⟨⟨(R u7 Z722 7),(R Z5037 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5743,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z2656,Z3647⟩⟩,⟨⟨⟨Z268,Z3885,Z268,Z268⟩,⟨Z1079,(R (R Z5170 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6068,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨⟨Z458,Z4711,Z458,Z458⟩,⟨(R u121 Z1271 121),(R Z5317 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2258,Z6408,Z2258,Z2258⟩,(R Z3119 u92 92)⟩,⟨⟨(R Z596 u92 92),Z4927,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1677 1),(R Z5484 u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2451 u127 127),Z6894,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3446⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5066 u20 20) u48 48) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,Z2693,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5073 u20 20) u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R Z5797 u48 48),Z1885,Z1885⟩,(R u100 Z2700 100)⟩,⟨⟨Z289,Z4027,Z289,Z289⟩,⟨Z1088,(R (R (R Z5176 u20 20) u48 48) u84 84),Z1088,Z1088⟩,⟨Z2083,Z6104,Z2083,Z2083⟩,(R u104 Z2914 104)⟩,⟨⟨Z470,Z4737,Z470,Z470⟩,⟨(R u28 Z1299 28),(R Z5324 u91 91),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u100 Z2273 100),Z6436,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z605,Z4934,Z605,Z605⟩,⟨(R u65 Z1698 65),(R (R Z5491 u48 48) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6900,Z2507,Z2507⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R (R (R Z5094 u20 20) u84 84) u91 91),Z899,Z899⟩,⟨(R Z1922 u69 69),(R Z5839 u48 48),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2764⟩,⟨⟨(R u71 Z319 71),(R (R Z4174 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R Z5201 u48 48),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R Z6176 u80 80),Z2136,Z2136⟩,(R u121 Z2952 121)⟩,⟨⟨Z489,Z4776,Z489,Z489⟩,⟨(R u28 Z1397 28),Z5376,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2291,Z6576,Z2291,Z2291⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z641,(R Z4957 u91 91),Z641,Z641⟩,⟨(R u100 Z1751 100),Z5561,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2582 u54 54),Z7112,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5113 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1992 7),Z5918,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2821⟩,⟨⟨(R u7 Z342 7),Z4402,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5260,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z6252,Z2189,Z2189⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z543 u91 91),(R Z4861 u48 48),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1495 u94 94),Z5404,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2336,Z6668,Z2336,Z2336⟩,Z3335⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5009,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1793 100),(R Z5718 u48 48),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2629,Z7630,Z2629,Z2629⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3874,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1058,(R (R (R Z5158 u20 20) u48 48) u84 84),Z1058,Z1058⟩,⟨(R u104 Z2058 104),Z6028,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u65 Z424 65),Z4630,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,Z5289,Z1224,Z1224⟩,⟨Z2235,(R Z6348 u80 80),Z2235,Z2235⟩,(R u121 Z3046 121)⟩,⟨⟨(R u28 Z562 28),(R (R Z4911 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5468 u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u63 Z2417 63),Z6800,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3388⟩,⟨⟨(R u71 Z746 71),Z5043,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5765,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z2663,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z5079 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z5807,Z1895,Z1895⟩,(R u100 Z2709 100)⟩,⟨⟨(R Z295 u69 69),Z4099,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1102 u54 54),(R (R Z5181 u20 20) u84 84),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2093 57),Z6120,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u104 Z2921 104)⟩,⟨⟨Z477,(R (R Z4754 u20 20) u84 84),Z477,Z477⟩,⟨Z1313,(R Z5333 u48 48),Z1313,Z1313⟩,⟨(R u100 Z2277 100),Z6460,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z618,Z4941,Z618,Z618⟩,⟨Z1706,(R Z5499 u91 91),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z6947,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,(R (R (R Z5098 u20 20) u84 84) u91 91),Z910,Z910⟩,⟨(R (R Z1945 u40 40) u54 54),(R Z5844 u48 48),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,Z2770⟩,⟨⟨(R u71 Z327 71),Z4211,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5206,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z6192,Z2151,Z2151⟩,(R u121 Z2956 121)⟩,⟨⟨Z493,Z4797,Z493,Z493⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z5383 u48 48),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2299,Z6596,Z2299,Z2299⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z649 u69 69),(R Z4961 u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1755,(R Z5566 u48 48),Z1755,Z1755⟩,⟨Z2602,Z7212,Z2602,Z2602⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z5142 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1997 7),Z5956,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z366 71),Z4531,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z5264,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,Z6284,Z2200,Z2200⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z547,Z4879,Z547,Z547⟩,⟨Z1499,(R Z5427 u91 91),Z1499,Z1499⟩,⟨(R Z2345 u110 110),Z6708,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3353⟩,⟨⟨(R u7 Z707 7),Z5017,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,(R Z5733 u48 48),Z1805,Z1805⟩,⟨Z2635,Z7831,Z2635,Z2635⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3878,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u69 69),(R (R Z5162 u20 20) u84 84),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u104 Z2064 104),Z6036,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u65 Z431 65),(R Z4658 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5295 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z6360,Z2239,Z2239⟩,Z3071⟩,⟨⟨(R u28 Z566 28),(R (R Z4916 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z5473 u91 91),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2432,(R Z6886 u80 80),Z2432,Z2432⟩,Z3424⟩,⟨⟨(R Z754 u80 80),Z5052,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1859 100),(R Z5770 u48 48),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2667,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5083 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1903,(R Z5818 u48 48),Z1903,Z1903⟩,Z2738⟩,⟨⟨(R u7 Z302 7),(R (R Z4126 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1109,(R (R Z5187 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u121 Z2117 121),Z6142,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2939 57)⟩,⟨⟨Z481,(R (R Z4760 u20 20) u84 84),Z481,Z481⟩,⟨(R Z1339 u94 94),(R Z5366 u48 48),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2281,Z6484,Z2281,Z2281⟩,(R u126 Z3201 126)⟩,⟨⟨Z625,Z4946,Z625,Z625⟩,⟨(R u100 Z1739 100),(R Z5535 u48 48),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2544 121),Z6976,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3809,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z914 u84 84),(R (R Z5105 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1951 104),(R Z5850 u48 48),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u71 Z331 71),(R Z4227 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5214 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,Z6220,Z2161,Z2161⟩,(R u121 Z2960 121)⟩,⟨⟨Z517,(R Z4807 u91 91),Z517,Z517⟩,⟨Z1461,Z5394,Z1461,Z1461⟩,⟨Z2310,Z6628,Z2310,Z2310⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z653,Z4970,Z653,Z653⟩,⟨Z1763,Z5578,Z1763,Z1763⟩,⟨Z2611,Z7387,Z2611,Z2611⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R (R Z5146 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5970 u80 80),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z2848⟩,⟨⟨(R u1 Z389 1),(R Z4563 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),Z5272,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2220,(R Z6304 u80 80),Z2220,Z2220⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z552 28),(R Z4886 u48 48),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1518 62),(R Z5458 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2356 62),Z6744,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3372⟩,⟨⟨(R u7 Z716 7),(R Z5029 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1847 100),Z5738,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2647,Z3642⟩⟩,⟨⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1076,(R (R Z5167 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u104 Z2070 104),Z6052,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨⟨Z452,Z4679,Z452,Z452⟩,⟨(R u57 Z1254 57),Z5301,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2245,Z6392,Z2245,Z2245⟩,(R Z3092 u64 64)⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4921,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u1 Z1666 1),(R Z5479 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2448 u127 127),Z6890,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3441⟩,⟨⟨Z811,(R (R Z5063 u20 20) u84 84),Z811,Z811⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5775,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R (R Z2689 u20 20) u36 36),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R (R (R Z5088 u20 20) u84 84) u91 91),Z882,Z882⟩,⟨Z1914,Z5828,Z1914,Z1914⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4162 u20 20) u48 48) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),Z5194,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z6160,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z485,(R (R Z4764 u20 20) u84 84),Z485,Z485⟩,⟨(R u28 Z1349 28),Z5370,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2285 100),Z6512,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u63 Z3229 63)⟩,⟨⟨Z631,Z4950,Z631,Z631⟩,⟨Z1744,Z5540,Z1744,Z1744⟩,⟨(R u121 Z2551 121),(R Z7038 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R Z5109 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1963 104),Z5869,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z335 7),Z4243,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5219 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u110 110),(R Z6236 u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u121 Z2964 121)⟩,⟨⟨Z526,Z4815,Z526,Z526⟩,⟨(R Z1472 u61 61),(R Z5399 u48 48),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2319 u61 61),Z6652,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3321⟩,⟨⟨Z677,Z5002,Z677,Z677⟩,⟨(R Z1789 u36 36),Z5711,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2619,Z7508,Z2619,Z2619⟩,Z3570⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3863,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1051,(R (R Z5152 u20 20) u84 84),Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z6008,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2857⟩,⟨⟨(R u65 Z415 65),(R Z4594 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,Z5281,Z1212,Z1212⟩,⟨Z2228,(R Z6324 u80 80),Z2228,Z2228⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u28 Z556 28),(R (R Z4905 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u63 Z1566 63),(R Z5462 u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2368 62),Z6762,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3382⟩,⟨⟨(R u7 Z723 7),(R Z5038 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5748,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z2658,Z3649⟩⟩,⟨⟨⟨Z269,Z3886,Z269,Z269⟩,⟨Z1081,(R (R (R Z5172 u20 20) u48 48) u84 84),Z1081,Z1081⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6076,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u104 Z2907 104)⟩,⟨⟨Z459,Z4714,Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z5318 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2269,Z6416,Z2269,Z2269⟩,(R Z3120 u92 92)⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4929,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u1 Z1678 1),(R Z5485 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2452 u127 127),Z6895,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3447⟩,⟨⟨(R u1 Z825 1),(R (R Z5067 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1873,(R Z5789 u48 48),Z1873,Z1873⟩,Z2694,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33259 ok33259)
