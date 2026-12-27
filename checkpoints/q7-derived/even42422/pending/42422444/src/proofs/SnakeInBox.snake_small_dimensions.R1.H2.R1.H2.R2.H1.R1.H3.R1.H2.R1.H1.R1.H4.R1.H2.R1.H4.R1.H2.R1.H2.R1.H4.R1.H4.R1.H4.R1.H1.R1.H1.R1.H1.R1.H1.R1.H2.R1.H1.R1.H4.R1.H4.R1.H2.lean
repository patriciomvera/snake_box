import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s37240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 864778000343957648) (lf 123155503644712) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 11953868503918762827780) (lf 981890277923356724) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8121032745) (lf 8560081958509419560968) (lf 8121032745) (lf 8121032745))) (node (node (lf 9740205152083120300038) (lf 139648178307083) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 1144034162321113178) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 1116994970223034426) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 7305703363693911605260) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 5771788299) (lf 3288473609) (lf 3288473609)) (node (lf 97318457409680) (lf 9150593952646429409308) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322191048) (lf 9372062992111659581512) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3227913) (lf 8191291199919214952470) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 119856096297044) (lf 102814874558611) (lf 102814874558611)) (node (lf 864795044787617948) (lf 864785690750517292) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 69825498701911) (lf 765696607303057434) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 936849888971980842) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 10201251892) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 1117004865827602484) (lf 127007083520195) (lf 127007083520195)) (node (lf 892973) (lf 8191291192222633558024) (lf 892973) (lf 892973))) (node (node (lf 1155085) (lf 1116978477548142603) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1116978477548240924) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531337228) (lf 9371846814931498893376) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140754200477880) (lf 8781559983183671934988) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1812127763) (lf 981886979388424203) (lf 1812127763) (lf 1812127763)) (node (lf 12819308723) (lf 5771788328) (lf 12819308723) (lf 12819308723)) (node (lf 12544308434414017740820) (lf 8486511192379956658252) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195157) (lf 8191147086930162090010) (lf 3195157) (lf 3195157))) (node (node (lf 156132597465100) (lf 126452897726550) (lf 156132597465100) (lf 156132597465100)) (node (lf 140200686117023) (lf 864785692092792876) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161129118) (lf 999910175803162698) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3547567) (lf 909831590682116158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 1008911879848591424) (lf 11745419427) (lf 11745419427)) (node (lf 57729259986953) (lf 1144034160575987764) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976881) (lf 8781316788803793485836) (lf 7449976881) (lf 7449976881))) (node (node (lf 7527046286980976582794) (lf 123154631229480) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 837755298369716252) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 9150566950839874437184) (lf 5436465227) (lf 5436465227)) (node (lf 14093884496544902398014) (lf 855785094202769428) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86321931657363) (lf 981890281211904064) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989973884518550) (lf 981890277923356712) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1549304248285167688) (lf 1144037459110920276) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3440925) (lf 6494001601647080685604) (lf 3440925) (lf 3440925))) (node (node (lf 2080595991) (lf 1144034160575987723) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 8486421102795223040044) (lf 106115691389105) (lf 106115691389105)) (node (lf 1900708) (lf 7674512142180183867400) (lf 1900708) (lf 1900708)) (node (lf 3375437) (lf 1044957171689521246) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221798021) (lf 102264782405643) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1035940074682630220) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 9150485882748046737466) (lf 128107132035269) (lf 128107132035269)) (node (lf 1007699) (lf 8559982881516640485388) (lf 1007699) (lf 1007699))) (node (node (lf 1433745) (lf 1008900880973791243) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 9371846795140289593372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714443) (lf 1035937872303784008) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 6493992586751244533782) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268893333) (lf 1117002667811340360) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 126450682986536) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 9150621008329054142554) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 855785095410728998) (lf 3195179) (lf 3195179))) (node (node (lf 10671595673) (lf 864776900563173404) (lf 10671595673) (lf 10671595673)) (node (lf 5033746499) (lf 9371927868729675431980) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 6493992579054663139336) (lf 128108608413863) (lf 128108608413863)) (lf 3391835)))) (node (node (node (node (lf 548869) (lf 3375473) (lf 548869) (lf 548869)) (node (lf 1008911880251703440) (lf 900814493675225132) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 112713432342661) (lf 109956800512052) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712016103) (lf 999900281473581064) (lf 16712016103) (lf 16712016103))) (node (node (lf 900799099506311300) (lf 85765396856843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416805) (lf 1117019161626607718) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698537163) (lf 9371927876426256826426) (lf 14698537163) (lf 14698537163)) (node (lf 16712130791) (lf 909828289194442764) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187981) (lf 126452897726516) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 837764092583575592) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 1035940071327039564) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178765) (lf 7453223280784909303834) (lf 3178765) (lf 3178765))) (node (node (lf 120409073901723) (lf 126452897726548) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893935505438) (lf 94563771777068) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 105785658228184424664186958) (lf 792723702625468452) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3522875) (lf 891813893100847152) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 136349643374644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035937878814244998) (lf 123151745450036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927727) (lf 6051198665889813790732) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017446539126980612) (lf 9328558120) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 774704903586414620) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849541) (lf 105558888316992) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007707) (lf 8781650055176219508748) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 1116994971498381370) (lf 14161191059) (lf 14161191059)) (node (lf 12416508055) (lf 136347495333928) (lf 12416508055) (lf 12416508055)) (node (lf 52232641372183) (lf 9372062994310682837068) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 1044936278955327514) (lf 3211543) (lf 3211543))) (node (node (lf 14832345243) (lf 136347495612427) (lf 14832345243) (lf 14832345243)) (node (lf 140200551866543) (lf 9371810775139363586092) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338129) (lf 6051162634893771505672) (lf 6510338129) (lf 6510338129)) (node (lf 3260741) (lf 936856486981271620) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 9060024331) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 918844285347528776) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899512329) (lf 1117019159478976564) (lf 4899512329) (lf 4899512329)) (node (lf 7315726417) (lf 7453160222693544607756) (lf 7315726417) (lf 7315726417))) (node (node (lf 253969) (lf 136348502523944) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 7379562406379015110684) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 9371954901322555981888) (lf 5302214727) (lf 5302214727)) (node (lf 140204310388959) (lf 7305793440084505690132) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85772108734610) (lf 1035933474257109003) (lf 85772108734610) (lf 85772108734610)) (node (lf 136902151184537) (lf 109956934729768) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909840411) (lf 1008926169741606998) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 7305676355290286866468) (lf 3195173) (lf 3195173))) (node (node (lf 6375596055) (lf 1117015860944044043) (lf 6375596055) (lf 6375596055)) (node (lf 17248559295) (lf 981879282807242796) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 6124994647185017716744) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8191246189211708604484) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 109961364463688) (lf 319495) (lf 319495)) (node (lf 10994520702000933650442) (lf 123155503644756) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1044949476249747652) (lf 8043699252721969889338) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 111830139851395718072385586) (lf 8560027917512914272268) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 9150503880653881835548) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 1008916274136924232) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075))) (node (node (lf 10268876937) (lf 112155958018059) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 123151745466408) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 9372063005305799114848) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391789) (lf 936849888703545382) (lf 3391789) (lf 3391789))) (node (node (lf 15100797081) (lf 981870490875019292) (lf 15100797081) (lf 15100797081)) (node (lf 13624713411) (lf 900822184887795764) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 8560027915313891016712) (lf 135805189808295) (lf 135805189808295)) (lf 3162463)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 981879286968041516) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1035937872303685684) (lf 1630279) (lf 1630279)) (node (lf 136355080093896) (lf 7674728314962298044424) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 106507) (lf 85771235786780) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 85765396955164) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921925) (lf 9372062984415078187066) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023655) (lf 7674701295563557027852) (lf 2023655) (lf 2023655))) (node (node (lf 11879456905) (lf 136348770959412) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 94563771711528) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 1008918473160179788) (lf 6107603027) (lf 6107603027)) (node (lf 3326221) (lf 828755800259641370) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539944263818) (lf 136348770959444) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575611) (lf 1144008871808237612) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862875) (lf 101166881923120) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309887) (lf 1071957878195994672) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 102264782635066) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 119852807929908) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718439) (lf 828743704692031500) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 109960223064104) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580123788) (lf 918820090991247388) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724033677) (lf 1116998268757901376) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105565) (lf 828752501322055700) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 105558753935367) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 102260219002920) (lf 12013854871) (lf 12013854871)) (node (lf 6510272585) (lf 136347495612500) (lf 6510272585) (lf 6510272585)) (node (lf 3326231) (lf 7674728324857902694426) (lf 3326231) (lf 3326231))) (node (node (lf 121506572230797) (lf 139647305891926) (lf 121506572230797) (lf 121506572230797)) (node (lf 9371810785588751483038) (lf 8043681230626878980140) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345490641) (lf 7305541231908302716936) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227975) (lf 936857586492899398) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 85772107743243) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 1008916277895102536) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 864793388808405050) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657385143260282928) (lf 6272586616372495335436) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 253963) (lf 94561490010123) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 8265006121918684200988) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 918844280918343752) (lf 7449731143) (lf 7449731143)) (node (lf 1153061708850118846) (lf 8191246162823429537812) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1252017190627065862) (lf 1144019866924613643) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11585104751532957909034) (lf 112155823800360) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696388194831515674) (lf 1035951066443415638) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211559) (lf 936849888569327652) (lf 3211559) (lf 3211559))) (node (node (lf 1564831) (lf 1117019160485757030) (lf 1564831) (lf 1564831)) (node (lf 12953526449) (lf 981879282807259180) (lf 12953526449) (lf 12953526449)) (node (lf 65428391780423) (lf 7305586267904576503816) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375445) (lf 8560199086184591867974) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 10201686100) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 119856968712278) (lf 12550774955) (lf 12550774955)) (node (lf 1044949476249731208) (lf 981886979388637242) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16510501042) (lf 8560036924712169029644) (lf 16510501042) (lf 16510501042))) (node (node (lf 1433759) (lf 105557411659787) (lf 1433759) (lf 1433759)) (node (lf 3288702993) (lf 981870486714236956) (lf 3288702993) (lf 3288702993)) (node (lf 101553310987325458780586000) (lf 8265123239698251857992) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260675) (lf 891813891356016662) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1035940071326973963) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 1008926169741606952) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853149) (lf 666609718919331852) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 7305793449980110340134) (lf 3522861) (lf 3522861))) (node (node (lf 15100780697) (lf 1144000077460652060) (lf 15100780697) (lf 15100780697)) (node (lf 14161633475) (lf 981886979388424244) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185733798) (lf 7674593206973476683784) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1144008873553674284) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 112155958018100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15973564586) (lf 8191246156226359771144) (lf 15973564586) (lf 15973564586))) (node (node (lf 1155211) (lf 981870490002604060) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786243596) (lf 85767544438812) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928551661581) (lf 8043681241621995257920) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905775456441) (lf 8191246158425383026700) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027202705) (lf 900822189115768890) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703204) (lf 1144008871808172072) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569923) (lf 8265123241897275113548) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 8191120065332397817882) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 119852807929867) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 8043618180232095678508) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612367) (lf 114361558327376) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440961) (lf 7674737344151785357360) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 918839887301017664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 139646433148980) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718383) (lf 7453151215494289850380) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552966797) (lf 9060401192) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 1116978477548339228) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989769868) (lf 1035933474257289280) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2089087) (lf 8560036929110215540756) (lf 2089087) (lf 2089087))) (node (node (lf 29139004465171) (lf 105562176667712) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974287270054) (lf 1144016568389681192) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8120967253) (lf 1117012562409111636) (lf 8120967253) (lf 8120967253)) (node (lf 3293467) (lf 8191291202118238208026) (lf 3293467) (lf 3293467))) (node (node (lf 12684861581) (lf 1117012563415990362) (lf 12684861581) (lf 12684861581)) (node (lf 175926223028272) (lf 918828887621337132) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821457) (lf 6493920521460625080328) (lf 17248821457) (lf 17248821457)) (node (lf 3162443) (lf 1044946176573243466) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 94568200896523) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 112160387268684) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 900822185693216826) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007735) (lf 7305604284502109274124) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 94563637493771) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 7527172387765978988572) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 9371864833728054919240) (lf 14966989007) (lf 14966989007)) (node (lf 17249067257) (lf 8560289130689348747284) (lf 17249067257) (lf 17249067257))) (node (node (lf 10256777031044682629126) (lf 109960491614280) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105016045559979) (lf 1144026463994478632) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733439131) (lf 1144040757645852758) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326247) (lf 828755801064947750) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 1144050653854679160) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 1144008871808516140) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118569510) (lf 7305604282303086018568) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3539285) (lf 8560289158177139441734) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740061023700435124228) (lf 126454038847590) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550758563) (lf 139648178307158) (lf 12550758563) (lf 12550758563)) (node (lf 12175256455500821782538) (lf 1144016568389894202) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023543) (lf 7305676342096147333132) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 112155286732811) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 1144000075715493916) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 8486511190180933402696) (lf 123709085556937) (lf 123709085556937)) (node (lf 3482023) (lf 7674737329858134196246) (lf 3482023) (lf 3482023))) (node (node (lf 85232590831888008332066826) (lf 9060401236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 1117015860944044072) (lf 12685107357) (lf 12685107357)) (node (lf 1008927827197264028) (lf 1071933684980760588) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3473717) (lf 8560226090190170095654) (lf 3473717) (lf 3473717))) (node (node (lf 12953264273) (lf 105563317338152) (lf 12953264273) (lf 12953264273)) (node (lf 97926090784102505085681668) (lf 900825483422728244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274569) (lf 828759097586614280) (lf 7047274569) (lf 7047274569)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 1008893188419813520) (lf 136349643374632) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 13490495683) (lf 1008911876090232884) (lf 13490495683) (lf 13490495683)) (node (lf 7047028777) (lf 882806691161735176) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187435657) (lf 85764591550475) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 1035951069798908000) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 1144016568389910586) (lf 13758980291) (lf 13758980291)) (node (lf 8523800663) (lf 7453277316283856453644) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957257) (lf 119852807651339) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 9150620974244193681436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8265082710607389065360) (lf 112155958083660) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260681) (lf 8560289131788860375062) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 123154362794068) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 900814488306352172) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 909811794976522266) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440955) (lf 999900283755282474) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 801734203301724323) (lf 119856968712244) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 127007486189767) (lf 1144026463994478644) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315497005) (lf 8560226073697495678984) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 1144000075715018763) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 1144000075715117084) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 918839882737614912) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905708339384) (lf 8191291194421656813580) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10134659219) (lf 1035930175722176523) (lf 10134659219) (lf 10134659219)) (node (lf 12416606375) (lf 119852807651368) (lf 12416606375) (lf 12416606375)) (node (lf 6376054855) (lf 9150593979034708475980) (lf 6376054855) (lf 6376054855)) (node (lf 3227925) (lf 909828290133966874) (lf 3227925) (lf 3227925))) (node (node (lf 10537361557) (lf 126450683002891) (lf 10537361557) (lf 10537361557)) (node (lf 12819325103) (lf 864785692227010604) (lf 12819325103) (lf 12819325103)) (node (lf 1144037465621381278) (lf 999913474338046032) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178821) (lf 936853188446388286) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 1035933477612863552) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1035951066443415604) (lf 5436416069) (lf 5436416069)) (node (lf 7449944145) (lf 6272568601973985820684) (lf 7449944145) (lf 7449944145))) (node (node (lf 7527046286980775231620) (lf 126452897726504) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 8043618171436002656284) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 9371927879724791709760) (lf 5436465223) (lf 5436465223)) (node (lf 14093884496544365527102) (lf 891813891221798932) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 86321931657349) (lf 1008911878707740736) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 1008911876090232872) (lf 12953526425) (lf 12953526425)) (node (lf 1549304248956272712) (lf 1117019159478976596) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3473693) (lf 828753601907441700) (lf 3473693) (lf 3473693))) (node (node (lf 4228112411) (lf 1035951068658057312) (lf 4228112411) (lf 4228112411)) (node (lf 12953575609) (lf 9150503889449974857772) (lf 12953575609) (lf 12953575609)) (node (lf 15570862244) (lf 8191020976244990836744) (lf 15570862244) (lf 15570862244)) (node (lf 3391821) (lf 7305793463174249873470) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 105563317338123) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 1117004867975446604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 9371846811632964010042) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007667) (lf 8781343810401557757964) (lf 1007667) (lf 1007667))) (node (node (lf 1695889) (lf 1035922479140667403) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 918820091528314908) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1117002666804412488) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 7305649325995941199894) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122774184073) (lf 1117002668079775816) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276715) (lf 136347495596072) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 9372063002007264231514) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 882806693175001126) (lf 3244331) (lf 3244331))) (node (node (lf 12953313437) (lf 900805697582202908) (lf 12953313437) (lf 12953313437)) (node (lf 5570617411) (lf 9150593961442522431532) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941383) (lf 828752500516749320) (lf 135805726941383) (lf 135805726941383)) (lf 3473755)))) (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 1008911880117485712) (lf 918828892184739884) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 13490495621) (lf 109956934729780) (lf 13490495621) (lf 13490495621)) (node (lf 15638257865) (lf 1044936277747367944) (lf 15638257865) (lf 15638257865))) (node (node (lf 900803497552822404) (lf 837755296490422283) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416781) (lf 1144040759390879846) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698504387) (lf 9150593969139103825978) (lf 14698504387) (lf 14698504387)) (node (lf 2040055) (lf 936849886958714892) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 126450682724363) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 864785690750451752) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229187940496) (lf 1117004865827668044) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195149) (lf 6272640667264605274138) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 126450682986507) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608856825886) (lf 981879282806980652) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105784551419033653416149022) (lf 101166076616740) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162431) (lf 936849889374634032) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 139648178307124) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035941177416278150) (lf 126450682986548) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8523735119) (lf 6124985642184786214924) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017453136196747268) (lf 102258474024971) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460010125) (lf 8043555121041219354652) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 981890277923520576) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007675) (lf 7305586274501646270484) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 1144016568389681163) (lf 10403111059) (lf 10403111059)) (node (lf 16577405095) (lf 139646432870440) (lf 16577405095) (lf 16577405095)) (node (lf 6510272597) (lf 119852807929940) (lf 6510272597) (lf 6510272597)) (node (lf 3227927) (lf 1071957876719599642) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 136348770959446) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551866527) (lf 7527172396562072010796) (lf 140200551866527) (lf 140200551866527)) (node (lf 193520556818512) (lf 6124949611188743929864) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342661) (lf 999906881764573252) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 9060401163) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 109961364013128) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1144050653250650164) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047094321) (lf 8191029985643268849676) (lf 7047094321) (lf 7047094321))) (node (node (lf 385041) (lf 136347495235595) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 864776895999770652) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 9150620994035402981440) (lf 6375989323) (lf 6375989323)) (node (lf 140204310388927) (lf 7453367392674450538516) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 83572884127876) (lf 1116998269764829248) (lf 83572884127876) (lf 83572884127876)) (node (lf 136352328261784) (lf 981894675969933352) (lf 136352328261784) (lf 136352328261784)) (node (lf 12765696389844703002698) (lf 1035947767908483158) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227941) (lf 828759099465662500) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 1117015862219309152) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 1008900880974118956) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616135) (lf 6493929528659879837704) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 8560181070686570725444) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 112160387686476) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 126454038577236) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 8265060181606887161914) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023635) (lf 828753600296828940) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 1144008871808172043) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 85767679016988) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436448841) (lf 1035937872303800392) (lf 5436448841) (lf 5436448841)) (node (lf 3195139) (lf 8191102048734865047574) (lf 3195139) (lf 3195139))) (node (node (lf 12416393365) (lf 981896874993221643) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844221098) (lf 126450683002920) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 990912328639266970) (lf 9372063008604333998182) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440941) (lf 999900283486847014) (lf 3440941) (lf 3440941))) (node (node (lf 15101075615) (lf 1008892088639291420) (lf 15101075615) (lf 15101075615)) (node (lf 14161584323) (lf 918836583665713204) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365787996358) (lf 6494001586253917896712) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3211615)))) (node (node (node (node (lf 286739) (lf 3506545) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1008900884732313644) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 1117002666804314164) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040681643) (lf 8560172030501967134728) (lf 16040681643) (lf 16040681643))) (node (node (lf 221195) (lf 85770967367708) (lf 221195) (lf 221195)) (node (lf 90673421184014633310388236) (lf 837755296490520604) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388921869) (lf 7527172407557188288576) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 8191210129628363997196) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 139646432870411) (lf 14026940553) (lf 14026940553)) (node (lf 1466515) (lf 981879282806915112) (lf 1466515) (lf 1466515)) (node (lf 6107619411) (lf 1035940071327055948) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 7010528444612839030810) (lf 3162383) (lf 3162383))) (node (node (lf 8043618171440365453450) (lf 139647037456468) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 7379535393577343860780) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 891809491094913072) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 7305766433879904206896) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1008908581313708090) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 123151745466420) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 7010429357724455305228) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049477) (lf 112159246352424) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 85767544537116) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 1144019866924777536) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105533) (lf 6494001592850987663380) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 105562176651328) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 981886979388424232) (lf 12819161239) (lf 12819161239)) (node (lf 8120967255) (lf 139646433149012) (lf 8120967255) (lf 8120967255)) (node (lf 3162395) (lf 7674737332057157451802) (lf 3162395) (lf 3162395))) (node (node (lf 10537312397) (lf 1008926169741606923) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 8559919828922833928200) (lf 15101321425) (lf 15101321425)) (node (lf 3260743) (lf 999907981276201030) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 85772108652572) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 1035937875659374664) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028745) (lf 8043645209526441345082) (lf 7047028745) (lf 7047028745)) (node (lf 1657385142991847472) (lf 6493947545257412608012) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 385035) (lf 837764092583575563) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 8486367050803601473564) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 8043699260418551283784) (lf 7449862223) (lf 7449862223)) (node (lf 1153061708849987774) (lf 8560181044298291658772) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10256777031044682629126) (lf 109956934729735) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909018) (lf 981896874993221672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350219) (lf 1117015860944044118) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227943) (lf 1044936279626416164) (lf 3227943) (lf 3227943))) (node (node (lf 1826975) (lf 1117019159478976523) (lf 1826975) (lf 1826975)) (node (lf 141300197695665) (lf 1008900880974135340) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 7674521149379438624776) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 8191291226307494019142) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 10201653334) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 123155503644758) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 1008908577555513402) (lf 1663051) (lf 1663051)) (node (lf 991349) (lf 6494019602851450667020) (lf 991349) (lf 991349))) (node (node (lf 1695903) (lf 105562444922932) (lf 1695903) (lf 1695903)) (node (lf 4362477609) (lf 1008892084881113116) (lf 4362477609) (lf 4362477609)) (node (lf 114912858317001) (lf 8486484168583169130568) (lf 114912858317001) (lf 114912858317001)) (node (lf 3318163) (lf 999900282413105174) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 1117004866834595916) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 1035947767908483112) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 792710508083281932) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 7674737338654227218470) (lf 3375413) (lf 3375413))) (node (node (lf 12953297041) (lf 94568200896552) (lf 12953297041) (lf 12953297041)) (node (lf 945866985711370435) (lf 1008908577555300404) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1108016365720617126) (lf 8560036922513145774088) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 109961363914804) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 981896874993221684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1654954) (lf 8560181037701221892104) (lf 1654954) (lf 1654954))) (node (node (lf 1269899) (lf 1008892084880637963) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 981870486713860124) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 8265042170506912530496) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303956185273) (lf 8560181039900245147660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1204243) (lf 918836583665713163) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 105557411659816) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569875) (lf 8486484170782192386124) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 828759098794573850) (lf 3293455) (lf 3293455))) (node (node (lf 156132597514260) (lf 123154362794070) (lf 156132597514260) (lf 156132597514260)) (node (lf 12953575583) (lf 8486340038001930223660) (lf 12953575583) (lf 12953575583)) (node (lf 1144037465621479630) (lf 936857581996605510) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3473729) (lf 8191246178216592326704) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 10847144904496058220550) (lf 105563317502016) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120453641) (lf 1008926169741606964) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452495) (lf 7674512144379207122956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6346382602072256233604) (lf 5771689995) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 1144000075715215388) (lf 3288719399) (lf 3288719399)) (node (lf 990904631520952460) (lf 1116998268757917760) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438225983) (lf 7305703368091958116372) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46732801187861) (lf 105558888153099) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287270038) (lf 918839882200645672) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8120868937) (lf 1144034160575987796) (lf 8120868937) (lf 8120868937)) (node (lf 3326235) (lf 8560226083593100328986) (lf 3326235) (lf 3326235))) (node (node (lf 14832345229) (lf 1117012562409111563) (lf 14832345229) (lf 14832345229)) (node (lf 21475369008) (lf 918828887755554860) (lf 21475369008) (lf 21475369008)) (node (lf 1153045214564942032) (lf 828743704423596040) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195211) (lf 999913478834339920) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 10201653300) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 112160387285068) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035271) (lf 900822185827434554) (lf 128107132035271) (lf 128107132035271)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 94567060389932) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 900805693153017884) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 109956934828104) (lf 16040730831) (lf 16040730831)) (node (lf 17249067233) (lf 8781695095570539806740) (lf 17249067233) (lf 17249067233))) (node (node (lf 10268893331) (lf 1008916276754251848) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 5772050472) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733373595) (lf 1144050653250650198) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424553) (lf 828759099599880230) (lf 3424553) (lf 3424553))) (node (node (lf 12819095703) (lf 1144050653250650123) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 8265123224305089069100) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 7453178234893030866952) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178841) (lf 8781695123058330501190) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205138888510980100) (lf 136349643497592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 1008926173499752538) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 981886979388653626) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523817079) (lf 7453250294686092181516) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 9060384820) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 8265123215508996046876) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 9150593976835685220424) (lf 114912724066449) (lf 114912724066449)) (node (lf 3383707) (lf 8191246163922941165590) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 5772050443) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559213) (lf 1144037459110920232) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1071933685383413772) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 8781587019075087368230) (lf 3506485) (lf 3506485))) (node (node (lf 15100747921) (lf 109961363914792) (lf 15100747921) (lf 15100747921)) (node (lf 11953832472922519257092) (lf 918839882200645684) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274537) (lf 7231916385199915925512) (lf 7047274537) (lf 7047274537)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (node (lf 1008911880251736216) (lf 94568200962092) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 13758931139) (lf 1116998268757737524) (lf 13758931139) (lf 13758931139)) (node (lf 66527500509225) (lf 891813890416492552) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 684626317392527492) (lf 85771235426332) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403964965) (lf 1117015863091724384) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698520779) (lf 8486484160886587736122) (lf 14698520779) (lf 14698520779)) (node (lf 7986798679) (lf 7674638245168773726220) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 119856096297012) (lf 5436219409) (lf 5436219409)) (node (lf 105564995960976) (lf 9372062967922403770396) (lf 105564995960976) (lf 105564995960976)) (node (lf 941365585509941392) (lf 981896874993287244) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293449) (lf 8781695096670051434518) (lf 3293449) (lf 3293449))) (node (node (lf 120409073885339) (lf 123151745449995) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244527) (lf 918828887084269612) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451407) (lf 936833392740794394) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473723) (lf 1044936280029069354) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 123155503644724) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 5772050484) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 94560953106443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 7084324429206577840156) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301387) (lf 918839882871832640) (lf 121510062301387) (lf 121510062301387)) (node (lf 140754200363192) (lf 8781587004781436207116) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10403094675) (lf 1116994971229945914) (lf 10403094675) (lf 10403094675)) (node (lf 12819308711) (lf 123151745187880) (lf 12819308711) (lf 12819308711)) (node (lf 6376054807) (lf 9371954907919625748556) (lf 6376054807) (lf 6376054807)) (node (lf 3326229) (lf 936849887898239002) (lf 3326229) (lf 3326229))) (node (node (lf 10537361549) (lf 126453166162006) (lf 10537361549) (lf 10537361549)) (node (lf 12819325087) (lf 8043645201829859950636) (lf 12819325087) (lf 12819325087)) (node (lf 1144036915530023070) (lf 1044949471014486096) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195205) (lf 999903583229689918) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 1116998270905679936) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 1117015860944044084) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944113) (lf 7010438364923710062604) (lf 7449944113) (lf 7449944113))) (node (node (lf 139275) (lf 126450682626059) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 9150422815860589019164) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 8486511185782886891584) (lf 6376005711) (lf 6376005711)) (node (lf 141304358887647) (lf 936849887495585812) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 702645114753925252) (lf 1008911876090232843) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16711688377) (lf 1116998268757737512) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248956256328) (lf 1144040757645852756) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3490077) (lf 7305658340891777351716) (lf 3490077) (lf 3490077))) (node (node (lf 6375596059) (lf 1035951066443415563) (lf 6375596059) (lf 6375596059)) (node (lf 12953575601) (lf 9371864818334892130348) (lf 12953575601) (lf 12953575601)) (node (lf 1605796) (lf 8559955857719852957704) (lf 1605796) (lf 1605796)) (node (lf 3457357) (lf 8560181067388035842110) (lf 3457357) (lf 3457357)))) (node (node (node (lf 73735) (lf 105563317952576) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 10201251924) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128106595131529) (lf 918836584202731578) (lf 128106595131529) (lf 128106595131529)) (node (lf 811059) (lf 6125057699778824273932) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 1116987274648551468) (lf 1302667) (lf 1302667)) (node (lf 26941189365801) (lf 918820091662532636) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 1144024264971288648) (lf 16040714439) (lf 16040714439)) (node (lf 1157564758855778496) (lf 6494001593950499291158) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10268893321) (lf 1144024265575612488) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276699) (lf 139646433132584) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 9150621011627589025888) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867))) (node (node (lf 15100797085) (lf 85772108202012) (lf 15100797085) (lf 15100797085)) (node (lf 6644359235) (lf 9150620983040286703660) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941351) (lf 7305649318299359805448) (lf 135805726941351) (lf 135805726941351)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 94568201224236) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 981894675969933364) (lf 13758931077) (lf 13758931077)) (node (lf 136904835915977) (lf 7305766411889671651336) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 900803498022609030) (lf 864776894657298443) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926403915789) (lf 1144050654995529848) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043708269824413548682) (lf 9371954898024021098554) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114783975) (lf 7305766414088694906892) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940557) (lf 136348502523956) (lf 14026940557) (lf 14026940557)) (node (lf 3557187603) (lf 918828887084204072) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1144026463994544204) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 828753601236353050) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 136348502523988) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732696719620923834398) (lf 1008900880973856812) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 105785658228184424395685918) (lf 101166210785318) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244351) (lf 999900284157935664) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 900822190256619578) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 136347495596084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523735087) (lf 6272559594774731063308) (lf 8523735087) (lf 8523735087))) (node (node (lf 95118293082253) (lf 105562176487464) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580123812) (lf 9150359765465805717532) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793849485) (lf 1008911876090396736) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007725) (lf 7674539170375017906196) (lf 1007725) (lf 1007725))) (node (node (lf 12013723795) (lf 900825487650652224) (lf 12013723795) (lf 12013723795)) (node (lf 16577405079) (lf 864793387331960872) (lf 16577405079) (lf 16577405079)) (node (lf 5839167561) (lf 123151745466452) (lf 5839167561) (lf 5839167561)) (node (lf 3277079) (lf 7674701303260138422298) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186389) (lf 139647037456470) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325167) (lf 900814489111822380) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212113) (lf 6272523563778688778248) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162439) (lf 1044942878038360132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 126452897726475) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 109961364029512) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094345) (lf 7379562422871689527354) (lf 7047094345) (lf 7047094345)) (node (lf 1657385143260479568) (lf 8781325796003048243212) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 647185) (lf 139647037456424) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 864776896133988380) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 9372062987713613070400) (lf 7449731147) (lf 7449731147)) (node (lf 140203773386943) (lf 7674728321559367811092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85771907383428) (lf 1116998268757737483) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 1008916274136809512) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 1117012562409111638) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3309861) (lf 7305703376888051138596) (lf 3309861) (lf 3309861))) (node (node (lf 1302683) (lf 1144037459715145824) (lf 1302683) (lf 1302683)) (node (lf 12953559225) (lf 1116987273641623596) (lf 12953559225) (lf 12953559225)) (node (lf 61029942616103) (lf 828744803935240200) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 8560226106682844512324) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 10201653332) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 136349643374676) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044945627757707400) (lf 9150503897146556252218) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023603) (lf 7305658327697637818380) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 102258474123275) (lf 1433735) (lf 1433735)) (node (lf 3288703017) (lf 1008892084881096732) (lf 3288703017) (lf 3288703017)) (node (lf 6510223437) (lf 1117002666804428872) (lf 6510223437) (lf 6510223437)) (node (lf 3227907) (lf 7305703369191469744150) (lf 3227907) (lf 3227907))) (node (node (lf 12416393353) (lf 1008918475777507404) (lf 12416393353) (lf 12416393353)) (node (lf 855787295844221082) (lf 136347495612456) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305051) (lf 101164197568520) (lf 15101305051) (lf 15101305051)) (node (lf 3457325) (lf 1044936279760633894) (lf 3457325) (lf 3457325))) (node (node (lf 10537345169) (lf 1035913686403563548) (lf 10537345169) (lf 10537345169)) (node (lf 13624729795) (lf 102260219002932) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365787996326) (lf 828753600028393480) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3244383)))) (node (node (node (node (lf 548883) (lf 3539313) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 1035922482496585772) (lf 3422904355) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 1144024264971190324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1949898) (lf 7453376393276635529224) (lf 1949898) (lf 1949898))) (node (node (lf 352267) (lf 85767678558219) (lf 352267) (lf 352267)) (node (lf 11068532859376786292748) (lf 864776894657396764) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 42336231399437) (lf 900825484228100160) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264583272) (lf 7453376395475658784780) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1450129) (lf 139647305891892) (lf 1450129) (lf 1450129)) (node (lf 12550824099) (lf 1008900880973791272) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 1117004865827684428) (lf 6107586627) (lf 6107586627)) (node (lf 3211535) (lf 7453250302382673575962) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 139646433132555) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 7527109346167288709164) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862863) (lf 1044931878425788464) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375425) (lf 8560145030894435418160) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 1116994972370796602) (lf 56628003282983) (lf 56628003282983)) (node (lf 40136939708425) (lf 126450683002932) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093893) (lf 9060384808) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580074636) (lf 981870486713958428) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769924) (lf 981890277923536960) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1810621) (lf 828753600833699860) (lf 1810621) (lf 1810621))) (node (node (lf 7748434236364146507923) (lf 105558753935371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454247) (lf 1035930175722176552) (lf 16577454247) (lf 16577454247)) (node (lf 8120885321) (lf 1008926169741606996) (lf 8120885321) (lf 8120885321)) (node (lf 3195163) (lf 7674755346455666966554) (lf 3195163) (lf 3195163))) (node (node (lf 12684861589) (lf 1008926172627337306) (lf 12684861589) (lf 12684861589)) (node (lf 175926223028272) (lf 9150485875051465343020) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821471) (lf 5534689829625983565832) (lf 17248821471) (lf 17248821471)) (node (lf 3293511) (lf 1044943977549987910) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 10201653288) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 1117002668952191048) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 9150449853951027707962) (lf 114912455614661) (lf 114912455614661)) (node (lf 1657384043480219696) (lf 828747003226963980) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 647199) (lf 864785690750451723) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 9150449837458353291292) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 8486421118188385828936) (lf 14027448523) (lf 14027448523)) (node (lf 1153061708313116862) (lf 7674755343157132083220) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1252047976952643590) (lf 109960223178824) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 11585104751532957843482) (lf 1008918473160097832) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350171) (lf 1144037459110920278) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 7305766427282834440228) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 1117019160754192486) (lf 10671579287) (lf 10671579287)) (node (lf 17248559289) (lf 1035922479141011500) (lf 17248559289) (lf 17248559289)) (node (lf 108203214782563847118798918) (lf 8191029983444245594120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424597) (lf 8560226107782356140102) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 119856969113690) (lf 1122313) (lf 1122313)) (node (lf 11745452195) (lf 126454038577238) (lf 11745452195) (lf 11745452195)) (node (lf 99739700883462732043010058) (lf 1035930175722389562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958549) (lf 828755799320117260) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 109960223064116) (lf 1695919) (lf 1695919)) (node (lf 3288670225) (lf 1035913683047989276) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573325) (lf 9150566955237920948296) (lf 123709085573325) (lf 123709085573325)) (node (lf 3350935) (lf 1044936278686892054) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 1117004865827602443) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 1117012562409111592) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 792710508485935116) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 8191246172719034187814) (lf 3391797) (lf 3391797))) (node (node (lf 15100780689) (lf 10200973352) (lf 15100780689) (lf 15100780689)) (node (lf 1613893) (lf 1116994970222805044) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 6494019600652427411464) (lf 1908841) (lf 1908841)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 112160387203124) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 1008918473160097844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973564586) (lf 8781541966586139164680) (lf 15973564586) (lf 15973564586))) (node (node (lf 1400971) (lf 1035913683047514123) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1008892084880736284) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 8486403099391829803072) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140754200477928) (lf 8781541968785162420236) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1543675923) (lf 102260219002891) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 112155286732840) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119860928987282) (lf 9150566957436944203852) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326223) (lf 7305703371390492999706) (lf 3326223) (lf 3326223))) (node (node (lf 156132597514252) (lf 123151745466379) (lf 156132597514252) (lf 156132597514252)) (node (lf 17114341567) (lf 9150422824656682041388) (lf 17114341567) (lf 17114341567)) (node (lf 1008928926708908190) (lf 999907976779907142) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506497) (lf 8560181059691454447664) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 10847144907794660253702) (lf 105563317518400) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028807) (lf 1035947767908483124) (lf 7047028807) (lf 7047028807)) (node (lf 140203773452463) (lf 8191020978444014092300) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7526974222789667537028) (lf 123154362794024) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 7527109337371195686940) (lf 4228259887) (lf 4228259887)) (node (lf 990906280989720716) (lf 1144019866924793920) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 14093884496544902529118) (lf 8560081965106489327636) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46732801122309) (lf 105562445103168) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107986675349635222) (lf 105558753935400) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8120967241) (lf 1035951066443415636) (lf 8120967241) (lf 8120967241)) (node (lf 3375389) (lf 8781587012478017601562) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 1117012563684425818) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421873) (lf 8043699245025388494892) (lf 106115691421873) (lf 106115691421873)) (node (lf 15637979301) (lf 7231790284410349322248) (lf 15637979301) (lf 15637979301)) (node (lf 3244363) (lf 1044949475108126800) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074183301) (lf 10201686068) (lf 11074183301) (lf 11074183301)) (node (lf 10920940892388331929636) (lf 981896879154085964) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912455614601) (lf 8043681238323460374586) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 7674539165976971395084) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 94563771711499) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8043681221830785957916) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 981894675970031688) (lf 13893198023) (lf 13893198023)) (node (lf 17249067201) (lf 6272586621870053474326) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671562903) (lf 1035937874518523976) (lf 10671562903) (lf 10671562903)) (node (lf 103916399648939) (lf 119852807913512) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066955) (lf 8486511200076538052698) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457321) (lf 7305703377987562766374) (lf 3457321) (lf 3457321))) (node (node (lf 14966579351) (lf 85772107841564) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 8486484153190006341676) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 7674539163777948139528) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277145) (lf 8781695128555888640080) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605864921497911300) (lf 136349643530360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 1035947771264024666) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 1008908577555529786) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147495) (lf 8191120057635816423436) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 5637570571) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 8486484144393913319452) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 9371954905720602493000) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 8560181045397803286550) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 9328836692) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559197) (lf 1117019159478976552) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034775) (lf 792714906532446228) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 7305703380186586021930) (lf 3522869) (lf 3522869))) (node (node (lf 15101075609) (lf 10201235496) (lf 15101075609) (lf 15101075609)) (node (lf 11953868501719538221060) (lf 105558753935412) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500754985) (lf 7305703361494888349704) (lf 66527500754985) (lf 66527500754985)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 1008911880251736208) (lf 864785696656195628) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13758963909) (lf 918844280247222324) (lf 13758963909) (lf 13758963909)) (node (lf 13282196222757367775272) (lf 936849886690279432) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7379382255801213173892) (lf 774704900767711243) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 1144037460855996512) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 9150566947541339553850) (lf 13893198019) (lf 13893198019)) (node (lf 17114800375) (lf 8191147079233580695564) (lf 17114800375) (lf 17114800375))) (node (node (lf 9731940489) (lf 123154631229492) (lf 9731940489) (lf 9731940489)) (node (lf 105564995944592) (lf 94561490010152) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322190992) (lf 1008918473160163404) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326217) (lf 7305649328194964455450) (lf 3326217) (lf 3326217))) (node (node (lf 120407194820755) (lf 123154631229524) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956091) (lf 94563637559340) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418591) (lf 792723702222815268) (lf 69825364418591) (lf 69825364418591)) (node (lf 3506491) (lf 882806693846089776) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 126454038577204) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 119852807913524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735143) (lf 5682263784414951669772) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000833945388945089052676) (lf 3489988619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 774704903452196892) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 9150503900445091135552) (lf 114912724082829) (lf 114912724082829)) (node (lf 1040507) (lf 8560289126291302236172) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 1116994970222805003) (lf 12013707411) (lf 12013707411)) (node (lf 12819308695) (lf 126450682724392) (lf 12819308695) (lf 12819308695)) (node (lf 5839052823) (lf 9150621000632472748108) (lf 5839052823) (lf 5839052823)) (node (lf 3162391) (lf 999900282681540634) (lf 3162391) (lf 3162391))) (node (node (lf 12684861595) (lf 136348502523990) (lf 12684861595) (lf 12684861595)) (node (lf 17114325179) (lf 9150449846254446313516) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 5460866824533992112136) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 891820490707484740) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1144019868669952064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 1144037459110920244) (lf 7047028805) (lf 7047028805)) (node (lf 7449747505) (lf 7305586270103599759372) (lf 7449747505) (lf 7449747505))) (node (node (lf 139271) (lf 126453166161960) (lf 139271) (lf 139271)) (node (lf 4228243495) (lf 9371783744745506291740) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 9150593972437638709312) (lf 7449747535) (lf 7449747535)) (node (lf 141304358887615) (lf 999900282278887444) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 702645114753925252) (lf 1035933476472012864) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16711622809) (lf 109956800512040) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1144050653250650196) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 8560036937906308562980) (lf 3522845) (lf 3522845))) (node (node (lf 4228112407) (lf 1117015861950873696) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 94563772039212) (lf 141300197744817) (lf 141300197744817)) (node (lf 15570862244) (lf 6051207670890045292552) (lf 15570862244) (lf 15570862244)) (node (lf 3490125) (lf 7674737355146901635140) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 109961364430920) (lf 188423) (lf 188423)) (node (lf 10994520702001000833034) (lf 119856968712276) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 128107132035209) (lf 918836584336949306) (lf 128107132035209) (lf 128107132035209)) (node (lf 679987) (lf 6272631652368769122316) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 1116987273641295883) (lf 1433739) (lf 1433739)) (node (lf 3288719401) (lf 8043699236229295472668) (lf 3288719401) (lf 3288719401)) (node (lf 16040845519) (lf 981894675970048072) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 828753600967917590) (lf 3162371) (lf 3162371))) (node (node (lf 12416393367) (lf 112155823800331) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 119852807929896) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 9371981940512506298464) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375405) (lf 909828290939273254) (lf 3375405) (lf 3375405))) (node (node (lf 12953313433) (lf 85772108218396) (lf 12953313433) (lf 12953313433)) (node (lf 13356277955) (lf 9372062976718496792620) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 7674584199774221926408) (lf 131407143297191) (lf 131407143297191)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 94568201240620) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 1008916274136809524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712016073) (lf 7305793433487435923464) (lf 16712016073) (lf 16712016073))) (node (node (lf 1138699) (lf 85767544340491) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 774704900767809564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1679437) (lf 9150620990736868098106) (lf 1679437) (lf 1679437)) (node (lf 2089207) (lf 7453340366678639755276) (lf 2089207) (lf 2089207))) (node (node (lf 1187977) (lf 136347495333899) (lf 1187977) (lf 1187977)) (node (lf 1532083) (lf 94563637493800) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 981896874993303628) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 7453232287984164061210) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 136347495596043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732696719070832476190) (lf 1116987273641361452) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025195727) (lf 101166210834470) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277119) (lf 1044936280431722544) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 102264782618682) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 139646433132596) (lf 1646665) (lf 1646665)) (node (lf 13503584176538181550126) (lf 6493920523659648335884) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112710479126669) (lf 105557411561483) (lf 112710479126669) (lf 112710479126669)) (node (lf 792728653582860428) (lf 9371720694350722990108) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301381) (lf 1035933474257272896) (lf 121510062301381) (lf 121510062301381)) (node (lf 208915397509228) (lf 8559982885914686996500) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14161207443) (lf 918839882200645643) (lf 14161207443) (lf 14161207443)) (node (lf 12819259559) (lf 918836583665713192) (lf 12819259559) (lf 12819259559)) (node (lf 8120885333) (lf 126450683002964) (lf 8120885333) (lf 8120885333)) (node (lf 3293463) (lf 7305793443383040573466) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186381) (lf 139646433148939) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325151) (lf 900814489246040108) (lf 17114325151) (lf 17114325151)) (node (lf 15101321437) (lf 828739306377019400) (lf 15101321437) (lf 15101321437)) (node (lf 3211591) (lf 1071964475802632260) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 85772108619804) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 981894680130830408) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436416009) (lf 864793388674187322) (lf 5436416009) (lf 5436416009)) (node (lf 1657385143260479536) (lf 6125012663782550487052) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 90119) (lf 139646432772107) (lf 90119) (lf 90119)) (node (lf 11879702695) (lf 8043645193033766928412) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 918844280784126024) (lf 6375989319) (lf 6375989319)) (node (lf 1153061708850118878) (lf 7674737328758622568468) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 85772108734596) (lf 1144019867529101376) (lf 85772108734596) (lf 85772108734596)) (node (lf 34638576050203) (lf 1117002666804314152) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844702937114) (lf 1144034160575987798) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162407) (lf 8560081973902582349860) (lf 3162407) (lf 3162407))) (node (node (lf 1302679) (lf 1144037459110920203) (lf 1302679) (lf 1302679)) (node (lf 12953559217) (lf 1144008871808499756) (lf 12953559217) (lf 12953559217)) (node (lf 57731273252903) (lf 7231799291609604079624) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 7674755370644922777670) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 10201235467) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 139648178307156) (lf 11611234467) (lf 11611234467)) (node (lf 1044949476249747592) (lf 102260353433658) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1728691) (lf 8191102043237306908684) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 102263909990452) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 1116978477548601372) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 1144024264971305032) (lf 6510223433) (lf 6510223433)) (node (lf 3252619) (lf 8781442895090918227990) (lf 3252619) (lf 3252619))) (node (node (lf 828746454143238280) (lf 1008918473160097803) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855787295844155546) (lf 139646433148968) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853197) (lf 666609718516678668) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 1071957877524906022) (lf 3506477) (lf 3506477))) (node (node (lf 12953297049) (lf 1116978479696379932) (lf 12953297049) (lf 12953297049)) (node (lf 14161600707) (lf 102260353220660) (lf 14161600707) (lf 14161600707)) (node (lf 1071984270166769830) (lf 7305658325498614562824) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 1116987275789402156) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 112155823800372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1949866) (lf 7674737322161552801800) (lf 1949866) (lf 1949866))) (node (node (lf 614411) (lf 981870486713761803) (lf 614411) (lf 614411)) (node (lf 11068532857727317475340) (lf 918820090991149084) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 900825484362317888) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303956300009) (lf 7674737324360576057356) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1712273) (lf 864793387331960843) (lf 1712273) (lf 1712273)) (node (lf 12550824083) (lf 1116987273641295912) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 1144026463994560588) (lf 6107586579) (lf 6107586579)) (node (lf 3244303) (lf 7674611231267590848538) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 119855827861590) (lf 1286173) (lf 1286173)) (node (lf 140200686117051) (lf 837764094328520748) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862815) (lf 1071953476190060592) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408193) (lf 7305793455477668479024) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 900825488791502912) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416071) (lf 136347495612468) (lf 5436416071) (lf 5436416071)) (node (lf 17114718415) (lf 7305577262904345001996) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835717) (lf 5637472267) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 1008892084880834588) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 1008911876090413120) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17181671612) (lf 7305658332095684329492) (lf 17181671612) (lf 17181671612))) (node (node (lf 1220629) (lf 105562445086784) (lf 1220629) (lf 1220629)) (node (lf 855785096216887446) (lf 1116994970222805032) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510256201) (lf 1035947767908483156) (lf 6510256201) (lf 6510256201)) (node (lf 3244315) (lf 8191264180520473935898) (lf 3244315) (lf 3244315))) (node (node (lf 14832345237) (lf 1035947767908483083) (lf 14832345237) (lf 14832345237)) (node (lf 21475369022) (lf 9371846803936382615596) (lf 21475369022) (lf 21475369022)) (node (lf 15101305041) (lf 6124985639985762959368) (lf 15101305041) (lf 15101305041)) (node (lf 3342663) (lf 1071965575314260038) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 10200875019) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 1144024266716463176) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 7527172404258653405242) (lf 128106595147973) (lf 128106595147973)) (node (lf 958547) (lf 7010456379322219577356) (lf 958547) (lf 958547))) (node (node (lf 647215) (lf 918828887084204043) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 9371810766343270563868) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 9150503904843137646664) (lf 14027448519) (lf 14027448519)) (node (lf 1148553160883421374) (lf 8560199058696801173524) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1252047977422446598) (lf 109956934729739) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 11585104749883086422042) (lf 1117004865827602472) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733439179) (lf 1117019159478976598) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309863) (lf 7674737337554715590692) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 1144040757645852683) (lf 12819095707) (lf 12819095707)) (node (lf 17248559281) (lf 1116987273641639980) (lf 17248559281) (lf 17248559281)) (node (lf 108203214782563847118798886) (lf 8559964864919107715080) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490133) (lf 8781587036667273412678) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926016521) (lf 123155503964256) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550791339) (lf 136349643374678) (lf 12550791339) (lf 12550791339)) (node (lf 12175202411205714526218) (lf 1116994970223018042) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 958517) (lf 7010528436916257636364) (lf 958517) (lf 958517))) (node (node (lf 7600842271574581133446) (lf 109955995041803) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477585) (lf 1116978477548617756) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573321) (lf 9371927884122838220872) (lf 123709085573321) (lf 123709085573321)) (node (lf 3449251) (lf 7305793441184017317910) (lf 3449251) (lf 3449251))) (node (node (lf 85231410240267290920763402) (lf 1144026463994478603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 1144034160575987752) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 101164466003980) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 8560181054193896308774) (lf 3424565) (lf 3424565))) (node (node (lf 15101075613) (lf 102264782405672) (lf 15101075613) (lf 15101075613)) (node (lf 46734412161093) (lf 1144016568389681204) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032807) (lf 7305676339897124077576) (lf 8121032807) (lf 8121032807)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 10201235508) (lf 12013854883) (lf 12013854883)) (node (lf 113812943986883) (lf 1035940071326974004) (lf 113812943986883) (lf 113812943986883)) (node (lf 893005) (lf 7674755336560062316552) (lf 893005) (lf 893005))) (node (node (lf 1663115) (lf 1116978478555529244) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 1035913683047612444) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124496039062568972) (lf 9150485886046581620800) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1153058410315186360) (lf 8191264172823892541452) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1812111379) (lf 102260353220619) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 5637570600) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5704818709) (lf 9371927886321861476428) (lf 5704818709) (lf 5704818709)) (node (lf 3178773) (lf 7674638252865355120666) (lf 3178773) (lf 3178773))) (node (node (lf 1279038238836817932) (lf 123154631229526) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117039) (lf 7379562415175108132908) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479582) (lf 936859781019861066) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522881) (lf 8781541988576371720240) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 981890282084319296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528713) (lf 1117012562409111604) (lf 4899528713) (lf 4899528713)) (node (lf 1144045712428351662) (lf 8559955859918876213260) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7527046280383705464964) (lf 123151745089547) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 837755298235498524) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 8265123235300205346880) (lf 1695823) (lf 1695823)) (node (lf 14093884496544902529086) (lf 8781442893991406600212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981046450943836164) (lf 981890277923356683) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974287171734) (lf 105558888153128) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1549291054145634376) (lf 1117015860944044116) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3391773) (lf 8781650062872800903194) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 1144034161180262490) (lf 1302559) (lf 1302559)) (node (lf 12953575613) (lf 8265060173910305767468) (lf 12953575613) (lf 12953575613)) (node (lf 1900740) (lf 7305577260705321746440) (lf 1900740) (lf 1900740)) (node (lf 3342667) (lf 1071971072872398928) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 102264783036474) (lf 13221666949) (lf 13221666949)) (node (lf 10920940892388331913224) (lf 1008918476918358092) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128106595147913) (lf 8265042167208377647162) (lf 128106595147913) (lf 128106595147913)) (node (lf 974899) (lf 8191048000041778364428) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 981879282806915083) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 9150485866255372320796) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 1008916274136907848) (lf 14966972619) (lf 14966972619)) (node (lf 17249018081) (lf 6125057705276382412822) (lf 17249018081) (lf 17249018081))) (node (node (lf 711652314142883974) (lf 1035937872303685643) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916399648923) (lf 123151745450024) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 9150593986731289870426) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 8560081975002093977638) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 774704908015599644) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 9150566939844758159404) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288199) (lf 6125057697579801018376) (lf 135805324288199) (lf 135805324288199)) (lf 3359067))) (node (node (node (lf 9740205152082650513412) (lf 139648178380926) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 1117012564556841050) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 1035930175722405946) (lf 13893214411) (lf 13893214411)) (node (lf 8121147479) (lf 8781415867995595816972) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 9060401204) (lf 5435957261) (lf 5435957261)) (node (lf 105564995961004) (lf 9150566931048665137180) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085524113) (lf 9150620998433449492552) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211529) (lf 8781541974282720559126) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 119852807913483) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 1144050653250650152) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701915) (lf 765696606900404250) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359035) (lf 909828291207708714) (lf 3359035) (lf 3359035))) (node (node (lf 15101075601) (lf 10201251880) (lf 15101075601) (lf 15101075601)) (node (lf 11953868503918561476612) (lf 105558888153140) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8121032777) (lf 7674638242969750470664) (lf 8121032777) (lf 8121032777)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p37240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0485b515b891e141a8acc7af0f7720ac3dd5157813a0b3407b515580e20b3c07b5153888a13c28a8c0e301ea0c028a7c03d0151435686a80d8a29b038c1825143820213248a15149898201941f09148a29701948a4c43b082d1c5e06c87170e0201f238ec71d01b1451e06f80f10601451638087cca287096c22086ef80ca1bba389c71301b10e3e1a7838ea28342e411c513f87060d0289ec0650496010403c50e180ca010c225807aa18706fc06f80f10d760e341d983048eaf019487087f10eae08dc00980072185438603287050e5e438286ad0d5047944ee35d838c8f1f201c3c751398e561cda3b2c7f10ec944de03781dd02bd1e9e40c87a6a26b086415847b78f261eda3a7c74f01b144ce02c82a122630864118512f82160bf2896c16b069544ae03280fb014a01ec894c7010e190546090815084c70d3c13151278a2615f42a6512583ae448e16883b0a22f03c488b5121812a098a883c673220d447e17583baa23b04541e8910ea2370e1c1da5119907e1e064188780a22f037c1825115822a0c12889c7cf0f261c42212c07309ae0f9c212511180ba052a887c2cf060943ae04c810b054e43aa886c81f0f31442e34a91098d5e2074418882e8ebb20443ae51078cf61a52882c83f0fc320c43f0477f8efe20f43ca910385e60ed240fc821103d1c6e38d80d88fa720c43e951018cee0c2c18d5099a1321dfa360c6830b021b02851c30b063120ee41e883b21451c86390882b0dfd43fe0878165010943f60908158a1f7136c07b50f989ce168237ac1070de943de0b683c3021e08023b0c2650e2b036438a87608ebf20a43af50f58426174c11f475390321d4a380c8190e0143be034824f21dd435e033815082b3019c06c90d702b143ce41e877ea1e319dc18c90a10d29416e028905aa1df00fc03c470b90561c2a876c6fb0d8143ae02c80baa1cb20ac3b050d5a1aa1d4a868c06921c91d3e38988290e111bd604c804f01751bce3db80d90dea1c72374c74f0eae1ba437986fd0f6a43423d8c71701b11bbe06c87130e2e1ba437786fd0f624346868807ca1d320643d850e78eae1fc43da50e5842608e2871c3e10a521072870c079000a054286fc0532059437604f90db89aa03da86cd0d301b11cae40c872aa1af1cac86ac8190e2d434e38c905702a143460048416a19f0164118472790521c9a85ac07901b242d437e50bfa17e1d3a866c1c102a1432e414874ea19301b4042473590561cd23d6c8290f591c564158714a18f0f141d8419181360642862c0df05f91cb639688070ea9430e0a8807921831c9c85fc8290df942f64158720a1771bcc3ab50b98eae0364379871a832b026c0ca50b7842608da0cac12b032942d64148712811701b4045480f8c9e1be637c880ea16701cc1f38428a163008c01b8230a01f015480750af8d7e1bee41d86fb105b20b435750ad813606527f6c67b1fd942ae07983b0a12342443bf50a9843e19c2853c0af097942960b9819aa14719ec8495085a10a1dfa850c81d0eeb20c43ba46f7903e1bdc3cc83b4a13f0b8c1da50958d5e16ac84a882ea13b1a2c37083450d41426e8288038a1331bec3ca509785e6400a84ac8310fe9424e35386c08eef1ddc1db86f70f31424641e8772a11f0c6c829c6af20a61dda3eac8210fa91f7e3ef883d0e79423634386d0a1171f943fc8786a11320f43ef50878fbe421641e881aa1071d04840c8210eed41fe1be86b6a0fb0b5c13d45178a22145c1fc80190f4620a4373507b8ade121425a50798d4e1af4326850b907620f440445018a02038c28550778db21a7a83ac01f006a103a839c21b04320dc2838c219053e09ea837c4e3207d41b60368111010916e61f685b8a0d71b7c3525069a0be388c21e8e16a0cf0ddc1b8506581be038c2ce478b90521e2a831c6dd20c30dec35b505f889a10dc70d505d80e6109282dc06d021e05a404340018012001400084c3086e149c20a815320b31ecc82bc8070e59415621385df0ce1414e4108832a0a3086c338504f80e61374212504d8d0e166a825c16b02894126039869d0d1210b2823c10f039e0594100504589ce03da821c5730971410626c903f83a6167281ec6e10d4940ee34486a2a07300d40a650378afe16aa81ac10f039e05941015033821e01b40b680848fd320a43f4503182c2048c0a3502f8ae612f2105c0dd01d6081a102c20b01be0812816c06d08ce0222815c6870d4140a62d9902789b21422812c305204703c4103502180da0444044501f80da1194044501d822a0c0a80dc11520330f44182501789e21eb441487c8a02b0b4c31f45b9813e137424645b78b7216dc35b50138b6216b435b501183a6080410186e30b5e1ada804c09f07d240222cfc4d700e611541f384268b37167c079859aa00b135c802500f80da044c2318088a01b074c2d984d90b41402e036811308c6021a804c4a309aa1232803c4d708ba1092802c45d0a11400e35783b5105e20c43cb50018aee3ffe1bf86b69ffb15dc35b4ffb8a963fe635787df107a20b27fbc21d04f53fd61488ff38d5e1db440888349fe315cc35b44ff89ee13fc07b4fef8ce619ec35385f10be617d43128fed8d2a1afc40d8feb907a20ea7f4c133031d3f9e31082ef0ca93f96354857d0a26152a7f1c61f09353f86177862105213f7e27584ef1a45) (ReplayFast.packedGroup 6 0x48660e88208a42f0464180521589b2168a909c035024e04a421685e38bc619c21f7c3ef0ce11c5604a82c3069e1c52908d0bf0471483e16883c1240948368a5840e87af06ec90683cf87ae0f3c35b520d837216dc182830701ea02e4283520b8a4a054a904c2d1022a0f1417e52078a22152a8d0c20f234244f2902c1190609480e22b8426a40301bc0ed80f6a3ff16cc104515d80ba457440251fd87961ada8fdc03d088a125c8fcc07b23ef44a405351f58c6e1b3a8f0c3b106f247828f9c2d3060145ee037917aa3e3123c05351ef823214128f6c3c523d70b4488a51e9858a1ec28f3c5b3040d47961a782c30e661d7c8f2801304d147961a781c302ed478e15491bea3c30c3c1b851df87820b441824395872a03da8eec2d103be45ca822c1df208943d6108826521ea08aa8edc3dd082946360ed806f231947660af803520b9474627391d0a3af138c216504585be41128eac4e30855474e271905ca3a31b348d851cf8e6605e28e6c0330295472e1858350a393125c053502d822640b28e3c4d720b9471686590b6a387115c82e51c18bb610b200cc15320ae00628dfc109067d46f639590cca3770aac35b51b9a1e620b28dbc3e720b91e4e389871d0dfa1edc3c951b5889e02023c9c07d00121052303c2390ea21d643d287b70f260ff420c852f0c0d46ce2948152a3630b7c31f51af8a3e04fa839d073046146b60a9913902f146ae1f3842ca35300a411851438ea6450a8d3c5c908594696380807ca3470f9c21351a18dfa432c11b519f80a643228ced0bb046d466e1ee8416a333135c216519789ca03da363c2df0d8e0ec28cac05902120aac0dc80baa2ef1b342d151758ee642242a5515d806605328a9c7272199453e357879f076d452e1f58670a287071426287b0a2830714389512ba1824332815c6d9205543d63a587628df71bec35e50ed821e439e0b480512191438e22f8718a1ab1f1c41950698246057a19fc5b70a110cde19b866d067d417e8738416a073008c81c474f81221d3a82ac0692281409603490d48a2f1a9c87645158a2a145a7f6c07320a93f8e04b91428de7132437946e980d61ba2131c09504c520f608191529073025c8ae483780d643d241ac4cb21c520c6048912a905f1a9c7f6482b8bea41a2414c115204920860399176903301cc8ba48118986452a403c091229d201602e82309007113c82f407d80ca01f203cc06500f101fe032807e80f7019403d408180ca02022a7c6a90a9d152e354854a82ef024c0bb423780d208da054c091015102ae04880aa84cb02541324179812605e20bdc09302f510660358418882f01ac20b40a58122029223bc09708ed10560358414883b01ac20e441b80d6106a11dc069047508fe034823e847301a411c423d80d208f20a9c06702a50556033815482af019c0ab4475812e11d223cc09708f1029e04880a6900313b47f1431d8cee0c7218dc67706350c7e33b831e8a4319d429043198cee0c62134c09504d111ee04b847a8d2b19cc34a46bd8d4e1af21a8c6ab06a1154635485508a9b1aa42a643578d560d5a1aac6ab06a90d4e35583528d7f1a9c35f46c38d4e1b0a133c09504cd021603780848fff20843ff475b90421d6a3fcc831105d1f0e41887c28ed320c43b4473f90621cfa376c8190dd91d2e40c874a8e472064391471390521c4a373c8290dcd1ee641488048f4320a43dc479f8f421e7a3c4c7a10f111df63d0877c8ee31e843b847478f421d1a3fbc7f90fed1f963fc87e48faf1fe43eb47c78ff21f1a3a2c7f90e891ff640888008f8b20443e24669907a19a23f9c83d0ff91e4e3c988028fe31e4c3f947cf8f261f3a3d5c7930f551d363f8874c8fdf201c3f747dd900e1f72375c82b0dd51e9641587a48e9320ac3a446af90721aba419c8370d5d20be41786ae902f20d435746f190661aba334c8170cd1006637880188ddb1bb400c46eb8dd60062373c6e70031464e1a781c305860e2285bc069216d4336090806721994646083804f2191458626b9160a14719dc85151278d52449a360c6a70d8143fe03690fea1ef074487b507d813a41f2838c09d20e1401e0399006a00b044c8025029822e40a2246c09f0919030e04c80c2817f026405f424780e2091a13dc09d04f53fde04e8ff6884f01cc213408780da021a046c06d011902f604c80bc8177026405d40c1813203020afc06f02bd022603680889fd3026c7f4418f8136063a0c6c09b0319064e04d8192885301cc214442b80e610aa827c3ed209d40860299020a1bf044c86f518f8db61ada8c6c2df21f5462e037804f21fd46263bc876d90221db2877c10121dd461e371837b1fe105460e1806902a141062d99040885b01cc216518583a6168a3c8c7f10f21460e0e38756a30316045e847bf8f261efa836c05320d9021602880848e6720a4399517f812203f41438047014945f60858304a2f7073c07b47158e2a09a2805c05520151c6603680530111036638c80d8a2f3014c819517788be02228bac11909ae03da8b9c11922e3136407b474f8e9e02a28b7c16500de057c00f90fe810b058c042516d85a60c12869c06501b20194869516b96162c241c38b18a2d302540ac51678f5a1bf2379c065012e1bcc8a45165902a458e3d0879f07754586038845b0bc210aa8afc48f0a0945761f0847aa16f)) (q (ReplayFast.packedGroup 6 0x4b5e01e807b2252201a96ac6f9102d4b4e4138694a5a30b5410e8246a59f430486b52cd859e4b1a965c05b017d0a3633b87750ff20a3418f52c9844219c2963c217048d4b16942837f01794b0e2d192c181be141a95fc4c907c2107495ed15908f54aee08c8506a4070f9c90152b9899a0f842e9841ca56f025c2658712a56b096c7b652b383ae0d9c0c652b18d021afa957c115255b074407b52ab822a4aa60e980f6a54f139421552a5859a0c02951c4d70a094a86166829b253f086413d529d821e467a41dc83b10354a6e288854ca533124c2488e34a52f0bbc80152958c9e4a4e37c8822a20b44142a65291822e042471d528d807a49fe24980a682ef07040908176a4e344a405251f181f600f48f385b30a06065c8f851af809a46ba933c09d05ae03da390c4490a3e1c8403d5251823a048471347218e4204fa923c5af0376081a920c131215944e637586fea24304740cc81c102ee44e40a9507180c200e24ebc211050644824e9c6db0d9d27163488670936f0bec1bd80b10561268e15c821104fe09924c5c4d10b96105a4b8c0f501c6091c010808892bf1374946494986ce41f2491c38304c20daa485c3b106ca4782183c10b017d0bfe18380e105fd23168408798913b0e44187836a87731b8435b4149829e007c0a4435986b21d1404883b9113a024c933435986b2275c353898b0cea20cc4af88c50c3e242a471c4070b7d2316938860f13a50ee61dc89c524e2274c36f895f0fc7183c345869c8773257c1dc89b724e2274c1ac89d70126025c93087e30f8a183c2df83f5080e20044b843b9a4e2274c2b888c50d6e1b844a486df138a024404a83b911c6188417782950ede1f1c4af860f248e242e2df840712e10ee62b888c50d6e242c1dc8922921749c44e986e112921b7c4e2835913ae024c04a838706aa1e2442386c113450ee60c2927113a615c446286b70dbe27141dc80930122025494882711ca12316049809506fe0de4471890b12460c2c1ab87850eda1884920477185b241c21dcc57124e2274c1ac89d70126025435b86e10ee225240de818512460e1c1aa87810f2e23141dc4d858cea205a3b8c57124e2274c1ac89d70126025436f86e1138a25243b888e3017225c430f92470f8243cc6c2818524fd1dc693889d30dc225241ac89d70d4e024404a862105de0a543b89250a52315c40d58d8586b2024c04b80951b0a12142b48f150c2a0b64273863e9b0b0d644eb85a70d4e024c04b809112e2187c276849d0f8e20cc6c28d8309aa4a3e0868506a51b0fb4213528b8e8e067a944c677102d231617988c4a50f205c37c8654a50b043405f528380b612ac940c3e9081d494e3eb883292bf257c929898aa4ff248c93ec38706a949ee30f86f0a4f3187c92352758ade19ec242856524ea185293bc6e30b7549d6312857b0d7949ce2e085bf00c20fac2075271931614bc4d1526f8f064204880526d84e2419a935c56f24d549862bf854ea49b199c1ab524b85ae0ec2921c4ed109b187c24e435986b21b6c4e289a30a56262a1acd243138a21344db856d06b1213692586a9109a1f9492189c50ae625c44c5861f0cea20ca925c84d0fc61f9c3c4876d249a1884471924b0d6d49360498091012a1adc92588e3052a0bbc9268948a497024c04a83772495496e1bb86b6a4a714b44d141e583ea079407b5241812202541be837f1292238c6c0c2ef0529213692189c524a6496c4db83598b22262c33a884d12e236042b2866b0da60e0c30f861b0d6e0d6449186ab2481360642689710c3e262c33a9243138a164493686d30d9e0e0c30986b71b02490292bc13b033d360604980950d5649846c052418126024441986af0e8a1e2492b9240a4db1a1c4d1852f13a5213692189c50b222134935c4850ac921362429243138a1644426808f0ad219ac36981d70d9e0b7c31b86b701ee0d6c0fa921ca4c30d6c491525b8126025c92d52538126025c2b6926aa487494c921926d113a15dc930526da4a6490c0498097248a1cf4844861f12e215bc935d25b136d49a61c183b6a4cf067c485813b1315498630f8970a4a7494c4919261113a024c04a890b061649141ab9265a1e61cf2929d2430d6e0ddc929526384e2185a930d2430d6e0dfc929c62111c5493e3f28550a487494c92789230d6e024404a924306ee1d0c471890b0eda0a5c11388c4a49f493c3558093012a242c92fc82d061643cc1ab525d86ea1ada92dd23f13154966138836aa4af024c04a837906aa248a929d25324ae2272929c093012e49143a1873d0e8e1f148449253136e1aa42a886570d5d495e04980970ae215dc4c589b712e248fc92392558f8a1f8a929d2470ade25c2928c6af249f19d44c5524d86ea492e491890b24930c2c1ab5247812e0244276849ca48b024c048819ca487024c04883792483067444e523f8a22154291ec0690f6a43a485d87b1001e08e291dc099021203da91cc01f046148de2b7856aa46b016c05e51e7822e479a919c70b0f5d48c61f08441245f105c8b3807ca2e3074c08b9170906b019c294883520b2054a916c0430202096c225807ca457010c21a841722ce01ea7cbc43f08923e5a914c04f0179489e0ea812b031948962af8fe8a447044480fc055203d48860e390d6a43f04940e681a3031948760c681910266159290dc0570295) (q (ReplayFast.packedGroup 6 0xbbc17b874f000a05626fdd3a90b6236d49e3833f1bf64ef470d85231d9e4e0270dc07300de01b46e88e1b0d6e149436f90d09bf74f1c039806f00da37ec6fe8dd10a4a44a26fdc0dd085e03bc28293c700da148c21988db1bf644a635b86e32701236e27485bd09620ad446d86b70bea1a6c37186db134e24e44d68fe72526441a6dac33f0b6210bc039806f00da36e46df8dbb1b6a14a48949381a70222e2894c0ef01ba1424767c6e31b830f3435b43cb80e60f2c21f8ece879701cc0368dc11b7d0cfe19f912926ea0f2c9b9512981da0f3c902433f885e03bc06e9129067e4dd603993c3230710fc2278fb0a2531adc1e99372a1a317fc4d34fcb8892114c7e54dc38a52266a2d8d385087e16c242ac21320a916c66e1938500e616c47688f010892113c7e38fb10b7a3d5c0b588549eeb0b0486845b1a6ea370c9c285b30b613d1612591a09df714d4296898c9cdb20ec080807300e23d147368041050e201c894807890770b8c12793828b6316c421780731f6611242278fc91fa64edc9e445b181da01cc371883b087e3bec2d893869df701cc9b9844f1f3120ee21f807300e220ec7ba85b11e0120ee15d824f1df6040422991830dbe1b6c466883b11913bee039806f1df6113c2d88ef8a70b4dd46e1842f00e601b49c293c127864f3470b84432796383a9e6d3c300da4e142178437086638449e5c5b5279520ee41d9106a7974f149e4c6b7278f05ac013801b036a05129e2c02b003615cc20753c380e601b470284371c0d4f066e193750b664e129dec07300da4ef29dfc6870d394ef6700843d1bf94eee6f285271b8d4ee613d861aa70b01b49c28e08a76f00ac00d93b5895e103a9c2d385276705ac43953b1830a4ebe187836ca6db1a3c9b65375a6ea0d8c4e3853b13054eb632f831a9e0301cc0388f011ee54eae2278f569da3113c2298fd49b87370c039806d1b7e3b44767c44f1d9d3b460398dc31da216cc9d4c42f26cd370e21f8dc2a74f03bc06e85049b8310dc6e04dc380da370c0378db526ea10dc2938dc10b66266a9d2c6910be54e6e3d990e920ae1ec40068152a6eb169c9cd4df3a6ea37ca9d1c2c70ead4e863ba831ea7370d8c9cd539f8cf61af242ac24b10a94e762428614a73714f429889a6a73301c4039806d1bde0b241638e1d0d9a38329cbc0b909794e561f08474a727070487e5391802e001c91750778d0e41da9c5c04300f64c461fd92338f4a1bfa775d233014d242e345834526210d8e84e8eeb06c64e2c78143638d1603b4075807100de0d1c3508337067a1b6410583b106c6242a9c5c4e900e601b4307846ea7130bcc1dd4edf8a4e3b7a915c3dd24554e0e039807100da37bc9bfcf4504aa3d72780c07300e201b421b844f1bdd3bce779895b0a5a266a779c52b0a6e2552775cef3068e3bac780937f0db21a7443b886d0a6e183c433537f81de03ac2d14f0390ee219c29888729e0303bc075937e9dd74e0c9c293891e0201bc0388eeb270a183c781825327154e3e3d283f8a7134e0c779938906924e3643b852b10d94e2603993830a4e3f4c9c29389271722f429588b4a71301c40398f7501da093c9c3d2051f354e16039806f00da37542938e18a7073bcc1a38872a7030bcc49c4ef3a7023bca780c06f00e603bc06e85091e023f4c21f852712a93bce7dd868b00e63ecc0378ef30a4e03b435086e11272481445c82f31f194e0607780eb27021b642d1538181de03ac350937f8d0e168a9bec23f0e5a054a9bdc6270d794de61da93778f3e211a9bac2491c014dce07680dd06094dc62b886b6a6df3af46dc82531d654db6038806f074e0c3c1a04f4b849e092c7a5536b80e601c42f8536980e601b4702824f1f114d9e07780dd0a114d96038806f073a0cda9b1c7030f6610ec20a9361801201ea9afc6130bd51ba63748238a6bb0f742198414a6b7083c9acc2c90471469627891a50f994d5e0278107010d4d56260849108ea0fe49a9c7a70f794d462728426a69f1784963534d8c6617aa9a5c4ab26930fa424653478d1e1b429a2c2bf01fa1ec22afc55f21594d0e05d80bf26830de47fe533f8a9205ea99ec1c10242054a99dc06703921c6a99cc16102bd4cde2b085b8a66b0b0411f5333838e054a998c107011122761ba889ca65f213c436813b10b54cb60388247005e03da0cec7df03394cae34686cea6531b8c830519988da466423852ed8d1e0e74976532783a2499a3b8c61b0ee21852992c48509754c8e2e085bf00c24a02990c26b0c2d4c7e358847f09714c762bf854aa1ab4354400531b86fe02e415853198806102c01c531787b20b8c32750538cee414a98acded1ec610d47b253138d124c46370869ea423484403e530f8c1616fa986c3830da14c2e275864ca6130fdc7d453079fd61afa982c57709714c0e40e93018c421fe297ac56d25e94bfe3ba9100a5174a2c35752fd8ada080a829d05321454bee40e92f98eea428a97bc82725e544263399108a5eb027c04d85910ad1442688492f38c021a5242ec5f50b81214e429885d027621c2978c77d0fb14bbe00e802f04614bb636e86d2a5d71fdc2d552e9902e1be432652e7901e205a972c2b101ce036c1825231899248c2971c8170df21942970c09f013a186a96fc6ab0ff14b7630f8832a5a71df496952db8a1212e296cc30b211d) (ReplayFast.packedGroup 6 0xbfc16682b29b7b137c2b085a09b63120c30a4cc783524bf40c7499b933632b42978cc6933714ac2998cb0930709c41564949859e091a46dc05b0175224e10193290401212e42589830a6625e2425c5390a5e266a17bc8770a5621ca055c5d326b1018e03180ab087e01bc036842f00e2372421b8433087a374c6e78dd705ee372c9d485b31baa148c2de8dc7049222e23a5c70d0e9608aa41dc1a5017912be2b0818e86c3416420e416b8a3a19c2055c063087e018c293816b133614f4055842f1e060d1c4d3416b80c610dc036816b0a4e02ac076887303fa24e445c82f3203637fa0b5c16b00c6149c43993a903e2224c29388ff027625e219fc66b0cde0d02055d375085e03bc06e85090156018c0b5813700de01b42d9816f1c12148c43942f781de03b406e92050a0a142418084af2651069e251850482ef07248d940ab887e018e055816b00de01cc0318ef100da04dc217918302de4d9c2d981771f65018e055816b085e03bc06e807300de212c0d380631dda113c2298f991f3a0d8428185b30b7a3e6c19f82f686c301cc6d88e8101f601c47ae848f06c21bfc89e85bd1e990d8607d807300e23d7401f870b014e16f40cb8199067e3d3478e83612341018e21781a702d602ac039810100c620ec6d88f01049e0aec2de91a1275520ee039842f01de037400d883b1da2140c96285b680c736f408e8101085e03bc07580dd00e601c403188db1da225246e884531eee3f4415d90ef0dfa1bfc393870b24423f141e191f11b7e3f626e8c02b00363736251840e9293114c74d48db9b7a212c01f842f00e6236c780824f21de1bfc3a485bd275625242278e969293083c143822a91b703bc06e850511b616f419f48db8946123c080803f00f21bf437f87270e1616f473682bb11b640a46e648db80e600a405380a9033216c413e828111b63c1c4a48f489b9b01cc0318e991d2a36fe0e492b69b7b040401f8073085e01c40378ee9049e113c2298ef900f23bf437f870b1b62391c9d3848f01520a1c2de8ee29b6303bc06e801b237e12c496248db80e601bc7718f55023a48820d3c0ab00e605ac0d388da93730bbc1dd41a7909601cc7cb8073085e03bc06e807100de112477b8f71023a43bc37e87270a1201cc0378ef724423f0c2db85b3034e3f2479781c52415236e22784491f8d212e1e8937290773b442588fca837306e435b474f8ade12e21b0c073004e0aec16382c11f264acc7be433f907601cc9c182a384963d32105c01b235105de2928872815701cc036816b1c0a05dc0368073085e03ac06e802b003625e429b851f0a76383c207833f015615cc10382030692271a055c0ab0d6e0f5410586df134d02ae036807300de374408e80711bde03ac01383cd1b7e054c39490e5015637640c681a7069a0d847068df7058e084c13440ab80da01cc0378dd1023a054c394870b0056006c207848f00e237bc06e8093015636c494184b10176385470b82a3055213046fe874f020a43f2055c04522420664055834d04fa0e0219fc42f12f221cc0f88ef282ef05ac036807300de374408e8e05085e03ac06e802b004e006c42588db1c2e149429a852d0886386470785b51b7a05dc70692210e5242f44dc8dcd1bb20cfc0c6856106ee4d0c821840e9b9b01b4039806f1ba204740388def24421ca485e89b921ca0b1c06e801b1b9a36c48ca80bb0546379413e8df7041e098a6e6c045033204fa4dcc06d00e601bc6e8811d032e06e409f80451b6105de6df83cd00da01cc0378dd1023a03b40758063034e37640498177076216449cc86cd1c3a26e426381b921b203fc6d849b981d6037410083471372227c0b9892482ef01b4039806f1ba2047406e801b069a0ddc9a18db1008a06640bb813f0e461cda0d3c0eb004e069a6dfc06d00e601bc6e880eb004e071c0e08e0d1bb2069e0d3835b031936f69e286b691b7212c036807300de37442d985251c31212e036807300de374429285310a6a0d8c4e3474f85760b046fa45b1850e02a22c6c58b0fe21cc21e9c3d323f90f2e31385d4867f03ac01390ad06f2063a0dbc77d063d06d639887f10b1905ae217802b003606d40b581b7276a01cc036833f1c0a11247d3433f887e10cc70141b7836a10bc015801b036e15cc2ba840f004e006c0a6807300da0cfc6df84491d910cfe21f84331b7906de0b581b5085e03bc06e85030aee3c0c0db8349041506de2178ef31df625e20b5c1b526ea0f2c19f80eb01ba06dc0b58202867f009c00d8575209506d62d8833f036a4dd41e5874f1096148c9d9484b80e601b40378dd10a4a4eca3a7c07300de10fc780844f1df23e64292884a836b06d421f85b1067e06d43a793a9085e03bc06e807300e201bc6e68eb71dd211242298525278e3dc446d8f769b9b1d3c9d4807300de373475593c70b6d37362d8833f036a1d3c9d4842f01de03740398dcd1d763e5c9e384530a4a3e7446dc8db0a09373615d81b5049e04042d881c90ead36d634a90a1063536be080824f05761c4c0ac86fd000a01e23a7c1b5067e1d3a425c24f11711d3e03985b100e201bc21f8ef11eca4da417bc525117106d619f85b1085e03bc06e807300e201bc0368db51bf637e47028ded1b9a133c29184330576072470193a90a0a12c46d7848f004e006c2db81b5028a212c03181fd1272)))) (q (q (ReplayFast.packedGroup 6 0x42405f548d804200dc207548b8cc60c62a44c4050b89484e2bb80b5242551ee1769442a8eb0bb414853f585d60ed2868d0d1182651d462250d1a64a434429e8c08a64b303c29d8c28a5b7026404f80db01d24b6a433c06310cd009604d802528c946969fa91a5264a51eaa26c0330a3a5132a43d45b06d55216014822304e603daa3ed3f5234a517c53653f5a90a4fd4a3e54859a5a34fc29a8cdea90741742f754818dca4d02a3fc117214d51f667d852d1aa551ee698853119c551e60af8336a8ef13b42778c06a8eb14c461b54738a66302aa38c533186151be26f84e127d551b626f85a2988351ac620857d187151ae2c0857f186151a651285331441519e1bc945303a20db2a32c36d06de0274a2d5463813602741b7546189ce40faa2fc5330a7a2932a2eca510a6a29caa2dc315062e00e2a2cc09b013206f2a2bc2f31405423e33b908ea8ab13bc7f35453837a0424104545185b21b42a27c6dd072e1b4aa26c3150ce1512e30486a2a8934de435f5447844e0c62a22c583273d510e94a9106a883189c2fb864ca87f17c42f6943d89ca4172a1dc5830d794f0e28993c2a8730614a1a543782e250d618783a706d950ce18783a706d550c63fc942f8f2e0eeaa16d425034150ae312864e893b13b4051849ca8530e0c8015427850e0c7a9ffc57f26714fae36c93ea8dab0dd436a86dd27fd509633b87410e8e420435786630635508e289854aa843144c6ab541f8b0615fc6a9541d8cf619fc6a7541b8cfa19fc6ac5419a09e17baa0bc30f07460daaa0ac2eb2005504e18794118d1619c2a07c531178d50362898bc68def1bdc34a540b861e0dcaa04c5131a61429e2bb90a6a80b1df4a025407a102501632f83189aab14bc6aa540384c20acaa00c10901754ffe1cb8eeca7fb160435e47f38fe6206a84fc383213d4fee2998c24a7f31a4419e53f78a5633ba9fac52f0a7633a29f9c5630ce14fc60788200a7df0de435b53ed85c6400a9f5c6870d9d030e02c80c2a7d30fc433841b7836e1aba17ec11905f94f9e1ba830f07220db29f2cff3052d127e05188330f8e127a9f1c05901794f862998aeaa7bf14cc68153dd89aa16ea9edc52f18654f662958d14a7af089418c53d58a36062c2b353d38ef61df43eb86af0cc214829e8c3a70d1e1b4a9e7c13b225344a429053cd88d201542374eed9dda1b4a843d087247d2bce2978af2a7970c3c1d2836aa793419c1b581d7031d4f1e05b82b0a78b1a242f953c38b06152a9e0d0870aa14efe1bd83b8a77b1b648d9496180c625829dbc06312594ed6339867712194ece16b93ad83ae0ec29d5c17124914ea601990aca74f13ec07b53998dbe1ada9cbc2e307754e460f080f6a70f1f9442286bca70b1b743675091a122472a96cc6ab0cee4b62842c387220e42148e55383a2024284883537f9ff248fa9bdc68d0be54dd61f485bea6d308642e04eb78c4a3ada92fc5f72672210692f8840a6cf101c987536386764d660ea812b031d4d5608b85088dab0e5c36a520b8d4e482a9a2c7f90de2207484093ad0d294cd63049334a68704ec18f533f8c1216fa929d2530a414ce6340937aa66b1a242f55331a1020c7a695c57f0b0234aa4f8c13b13e14c96299853d19b54bf6288931c905746fc2968c32900720ac40152c582762782961c8c507751b5636e86d4a56f03c410452b1a492424485152af89f216ea951c60d0bd94a2e20385c4a4e3103411785c4a4bf207c88352478ce619d461652298c4e4ac2912c1cd01ed484e20684bca4171fe440e910691eb018c47a51fd8cf644228fdc2f3250d47c629c852b134d479e1668304a39314dc2958c96a37f14dc2958c0a8dab184c36a51b38d0e1b4a8d4c1250299469629b85390a5633b28d0c5370a5629328cac53314c9460e0e68206a27b446435f51298cce0c6a890c6ab24bd43f633a813b251543be29c852b186d434629b85391825423608191a48e2b070c38a43cb8d020f2a825c10326c53fde1ef93549fb302449a24fd189b24b0a41ac1c910690e3e161838e9f97139490946f382061bca663c1cd198d16c602385b09f93071499f4fc58ade4c927e1c0ff23913e7608c92a29f37074c9234f9985a24aba7cbc0ff23f5098e16182629073132441c4837858a20da418c03d106120be339882e9e0715c47814475898211d26dec1d91b7912be0ec84ae9f2715dc9cb4f7d85a6406a7bbc1cf26713dc60e991e690430444410480781f6201a764c6dd1d91157e0ec855e9ebb1b649df4f55809e4cc27a4c1d924493cbe36c908c9e3b0b547fb4f078ba61ba2781c1850ad13c062b3866f06e13bf6049809524913bee2738ef985b203da77bc6a7102d3bce35386a913813bc633b86ab102d3bb6336836a9dd3182434f83250bd93b8e18783389da30e5c3684ec9873a4d1a75bc383268d3aae246861a84774e4411d4e9b82021ba274bc66f06793a0637e807a9cdb0f7420c4e47821a0302374d3910dd1387627381df0d9a168270dc2132669383636d86d29c1301740a64dfb8d0a19fc3418d6a9beb1a442f5482b9bea20aa6fbc1110609200e6fa88031c4537d621f8ed09b9f00f46e7455f8266157a6ebc20f058e08da6eac1072451374e35a826f056511d61ef849108e937462ed93509b9f03ec93880789b8f04cc2b190ac85474dfc12782a29b7f) (ReplayFast.packedGroup 6 0x4bec58d555f807e01eaa2fc62305313d2e11392b0937f26fc6f18f4b1e855176a2f945caabb089c12e555b8a7a3162aacc2272145555e658838718ed555619e9553825e19c2aa8c0e101be0ec2aa7cbb30a722eb2aa6c61b22621702aa5c3112a95550e03880ed2a852c865da8be30a6e2f324dfc9bf164124b64968616aa970c4c01c450389b2140aaa4c0631161551e16e82469b5f01a46d75119870e424c88c8354aa8b056c19b49bf84aa09246f649ad939a26fc2be89ac9327264c29589acaa3b54745224f8f9c163e3c1278f6ca37f46fc6128531181154e60de81e1215954de63c90a3185d54ce05c9304aa6319bc19c513d870e44f41aa51218cee4482a97c53b18b553ae1c38350a95f53ac53d858314e546868d094aeaa5b2a046fcc57d14f12c867ad8f4b1bf12c7e58f852f164154961c3835122321b0aa35cc6f0b0631c29c8c57527314c2630f8c64a5f7428c5965091824e04a43384fb381c603cc1044fa58c121a242f84f8d86260ce2793c1ed272134ae0e883b09a4b54b47ad82531bf134862bb84ba9a3f15c42b24d0f868e0ce2662d0a3070e4242635d2fb220d24b663585c1045a16fc030861b07d224b4270809f06fe343c2b8952f0d6e1b9466285710d1218d49b586710072049c09881bd0ace074c91d4cc5925a186c63585bf0b8201841168d0f0ae20fa4a9784e1013e18fc07680f10072060c6624d0f87d21384a92848c98d754c449685bd18d64cfc98791a498d7186c270863f045e08b4496861b09c2027c07680e101e20b4c16e82df18d615c424580390306146c662c5a30acd31ae98d85070c363c0424685a1006a0fc4856861b263616e41bf82b1014216f411284731e0254cc345860f0ce20c24a3581bb18d532366328cc91a1131ae2fa86b70d3632346358cc50afe1604695952b1a1e4c246734cc59f4a3ecc7dd8f6b1e4e3e0c7c6806b09860414109871498d71a9c33b8cc506321dcc3be8feb0d5e187c6358d2119930e1c9144cc5993632fc6628cb70b06104c7d94c8d991a0c643bc87730f8a42249218d171fca347a646c677191a33245bd8d2519fa1aac179947789d65502a35c1bb0d6e1a6ca9b882b28d651dc7dd482b905630a2a9bcc47182a14dc61755338dca06ec8dd492d8c36138404f837f0aea1adca98822d045e54cc49695370d2218d49b581e4aa6f16fc1f484e1091a54bc2ba809f0c7e03b401c81832a6d24b630d84e12a623c0431285f50b7a54e431f930f1259550e03780eb07620cda496c37f0aea4e6404f892d12c20792a9ac61f0d5d24b604f81e500c62594496953512312136275884caa7f146c2b355398c3613841bf85750d6e54c4a99822f045a4e6407680f105ba0b7ca9c953ea7434e8440555418c3e4a1aa9fc48d006a07c4a9ec34b28f1506e34a9107283554ee33e8d58aa7315d404f848b0072060c28d95378b6a159aa9ac387105d54ce98d82d303ea0c12a98c37f05660ab4056916caa5f138404f866b0a3600e4076936b0c7d54b6128825b1bd9548e30f91089e030dfc1388617072a548c0c285711e020dbc16f86cd03be4782a95c4ef09da334aa93c537184d548e13886170c361384a93848d07e2548aa94c2f325cd549e1ca82710c2e549698d82d322292106420939eaa4709c41bf830f286627148d8836a872b09c444e439387260e52a90c5752651547e5378a570a5a29e251eca3b146e14b451e551d947614bc51e551b94ce14bc538551989c611baa88d51114d9545e29d8a64aa2b28342978a0e92ab19fc4aa4bc7978e14ec2978bae978f2f1c29a8bacaa27325429a8ca8aa2329542968a76a79b11bc9e690c8aa1f0a1c6e7550d8d02355aa85c5bb0b2a0792a84c6910bd9541e288850f196952cea59882caa0b1eec3e554518d121b7c306869ca20b1a0c2c18513220a1af21d5c379075605f41b6540d8a225032a04c51128110ea61d4945106d5540e27e84f501ed5406333854ca9ff14cc29c8bc6a9fb06149f354fb8ed21e5aa03d4070de1266e4cd8cb6a9f314bc53952f1a5e21482a7bd4b30ee54c1e98388088fdf03643f7858aa9eb1a0c2898583220a424aa79c6d92366536c2ce54f1868e1a7aa77c65d0a9953b63fc8797137146062bf9180a9d715fc2c08a70a9d300cc28e54e7868e1a82a72c5f522cb459432a54e385de3f9ca70d4cb076950ae3fc8383101650ac79754df85b23cbaa6ec8c50635536e36c8f2f09ce46ca8e6c0212399536626f859ca74f13cc9d3519780e6465aa6bc18528cd53562769286a9a742247f254d187de10b2a67c2ed0ca553362df8061046152bea578a4a905720ac60754b1a9622942a1cc3792871532e37c879aa99317d47ae54c78c1e3d72a62c6250af64faaa61c68d0da1530608b820901e6141aa5fc62507063cbaa5ec2ef05da2cf2a3dc6210bee189ca3d54bb85de0bb45a054b985da193aa5bd0bd0f5d52d617792e6a5c70bbc97154b3a1121532a58c52d14e552be2988a6486930d2481e54ad8b024ce2a55c2f3162552a6a47805b0379529e2768650a94b4c642df54a386124f5aa50c32506d551b6a36856aa93f1a04675549d85de193aa4dc033006e1472a26c0372899526661690ef1889525e07185a2a92b1fe441f86c2a9274f6c6145491844e2dd294dc57b0da534462978d109ff33fe494d548f837a)) (q (ReplayFast.packedGroup 6 0x379c21f8f56ac5b18c4764562b8d521bc2774c6d91dd23cbab14c4eb0ca9589e3128ec8ab67139cad9557f8c624faa781c4851e053d3e27384df0c293d1e0ec957e9be71a3431885ec9bd33d1c6f98de89e8f3d1c127824b1e9d3d1e7a382551ebd47769f591dd1e5d4e7e2bf939ea6a715b42ba818e87f70f7c23b935307f5568e02795a2a7e74fcc1b8562584e20dbc1b58131095e186ab11c6750cee287ab10c287002e00243a887490455587e04e82d92b6d5876163823caa6319aca984f0789a23c1ab0dc04307be1254988961981f601f2b0bc4d7085553be2bf8feb211253bc35e56158dba56c43695613822e16eab08ce351c5638dc268820f07ba10cc05549c393861952b07c621250d1d2e02382870e9616c2afec0412bf9583612d8080ac17091c19590a8814b00f40525609824205e2964d2c904f5581e2a3960589be4d22b01c21d0bba091ab00c547031d57fe964907cabfb095403c55fb88aa1092afcc3e10992105aafbc03d00f557d60ec818cabe702540498e50abe31eac38855ef86fe4e426dfc69d0d6636fc18255ed8c121702a29c1cf28a555d60959574abd7043c10455e989ba0fb421655e78022005c82a5379a4520bcc9bc55e585a6453480a462f89a618baaf1c485246d4f762c793dd0ac957861218230abbf137c2464a13942614e450655ddaa2a285a3f5c58b02f21cd43f553178706202c98b48438ffa210aaedc48b0ac9482e339920aabb30184ab7528f894e4a3aaebc6df0d39575611282b49d370aec74d50db839a026c08b90da837707340c641b9837606e2863c1d1218d574e0d5818e8e2f019438b55d18bc2480aae7c1c90a4a55b2ae6c4cf26b9572e261852726b9571604e82d501ed4e3626483e1082947e6224849523f11c8609584ae879300fc39043bf87920efc35b529b87ba10cc28f83f8a3e3043426a84a7017a008c24650d586864d927d2c4ed212927367d28796932f4e34439499387064a6a4bcc10100f90e161c283b486c7130c86c42f790ee01bc036899705ee05bc4bc887b139a0d8a4bcc06f00da05bc299887285ef212c43b899305ee1604295836313190bde4d38979068e0bda4e3c61f21a9265e4cb8993932621da4cbc877132e16041b1953e932f009c00d814b029a21dc07780eb0b4657144bc899723e214e44e383470ae201c403781a31d2e159a8f8d1f110ed265e43b899723e30d8c8f855c58d16212cae255c982762632ae2d53f134d570e9bb9568a9af15c4a6b53a5830a4a4e1bc836ca4b3134410780aa9f4b1e044d64eff82e6449a6e1c6d50ac926b61858352932f21dc4d685810afe265a4e6c87f0b0221ca4e3c9d90b02269a4e1d2930d2922f63138efe90ef21dc45e496d80e601c4acd495b86ee496243bd5c510ee250e03980711f4921de4e680ef01da18fc43b89c700c6531c4ad4877938617ec4e6862500e601b433e806325e6256c41186f910ee250c179864f0ca6187c274896d080e11aa43bc9cd01de03b431f887726c92736031895b274a271cae189c30bf60d8c2bd93eb139a018c4ad95c31386189c039806f0c1e3c146e18fdaab8701cc038860d0bdd4e96ae193a51386572476489ccab9319f4979881b1fd601c4037922907060cdc43bc34310ed571e30082ed0c42510a9d2c07300e24e92ae1c07100e6570c2f7806312b61834ae255c39286037407683051386570cae2c84b138d570e179807300de0d8c2bd93eb139a189c7cf8dc31ddd54fe425898d0a56271aa17c5e72a8d4abe2b992aea097130c825438f83860e3a690c0b91a41260e1bb89828b6303f42d84f9d88b63e727cdc1091f3546ce36c91b2a84f15c4a9f4c898d4e32227bbc1231eed4e6e34586df29cd430e16590c2a1b3019c86c43d7821a0f5a82fc06727353ba63448ee88157174c82f80aaa7271114021807aa587024c9c942fb85160bea146d2c322010a2e356828b051a50ba17dc7f90de21e5c840942707750be617d82f901ed46ce34386cf05be46caae0c68d0c7a1b42adfc51302e61532adec61f0ff156ee09d9100ab73017c20755b7822e43ea841d083220156d61ec95b385a64aaaad8c3a1073e03daa6ed4dd2ad156be02a808aab5b185c78e85f2ab5755dc18055a9870e5122ad3c099013e12eaad2c09b013e15aa8f0c66b0cda04d2012c3790136027407280e723c20092ad1c107017d2fa61c38be8aa1b19eca8655a18bca19c2acfc5110a4156760ef83b0ab371a442f8559983a2492aacbc22d0b814ade07092b6ab2b0734856553b80720604a32513fa27e1bda6fdcdfb2a750cb61968670aa27544c297853b192d564e185957caacf089cab355918d562fda644c6a90d563222ac7c261239556360e895510411562e04d809d06e156261c39566ab0f524461f5585870e4fd29d4d3a904f5560e06d80e5041155be04f956eab0316846de957f83be0db2abec38706a555ee90a8568aa7f060ca9f55798b4615a2abbc2cd05a6185aabac1d502bd55362e0954d2ae701842df50c581e243127e1c0491f85533610d94ccaae3075c8565239806648e2ab7c3e90071556eaad8c5f0a7631caaadc5392ab555b608e815287e30fc424647778eee0c62923c677248d54366fd950caad70b6c1235569870e0edaab3d3f5118a428aab2c48b0c29558e335943eaac31a44aa58670a5f7) (q (ReplayFast.packedGroup 6 0x5ade714825904aa38fcb5b8e2ea187430c71756c18a52106ab5bc0df01e217748f9830525a25b1ab58c0111c5a10742e492d0ad5f0a6c18050d38242024c0df90d296df01cc97080f705a22dbab23c5cb0882591c20d56118bce3aca6dfd2e11b7e580eb538e329b7f0af41658dbea0670ae41628dbf9c5e390408c84db22a908ee22082530b9e08ea303d2cd2da238a22e1c11522f511a626083df08ed0d861b0815684af003486b403b807638dc8198e3f08d238ec8078e3122f2170a01dc03b206638fc08786071c6205b48bc8e2904ae38bc1e8832b1b7e0d2a303c6072d5200ea303d0331c7e00ec036810f0c0e38f40e992e109c603dc16e96031c81181e30395790075181e720803b2d4e38cc35d857b1c4a40cc71f85250c0e584426b96978c8638eab08c03b206638fc970810f2c0745545b7c6451c5d181e01d96a701e203ccb6182470bd21b5c5b7403b9c5640cc71f810f007639043038e2f2d5e41b404690c91c52015412686432c22117471d4607a0665a8201dce2b206638fc08796031c5e00ec71b96af011a1174b4b403bad5e40cc71f825108d238ec8078e3507ba10f42e782bb021e432494e803b1c52083c303560385a6043c8ced6bd060940ceb588e372d823904b749033099e130c71e8e3b08ce40a2819c10f203e38d48198e2b2d823904b0196b726ba46743da8e252176059494e96eb1c515ac622f96b0addb10bc225842707ce38d2b75c20f046e0924b74ce311efa38bab58c10f2d614df60e38067001e1ec40ac8753002608fa007c00d001e4df2b73c2b7059e38ac109823f0e5a4cf2aa9d6e71c4904b60969552adcf0ccc71956e58c8638fab71d1d11c815b8626084c31c7257a471b56df802a005c0a9872d04715b763d987b520ae42ec0a9801304715b6e3d9905702ad5b66036811101ed0b0e04a82c30f615b5e0b38e30adab08dcb69d0bf01015b461258e31065238aa838d14b20e15b3eb558e30ad9b192c71f5603856e0ae415d82bf1c5a38acb018e40ad97191c71756c9821e4a446d3843704aa0104b5656c786f60acab62c3c11c615b0e01b8243085946768198e2b0576043c80f8e351c6205b48bc808d1c52119c10782491c76572c8ce87b4a0675b0472082dd0bba091c0109032ad835b0c71796af2d815b0eb5792231c6a1344b5b935d0f6a42ec8368e292d860b3cb5f56c39c560b242e9820f047d5b06087808d08ce5ae2b5fd1152d7b0f4471856bb8c8e3902b5cc6471c755ade2938e252d6b073c8b756b38c9638bab56c10300f911a62fa810f082213a4b5684692d630234b57c16d1c615ab602a9033a06638c2b55c3291c495aa61948e30ad4f0c9471856a5a09e38dab51c4592cf1215604a8854ad43191471f569f84a209241278e3f1c52369c32390df1c755a7608282c9049e10ec78352118006003c908569b8192071c712957502ca5a660408da6ad2f192c71d56958eae3892b49d2d11c595a4621f8da6ad1f174c1ee84d108395a3693789acad17115c6e85689a7ea2314a234dc586ee3712568c53902762b42b43ccb115aa04ec6024a139426285a4f8c9f114dd281650689df02762812b42c57709693b3694c8ecc9dab5a1476a84951c755a1624b84911c7155e6272942f0bce00dc216536f8366419a96bc0fb25ad419e02b814c9f1f1f2c7a9c7bb08ed3d0602f814c9d731aec66c49dd93ea27f409d89dc9d6713942164deba5a24b341594de982b2417c6f1c015082937866f08f531eda092c7054de19bc2094c1268de29bc33d0c12c8dec9b8b419c0eb836a9a4b34947c749f193e228aa2d0c5a12af203da6dbd36f1b6e37141278eb89b6f3acc1288db69bbf37a46f58f411bbe37a46f58f411bc15a0e4f189e50a5a279a6f5cde904ae09641268dea9bbf09446ef56818c460a5ab3fc6a70d56318aa4fc683293d53c634594f0acfb0d1c19b51bda37a1c32b3dc1112cf3015404444a98952154cb025635870e58d2b3bc4550b7d267e3cf911a92fb25f42978539133d25f64be8533130d59d604f809d01360dbc1b986b50cde15aab39c13b211d59c62ba918eacdf19ec857557981d2039404f809b2af13ace129825b1d6559b628e9412ab170dd4ac5566ba1161542b34c09f013a1872b33c66d0bd54a5e31092968943028c25054dd861653727a0c25304b609647a055a78d5650c296dd2db080e569ab32c30f2b15598e04e809b061e419ab30c3832815597e33685f0acbb15b42b549ab813a026c1d3940a932326ac4e5852b1321596e04e809b2cad596604e809b06ee0dbab2bc37506dd3d5e3468f5695af00d428c92372bea1592569cad724522b4a136c37728ca09b4a4354658072062ca32447d88fa163c2b24317806a09c418b92630c36419c270818b09195956138837713060accb29c10b0179594616f8616a36313848d8564f8ac240fa0aac11d02a959363d687daac97459c9c65649857608e2b23d16700fd59162d38506ac871eb43d150178986405c9c65641896248d2775c0ff271a124c775563f822a0ad2b1ec103272558ee580813b1a7d54b629c8a82a537013494d54afa95e54b454356398d220d02adac39729b64ef479783750dba56d2b1bc3691e9219c2b1ac6ab200558ce19c833d03b655540af5631872e0f62986c3b50c4a4c32b17c26d20cd3d5e31885ea9bcf) (ReplayFast.packedGroup 6 0x87c1b98e3b1c5e0b3c902831307a20cea165c2cb1c7e17740a88e371c820e3e268838e8873054471b838fa1f6389404981c10236035c2938158859738cc0b881511c6e43ec7128027005a01dc2fa85eb05ba1cec1c784bf098603dc89582ca871f43ec0a881710bea17ac16e873b0b9238940e080931c6e019c06b811b006a007c013802d00ee1c6c38e871301b21e443db86fd20ae05dc71e84e701ee0b2c21c841707c238e41c786b926c216921c7c38f1add17ae8f085eaaba3135c71d45e9826204cc2f4525181c6417239bc6472dc5178e1b38e2c82a343ec71280d70236054425f84e309ba135c71e8e391c76072404b821f0a4a05620a8c03520ba10bc2f190570e0600ec6d381511c561cdc71783730e7238ec1b993932c1a38d4870d5d11c7d1ce622d84551c7e438471a4737806601dc39b82cf0e71054601d8da70bc6415c381872f217610bc06b91a702a238bc066873682a310bc06b922104a638fc22d845702a238ea910d19300f9469e12789792327001c11b45e3a1f6389401a8077232638cc8d380d50382389c0988133085a48842f18e3b2522390422d8b6f1c7d488639b8e2f006a10b42f196baa34f43ec712811b21ad464e87d8e250236488239bd0fb1c4a019c06b811b006a464c16982cf05a20b347208e2b1c6638b40e380950e6e1ec410f8e3b20ba116c71f85cd1c3642ec39792208e5b1cb470d5193804e00b403b811501ed1ce69288e410bce091a39bc753234e386a131c7390f221d9439b87530426098c11b82eb2325568621f8f06a41f38e42e495e8a18f483c718425180ee09441298e2f2db2369a819c6c90ce11cee013802d00ee03e410f80f709b638ea2f4c5e90ce10b2e71d8119022638bc6d384412c19035e1658e412c0638dc39d80d7023600b403b8313218e17242ee86310c66568471f812f0a3638942d28e3d02ee20d43988e390f6e184cb608e2d087240cc71d50c78e760adc019824685970b2c8638e32ac071cecb01873b006a0b2cb088e40a18f5a9c39d4fc982a641649c647bf906a389239dce2b057638bc016873b058e38cc0138f988e7738ac15d8e2f058e38cc15b96b7218e0b2472084e11c72139471b83e109ce38f41608e2d058e38cc06b811b069a0d9c71385491f921cec3df847aad6f0b2431b8e40a06740cc1608e2aad271b2c338557983960c9c7195553839207147128e27025601dca17d6d702bd4d8628d95609f1f00dc21695e91d6610a471c8f8f1c814a660e481cb2aa53e3e2718e3d097e5b9422f84571b4e38d494c85a907be3e3c41e51c788b6471a928c4c709a2133471d8e371c72027c40c4811838e019c10f925126c21bf438087ad0e4e435c0068015242e3904abc8e370986204416185c92d254d8610f93931c6a452c03d842f0876114471b8e3f0bc210a2928c1c700ce087c0018009000a010486b8e290e621cac96687b70b92204471b85e71c82485e26382cb0f6147ae71981c71c4a070c713812b00ee059c0af429b859a0a6a4bcc24f12f144763809392a1f738c4196c313025e0cb2869c5db2bd1430e16990faa037430c715901b2d3e38ba861c04307ba134421985c9082e1edc383911d1c5e040403d501b8c4a38c480d905f859a185a3c6c75921961edc37e8417001201fa303c607039638ccb6291ea8c0f10ec10f84d100d60b1404a80d90e261c7482b86fd0f6e1e3482f85d31c564b34714804100fa181c71285291bc7378c0bb505f812a0b14268878d00d6087c38d90bb0e3a1edc21d86ef2d82389430388371c551e36035821f0e3a1edc38986fd087617249b088108e2b0b1413242578b92095c71582cf060a0c041c6c37b1bd5095e2e484c3043e01ac03b85d31c82139c169901523a21ae4719825722ae03dc716809b04261c547134257858e01bc71281c726e60ecc1c6878d0f1e1cac12b80d8a0334b447154dd7a0be10526b8d0bb1c3505469c98e3480ef054471d8077098a5ba20dfc023010d01de0a88e3b043e01dc71581bf039e07340e88e251c4e49447198093058e436210fc103043d106621891da82a3054410f41578a4e38920a8c15103a238ca0a8c41900ee38ac0df8d7102a2055c71381d90a4a38f26b8c0771c5603c439790bb1ae2093cb5f8e2e9ae301dc71581bf01e24e8c6eb90b7020238a47168e2f05370a6c90b4d6f8c2638b24fbc6130bd90dce080821f8076369a03bd6a9007601da0aec5e1048d01de7128da703a238cc0e98e3d039a389c03b821f02ba390486684d305961cbc86987910202430a10fc1d11c660734713807701e603c407580e51ade35c410f8217043a38a47168373069e27dc79381e715262cb40d087470e8a1abc3ce828516124e5c1574077807601da736c7310f6e106a03bc1bf01e2369c03b92c725a238a4b5b8e2d04aa5b447208095058a38bc7128e6d240a38ecb708103039a494486c407780ee10660e78e2480ef106471f85dd1c82178471b84d11b4e01dcb744e6d9b4e38c412a83d11c5d01de71b85291c8217240df81570e621edcb60841d00ee004400a90d90596580a20ccda701be03c412d8e31203238ba0aec0f1048e177471f942f1c6e17240df843d2d860574712852702ae1cc482b87b70e061064736841b001238d4261807f1c76403c6d356c3ad865ba60e98e3cad8750bc71b852313fd))))) (q (q (q (ReplayFast.packedGroup 6 0x38dc8a487b70e0e1ed485d84e71c7a12fc228821f047638ac2f2807b0076369c01680050086010471a8e29042e41c419887be847700ec11d8da6a03345dc719500d80aa43227c7ce2f1c523c1e16696ae9d370c0413e871492e3117c2f08971085535c627082d32db110c62618431233535be71b8e2b0576087c3238e4109c2139c71c8e3d086e00ec2918da7271a1ed43db90bb0e0e48824a4ce4109c238e42738e3d012e01ac10f84bf042e08747148e2d05724a6438d876513451e4e3c984e51c825b9441ccf8f02b91e4e3c98077265920d603b84e3106a0b3c3c9932c906b138c717842d006e551cb5d481180ee45543c9c1191c761e367188329064a0cac1918e25102238ca3acc2bb0e021d4c8d3473b9c7e176c720472f9c4a071cb4a438f89a20afc1b9843f071e38b404a872f1c565a7c783472f887e0c9471983291c4a149c0e38de8871f0afc1b9838f25a25a7c715438f887e3c1c80c43639c7e0d8c1c78e2e8bd74b8407b438f89b601dc01d81171b4e0e3c1278e2b083b0b742ee932c871f045c1b984db071e17ac71686fd0ebe471471582dd083917ae01d8da709b60204224843f1c6a38dc2ed9202871f00ec6d3811709b601dc04e82d92c3e45ec03980631c4a38dc293808122ce4e341c7441d80ee01c42ee95c5258e38b44d18e2887830f9cb4543639efa38c20bdc5050ae61422065ce33076644ea03ad2e106e638bc10f8e3b00ee01d416588191c6e38942938e2525c20dcc717821f1c7601dc03a82cb103238dc22080cd0192032c0bd8e3d22e613640388e2b04a2173cb6f96dd082d05ee71292e106e638bc10f8e3b00ee01d416588191c6e110406680c92db605ecb6080710b9e38aa165cda706e638bc06682d3059e0b347208e2b1c5a17341298f75059638dc220878c8597369c1658335adae00b403b815e859738941b98e2f059e38ac12982d31c8217341668e2d1eea432c37e875520ae087c71d80c921ae001403f842f0896109471a417b80ee03e410f8e3b25c20dcc71790c31c82206407b8e3709aa05441f08e3882af42b471341518882262a06bc119218500b60a88e3702f6389c0988133005a134426784c90986390471e8e391c76158433886c9201900b6013802d00ee0b2c71e85eb0782390427380f72522054471b83631c5610dc0168027078239041658e3d2b6638bc397803b1b4e3a6c2e490fb1c4a035c03381570bd60cd420e8793038e4744719472f878239041b18e2b059638f4013802d007656cc6d3824f1c5d0f062f582cb1c7a1cbc717815721f638941b18e2b066a035c0a88e370ba60f02397c1511c6e0d8c71582cb1c7a17ac013802d007645c46d3969d1c7517ae0ab83631c56054471b90fb1c4a035c2f5872f0e7639042e9937d1c660b4416b8e2f1c5a5a7c3238f751c761d643db92b92d1e38e48048e348e5f055c1b18e2b02a238dc87d8e25023603241b98e2f05a60b340a98e411c5a1cbc2e98d708e77055c87d8e2501ae046c16f82d91c6638b40e391688bd7055c1658e3d02f6389c87d8e2501ae046c2b08e39012e17ac39d8e4105be38cc0e381588e7705ec71382cb1c7a158471c854702ae0d8c71581511c6e174c95f45eb82ae0b2c71e90fb1c4a046c06481530e521eec2f5472da172386a2f5c17b1c4e054471b85470ac220e471c4363a1f638940a88e370a4e17ac1678e2f06e643ec71282db1c66071c16a8e2d012a035c1b1415782a238dc87d81568bd705ec7138133006a007c013802d00665584123443989be593a19ac027005a01dc07c821f01ee136471d42cb859638ac21c817b1c4e04cc09883350ce110e61658e2b006610e41b98e2f059e17ac2e48246887338cc21c81511c6e046c87d8e25039214a40bd8e270262035c0ac841d1c820cec34786bb135d10e60a88e37023643ec71281770e621edc39582cb1c560724294806701ae10e40ac82c32d6110e60bd8e2702660dcc71782cf2c1617242f542cb859638bc0a88e37087239042e9872d21f638940e4852901ae046c2f5800f02b11cb60a88e3721f6389408d82cd1c5a1cb40bb43c1a6fa38cc71883c1222910e61658e2f21f638940e481511c6e14a406b811b05a61cec21c42cba1f638940e481511c6e14a406b811b06e60b2c7208439883a0562165c37321f638940e481511c6e14a406b85d32d3e0b2a20ec095012e38b41c7c6131c710d8e08d8158859748f4af3841c82f705ec1c78e4121f638940e0809302a238dc06b811b004e00b403b82d30e760b2c07b811906c638ea165c38f1c8243ec71281c10126054471b806701ae12fc27084e709b61c7471c8e3d1c761edc1f08529086e10520bdc17b1c5d098e8e88e3c82f705ec1b9843902a238dc013802d00ee12fc261929101ed05ee1b9838f1c820b2c71590fb1c4a07040a88e3701ae046c03b80f505be0b647198e2d069e098c21c817b099e151c71e86390b490e3e41a8e2f06e60e3a41ac83502a238dc1658e2b0ba643ec71282cd1c5a149cb73438f82a20e3c71b483582a238dc26882cb1c56174c87d8e250382024c06b811b21b217ae0a88e3721f6389408d8027005a01dc07c821f01ee38ec26c84d51c7a20d471c42cb80660b2c2f58373129238ba2f5c43902a238dc013802d00ee13442618e411c760b74adb42cbad4e43ec0b891e10596) (ReplayFast.packedGroup 6 0x1d4c8c9425b838e38cc0e4826282f702ac71582130076369c21d8075015638ac15d824f06e65b52055c07501560b74720817b2d71087e2d9843882f702ac16e8e4100ea5a840bd91611c6d05ee01d8da702f602ac16e8e4100ea0e3c718417b81560b7472084d105aa03d403a83730076369c2e4821f1c720d8471a804307ba10d40bd922e843f11cc30e417b8076369c12a8e291c6216f480d8e34815701c403a83730076369c0328077015638ec86e8e39012e087c71b817b09920f8412d825506c638a47188e41258e0c9419482bf0b9238cc71281c70f6243a421f8416843f02ac71d807100ee135c2f5417b815638ec038807702f638f426c85ea82f700ec6d3843f0992025c0558e3b00e201d41b9803b1b4e05ec1b18e41057e4a6437787170b9201049638e2882f701d401d8da700ee4b8407b84db1c82172c15f95531fc502ae03a82e301565acc71f40ab80ea02ac0a8c5dd2d7502ae0558e3700ea0b8c03b96cb048e252499640ab8bc220e203ac03b1b4e38bc03a8e3f015605ec71d81511c560b3c2f0879282a305ec71d8e2f015601cc03b82c302a2131c2608e411c720b4c04f80f682a30b2414d8e2d0582025401d8da702f638ec10f8e2f02a2019439642c99c6238bc8ef91ea85870a6c7168213058200ec6d38e3102f638ec10f8e2f0156019407a84bf09c6139471e8e41058655e40e48e248587025438d87651d350a6e01d8da70536092c7c7429b82f638ec10f8e2f015601cc0a880771c620b0c8ab829b097e138c26e84e51c5238f471c8e41041e025c9ad82c921760ccc82a42c39c6205ec71d821f1c5e02ac039815100ea38fc01d8da700ca01dc716809505823dd43a990bb05960b0c07b84bf09c61c6c71e8333aaf24cec71242c3813e0b0c46342cb9c5a025410f803b1b4e019416982d11c8238cc8f592168587176c30e429b9e0e38ba0bdce2f00ee01d471f80ab09ae0a6c715817b00e6455c716821306c639040a882ff04fa386c3a890e50e290a6e16785e1265905ee03a8e3f0156135c22d817a81575af4055417b82f60cca055c60700ea38fc16183fb1c6e00ec6d3829b1c720d8471a84351c6e01d471f83fb05860a6c71c83611c6a0f741b18e41059602aa1b0c461034d0b2e71b807505860d8c72084d11c7e0fec0a8803b1b4e01dc12590c705fe38a47188e33054a16dc284820908c2059c71a8e250a4e0f740e38360853738dc03a82c306c63904268815107c20b2c20b87af21ca0c1417f82cd04fa38b41098714815713440559259042638a414d8e2c859700ecb4842c387f638dc0a880771c760b0c71c841d1c5a02748ab91551c5617940378e250076369c38286f3058e0b2a382c1c70595107671b81510076369c71d82c31c7245243da90bb083a386c715441d84c20b0c1fd80751c7e01dc20e861c8c0f443c71542c39c6e38ec261803b1b4e087c1fd806500ee027c8aa8e2b2d7a1794716830522da38c41688e411c6647ac16145e580ee4dcc8ab42c385861d4c41b43fb81ea46721c6c03b0f1a369a199c3d31c610cc627484451daa0f7cb5686fd0f4211da165c3c51c6505460a88e2b0b9201d471f96bd22da39042e98e370596257c1988e3b1f3a167c26b817b09750cc6b5e916d1c82054471585d31c6e1724165895f1c7200ec6d38331216638d2198c4e9099a010c2228ed507f50b2e03a8e3f2d7a45b4720845b08ae38d42e495e91c76131c10f803b1b4e38e476a83df08ee44743de42578b7a11aa11dc4e10c3508ae125820f00825ab4115874d0e0905462e482cf259a4b440a88e3b240a5b1c18041518b924b44716807702a23904167932d047638dc01d8da70c0e095c71e4151859e47cc1c6830480eb00ec6d392e100ea17242f281511c56204496690fb1c52010411d8e370b961104720807d09c2139c37e8e391c7a1eb49c68e310a525aaa11dc2cf0076369c3c995d082a301d497080770b9a173c7208e3701970b4c8cb40758076369c03a80711c56094c46180750bea25b203ad2e10076369c01680770476032c12982590bca38ac7148e3122aa085c1958329064a12fc191807520e238d42258151245638da0a8ce351c66390427184dd09ae108c71e86d7096e3b5475c40cb84763904970803b1b4e01dc0658e2b0662455c07b8e2d05963dd486586fd010200ec2298da68197206411d8e4125c217d403b9155097e42e471b9667218638ec26a84d91b7e38e471e803b1b4e0f840a887b30f1e025c22082cf25321bbc03a833301964452861c03b1b4e1104970802d043e432471482170d2241c471a843100861edc38396aca1730b3c970807721712066970803b1b4e01dc8618e2b10220b3c9668e2921f6432471b88190f2638ea87dc03b1b4e5aa403a50a9a152091a864c03b1b4e110402084bf246201f471c86fd09be1eb471e96c12d9d430e11d8e4125c200ec6d3807705920cc48ab80f71c5a0b2c7ba90cb0dfa430c71b84d10f7d430e01d8da72dda00ecb4c433185924b8401d8da700ee03d425f83310f7e38dc85cc8192d2d1efe22086e8866300ec6d3833500e908ee970803b1b4e01dc06b82d31c7603dc10f84bf09ca138471b8e3922921ed485d83310bca48c40208e29259a08ec71545e58076369c12982591c564b34714433180ee4b8406b8e3b0076369c2708e3909ca)) (q (ReplayFast.packedGroup 6 0xc6211ec6250c2d08ee31086ae847309e4a524121824246b210ec2710c3505ee242861a82eb02ec086907a82bb043405d40ab8d5219d47fc4077898a072c389407585be4ab201dc1252ba500b611d863e800f11fc30a400589564b2a001c075022a38bc00182bd1c660aecb538e2a8007000c0028e3701aa0cd4712807501f2038c07080db0076369c0038e2b047e131c2608e411c720fb43ab8251238238fa003c0752522001471b803b1b4e13142638e3d1c82179c41a400580ea130c9484003800a38acb538002800b000c00283c31c6100160558e2f000a000c19a8e2500ea038401d8da700ee00b400381c10392389c71e929102ba1bf486581751c6e5a7472086cd076242dc2f1417580ea0cd47129291039238f4001864b0c8e1cec39b415d80ea4a4407c803b236a369a003c0ab1c5e001419a8e2500ea03e4071803b1b4e019438987b1216a36bc37e8753000e020411c842f082617242158e36805b0cd4712807501f200ec6d380d10ead001603a803b1b4e093c0bd4003866a389471981c700ea03e406e803b1b4e00b40028e2b02ea025404b800d1c5a38e410e80031c6a5764714823d1c7604640ae423d805a0254716821d012e38e403a80dd2bb238a400683351c4a071c07c803b1b4e0e340aece2f02a3435c86095fc800705d40068003066a38940e3807501f200ec6d381511c5e046471d8445259e01ea0a8c175012a38b403a929102a21eb4b66821d00ea0384968815d04b5054601d8da70dfa48b471f815125a105d619a8e25038e01d407c80e10076369c03287130f621bf4874823f071a08f47178e3502ea48b412a8e3f1c524d3c963825b9c6e1724218423fa52201d211ec3351c4a071c01d8da700ca01d407c87130dfa038c06e80db005a0e347178e3106460cac0098e2900820954b6487171c6e11448704013842e41c2002c3351c4a38cc0e3807501f2038c01d8da700ca4e8c7a28253049e38a471f8e2f023238ec11e87130f62436437e8753000a004c9c9807b047e38d421d85c9240638da11ec075023238ec19a8e2501f200ec6d3800d21ae16f482b8e350e064e4a109c347205505ee08a8e2e82af14cc29c8ca88157045403ac17b1c6e084c03a84e32aa638f203ac1571c76096c0bd8e3700ea02ac71582bb0076369c127829b0dfa432c11b823d000e1724af491ab1c720cc471a429b82ae38ec0bd8e370076369c03a80ab1c56093c1b98175010238d421791b68427055c71d825b02f638dc03a80ab1c560aec01d8da7049e0dcc1098e350086111438b9211012e483a109c29b1c5a027412d817b1c6e01cc03a80ab1c560aec01d8da7049e0dcc032807707ce084c3d880971c72137407b82d91c820b0c2e49211059310bc82742c382f638dc04b8e3909ba02ac715920306b2173471f421382f638dc109905d02ae38ec0bd8e3700ea1394b5d429b82ae38ec12d817b1c6e01d40558e2b057600ec6d3824f06e6019404a88550f62172438081751c6a0f9c10993512d75084e01d8da700ea02ac715842f0eb105d602184452d59055e12d817b1c6e01cc03a80ab1c560aec01d8da7049e0dcc032807709ae055c1b192e101ee0b64716809502ea1ec442a87010b9248b42cf8e3482eb055c0bd8e3700e6135c03b92e101ee0b7c71982d91c5a00ec6d38075015638ac12782c9038610bc71390b7217e5a6a0abc2c302f638dc167829b1c7205ec71b84d700ee01cc16182cb0592499c71680ab1c56084c12d8075057600ec6d3824f005a3dd43a890e50f7609a41a68505091e11e42a3817502ad0b2e14d8e39012e0b2c0bd8e3705860b3e2e496168597096c03a80ab1c560aec01d8da7049e0dcc81242c99c66072c8148e3c858739040bd8e3700ea116cb50429b82f638dcaf480ab00ee05ec71b807321ba01d41718e4105360b84161845b0d2227da161c17b2d490a6e0bd8e3707da135c03b8b6f238e38fa12dc17b1c6e01cc03a80ab1c560aec01d8da7049e0dcc03b84bf066a1cbc71992671c5a096c71d829b058639042cf84cd1c6a38e4021895f00f2116c37e8e3f219617347ba425b84b638f403a80ab1c560aec1b9803b1b4e093c19a872f1c6605ec71b8073098e13047208e39013e4112161c07702f638dc039829b1c82133471c84bf00ea02ac71582bb06e600ec6d3824f066a1cbc71992671c5a17247ba904f21961bf439c429b84b638f403a80ab1c560aec1b9803b1b4e093c19a872f1c6605ec71b807325c2411212dc075015638ac15d83730076369c12783350e5e38cc0bd8e3700e601dc26284d3099638ec7208e3905be43720bdc02d00ee05ec06a942f04b5098e26a836082f702ac715817b1c76098c01d8da700ea093c15d8373087e1ba2131c5d30b9e0d8c720425b82f638ec03a80ab1c560aec01d8da7049e0dcc03b8e2504b617241318e4106c6136c22087bf099e38f42d985272032093cb0e87552196415c37e9333000a25e2131c03b1b4e01d40558e2b0576093c1b995a084b701d40558e2b057600ec6d3824f06e6096c72085d309a20d64812425b82f638ec03a80ab1c560aec01d8da7049e0dcc1b185cf08823f8c71c86131c5a5b4c7ba417b882201d40558e2b057600ec6d3824f06e601dcb4e8d6f0876130c72086e90b9205ec716809d05b203dc0378e2504b6212403287b10e2e) (q (ReplayFast.packedGroup 6 0x14bc29c8b68a5834b8410b806d02b64c627e4c1c11f914afe58b82ef168949fe022819924fd0b8696882e0a573149c99e5205825227127e4c5271f9147ce90280f523e54ad630f84ed29921952957c60f11c54ab60e985baa55345544f647498db638343a485baa53338247a085c4a52b08742709262a5231a9c3558c90a51f012c87a525d84de185a92cc37704e20ac291ec677027606da919c60b1be93bee04e8efaa283024c8a052318a4a4cf2917c0df01e61422916cc470b0630ca915c57f0afa33ba910c39706ea0daa5d9c53b0a722eca90bcc390a5e30ba908c4890ada163c2b4520f85fe3e2a8ffc09505721ec28f9c1190a114566a2e8a549cf302540488e7891b742dc8ac938c897312e446d84b4a3770dfc57b8aef0ee214b456f477186fe2ae48f98ae9080e0ddc5628af70d6a1acc2e2822523761dc40ba90a3066211cc57f877329a62c028f9c37f15720ddc56286ab0cee0dec56a861f0d5e1e7c9c48aa0a3d7089485151e189c24d228efc61f10591d363a685f2a38b05c44e651c184de088a8dac5c1080e18428d6c6a90d562fc28d5c1d90321422e8459260a34f14dc4f1519d89da19528cdc6732689465e0878718a32b19f42fe8694a327182c2e049cd939a0eda8bfc4e1091945de04c82aea2e70b7c1d8516d85e62a82886c3b7221a441a8b4d2ff0f2d459e563831ea23b006c013806d223945860b990838276420a8aac6350c294526acb94a4a277116cb3b512b82e653dc8804ac797ee2b1c09d8c78a23b05340b74a2394ce04ec511510f82120802885c13b284a066a87dca6d13de04ec51450e5870e1a9c416851721e6197cabe50e196fe0bcc66650d98c4e127a86bc6750cee2ff2189c3132949432e1c39378a107420c0cd50bb8b8a115c2e04229a17608a2864c1930ad5431e310949c8e93045c3a444418626110256bc68327f912062408ad6a1870ddcb1250c18202583285fc1d323fd42ee2b693dca173093c95a50b789924e52234c49108d110d61a384348833130c20c4d71813e35c223ec56d08f942d607d95f6a13700f4b0c509389aa4a3a82ac5232b99409e03895c480631ae4a864025806200926fdc6931bf5409636f92ae8eaf1b6c3ab46078346181a0eac0912be506560ea8194a0370434b205019862a52127fcc4df2b013f8e1bc953a9f8f0c4caaa4f9d8c424b8a7c7c67527a53dd628c9562804b00740124dfb8cf637ea783c95f2a213be618889c49d7315c49f74e9b99ce33dc2c08cf08b1b1634ab64425a09e109425c4e978c2a186c2728ef89c83042491a4e3f8ce619dc61f483b821220ea71ec05d213538ee2b984b4814b0a040524427a906109a0d3c4d5034d0f1e0eb9266877b0ef41e386b69c2f19ac74b4e0f9c1e10fc21b84331c21383e70784490886385a707cfc7089e383a71cc57309f2101c25a474f835e1d3a71bc2f3286138d631392e88ea71b743a94e3386d24f1ca2d4e3188e246ac2374e2f8c1a4c4a716d02709b2037c2d14e2ba5a20daa24fc61f093d38a61a295b49c4f1a0c1c3911b26ee424a712c573231d36fe0b994b29b5f4a5434a4da78c4e20ba6b7c62124152dbe32083b48ea31884378474989b601d2375c60912150c3631094748453584c28285ba833704ec0cd41398ade120420284ba808f09241078069050e011c04887512c421c2c3a486eb22fe16c4114830d0c3e04e4847416d82da023253bc0a31fe60a62513c6310c2927de1bc8571030a523a4f6c61b0c2a25e616c863e92bf257c29a951692bf292c2978a4c92934684a588a688ec302543b048c7822a082242ac2f30f2e446a421c6272452210c2eb481984f2088a18ec30b06391d4e3a986d28f7f1efc40c88550a56183c5d7485590321efc3078bac903353fc40c48498ce6442a41cc3970ea6513a41bc4ed2a81206640c8bcc906b14e440cc52b17ad204636e83752c611efe29b940e8f6b195437c87788f2701241fc95f1014d1e360ad834083bb07742d14765870e1b023acc06312c220bc4b2417582f617147e28059054205d23abc68d0b2a18ec3674755880e171a3a9c6dd07b256cc36843538f021f84a808352832706340c981d90ac91d361f7905c8e7703849f8473993da29ac09d8a268e6f0424060472f8dc64972396c7af0dfe1054066807a8e2b16e4379846a8e0b096403f923307f91bce26a848c8793047c1e446ef81e64b02374c05d00b206f2366c37704e20c5c78093c88c3b04940c74607824a07340c745eb80ae02f22f2c3ef0851178e68e862317bd178630d82b309c24d2a2ecc03704f60b646d8459f86ce157a266c0530115132e13883770565127e276864c88f3187c90544518cee400a220d3e7113a0e4409592d1068110d634586a286e719fc6a48363a83a0d8c33f865f0cf21b6c3688383074e0e7463d8cb506e60bcc1da87970f020d44218c2610c2d0d8e1b1941c883b538432743fb855e0ad435a861309710e3e30f92e8871b19fc33e8d4a86e719fc5b343638cfe19f43188d4a828b00d4011814486c32f8c2768bc2866b54b45354333813e137c954433189f240ba194c329150a0cae536852b14ed0ca619494f914d10ca629c919485c3551c30b42cf88261762165d5750675004e038801285871c2437e880709d6586214dc623093d096e31180a327c90946147823fa312) (ReplayFast.packedGroup 6 0x166467a86a92736293a2ccc6db0d5216642fa85f719e618c49608f568b331aa40af8c9901da196434a88270f3e0e3c31286d107060ed4177926317610e3e32c86a902be32643568daf05e62d2a0afc01b01da1b741cb965b02be0e3c2cb85950d1e1b4431c81ff01ed0e3e3548599071e33d4408ccf10a66339a2ccc15f01da166440883451095204600d83972cb620e4408866d255609dc910484b86864562216c26104790e3e00d80ed072e596c71442f7980e333c09d8ad884174ef43548cf50bee33ca0afc0ed0dba4f420a8d44f0cd615b46e1412d8c624caa076c6ab01da28b2077c0af260903b6355967f01da084c63040ed8d563164355852f18b503763548ffa80e304040a8406f86ce0642036c6910859018e08a91e68057090ca844029825a057a00dc01b213a018a00dc01b1165009e276838e8037006c031802721aa0bda013c9970037018c013801b068607dc427401b80c61b8c00d837b0d6e253c0138575109d006e07680dd00e201b400d8029060208c44df402780de00ac013801b032e018c1bd80dd265215cc05e80eb87a20ad2013c06f00c60d0c013802b01d6089499493530ae64f9c42f885b10da21ac355861f247901be031807100de253c077822526ca0cdc1c8887b10be21fc3008c6b10b503be0cb806d00e237842fa894f00c601bc9b28337072221ec42f885b10fe4cbc9c1402b81da0374038806d0602082c4df80630dc63704076806301de03ac0158027005215b49a98573091a4f9c9dc43518d522122039c24b1dc9018e1a8884b10ce018c43f94c70695018e456806306a20bcc07680dd060a01cc4a1887910ee21ca458c3792761227e26184148bab151c246407386a20d2c42540638baa018c03988b10c1e2322039c5d511925524039806d08da101c23780dd01de141c3acc68b2bad1756425869306960d462ea83510d1e03b43ac80ef0c7e01cc037889f1186233445c88bd24bd227e2ea83510cf222b43b8c8ff25e5175642583510d1e1d641a388c913a227644d38759115a03b406e82f3060a21da1a8c8ad116a0d443ba879727110d4645a889f06a21d64425834713a22434456807100de0c241858341124a0e0c9b6937913b10d4645685d510960d1c44f890d0eb2274445a80ed01ba0c149da807100de0c6418d9447044a23949c487970f2a1e047f5891906820e0c91489d926da24941a88261055a57243b84919861e171449284070d5656f44b9489f916a227c2fa8759115a246447f86950cfe26824a3c37f0559246645688b51213465447fc8270f3e4e2245ac84b068e22ce46488b50a5e22e244fc89f116523ee2fb88489167212c1a388c90eb2230c33e85d5116a01cc036846d08de101c27488b30bee187c29793811385227e2e08225003600a411888fb1212212c1a385d50ce216fc1fa850d131a24344d388ff0fb21df4851831f124a04ec9b6889f03e20bda47fc98d00e601b447f490990960d1c48685d5131a01cc036801b00520c242e089a7044a08c428783190ef616fc3eb83f511ff1484a9f813b08de46ec2db48fb80e201bc484838306820c2447d85c1044a0c643be8827232a1d644c4852f134123ee47d852f11fd24264568759123224248ca88270f3e0ed417988ac923322b417988ad076a1e5c3ba88ad01da0374038806d0c020c147008f5f1c2e092c18c47598baa1a44305936a8bab212c1a38063115a01cc038806f0baa23d42fa89550d2217cc3128759070658e41878919070e251c4b24759928e1d624aac84b068e175430888f5844a17022eac84b11ea0d1c4b080631162006c014895512da25742fe91950cfa207441187750ffa0c648518665061224642e082311e0a175477785d69e0b18949314eef80c64db44ae85d30eb20e0c4ad49558bea22b442588f5068e258403188b10c220bcc3488e1706321df441389550d29385e038806f0612197c89f494b86fe02e415a49338db6530a43bc0ef01da01cc03786b90c4e18fc499484b90ee21b44a5894f109521de4a5853910ee253c2978872929f01bc4a7494b929601bc4d3887b223a07c4a9f494f83e244724a5c07100de385ca09902b2a8524ce77785271f3d22b69db8933129622b4a63894e928f01cc03889398c624dea456d395126622b44a548bd8a46149445e4933927214bc49948ad92721ae49db80ef01da51444a3863f1e0a17ec4564f058c4e01cc037860f1fb6149c78253958d720bda9c9c30f24d90da63388369259120e61ba839728c620e29bec6150c360b649645253a5a23b8a774c6311dd13e3e7c7831b0cc6199c929530b8c3e4c2a9bbc2170b812f4ea7f8bd30a5e2f2a9b9c051011138ee71d8dd4a45b05cc890522581364892620cc41245a30ea9b0c0a300054b068278614a4a30f9c22c9250a32f1aac30f90529bd3544c65d852d1961375e9609196802337a40088dd69cb7024404b8e5aa6b719c49a8c55d09be0fc2736ce6d02a54d3e0b994f4a667134420d51138982124c278911301514b0699992c10b7d4d162898caaa677189c9cf5333842e182c17045a58b4a16721fec51f009a0ff2989c6db2b814bfe33892e38a36146401c52c1a53a085c96082e08b4b169436d86d0a59f0a8430d52c188ca01b4970808325821a4402984591bea100caa59179067618cc03a4ae995c62ba42978ae4a59b)))) (q (q (ReplayFast.packedGroup 6 0x4dee9bd8c250a6630a29f2d5e908d54d16a839344a7c3253c2e249e793ca14bc4f3536585e6446a962c2ed174549fe4a580630e9947e69628a3a97e72fcc623501981f6406285fc0ff24fd029607d80a4801f034c007406f83ae01ba240c56f0901396e08b90be9c2f1b6c9b24dbf8126396a17dc67705f51c163558dbe8bc3178430b435f86be385a020c0410e0913462689646a03301248fc47eb838a1faa017c02f203108e604e8238801f034400749d9acea27629eed34d1511414e355905296432ecc590449d8c461272136d65904d9269ea3189a69767553c5d9853d17952bce579853927c14f6e517852f14611106335844086bb0d7429a853b1a654c36413879f10461be4177930d218d4f4e177911aa68b4d1465453c98d1a3b92183c2a7060d2a7e2fb8601153d4f1e592853927f54dee29c93da9aab4dec29c8d549e8f06249e385690cde3d1a9e3c1890ad5359e6a285391acd0e4e1ba8392a6db4db415653b58cf61afa9d1c14900054bfe29a8b5aa58f19fc33e8c349d673acc8eb86cea45310142df507f8c2e186c31b848c8557101c71282ab06612f062d79062932f48e485882310a3a41422f8d2c706810cf6310861f178109162ba86e320fd00b6016861682cf18040b385f716c214bc5b5416782ce27f429793b482cf4b8497f930f0806217403089610bea1a449c09327067a07a40b38df50be211bc16e899682cf07ec34892e10bea108c07b82450bda07ec0b3807506810cf699392e1261e100c03089610bea48a419e8e28a4534b84987840300c2258434885f504624ddc01593a324520ce297fc5ff25fd4ede07080f50a0d4ed630089fea64f1804966d2cd264d4ec634991a4a7471a449bb802b09ca17c29cbcca30c462e82688c5391a212fce5f9838718052da697085f5129e16fa2fec5fd272e14cc9d145fd8a7214bc6a885fd16d14e9e123954726414e8e69e85fd16bd4e5e69785fd16b54e56637853318e54e0622c8dd70be14dee6a085331a6548160ab8cb70a5e32b219ec15b0d220cf46eb920502dd2bce5798aeca2e7075c8b9536da7c60ac29b5d4cd0b814d963479363875e165c369534d94d614bc53a5269a4d222c2997c56d0d6d432635a90c8a657037ca4b4ac78d562b1a993cb5b0a662d7a98cc3ad01ed4c4e1d183a501ed480619c833d07464802560cac10b062b0a97fcb490a5e2d1a97aca1f0a5e2882978ca790a5e29ba971ca790a662a1a955d2ed09ce3b22933c4e705a603da91dc30f07224d8c9f3522983f601d2912c513225529de3118a76a1b707a486d484f8ada213a462d0a3118a446a3a4c6db0e91488630f962aa43b22d40f484fea3eb55d41a051e78486566a8eec63d0c7603da86ec39d21b945c635390ae87370e6c07b4147824a051a8acc22528050e4e1c989a6915b15dc45651578a224bc488051499d3615fc2c18ce8a27f18cc31a80f6a27318cc9a684dd0c2917ce2f98614a23b1a3c9769637113906760ce8550a1bb1a3c1a18752a1b707ec07b50d585e62d223a4c7490d9d408e0709022a0e31acc36850458d1a18c436b4ffb81c603cc10042f982fa0be27f1d59503793f6e36994610da13e7e46289b89f3318949a34f5f875a4c4a7abc6870e924faa793c485144d3bee9cb894a90ef0dfc05c95388e9b0dfc43b4591aaea514a220c66f0e9905460a8868f27ce4bb42208597031d05462c88150916b15d445a401b80363bea777c01b24493b9600d92fe9d2f006c9714839803620e23a4c01b0e9138f600d8e3c9c67006c74b4e2980364522189c01b06250f1e00d83c68ea7006c3a94e17803638ca11cc01b04710cce00d83329c03006c86e4dc3803641c26e0c01b2bb1035e00d80d680eb006c03a426d803609b25a5c01b2ac1276600d94648b43006c2d049d3803658524e8c01b23b9269e00d948685f3006c17c49a1803656c24cbc01b2b6d263600d95b29313006c7f1497380363c9a4b6c01b2add0e4e00d839292cb006ca8149618036552a4aec01b274d255600d945a929f006c98c494380364c9a492c01b22ad246600d92aa921b006c93348e580363e62466c01b2475079600d81e49193006c8b848c38036411207bc01b01ed13fe00d84fe8073006c01c48bdad0604ec50d48b986ee09c4a1948b580361b6ca8545f3a09e17ca459d21d0ad122b600d80b91f26348486d81bc90ff0ed413082e3263521ee2b6868f109d0ee61be8577077121e61c1929690ef02e415948739eae16e4513419f82e6028c0cf486d8cd60fc49a891f490cf18dc9f540ed8d4e03b443386a701da21b4680939b14ad21b635380ed06b921aeabb912e90cf33f49fb8ce486bb33bc2978ce48453139c2d140ed81da08a443386870db21a841a3894882bf006c75c92e102be0d740ba486781da08a48d2435d82f6103413c835d25fd217e00d92e32bb600e2114c56d0db61644427866b24d608a242dc20d2271213e00d859125ea1d241054599981614bc604438f8c62498a105c59113a5057e2b786b681db082c076815f074e3cba0afc6a919ea0e3c32c8695104e1e7c354815f19324e245a5438f8d52532467a86011695082e35480ed071e33d41d3820a871f1aa43188cf30c4a17dc1c7420b8416074c2cc94f284171aa4318862504164ef41c78cf48b331a3c2cc484b9372532c86345998d52) (q (ReplayFast.packedGroup 6 0xcde70b86db2a2e4d1a0cdc5c51aee102c970840312c203ac0b3819b103209e4661419b88164b8420189611bf61a4c4a782e102b60cdc1a0866b0d2a2074413881f0f3e37ac0cd912d0269066e39f817116ee2ee45c2852f033618845544b778ce61fe490586a917c22dda6f5c18b2422502c13b90da9ba70a8c6f78de48487090c1a04635913a4f9c968863494b7171423285c092bf424494c4635a6b20cda1e2cf8d226e0cda0a8c6732cdd03ae34980eb02a207bc194415181d605441e28579079d0f160a885c50d2603ac2e091a50816594c8c992e102ce257c1bd83cf078a0f446e98deb065255144a7415181d617142e0869302a215e431a837b056a418c91a80e31d96182c8d2463582a21a4c07585c507ea17040b386730c6a464c52d8391113a4f9c9689359066e0d0c1944635a8fa41d431a81e7031e4f9a0a8c5c52b6e1a4c07585c50b82059c4af860b28fa0d0c0a8495f87ea1a4c33986110816100c4af8a5b95e64b349ca8bd305da1aac31092e70c4a185476484731aaa0a6c3138d0893b309e4abc495f86ea0e4444e827913b105462e081510d224b840f381f9227e1854ab295ad091241720a8c691061e0e449f38ee30ce217742b1861481d709142e292e10b82059c34980eb1b160dec9dc95b72aa60b8c644895f03fa4d34978862725ce187c52c852f14b503ae34985c50b8203ac0a8895f8c1607f478341518dc61a4c30895b303fa15ec0a883cda46e3b220a8d2f124be4d32075c0eb25c2059c35a875303fa4c0a075c2450b8a4b844af9193079a3b3c35a815127723b2c071923501d505462e2895f079a100c8c982452b821a3c0a894e920fd57061a18167260719cc97895150d4e4c0c88343cd879a554a4afc34312bd56de1bd8e4105694ee67648e1703fe545a3a9c39d0d1e1d4a31ac611291a553c319863526924ee2adad20b165555e62058403131124e6abc8938ab6711842dd558190461be440e87c32b014bfe97f8b46a8e7482c1ae519b8276466a105c7570c621a34513820b26912b1e9058ac6a677187c8ce50a18c3e4b7a5dfd0a123292e1630f862117092ce63558b38867b187c310833d177a2efc99d8bc4a64b4c9429e9472ab63079c0fc953ea46f07ac0ff953e916712149ce856f043a27b427380f3116517861bb82710bc140ce242939d02f609bc01c8e97246e49ac0989032ab4316ec720806327ef1ad415a4d8bacaa132e02d84ca9aef4fdc2e04b77ac562dda6b6c10f2cf12eee29d80ec845736446c58d771b1e35b41158d989757188430f8bbb17555656242939d13da518426d84b884570a1c11555819002127cab7c4732add55e62ed85b90c2951d689f9474aadf189430a55638d56548aab0c6b72aab07c4372550384e60e4aa50c5c11032540a88fd2d12941330e120802c97c3330c88f8be0aaa71b8c997458d83921632aa7c6170c2a09ec07a9348aa97188430f8b94aa1b09bc2f052bfaa1a4afaaa4c2231dc9550e436861aaa8318c430b553fa5c2545aa9dc3af263137f65508b5701462c5a6f7c2a31bde09246fe550d85e65432a9cc47f01ed54b614894fb27e90a4e1768292a70b18849c25519991631dc2958c80aa2f18e431b80f6aa2317ec6b2430780b20c1a5dcc6210c3e2ee21cfc6dd073e5702a86c2ed174d542e130950988e6186a2a9c55320c54b9e33992e6a9d3523c13a94e9259145961799164a7b34f646915507890a15bc2b486c5273946d68da85c4aa07253c3085501940214cc4ff54ffa59a2de45b6852b16c553e65808aef0a562bda9c2c2ed1b5d154e2a99384a9ef188430f8bc2a9eb188430f8a0a961b188430f8b0ca9e7038428454e18c4252d2a69c965208553266a6852b1abd530e6988d391dfe34fa718d5191c61521616f9484a9671efc5f1546d8cd651b4a4243f387e600e2a58cd571a8614ac6b254a58c36185431c929ea93b1a3c19d91370da5525e83f83e90c35523e13d907d01e203d431c85a50dad516e31b861494bf297ca2d5487a29605aa1f9ce9707e552169d6959d0acd51d630b809d2aca00e2684cd111a110c0e34992f127b65474aee93dd1992189c181546d85be0b5c30b546589ce27b29f2d3e509694e569ca852f0a7231f2285c6a70d52358a181c50b218d046608c95770605518e74b85668bb31764709546181c2038c31f46fb8d4e1bea1f9c48b07e5107e1f6841f13d9517e30d91490c293f7e7ef9460a15f1b7c35049918d521aac643497d92fa26427e6c627215d3b36a3685669c27120c30d4e118146517a226ce1308a6111c2268e109d974d244f64e239daa3b347654e139c2611242218e229c27384c2278fcca8c3335c2768cfaa8b729242768a5094bf13bc2758a5ea8a7413c9538614887710ec6f64fb7a8a617342e78fb6a8a73d942e58f6ea85f008c214443b9eca10ec7b4541da09e176c30a522b822a56aa8a4c2d904f50a0e7a18e6b05063d626f8d1491be210dc6f75149887e113c7b94e9ba2923a6c9158cfca81f475495393eaa807045c28347f38fe61a52956cccf24423372887d2ad221d359e33e867b1acd4ff63108848a5cb027404c92e4984b15b48c74bbb8a6a2eea2ccc5990a7614d46124c6f98b214d463753dfa7be341a9fdd367080e38e427c83312bd21bd423553f78d2618429f8c10300f54fbe7aa92230569) (ReplayFast.packedGroup 6 0x48ee33a8677181148de26e8e32842f085c17050a98d1600cc1708fc69c6b17e471a4a058c422812165c30f05960db2123c247293642a2908c405081a2582902c2a1097547d62458d671a1947466a1813b160518d631a8691247546765e6813b1559466e295853716911d4e1bd875296731a9c59c51778c4a4e72188c03306225272834d0690b2126b60b989aca25b4aac2ce92ec89eb11fcb4244b981c611fc27a84b8a23b19bcb1951138d06160c37d44838906348286dd307218d42ae187895a9c6b1a9c71a50a18d0a189c850415d80b20572850c5810df53b3e3478ecea13f49ac2428d669a2334449ef507b8a662c42832d2ff0a5e14ec5a45043890a41ec27989eca00b09bc68644bd822612f26b6cd6d02dd3f3680284b688fb15ccad2847d01ed3e363538fcc9d9f0e9c771409d813a45da765c2f316b537ae137874c9bd344fc0034d77a086185430d80af0035359ea328614845334ac1bc82289a5715dc1bc86b7030a541a686c571284e217a27dc4fb214d342623f84db2d09107e210841e85f30be492c4d038c2e185413b9538845315dc242939d1e063d1c1144c8d931209e44d34c6f9d2e05c4af14c25a73e55bc98e4be1890a087240cc31510312f4e130861a978b209c5d5c79f2ad1260e187898296ef1b6c596ce170d1e545c36793470b2a4c624c1c95b213e260a57cc5470b712b9635386f095a7375491a846a915b0dfc4564ac7a8b225ca43bc57710ed0b0e01e82c2955311949c04a95a23a4f9a42fc22b10bd27662178de8889703d4954431386220c4a1afc09b06bd0106225804090db09c48618eec909f0bb453b47998c6224ca17cc271043a595c93184e105f1198632f880b0eea511a29ac62726150cf6176919c8457026c04f85688337066c349822b2326171410591a484570cf40cd822b232603ac13e816706ba1664a899107103a209c3ba879f0996428c880908522360ae4179928e899731bc297952e88c30dfc9b8433d833608ac2e291930d220c3c265920c86770de4a1942758c3e2f12115c19b232617043488167283a08ac31895ad061e0e9c11189c484572eaca39419b833603ac1158673240a4e5496686ab27121e5c3cc87f9103e187c8ca8d08833709d4780819a84eb171419e868f0676102c201822b033603ac0b392e112c219c413a949708c2526ca474461a5c20e9c4ec42758d1e50e49ca86ab17a61884902867304ea52d41c1862504450cf611580eb02ce359c34a88270f3e0cf46aa920517a64b34ac29394867b1a4c11580eb02ce359c34a881b1fd61b940cd8eb91aaa4b34353833d22110cee11593b0866f419400d4303861e47d41b642d581fe444a115c19b01d61a4c2e0822b0606184434785c525c21704230840308160d2c43d88b512c258cc16a949686071a4c0cd822b01d6059c19b8303125a0984a8e93db25e2421497a43378d26066c11580eb02ce3c046fd951d25e24f74a8a862105de189c6d7422b83e2066a0f4c67f0cfa26920ddc68f06ee0e9c929943283370cdc0cd81e90676059c11581bb0d521aac9ca887b18e108ae0758337033607a40b386730cc214cc33f85350d2a207c115878d8c3e341a115c5c525c2170434786db10f6525c956826f0806102c230894f12c20b84ad08671025e08ac1a046618c3e340a19bc1e90336059c2e2833b07ea14bc19b81bb0d521aac63d887b27290cde19b881d0d2a19f430f8d12866f1dd43e9861f18324f3c57241e9866e37ec0b380eb0d2a206c7f5881d033619cc19d81e918f2428468641e983d2482a19bc16701d6066c29783370677362c2e243379bf61a5440d8feb103a1dd419b8af9187256ec64143378d4e06ec19b861f1a26332463343378c3e32920f4c1e90c3e32320f4c61f194506ee424867f0cfa30d457a919b1a5d066e349819b0652066c07581e9070606ec1d382758ce648145e993950d564a5a115d1d126a218520f4c19b0b8a4b8407581670d2606ec3478d770816100c4b0867103d2088c3129205259a2f4c9ca82f30c421aac97342238c2a4d4436b41e98d1e19c42e281e925a2186ca058563292d07a62e292e10f1a52820ddc19b02ce2f4c6b78d5483371cdc2e285c101d61a4c3398d77085e296c23082ff03360d2c0f4838303761a3c1d3884f292e4b4411589bf161a453c5968b41152a2cf48b08b1a83d31a4c6bb80eb03360d2c97085c50816100c4b081bb0d1e385c014833a8377059c981819ba5c217146bb840b0806258407581fb03360e040dd81e90d1e0ebc61286db2a2e19c4436861483d317140f48ecb01ea42aa0f4d2e10b8a102c20189610ada51b47728d2b05b60b5c11141bb83f64b8419b819b0b8a0fd40b38dfb0376322434a881d0cc221243ba8bb9170a552c586852f02762aa20ddcd770b8a4b84205840312c203ac0cd838103f6059c2b6932f158e00cc0f481bb0b6a48442b380f70cd609d41209548958f37ec970840b080625841fa8673129e3a5c0ad8695103a1dd43308137026a05c45698ac70ff12b4e5dc8b852a962c3429790831553556455446618fa61dd43398ad30ff2482c35586610a4231e2569cbb922522e120cdc5c501d607ec97083f502ce066c1c183a707464c4c0168367242237ec34a881d1036209c40f87750fa63fac3cf83b716ee4e5c56993cf1709066e0fd92e10336))) (q (ReplayFast.packedGroup 6 0x17142f0817b1b150cb6295802684bb570c3b2402798160cb40138c97073a1a3c12e877f18b61d6c41c477f804e325c3bf834314991dfe12e8ceb169217ec0138c97065a3b2431289590ea62ebcaac862125561de23adc34306ea18f21dccf0110d90cb612e8cef293e009c64b867719d6189c196875b07722ebc310877f0dc20df49b88e9b0df51dfe0138c9706fa4e421dcc75b065a57bc0138c970eb61b84196846104ba33ac67786771d364ce441f83b919a2187c96f8f0118b51d6e1968cef004e325c12e8ceb19da497c2bd875b175e1844acb85bf0b8254840308d0d1d351d6e12e8ceb0bee35ba196ccdb15b609746758cef0c4e19dc076813b169217ec9358baf065a33b4013909d192d0cb612e8ceb0bf6009c64b9383072a316a013c32d19de0974675875b004e33b433e85f70d2a207441187750df2431c5d786110b82089485188b918b5009e86a8b490eb619dc12e8ceb01da17ec013926b175d009e12e8ceb0bf60cb4677875b004e2b6c3bf8c5b19b6213e09d828c8eff0cb445c8cee804f19dc07690012bde33440138ce88eb70cb4677867704ba33ac07686250eb62ebc3bf8ced10f23cba3bfc6210cfa23ea3add26318b6185c130832d19de09746758b490c9a0e0c7978ced0c2246542e0881d044a4be2326c77f23950cb612e8ceb0c4e0974675832d07064de45a4432d865a316c187867701da256c5d794e104ba33ac2fd8b488c7b0c3c88f8302865b0974a4f8387065a570c35f432d84ba189c67542e7870642aa12ec69104ba18944ac8c0b0eb617d42ee86091dc22d246768661175e0b9c30f8cd124e218c467791071fde20741c187752156316c85182250b8a4844202834106724704196803885cf09743ad85f50c1233b4173880d103e441c3188cee8c7719dc96f42e784ba18943ad85f5169218246768c0b0cc22ebc4278ee10bba1a442e4895712a6193c32682e305e60b9c17a8c9706f618ec6778fef1082072c262871b0f621e4487483890836428c1128def27de171231dc25d0c4a302c3ad85f5169218246768661175e0bcc64b837b05c6177434889590c7618f4976839d21ba0c0c0e988cd18b65754829484f92b21de43be86f9104e193c88382f319de325c976837b21ba418c2d7945c8cc318849c2866129711d6e12e863118161a444ac8cef0eb62ebc2e095970b7e2d24112822f07ea213c668922924224c2c66d8ee519ce455c62d8b4b026649b28abd0a322ae1dd409d879715b629340f79569192d213e24792c119da1bac64b884f2942316a427c691109d4b06348816718d6316c427c30f24191d6e6778b4904fa1884605867704ba189407682ed044e571c67686eb192e231462d830f0eb633444278adb06f2248e94b89231fe91d6e34892290b7e1034a1f95e10b8117ce0b3920a84bb302c12e8baf1bce33b430b82610d22059c2f98b490466089c176830d2aba1d6c3b5425d9bce33b45a4860124c6316c30b826b18161a442f98233258208948518c6b0ef233bc3ae962d04ba0bcc64b52c19816379c67689590b8a066c1fa939d000e336c6739157027629344b98adaa0e350cc1d390709bcf4b0499a4de59bce113c21b8de4848719bc3358242a03f043c80f552d982a428c63155159a02327c1c38c6097d32fa45fc54f9845e08b401c434b8d160d2a9ecc5811c4d4b8e57994f885774b8c5464237a7b2342a107c06b012e13243d84047841e092402382bb046d541e107804704925922a82c4652b5d53a6554930ea5ab1acc17f9117124a0aca0a8c6a702a10be61bb86dd072e0be44364d2b9a56121469092d4a96b15bc4599594a94b49ac2168ff4a9430bcc4624f47908e1d92781c6db1d7135de1bc8571090a3c0c7a390131aed527630d844b253d51ce39b8d72a7ff180cb1453bb9fd64ffa4cfc99f102947fe3718ff0a0a3089482948f58c423fd447a94e0836f19dc0db4f4d9d66541423a4c25903a206c3f08feb18493b862ed92a69dbf03f48ff4cc3a5a2330c1704eb38982124441e436586ca49026f1c7a108e9372639387ad0a52133c6f142a3a936414212ac4a50d6d093e17682f3140d01ce039824f277609246f785271b91093e1518255049e3b7a6e5c1d103a64ef21f7c3ef1d6501ce7a685271dc201cc6e54b11a58a2c441778b3ea58b0bcc962546d85d654b28a6c0f5229951967fd842aa8b34fa4246541d85a23cba9efd48f2a8537fe21b8dfe9e9b37bc7a641bf885610a407181bea15f1a2c85753dda3aa4a9c36753cf8d661ac40de81cd2bd54efe26d863ea72f1a3c1ce83c525d93b362b88ecca23b19ac88e51239eca133c7b549f982ce20ba34fd24b22460ac220fc6090d3d0fce20f83f293e727cc17789f8a70334542968cd690ef0acc03182b4827300d405c813910ed4c76ab595471e5d4c66968956b06d54c2eacb8039045e1702485c60f12152b4e2728ad2896f3d5425b53078ade4efa83cc6270d0215ec83c5303a4e240ca421c6811085400636c9000a3331214aa648f58bea23d281cd03923314b9e9738a16a5ff0fd497845358bf214d2978c2250b894b9e531814921f603049b089eea5ab171424294a4a59b18845c7459d8aba1672956c625273a088a71ac4ef1c69496631085fb0c4e4962955c6f929714a3e3078434a4d7188492cd2d52971494e35386a91a9d) (q (ReplayFast.packedGroup 6 0x4e40f9894b212205042bb837f0d6e120c2df86970651120e09c81f3212205044a584070d1651f20f9c1f324e24b84a7c8deb007107ce20284828273252c78081f3027222b20f9c37f0aee02e40de81cd25c2252c93886b71e0207cc43f86e520663f8c92081330d1e19c24a5d2e10aee0dfc35b81f3017259c42db892d263e09ac0f2487f86fe15dc05c81bd25c221fc0998131282122b60f9803500461014a3f820901e2052c456487f83e653e493f41f38aee418c05c837f0d6e4b844a5887f079e07cc0f1931b04d603dc23f931f277e18524a5c577079e07cc0f1894b263616f41358d211c023e4a43fd36725c215dc91483cf03e6078c98d8c971bd2409ca4143a99e021dfa018cc4910fe00c464788b910fe0ea40188c8f13aa2c0c30f877f1a4d2c0e6b586a70752474458189b71a852cb6abb936c90ff0ea45818be51a8631248e8887f151318844dbc9d3128f4bfc91e487f8cc60c6c3ba879719ce26e46654783830a4e4a1d4c3a91a85186670e8ff90c310ea61d48d650a56355a1d4cc490062323c1d486210f050ea60188c8f10fe0e0c1bc83a91ad60c3c1b68171128e35843548677105a4224a1089b70a990ea60188c8f06f2275436d8d57061e1a3c1d48d43151214b490e8cfe928f0e0c01888b1191d21fe4a38d6110fe00c464786a71e0635aa4a3c6a910ff19dc0188c8f19ce332c94b87839e022f9235fc6770d56187c8a7443187061b4c2bd909486a70dfc056963e806300c421883530706312433b86ab20a61abc11287892b1e251a326c64d026e44043b9877521e61e5c43f91ca8c9b15dc05c837f238a06f2018c431006235ac1a983ad070631246738ccb19da09843268b7c88630d4c1c18ceb160631245968783135a35821a9c6bf06a610c46744353806235ac35f93470db6359434786d70af6339c6658353189219dc3558dc520a61abc112879f1df63e946934dc5806235ac35f93470db61a3c36b861f1a4e185423f939d207d1afe0188d6b06a618dc31c86bf19d20dfc6e2861f19da349c3098e252a66348420393549b8b0d4c0188d6b0c7218dc3128ce71996312433b86ab13aa414c35792df044a1e7c4058efb03ca349c6b2885d093d33a6624830b0d562c0c3c1924902e635846748b2d86a600c46b5834d13aa187c69389cd89024c0a3c1cc490f0642048e891008d7f00c46b5863919ce332c62486770d56098435f8b2d1606453c30f89cd1a4e05cc0bd8d60965b31246769051128f0d4c1bf8c490cee339c66586ab27da0ab235fc261006235ac31c862506a631244ea834f0d7e0dfc6769053128e08946b282b30db602b45964ced86a6339c30f8d27198b445498d494786a60dfc624867720a64b7c112880b0e9a0ab469382e3294d1afe6248b032106350a1a9cbe518921884676403180623122142c57f02e60d4a018cce719961aac14282e3128e428c662877d04c21afc6938031263637124a3c28519ce332c01889471b8b0bbc5f2494799ce332c1c3894723960a14879822505c619dc355894b23be349a4a3c225050a0b8c130827f17ca251c018428599ce332c1c383b50f3e19dc6738ccb070e1ae435583b5118a1e5c3c091cb04c21abc1428be5125a00c235fcc490cee54d2018cce719960e1c3558c490cee2eac42391d122021dd43cb911b0d5e00c432086be93a719d47c749b78b06355a1afc37b12b609c4931821d2186384c336836f136e13844e9901506bd1b561bd827124c6087486186d509c2518480a936c9b1715fc97e956f0df5339e6738a8899db33b48294ceb99d63122686c2612a121542677c227061933b61138b7c99d72c0c355830b19d359cc6a14ce783fa52c264bd2e1227d0f0e85885c482db043c0b642f785ee1b7c2dd8575273642743458ffb0e761a74304863e85ef1b7c2dd856d0ae615d435a8f5d0d0e4ef46e5902b23663df47708383078643dc9cd93d1064205247fd88cd0ce2526c1f893df056a16f47078c9701da48ec1db914f0f2e187c39f8ad919a60bdc8528c56992f324c5fc8c95192e2b22668ccdd181a04ec56e4cc796ae30841138bc2992f04ec7114c5b8ac2577a54ad02509f238c231ac52b1449156660182ef17190f6604a91e88723151c2cd41a9a33a2e3a0c5c1f301ed06266b3856481d703ac84e81890e5e0ca20c4c89d04ee0c3cac583910686079c0c481ef0c6a07e424480f683130e441ba889d04f20c3c0c49319068654c4ac590dd01d6359c2b281ef0c6906269f3830f0d22062c30a8189072a0e440d4935906821774aa641a9a7ce0c3c0c586152b1605f40f9913e83174f9c18786910ce204cc9f4851d03130c3c9f381890ac627120c4c18b061e562c9f381890c2a07e489f418b81d60dd484e86b70dc60ca2075c39501d653f454a93e70ab6062c2ac86b107220dd418789c50c2a27b4a30915107b20d0c66340eba7ce06a49f38395072207340c7801f0c6a0c3cac58fe9006a2d2c91c8343213a17042e28611080e15e407581ff25cd302ea44819a975f19cca0391089693499492b4adb86fa1b747fe4a4d8d12512a4acc6212971255e33f802691f70de41d3943312a609e447d4953881a171247dd489131121b63579405109120e629780268eff49c41bb8be104e2498c10e8e13134e25548d8926d1b8a3fa45a5475b8d12107a2f0cf0104e2) (ReplayFast.packedGroup 6 0x5a43f68ded0e0258f2258c2c31ed63da40858ee70a4a16a491890570e0658f46f6847582d229ca085c06f02c2073c0428203021637b2161d0ed1eee3b9c7b48ded2c7a1bf439387a105864334786445380de123c24b85eb1cd5042e0cb81b31f2e39aa017d1a5005e3d8c037902b021610947b493730853166c2a38ded2c7a1bf43d084751ece137c8c2410b82163daa213d3731bd9042e0178f6320b63ddc6f68ee708921494013402f80de017c0178f65084e3dac291810a884f46944a4802f1eca10947b48437004e149c0b08ee6884b40ac26c9184860346a478642d18962128c735871d1ecd042e013843f0f2500be0178f412166424434491a4805f017c1f3840f0aee4b6c02f83e7081e04e4017923907ce42442e085df085100be02f83e7081e1094786806f0072022409c84270b820f047b7820d021617047a1806f060203c407a82cd05a200bc9018f591ec229341a78b2121a2556c1138b3682173d0c2478f5b137e1d2c73584b10215109e1f3806f0b7a3db4b3c8ded08a6109c6928b47968e466c5a64427860203d41698426884b049494c805f07ce103c2bb81ab084935ae29291d31ed5350eb1e87070f9e3acc6a14d6580de110c2278f631bda017c0444d6188be37b4b1e87070f9e355c7598f672bd216e42ed848f1ede131c41e4d578b5241bc7b54d43a09e3d9a690d63d09220f7c9c786fe9347148c013480780de201a4c6c59b295e3daa403c4d50a0d1fc6b2685408f2702246f6471d887e0b92364d33d1e190d9e21f852705cb592c85a427b8a4e009a133c2d91eb1086e44986f4820f0b4c270917a81f3131c2628f6f131a3daa06fc4970f2502a6046806f80de03e47b180db01c6038448c8f5b01be2334735810f1bda02a4336866f1a86045c7b490b50dfa1d7c083848f09263d9c1f48c5b1e1a086c41881991d6a049c02f80391c7a08847a189a31eb1086e05480e101b609f414382811e863d6410d806112aa09ea07cc0db01c6038448c8f5b01be2334735810f1bda02a4336866f1a86045c7b480f9092e099c7868f9725ae06641438eb51e86049c71e83db2715099e06f80e101c6233473581171ed2125c06d89191eb6043c6f68d4325ae02a4336866f01c209f414082668587181c2a3856108ea3d9a133c3691eb102a605482c31ec6099c06d80e300de038448c8f5b021e37b46a181171ed242d496b86fd05021e847ac86471ede184c2348f668587099c06d80e300de038448c8f5b021e37b4083cd4325ae0a1c7a185bd020d0ae62608f6684cf036c071806f01c224647ad81171ed201f4247806f022e3da42498f67092e3d8c1f48c5b1e1a58149a884a901b6038c07089191eb6043c6f68d430c263d6433882b905021b2417282670ec61d7c38082c30e3a16f44df42e5869a0d3c7b083bf29090b563258f5a80df045c7b48f6b0b5201ba083c1171ed2192c7b6406f822e3da47b584c51a8601bc7b281091cd6043c08a8ded1eb600f40838f6709260d9c16a82e52119041e0878ded022a3d6c08381171ed213146a180f90fe213c43e5870b1a42201a3f8c1151eb6043c6f681171ed213146a184970c263d8c7ac8d570fe21d8a6abc281057201ac13289a3041a3d0c6e08d571dbe07140e48f0d02563b9a6abc7010b7a1c722e1cf771dcd041e7b785c3020d343e2a393488fe31c0485a45c3822e042e3238f6880fb191c7b740779d661f2c3dd846880df3dac03b806f1ece01f4083c1151eb501be08b8f69098a350c2e187cd0f961c043dd870b00de3d6c08581111a1e39aa037cd43022e3da415e82bf05723d847b78f59020e39ac0378f6307821c749288dec80df11d47e185470a92065c0378f0c8e3b42e484d41079a86041c6f6871d21823db238ecf6f022e3da41e084691ec5170e6a181171ed203e42788493092239ac7b1810b1eb60afc6ab407780ee02a60848e6a80fb045c7b486470c963dbc8698f6c80ef045c7b48f6b098a350c07c809100ee3b9c03381c90e261c743e487f109e2123c2498f670b72151c292858a80ef024408b8f691ed613146a180f901c6038406d810f0b8637b47ad8065007a01f48a080771e1a3d84054908d092e3d8c3238d578c963dbc1e08f6c815304ac6f6803d1eb6350c08b8f6901f242e485a86ff0e1602a43238d5680fb00f46a181171ed203e437e87c900fa13c432390b91aaf125c7b783c11ec50d9e6f6803d00ca3d6c04881171ed213146a180f901c2124c16a84f1211a09f414087c9137e3d648a08077253e3c341b38f609a87045c7b480e3085e110c21b8f63236e3d92693d2d71a430a043098f589a1f42d46f640a98152029c140819725663d6267fc6d926811d3e242939d1ace27b42b484db0e9e1ada676d0b124721472675cbe50b8133a63cb958499cf089cac44ccb8d1e4ef41a08b03226d1a5e3048696991f0de4187818511620dc41c1826128d93126312895897cb1214a4e4b7d837a09849d54b038d16343a4eac37f056a0ab4059900492970ed4a658650816b02d420684ba90bf4f540ba817b04f2103442f48bd82ea057c2029303070122b674b8b4a90ff05d40bd826f24ea103474b46978d164cfc9b3840d242219c477293771ee918fe344869c8b4b22f452541359ff61cec777917b0269120e297853b004d07ce486801b0b490506a9f863e8273)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c37e872724620202043c4d708b63fb2042c1611bda015c02f8f6500123d8c09084c71f963dba033c129024e00d402f8f6500123d8c2178443088e051a02bc0091ec601bc02b842f0892109a02ec2d51ed9015e0048f63009200bc02b8f6b0b663da422990ed1bda03e49b78e6a80af015c786806f2462415c3818145009242d48338e6a80af019c0048f63009202147b58525039205240b48ded00ae3da4262812080af012490f8607029205a46f6834d0a8e017c7b2806f09ae3bbc0a682b7005e169c02b805d1cd63d0c04890b501f61bf43f7875f09a6275c1338f6e810b01240ec84af0c3a3d9c2a3814900123d8c01785a70b6605a47b48f4d1bd9017e024805f1cd602141688ee6810b021c037802f00123d8c21984110a4e009c27c90e708d5017e04380091ec610cc01780851ed213e47bb805e810f01bc02485eb1cd602147b48411005e3ddc77380870b66448a043c04900123d8c219802f0b4e149c8ed87b320ae1f7499e85431e1a066c0928e08810b00247b18433009200bc2d3806f0986114c07f812109e237b43e6808521d2572c773405f84f63b9a004c0871ed200247b2900f1bda10fc0438f69201e37b4024901b1cd600247b2805f216a1bf4393814d0246049477392b91e19021e0048f65009201bc21b80870f9a1c040a58f67019a39ac85a8145a1ce37b2066c4ab0bd5021e0048f65028a10dc26184e9005e169c0b08ded020603342788e6b091e42d4adc870308de1f742de819b010e150a0b0c06f21cd051621b84c300920fa40a28f6702961f340b081691bd9058601785a70206033420a84f0829710dc874938d010f149c2e1400980be01bc1f380091bda116404381631dce35ac0a58f691aca009a0a5c0091bda0f9c8034009801257ec7b44009801239ac1f3802f01f2124c7b3809f09ba052c7b7864323863db20a5c06f07823db43258f5b05a603dc0f5911681f3113c85a87070f9e03ec01785a709e2131c2608f6f1ece027c69380f91eb50026024806f0bd6406c255848f1ed23d9c260814b1bda040c22780cd0f9a1f2c38087bb001201ea0a5c05f00de116404440cd8092406c7b4806f0bd600bc2d38103089e03320a3cf691eda135c7f64121809200bc2d384532c7a451441e404980920582066c48f09560ae427840a59eb202947ad4049a1da01247b18197005e068c78685c3038203342d98f6b24621ca439a96090a8e15248048f66819b454c7b48ded01f61c2437e928d216a3d9c217904f0875012602480fb21da37b2024c5c3019a14947b581a31e1a00bc0248197024246f40534121892e16cc7b440cd805e01240cb86c90f661c3c06680a71eca123c24a8f670b72151c0d18f0d03820482066d5cb20aa3da4040c5b31ed500be037802f085e02040a58f63028e06ac0cb84b1091e129c73580490b6237b4233845d010a3db47b28ee707ba149c06680a70e1a1c24874872b1b92262c99e8f6b1ede3c340d68dbd0d8a0952066c02f010210bc0d581970962123c0a384a71cd6052c7b180490b6237b422e8f6500de02147738527019a4d743d986c98346415c36445b1a16a03ec8fb44b18102201c0a344759a4a53fa180d37b293106ae0a3808100de06ac25385ea835706ac6f6802f0102119c0a585be835700bc7358081028e13540d5802f085e02040a384d500de141c24792d704fa45720d5c42f1cd642d437f870b00de3d0c283848f25ae16c413e82831eb6451c4924147828e06ac73542d18246419a0a3c06f028e02140a5802f1bda3d8c7b383df085e03ec24a938a835706cc02b9031028f3d9c040802f085e01bc773814708b6119c7b28ded0a4e06ac172938d1cd61ecc2f59057091e4cf446d8f0d0a8e073401d41479ece052c7b1802f085e051c02b805100ba39ac6f68de12c35051e9708ee70296020401781470a4a149c7b58f6509b2117416888c91ee246141cf903885a337b40d58f66828f3b9c7b38081005e10bc168845d1eca4e343d99057267a3c340d1802f085e020422e8f65271a1ecc82b933d1e1a05a40a342d19dce3d9c0a58f63005e10bc6f6804303560b0c37e8727267a0c02161cded00fe42d46928de121d639aa0d5c14b1ec6065c80c8161836639aa0a5c081005e10bc23184551bda3d940a58ee70a4e05847b382e5271a39ac3d9901b20ae06ac36441619bda3d94773852705a2201a085c4e701ed02060858f631ed200bc0a58ee70102130c2608f651ece115c04f8f6d01f20b520a5c05f0246052a040c0811ed6074c0858f63005e01bc0b085271eca0f9c22b84e323ae461434692e123ba17b20b0c10b1ec6017c1618f6502c2070478681a3235110562498e6a858702047b581d302163d8c02f8f69005e01bc1f3845909c637b4970810301ee0adc9618f0d024a068c90f91832a0600e20b0cf69005e10bc00081530dfa43b49f88dec82a71eb43938415002a054a004c00908ed02060408ee70246042c7b1805f029705840a540819ed213142d4810b1ec600bc23a8ded0586020223ac5251ed216a423a40818a4a10bc25880811eca1d2e22b8f6c858714940e487270fd248c42c58f0d0a8e181a040c1030b521bf43ed82c3010112c608181c90002372474042c38c02150a085cf6905863dac26285a900de042c77385250962072478681a30c0e07342a382030b16) (ReplayFast.packedGroup 6 0xb240914045808a0fb480380450196137405080091d6a3da4005819703323c340838ee7209e03547b593370ac20cc481f40d581fe131429280fc819701bcb5140459eca01147b180f91ed210dc06540459eca01140548ee700123ad42198121019601268148f6a808b3d940048eb5085e032c27480f908ce3d8c7b6851f008a3b9c0248f6b0a4641543d987dd02ce1502024c1651cb640f402440459eca0f740048eb51b1a363c2938121008a4d7406a956d0e521e941fe40458a3e01143d787b30f4a1f741fc853f09324252090d5cf20b24152065cf6500123ad47b4800b01fe065c0cc8f0d020e3b9c00884391ed616a406540118a4e130c0048eb500de169c0658f6b0ac20ccc2da85af23560adc00881c70d6e0d6c7b040cb8a4e047426181c91b9239b406587c90fb613c42a185f708f1041e0e68721208e40d4095935324ed02a60b280a881bf37b407d8056814f44ec827408787da475c04f84e300de477402185a280af3d9c04f80091d6a37b401f806500de015c7b4844f0b52131403d86fd0e061eb439387b90fba573c77380a7010e3d8c28f90550a7e3d946a195e908e217242ed81cf1ede03dc15b862f0b0e010c4c28712814f1fa43d684c50b523d9c26e84e11eca3dbc291864326661744313889f0a8618a434a858907c645049e0408780ae3da42d48ded089e13140048eb5007e01ec38387cf09e2123c37e87272b9e3b9c38187dd013e019403793490a8e073c07b82b722823c340958079291a413c6e08f650336148c2a140799bda3da422780091d6a00fc03d86fd0e4e573c77381cf0fd21eb42d484c500f23d9423785230bea227c20d858b0b120f940e5884280f3019c3a540579bda01bc26a80570a0e13540048eb5007e01bc24784a7094a128c7358f63089201ec2d886fd032e06643c587271e1a573c77791831dce0adc1d983cf077e489c7ad8f61069a349c0e5838b0d763dba02bc0091d6a37b401f8057091e128c7b184490a3e01ec03ac6ff0f4a100202bc5a700123ad46f6803f00ea01e437e87030f5a1c9c3f487dd2b9e3b9c0438f630892147c82a85451eca0fb48e38056810f169c6f690090a8e15ec04f80091d6a00fc0378263034e3db422a8f652246148c268858b1ede072c8c68f6080eb37b403780a704c6069c6928de108aa0c1c7b28e6b00ea021c78640a78b4e002475a803f1ec6112428f807b0dfa1c0c3d687dd20aa15147b283ed238e18047b64015ac9601ea005c015024201840938ded00163d6c0538d251b9e09f409440a7802a16f4090400b824e005406f827d001610bc21d83e722a24172005c12701be09f46f68015024201840048eb5014e047c786809b023a3b9c005811b1ed203fc022806f0b6242d424784930e023d9c1f4896d18b608647b58f59098a041c9048f6f1ec2072c1ec4127802a04840308009024e3ad2090c0091d6a00540908055024f029c08e90ff1dcd048609080df9bda3da42278830814f3da400a80df024a029c6f6883104fa048403081271eb604a614091311eb1049e03795aa824309f4050806f02424a9414140a7802a01bcb518f6901be00541f480a7091e015420784651eda190c3258f6f1eb635c416985c120da079c6fb40a79ed23d94261801501be049407f80091d6a011403780a70e1a1c4487487230f9e04fc27885a90a563dac20d8333004e11947b6864b1f6e0b4c7ad4125886e0b247b240df802a3da407f80091d6a01140378f670926029c3868723027e037c6f68125085e59e2092c01500123ad40228f691ece124c06f8ded01fe029c38887cf098201bc278852b1dd65a8c7b240df889e16c200acf691ec6110c7b48f6300123ad47e1870d0e4603fc28f91af002a037a091c09f00123ad402290b50b62123c2dc8c5b0a8e029478641219bda3d0c7ad89bf2a1d03f604880091d6a01bc08e81c902b20adc77740a580123ad40cc811f0dfa1bfc399870b02f2002475a819900de07140e18f6b1ec2137c4a188e5014903e61f4805508c63732066c5472011032e08e8529036a05da03ac4d50b4e027c03781cd1dde0adc06581cb1ec20b5c03a86168197024426a809f00de032c07e8f5b01ae249430b40cb8a46133c03587b10fde43a42a3905520123d8a043c0091d6a169c0cc808580123ad408f84cf0a461fac2a390091ec6020682a94b7235d010e03780432d46010c02fc3e700be41742718f6b287a3dbc25f80f3209e3d9c8598f691bda040c0048eb5007e169c037844f00f6009c32187070a4a3db43e78ee70bbe13c4014848f092607c491a8e6a80bf3da46f6810300123ad401f842f08ae01ec7b686fd0e4e017c033d2e100de192c3218f5b01963dba02fc0091d6a074c7b595cf039e3b9a02bc1671ed9010e7b18f690b4e010c6f6963d1a861c1c23887cf1d663d9c30595e88087015c0218ee71ec63da422180091d6a147c8278cdb1ece14942488f6b199e16bc25a405780ae07f47b18f6900123ad428f8d8d1b1e117c7b6906b02ce2d8c65886491c6d015e7b18f690886002475a851f1496117c7b6906b0093059c5364043839e45bc017cf631ed2169c0378ded2c7a350c38384710f9e3acc7b3809f09ba57a48bd85db1ede191c82f8f5a8013170c02f8f6500123d8c024802f00ae00d40938129024a3c3403381611bda010c0428f69010e)) (q (ReplayFast.packedGroup 6 0x42d482086fd0a8e1e8423d404f9eca148c7b580191bda10fc0048eb5007e065c037804f1cd6002c2d884d922b5013e0048001039e01bc104815b1eca148c7b580191bda10fc75a803f00223d9c1f0806b012e02640d28f9b1e1a15ac08f90411ed211ac081807b0dfa1b9c106894e808b065c2d985b5001606e47354019ad6a00067b28ee70a4e00040088f671eca0f8426480191ea61ca200ccee70012055475a401780223d9cb1e86fd0f4211a2000c0091d6a3b9c08e80111ece3d94264806f091e00047b480191ec61254735804f262a005c7b584d90089013e0048eb5023a00447b384c9009e375441d81971e1a07042198527235e054c38f40199dce00047b4848f1eca01bc00c8e6b00ca37b423180751ed6072403640758b66140a036c0651bda149c23180091d6a00447b384c900d601bcab687310e561edc9c6843d1eda488c7ad85051fb2136c7b7406580220d9c7b340199dce00047b480111ece3d9426480091d6a406c0d28f0d038200647ad900f1bda00fc080843f0a4e01ec0a986fc80330f5c80d4001891e002475a811d00223d9c7b283e100d6025c0378493092239ac7b1805b1c824b2c41d81971e1a070403281051eb60a741538f591e86149c0008211003101960e080091d6a04747b280111ece0194394872b0e6a083c0bc82b70a923dac0e988cd09ce3dbc15f82c51eb60a747ac40658382002475a8f650a4e55b202ec4d722bd015e08f8f0c80873d54735402fa5c201bc32586431eb6499c7b7401782ee14a439887b723b500460088e6b00ae013c02e80171ec612ac22c9280802f010c0cb8057002e3c340178f6b00123ad408f80111cd646bc032871e808701740088e6b00ae013c0178f6b00123ad403780bd094e12ac7b48f63088616a428f806d0a7e149402190351dcd01b60048eb50fb6019639395cf00d901760088e6b00ae013c0178f6b00123ad40378f650a46017405e848f094e12ac7b48f630832590c94d405d805e3dac7b285232246015c0048eb5002e3c3408f80111cd6065c0408f63095603e47b481250b52009c3f584650a8e3db48f08fb70bde29d40f88d5080af00bc7b580171e1a0044735847300de37b402b80a502023da47ad84d5094e029c1838f65087e01640cb96450109016629180091d6a406c0cd8f630a3e1fc482a402f80123ad40088e6b00de016424784a7095612b47b48f6300ca02e402e8ded2c7a1bfc3d2929b1eca0ccc0e9889302de413c23893e5010e00bc6b085df2046154c214405d80b2004473584ab1ec6129c7b4848f00123ad402e8f6525361e8c3d695cb00db462c773405d80b200447358065016e12ac25383ed00ba3da42e3845f1042374403e8f5a80bb01640088e6b00ca02e42538f6900de43ac871805c80cb002475a80111cd601642558f630a3e01342538f690886123c00b8f0d023e01bc03280bb032e46bc39287ab080101960048eb50a3e0134221804f1bda01d4b1e405989be002475a80171e1a047c0088e6b00de01b47b18059018202fcad18197004637b48d783c9091a1c7c0648547239d01660048eb500da3d8c02680171e1a047c04980111cd601bc13e80c7009e01646f68f4300ca0ccc15b826b1eb2084413287630e021bb4b1e83dd1ed2029c7b240c780da3d8c0048eb5002e3c3408f80111cd601bc05e8197235e1c7c0cb8f0d013e01bc199826b1eb247940638f6080db137c0088e6b013e01bc96584a9246a0dfc35b833303a616d499095170b4501162d98506802f0044735809f00de01b47b584df0ac2076407b8017032e12bc0c8801f026202ec4ad88c32641005e0228f69002239ac0368f6b09be15849a58f630886002475a851f009a0764037809f01ee0354773811d235e1c7c392875f0f5a1eacae58f650b72123c1fc801701be06948d540df856e0d3413b82691eb103560088e6b00da3dac0d28720818f230c30b406d802239ac0d2806d002239ac23980451ed2029402785a90af6002475a8dd5095612b47b1851f15da49dc2dd86df020e2b2c5778a991dce0bcc30081211eb63db44108f6480db00447358473008a3da4052804f0b52131404f80091d6a01bc0cb8dd5091e12ac7b1804d0a3e110c06384f10f9a43a439587a720aa573c1fc8f651dce0f6c26e922700da258490040c7808a3da40088e6b032e11cc0528dd509563d8c22180091d6a013424786f50b5213140b880c7018a04147ad8107053a43ac7738f591e861494108858d0a2a0672052cded0206015a022c0111cd611cc03784a7008a3dac052855b01aa065c6ea8e471bda015c0808f5b079e0aa42db918281ab0734052855b001201bc0088e6b008a3dac25384d508e63ad406a8dd5017a391c80d93e31bda015c00f8f63033604040c6851f15de3d6c1bb93992575035600880cd834a39aa052c0111cd606948f84045894e027c2b081d918b647c401a8023035e42b405f92632026545c87c4011813e002475a80451bda03ec06a8f65087e42d40088f0d03320f24052800b019a3d8a008c04508e6037c7b58561208211cc02280df1ed615846f680d51eca10fc26f80fb1ed2002c0cb8721207e004477340d588e6011406f8f6b03a601bc19984df1bda027c00483ed01aa3c342b0821f0016065c7f4818f03221c8400f813104ee05bc1c9813481ab0fb40048eb50332) (q (ReplayFast.packedGroup 6 0x107c3078d3d19be34b4a07841310523e22027cb5f009232b401782f30cee1a2c00e8bcb009e350436c9077083e17d430781bb19be31cc3559476809f187c5af8049195a0bcc00e8bcb0d4e11441c18387215631ca024d09d005f30a469f8167005e32b40248c730d56013c31280571a8218c469e867d1092187c6838695103a1dd402cd0a3044a46d202bc38713f1013e69f802f195a0124639804f1a8230a4347805703361e3482840578c2a11cc30b8261003a2f2c4c38139273a36c49388aed1a6a25840b9867124921434b35404f82ce01246398387221901364fc9107104e1e7c5b74049803a2f2c45c90ab1a8200fe1c18f0513f100be00e8bcb005e0e54639402f8d5634fc0b3802f1a7a19f434a8849103a187c3ba8d07236a47ac614402f803a2f2c1bd8d3f02ce261c017861f1a0e58b409c927126ce3504614910718d64e0c40d8225026e3fac2e28c0b14d221fca8680390686056c6b6402f8d56059c424867f1a5900760178cad01d60074639402f96be0bbc01783b304fa0bfc01f8d91008b0d1c534403f805e0bbc01f8c290087188433b82272949010613e860f1b2a170493592390c4a08e430b403f8c06337c9478a68805f188469f8167003a31cc187920b1a821a3c1d382ef0ce200bc35486591a6a4ab46d7402f9a7e059c614867310921abc32f877d288e2d7a00ec6211852414c1138b5e8033115c85940178ae6066a00ac663288d004636e8ed080173de47ee85d31fa900267bd85cf1fad000600080191ed5000600b8f630002005422a8f6900223d9c00484931cd6016c247883b1e1a002c6f681030a9201e200cc0171ec6000400a84551ed2115c7b681d300cd00260058ded002a10bc0048eb5007e000400b8f6308aa3da4081807b0e0e1f3c0088f670982115c7b684f10b523dac0e9802e802f005421780091d6a002c6f6803f000200447b3851f1a423da422d80170dfe42d403f82c31cd60f5c692401780123ad428f800b1bda00447b383df0002005401f842f1a423da422d8f6d00823d0c03787a5217a0fe424784951cd64f8c0cb81a500ae46ba00ac017002a3d8c00584491bd9005e00c8f690002005c82e802300123ad40058ded003a557c85a81011cd63d6c1eb91e3280100760088f67003a00547b183df00123ad40058ded007e4c4200ec0191ed20004037805c803300447b380151ec60f7c0058ded02061114248938a802f00547b1800b1bda00040088f6709ae138c7b48f6b088a58f403b80270dfa15f46f14015801637b400083e72bf64174a1e8f6901ea12fc2718f6f1ed6017c22785a9008a294432381ef222a3d6a005c0010196002c7b4800100223d9c0048eb51ec601341ef84430922147c1fc8ff70f52151c3ee801508be3db40b385450b4e355a00ac0091d6a3d8c0088f6700163da4248851f088612dc667400ba01e000422e84d700163b9c0e7816523b1002e7b1800108ba010c0088f6707be12540048eb50a3e01341ff80091d6a1e8c39395cf009100060048eb50002005c005801502ca402c7b1851f14c900567b28ded087e002475a800b002a005c0088f671eca0b949c68e6b0f6e1c1caaf810107ae3d6a005c00b000210bc054843a801700540cb800b1cd63da4000801d0206006200ec0111ece005c7b2938d0f6e1c1c00a8197001639ac00080091d6a557c00cd18b1bd9005600b80011eca00447b380091d6a00647b4801d206a37b421d803f0206005200ec0191ed2005c00081cf1eca00447b3806f0b4e00740b2804f1cd603fc2499017085e02a2027cdd5043612cc71d401d80323da40088f671eca13246f6843b0089006600c8001003a00642d98f6b002e00047b280111ece01bc0b28ded0e3a10fc735802709f24f8c02c4019802e00040088f671eca0f840048eb500de40d46f6803f0e3a10fc735938d0e5a406c3d987a51ec61f7494d851f091e15049f1819a802f00040e78f65002201bc00c85231ed6013c1038203002e3da426c9041242a40ac4be89a102b63b3c86e95312191005e7b280010032013c81a8ded087e00447b380091d6a00fc081807b0dfa1bfc38587a10992005c7b1806f039e080c1f0815b00ca39ac720848f08ed019600081cf1eca00447b380091d6a42fc2498f0d2c0242da027cf650a463dac00c800100223d9c26485a70b663da421b80451bda059400ed11d003901160088f6700123ad401f810300ee01ec7b187070f9e13c424784931c8239aa00ec009039e004475a806f040255d49f3909d1e1a597487d89e72a3605cc9ed4019803237b40cb8001039e3d9421f85231ed6011400f913703e207bc00e9531009e01d200ec01d0002073c032806d1cd63da402d80171ec501167b285231ed600646f6804500fa07c48578f0680fb3d9421f8001039e01d4000812f00123ad401f8197039e00447b38f6507c201ac04b953100ca39ac04c81a500da3c347b4811f0206005c03d8f630dfa0fac373820d007101d60cb91a5205610942cd800b019a3b32022cf650a463dac00081cf008a01d40f79575223a4e5c766898c80eb00040e7806f00323d942918f6b008a08246f6843f00123ad401f819700223d9c1f0806b012e056c027953100ca39ac04c81a51e1a047c0368f6908d6040c1f5807b10b600e2036d215075a2322032c0111ece3d941f084c90016) (ReplayFast.packedGroup 6 0x98e840881f0632197c9794255844e414a0d1d09d00ce28dc1318a0904aa068c774822314a617ec0538a2d2ab2559c3bc83830df2312479740a78d660de49e883a72826037c7a480a6834709541318a090c42019c07681a3145a0de411189e3044e48f45254255946e098c50482ef0c421a2c03380ed04d2295c0d18a2d061e088ca09826700ce19dc43480ed0c1257b499f9139017e55348589239002644c49f9941907e2269c5278625008a0e0c12a8a508347068c52b4269946e098c50482ef00ce03b4774822304cf294c2fd804284c728dc033867701da098c36c88b91dd228b41118a5306160bcc2fd826704d2292430f94d5211e2944af785a484d31adc09c856f04d2278a133c8b9145a1b64345806710d20dfc4f182670c3e292445e826994964584527426786fe278c03388b9145a0c2c07696731495098e131822284cb19dc22890530d5e0b8c11287892b1e0ab2131c067146e295c4348263044a528451683a900f9098eaf685e114a6432c51642558afe5252127c2e7076d0936171911a846715d47ff422393fe088c501852f13f9086e3078755253a086a111c21f0dbe27fc4fe852d0fc606ea10fca0113fa14ac4ff413f8dba04fa094d2e1025102d62bb80b48437514454a4215a9d2464a108c5730971083e3479070841b35dc114420b83ae0d92003c633000d080e3358222840311949f741cf8c3e0cf20e4c9391be5071e31184a0838b18846c041c3827614440b9912b13265a320e0c287051250b20ddcb4703524e6c4fd41b58c2e09847f041ad8c3e06aa03ec30f00fa1b320d5c67310d906a68328b4e8347282451b8ce713f5066664f82ef1769063e3109052831b188430f8bb50272335a0bcccfb1a02318412e8c9e82ef0de41b54169827648f44e9822507ea171a0b2c6770ea2089c998416382ce441a0b0c60f069101060208152828f0d7c36a4041a13a01020a2c3450ea504fe1bd8397077101060a38c1d0c3e010408f813f188a19cc96f881d028904fe0b0813f1dd2310a0b0c04117e6047c3558147183a187c601801d0cea425c592415182e659ac93e4041828e04fc6218c1d0c3e01041c7837724c608741389295188e18940b08151188a1a24187941327e60fc20a3cb25028e04fc621860326ce303a0a3c147027e310c0208139156e289c793838f1dd211cc61d811f188a05cc00e90870289051e623813f1886241c0b08147188a058c34b8c3a82c7311c0b08041120e058c1d4811e82c7059431281691806010459282f32892197c0b1957c82d305a46014165980601049318617273a047c1308c3b02ca05a63c0879722062c920b2c04106aa058e0b98139156d051e8868c02827f04fc6238c03028e0586020838321562fca0adc3090ce104fe09f8153a6f6311209fc213144901060b08153180604fc6218c470c4e1564340944917e61a9c0ad8c0f292631145c68b2505fe17ec020416182b6303ca4994c71889056e0a98c03027e310ca498c45171a17e4033815b188e1a0431390db218e0e0c5f9880d061e2c0c3ff8233059e30ca0add493042631120a9d493213a311209fc13f29263ba4622413f82b6300c62386a7292631143448b8d0c1216fc2e0913907ea089409f9367183a007431186751b0a054c3b68ab71fc2098430d9349252e2c946478bf2827f303c09f8b8d02b6300c1779493188a182462386a70d12241c59291390b8216fc17f9239299a42c46ca801329061894935415ba92631141a29493188a38bc41541598bee055634a881d10461da437c805f9fc210b486340118c621a34008805e82a7096ca85829a828b059c0a28694829b100c987414ba1ba51a20a3d3791649051633f8c32827f180c5924135890240ca096c6a90d5e1e24872957d24fa161410a8760825719dc3108832825301f42f0412782f646642de91331f89049612789f2824748a49854121a29a47ba046d357011a56bc25e411fa72a322c08e928f1465047600e8c5f0a5a31f2083c13b0039040631385f7288503f68a4954e80cf4bd451480671eba017206fd413074e0c3c19f812f1995019e97a8a290c1e019a032c2f32c690176033806501be183c02e80fd2bad019684e89f500ca287430f8a2b0d4e47f4514406581be287c02e810100c904163a794b4820315cca2884f90c1e1d5420393e522f241aa07ec34b20d503ee304863e81f31aa43fc40dfa5ea28a206ac57324b50336abb917c8197170405f899681932eac35740c7971e2f340d489d2818304ec4e940bfaae6170205ec24d1b5502ee7348e71049636ca05bd51306ba0e1c26540a98d025122053d2d12815029631186f0813342c48988eaa810f09cca0b4085a1f64e8a02fc6dd0c620e7c096868d00bd020634991b5033501fe945819a80fb0874116822f062e122c01c407b9a5605d203cc511184901de5c2920a80eb13f4853406f8b06144ca22956f0a9501b610585be80cf287c032ca210a5a286a02fd5412b5a3d3c78e92c9253e42ec220405d943e18d451040578aee0dfc05c8b7d0e99013e33e87f30bad01360b3804c808b15cc9cc401d985200bc022801c8093203c778401d803a2f2c4c3804f1a0e04e402b80490efe31ca024c0571a8200bc0248cad16be52841c3822526f257b469e4057803a2f2c0278d0702722d7c0248cad005e0bcc34586d920ee)))) (q (q (ReplayFast.packedGroup 6 0x7540c18f0106fe4fac16a912505610b5604880b3012a39fc0c193eb1cfa3c0401082091ced02f634581831e02008430993eb017a492c0a192411b8e19c20a1c18327d63c0401080b30126024472f8e630412395a05ec1831e02184c9f580b306fe024c04880bd0aee56640e68e5f1cc606f472b86bb026e050a05ec18327d63c0401080b3012216e42469459006a0b540ca957105c2062405e81890122082474e85291c990b860488e931d1a3914294899d135e15fc4cc42d583064fac78080210166024c0488e5f1cc6082472b83211ca9082635d8189139e15f44e04183804202cc0498091012a060c0ec81df1b7e39443098f2f0b35060e0108f01016653648268dbf2482157c33840218f0600820a1c92b06be244a010c13906fe008436c9370804302cc0498091012a0b540a180211ca2566472b83e11b7e024c04884ed0912500c72e4143812602544b789cf023e007430f86a724fa19d48dc402180424cac07180e10306050c68f848b011e53e41a9414386fe02cc0bf869f0ae2023c04b8091012a158c73d8e8f1d3e09bc74b8189041241a40a18ac68413025c04885251c91062649d89af070e247a010c37f016605fc34f808f05c600840c4866f0ac6185464b820905c22c0a0c4c08f016615c4171817f06fe0f5c0a181890c2e18541358489158d062664b81890912184c80a82b085c7060c0bf837f07b600e4171826f24ba55dc64b802c87b7060c0bf803728ea47d21ebc17f041102ce059829d8db206e2096cefd1225033e48b8efd11e102ce05c827d018a033c06880d30126025c04a80b307ae0a741ed894512de26cc08f861f24fa04b43c38657249d0f6e0498097012202541ec87c124860f6c49743d7939e0f5c4bb429d834a4e4a059c1a5017215c405983dd0172024c04a878305aa0f7c1f18f171e5a0a8414e82d72b3a27521f1c093012a13b44bb891b24fa1e24423876512d10f7e05c83df09da0f864bb838712350f7e1bf8093012e025479a8f17053a184c9b88f1f1e7a1914792869b1e750f7684986ef2af50b560498095125e245c30f912111e102ce0d280b3017225bc30f87830ae2273c16a86a7128a023c0498095023e49f43c4884719920d6424588ad012602541378d7f0d5d0b564a2808f0126025c6c1856b0ad2146c28c857b05aa439408f43db923625ac845927c87b3024c04a90f307b224fc4e0927d12410f6687990890126025c04a92610aa2493449543d78126025c04889c1135e490c92a9126875b57bc1d643cf9cde3aa42e98e98875b0cf41d643c986b2024c04880951ca236fc78e86131c9e398c2e985cd1cb2116c73043bf8d7623ac1778950875b0eb447888d127220de447683bf11f90eb61d693908783024404a81c4875b4e6c1bc83ac877f1aac33a83b9812202540e286211fe50eb6048809510c62164430839f9dfa0e6e3c2876d03890e2e11388b686eb0714a7d89b8867b427419e43498126024492b8066867b243c1c588a10126024419e8375124e3bf43c3874506910cf61c588a1067a024c04b80912aa626ec4c78399a47e1f7c92b4393a4ae243a1c5c24506790d9e91f898e86cb3bf4487435fa4de3bf21adc093012e48fc7f2897a867f2f84094433d867a427419f4349a4ae263a19fc9a90a56263a19ed09d13910cde2e99506860f0e641cd42e78ade418a15bc2b700810b966f28df10492092c6ff8dd285c744d415a42d580722554b1742d18c2e45fc30d42cf968a2dfc353914e84b343ec847425394265404330946884370184029846a8217074c08540bd9c96149c74c40bb817602f46d482531cc902f612c80bc811b15cc10d808c8593200c859844c858b1a9c92c42c3a742256215fc6a722e21fe498b42b98d1e0ddca1a83a728664f440ec83370da10ade880811e850b1b6c9b1425d8bb6474c9f5417985a6507206bc9d1222e035a0b0d0a3023d04162c086a7020a187c27690950d72169c0bc859b0a8e04142478fd109da05843158627230a137c2718d9f1b360f8423d87bd21d214c420b4179820a123c27681610c56189c2d385811b46140421785ab28061fd426b84d50fc236746d08eff07c24af4afc41618b022b5c9758844820b058408292af02c204149b384070a661ae42d38031295a20fc3f0852b2086530a082c53102c209741c38533069a160434186b90b4e041441f94ad0d7a189414281791bce3272142c625273a185c30a8261209e0a140b98eff0fce1e249248c13266a3042142ccf50dd633ca082c16104ba0e1c29987750fc23bfc082863b2b76188464a8cdd19c64c1c5d641058fc23bfc0b0825d0a660d3435c8be9069a304c60686e10ade4c1c082425d8d82211c3cf883f050a14cc29585312ad232546048cdd19c618ec98386211759058612e82b9032e058415b853119250ade37582b682c30ae429582bf0d82211c3cf81612ad2328a15fc3871216328a15cc5330a56342a0b0c16114b10ade15b853119aa52b441f8775180e56ec66742b78a622b62154c617005a5184596429b94620a2414d811e851309a484e828904d20a9e36f860f0d3a0d2c352410599d6182408242898512068a14dc52b145d0a26518852d145d0a1e09c887e850719cc27694d50cb2270a140c65f04f7059c34a427385e64cea134d3db1469099e45c83a88347292c0d1883914a9) (ReplayFast.packedGroup 6 0x89c465400d800a243c33b833d129a08a4a1c88b112ea276c1c186230d4e50544654005867a0eb400780050d160c3c01d800d27d259b2006c005001a05f40108097012201c47448347118e06cc7414071834a00360068005061e03140698093012e4a4c0388dbf1e460d1c192913323223c3c7848f451bb501c601d8005061e1a2c9f4800f2cd900ee01d8005001a0c3c345800f00420de404980970122007c0c0943500e20d1c7918e550c2606c47958f2510d6191c78d40718b360604049809728ce15dc7d99459295e3cda02dc68b068e18f201dc005001e016c01d83470d1601c43038dbe80e3424490d403b8126025c0488f231d1205f401d405b800a0c3c345800f27d2504c848851c801b00141bc830f06d6008400780b3068e505c0478091012a003485886170c360b442709313203a02bc0d98e72801b00141bc830f06d602cc192837103021a2c0478819001a00e49f4861a801b00141bc830f06d602cc1938347279600340688091012a016c7218e67118e57ac73980711b5902ce187837906e2024404a81a51ce9016e02d85c4801f00140c2802106f20c3c45880b306e20e94192834704f2535c40295eb10ae0244007869b26e1003e6ef800f017502ce1878093012e02449d28185074a0e8c7918e5509122332002c143000a02cc0108093012a03d405e8347023249f41c387810f2e0ed442b82eb10b104660498095032a23aa05ec093012e02547918f7f27663e841c380bc81eb001401080970122234c08c80f5034a3a2208cc093012e02546df8f15226623b445582271e11003e166912e800b02cc002857b0042050c00781188287008446a8917012602540a1400f8306024c04a800f023e49f43c08ce9117d003e0c18021001e3c74059800509be07743cb883f031256143b288ba831322ac9fa8383031221820eec091035f02543b481c4830700840078f1d0166001426f895111d624ac0c18383110206260ee967c8307024c04a83550f021e5c9fa88ce801f02cc01081af0042024c04a8183016600146de800f0126025478880f5868e0a6a007c57b0126025488c83870d021a0c78981df07620b6c7888f0b064e003c76e40058166008405e8095000a03d40c4886103af0d1c7c14189804202cc07a80950232024c0c486832232050a0eac227115d062649d80b3004203d408c838703a90466049809511aa234c47591190d06237207ac0b30042062408c80f511c2160446e40f5804202cc0c4811901ea047c2c0891e81eb02cc01080f5004202cc0c481190afe024c04a83550f0a1f140ea893f090a49e449741d5812602541aa87850eda02440e241198126024404a895111d604644954189816600840c481af0b0203d20d7c8eb1256024c04a819592263d2c467411987360d5205ec091012a2544475892b073e244a002c005034a008430980bd023202447548ea30c8e0bfc7434119817a184c00284d52126024475480211e3a082c08c8e870c8a3a9c0ca8501035e14220cac0910412116c1e78358817b008400280b3017a07540eb819504171bbc957922e84131a24951419589aa184c78e8dc7032a1a242f6860d29e64b220cad3b30c26082c9ce8195041257a4170420b9b8e4edc345836883af075405e8021000a0bfc01080b301ea4ecc2d480911d0a0efc74841d5834a00120d9c85905de218a05ec0bd000906be070939d275102f60488021016603d430981a51af635e405e84e9035e160446e8f9d127506be4a88f9d11d502f630980910b523a92002c0bd0c2600840498091000a397c79f90931e7221ac3238f20800b02f40108005035e0b3417e41b1894e4a120d7c1af2126024c0488e631cc2191472941af8042135484993550c1a0f22002c021012602440d78e5d1e7a06c44358f1f0c8a3cec08481b3000a3ab4798851f0f7e0bbc49a41b18166008407a41af804202cc07a84ed036206bc4a8892f0afe4e7449f41b191ae23ac9ce857f11bd06be048809506e902f605980210126024404a81d51e32424c78b85a9017903d60498091012a02f64a289cf023e23841cd927c816702cca3780bd01ea4ef49f591b30c260ebc46681d481eb02f405980210126025407a81d51e220d1c08492b70665060e46a8917028723c4310912081eb51bc34386131e5e077c2ce95fe817b02cc3438021017a184c9f58f2f0b3e57fa05ec0b3017a10e43438091012a4ef40eb8dc71cea0c8433840b380420a7405940bd8db206bc0d886b681671a1c6df80b3277a157c9be40b38db21a1c0488097012a39ec6df907d2bfe08842cf8e9f2afe3a241f783271d2a0bfc72485291d064b1445d4021816600847808183017a36fc07a93bd27d655c410581332d2503d607a80b3017a36fc0488097012a39ec78081431d1e55441e34143812e02f404880b302863a840108f010306082474f41438166024404b80bd1e0236fc8b98e8f0042065472481831d3e14940c440f580423c0405980bd0306219c048809701ea36fc0ca8e491d3e4eb4747814309ca0b4c74a4143812e024474f82091d4102f67808021017a03d4079946f09c20ec40a192411b8e504205ec1831e02008405980bd03aa0b54158868720024ef4105945885630dfc0ea82b1012202548b98e77198a025404881d5032a390c73e85b91cf20b4e294818885630b4c15842d58166)) (q (ReplayFast.packedGroup 6 0x89403840d383360012038c48f01a61f843c0800d011e024c04a8071045e08b403e8e9711da49f448983570d1e056a069c00502ce1dd418c86630359034624787810ed20014047819b044a003c46c88fd1dfa01f448e400f81220254b40400d800a003413d80050cfa0d6433d867f001e58b44d740cf9dfa23f205cc7810e7e024c0488efd017103163f087810126025c03880cf1dfa0312067c7e10f02247477e8070818b48fc49040718126025c03840bd84e2099c15440b9a4ae222a01fc8d111b23bf492b923f11a6221c10688de804319cc5dd87f8801b003c40e87690122025401088a7007e0034468403f800a023c1bd803f12264ee40a5403f903a206c7f587e10f8600140478093012e024401f80412486498447c8287120500fe1bd800502ce1b8c7f8847911f1008640e80eb0f023bf43b488ab007e234c3108227004100fe3c08efd0f861cfc0498091007e222c92b891c807f04e4122891b24f2047a010c091012a0a4a007c8f1004223543108091012a003c40e876903aa0a5a010c021000a22e4855803f12a10086007881d0f02033a007c00502ce1a5433f893a801b18841768294800b0cf40028863067a0014006939b128a24d4295893a800b008400788a5000a49143a2879d271101c6481923f11f9003e0028091012a003a01dd099223500160108005067a024404a8887111a223c33a88890076220c11382510cc60ee201dc005067a2234010888705d6220a010c021000a024c04b80910076240c44488fd0a22067201dc0b900e2003401d80210166031409d80bd06be2482062c97f003a0d6c3ef9244817b024c04b8091073102e601d8071001a00840028093012e225c447923f0fce1e2477e888b01671b6415c40718126025c059873d211243cc038803b0042240c77e88b9124102ce00280b310a20d2443740b3a7360032038d23f0aa2144c4bd403b804200140498097012200ec4e08071114500ee01d80b90166008400e89b30126025c048923f0fce1d1c92b8040817302cc010833d0126025c04880b9127e02f491f87e70e8e495c47840bd867a24d205cc00d0166008477980d1017225ec00680d10172024c04b80950cea48fc28887e7211205443a380bd23be0312068c00d0dbe0084049809112fe03442b9896b0c3e43f448140d18042496c490890302760d7a05cc093012e144c04a8151220a189493180b8818b00340498091008a031492b88f8818b00340228966817b0ddc48f40b3800a00ec44d8005001a4e6c428403b804200340028093012e02542d3803b1146225c06292610afe1f9c3c480b3061e09c44ad861903ae214201dc0210126025c048803b138201c60ce8513135d00ee010833d0076491439e87450f3a093c1ec403b80420cf40498097012223c449f92610fce1d1c05e40218042034401d89cf132a14ac4d7403b80e20084495837700760032068c07110f6034445c811e81a301c4068800d0db20ddc92d94350aaa4f42038c021000a01c4451887b1136223c002852b112901c603880930122034c43d804102320072069c021012602444ca80d30f0e1d1492b891281a700840964071a48a1cf48798efd11fa14ac4804021800a0cf403880d3111a00845f08917020a24ea010c0d3067a01c4353892f24f2187c3e2802082332d2477e40d38126025403880d3248a1cf4879927d0e861f1435c800d000a023c04b8091248603d434b88b281eb04a448d40d3867e001407a8070818b00141bb80c501a603d644580b3112a1e247a340d381260254922873d21e649f4068c91f0a562472062c005067a024c04880c5111901c60068005067a024c0488071111a251436f856d24b6031648b88f11dfa1e1c3a280bda4ae24d2038c33f001a01c408f80b9a7360a22038c0050126024404a927d0f0e1d1403880b91136495c00e40b98126025493e8789108e33241ac800d000a514405c88950d0644f405dc6251bcd02e6049809524fa1e1c3a2800d0122495c9cd886e80e3024c04a927d0f12211c66483590f021e5c3c287c5070e003405c9451120223dc3418071227a45dc47c40b9a20622fa059c005067a024c04a888b24fa2232038c0970122213201dc56d2731008694488f0801b0cf44a680051142024404a800d11ce003e0e2876f0e8a4912006c00f067a2534002808f0042003419f861f124e25d41b2848126061e044ed8855119500360078097012200343a1873d0e8e1f1487986af06ca1a9c49389db17c221ec4ba92431391003600288a10126024400640218cee243a007c9bb131e0014450809301220e4c04980970e7a42241b3400d8726263a002c005012e024c0108767211200341b389ba801b00843b68005001e239c006887b13b61a9c3108d85131d0086002800f11ce0cf41e0894c801f3c04002800d067a253404b8091124e0d943c387e5001e26ec43d89db070e00844ba80b9090a4e7474791731b7d0086002836521e61aac4c7867523bd003e0028093012e0d9a006c0051392243c00789bb00421f9c3c4800d1dfa249a006c005001a3c0447340218126449c4d4400f800a0034473800f0f06249a007c33d000a25344878677001a239c04980950d563bf4958878121e608943cb8efb23be25d2006c005121e001400689bb0d520cf44a68677077100360028093012a243c00689272562) (q (ReplayFast.packedGroup 6 0x4fc6438225023107160b1819519ea06cc0a98cc116ea071411282f31a72075c68e861f20a622e464341d7937a099c09c8c87109e2bfa0e2c1c51a7204ec57f91bb24fe347471f85e12ce226440688d5e838b071430f9193236a34720e2d2d90bc2321a0d9c16302a606540d981c519ea33040eb8bdf05de188471f861704c2077c10585f500862dd2105c5c1044a3fd2104c2ef11e9079e2df88e32691075e5ef8cc10c4218940eb861b03ce202c86385f50b7e238c8f041e79c7e1dd43fc8663288e2dd20ebcbdf04c2075c0efc6632922077611f8fe083af2f7c130862505de38fc47a41c582c606cc0eb81530c4207140ca818303ba06a430082270cc2098c312876b03bd07760b381830c4207740cd822503ce19640d541e78336089431086951b5e2074312876903bf0a44130820e83bb06bc9b38621071a1a546d78155103a18945a08769041e07661308cee83af058c0d98bb1174a059c0c18b1303ae4d9c4848bdc83af2ef430f828306e62f6c37b8daf03ab1b6c75b41c5832a054c0e281d500fe2f7c64386212922414a0eac22503aa2f7c6438cc121461de43b686f91fc209845ba86172a82189401885fb218d075611281d50c3e18845de8b9926ce428c5898bbf17b9075611281d520a62e620eac22520a2314c599860102aa19fc63d41c59762054c0ca8cf50c4203b40d48227175d06ce0b18153032a06940768cf5176218840758c5d061606cc56e967319b906ce56d9051033506960d2816283632dc429c8b5c834b03ac7648625034a059c0d88b330cc22e620d8cec90c4a059c0d8912d03ce094a0d8c36304f620743ba90a3035f089403f41a597be2dd4764862501d6321caac87790df20044018819d8bf625620a9c195187e51c461f8b2302a630041b9877082a730fc613806703fa14e40a94195a98e3374527939b004e14ac67841898db21a1c3698311263a0f120c1d4bb29562e920b1c1831ac6058c67b928f1501060e69d852f1a9d05de09d8539063e0dcc96941639a7614b46a7415b8c4253b20a8c3d305fd052e08787192cf2171a0a1c5c127c21842096c2570c2104668cb8d1c81eb089404040d3a51e299a067c68b0c1e575a062c3f52b3d01c603380cf05360314069822521f60c743be832b150a01c4067829b00ce1aac33b823b142d034e0698a8501ea031403380cf05360c2c355825880e301c452286e3018a27bc067829b00ce0dec9978a6d22c229fa07ac071148a187c3108a63230e285a069c067019e0a6c35586770b4e0344531928b28f9031603380cf05361aac0388a450cee091454280d314c604e456d8a17151a188409587e514da03d42e0928b0bea068c27792e90c4a031207ac067019e0a6c0698a630272285c3108071148a2b6c33b8a8d15ca42048f540d380e229141228a8500ce033c14d830b0d5619dc30f86f121024f5c068c4ed0c3e17142e083f50bea271cab792e8819f01c40758a44815b0e5c1be86dd05f209c47769263015a0dbc0ec9516818b4e7430a8a7f08e64bf205cc30902ed01c603880b914c629fc3548a6d0c3e02443cf9389044502e606289ef01720a6c0388a7f00ce458453640c58272285c31080b90536019c829822525163c1a05cc0b906f201c453f806714da03140678139142d033e3548677252e04ac1c187e506de05c4a84923e818b01c453f80b906f21aa4033867710fa09841388a170c420bbc7fa9297044a0e0c2e28953080a323205cca6d13de019c09d807114fe1aa443e82671512285a038c071151a21ec1944095826e015a038d4570172025413486b900e21a9c0338677285222c205cc09504d2019c4f786a70d7201c453690fb136d025e1fa85c4812b280c1c3806706165a2450b809514c619344f791030f2e1dd4add8a6c812b187c033867700c9024633a86ae811f0bb4a52407190fa188430f8a170752298a007c5f529c100366108ab901462e3a002c00d001e1e5c1dd800d05de0014007881d04f619fc0b18071135e0014007881d04f619f41ac8679011e5504513826f0122182c1899367017e44e49e4945881230014007881d04f6255c002800f103a003413d867d06b218c433f8797012224cc1c1910311750246002800f103a14f413d867f133901c6002800f103a031413d400f80e2003c00280911172058c04b827a8123003c3c0800504f619fc4808efd123d01c63b4800d0122025405c807111b20e2c47e4071844a00140cd807101a1031633f88dc817307140078775000a23441408318812f19fc4d7409388fe342430a403f82521b32007c781001e00fc05c8967019e24745f080b9001e00fc413879f12fe23f43f087750126025c06282250632199c2a840b990363fac00780b8818b00344c180c48173025c04987e1247e00fc3c08005011e03d409c927101a6178406280b9026a0a1c48940f591f225ac77e80f481a704e4116822f011e099c062848120663a5c0ba9211138a427a01fc03f044a046403880d282331da40068091012a236414782eb116d034e46b80d191a2025c04987e1247e237c3c0873f01223bf492b88d3041a221a01fc7e10f021cfc0028093012e02440cd803f00e302440d7800c801f209c3cf8005091e0344038819b012e024c3f0923f0f021da439f800d0122089400788df11a23bf492b88d324d2221a038c48f01a6) (ReplayFast.packedGroup 6 0x3d45d0862102362ff431281670cfa07640cd939d06a232aa07ac11b0c4e32cc5fe85c91172313c09a8cb103d220743ba80f5214504d608d8627050632ca08dc5c9126e046c658813502d642a4140860f1c510a0608d8cb104af325412b801d0a6232a212bd39b147505ae08d8cb1068e28ea09acba1026a313c59e85fb12b20a044054135826a32cc0b58ba1167a435c162424986f24e620b5c30f023632c4345893702d5046e09a8cb31262095c4fc882307061be4124834d061e046c4ad8ba08237497c0e586210202510415e82f1098a046c1c44249826a313c659816717fa31ac11285c9010104d649b8bfd0492187c3108ca3174204e493888b9159604d46278cab050632c40f4881b268a08ea124c283196219f41418cb1049219940f4881d0eea2ff42e493d701010a0e10994c7147909260b3804f1b5e0a0c0f4881d0eea2ff459e8249214622e4627428786f23232141d4bd17410a063ba955917f909d636c94e684ab188412a4251842628ea127c0bf2261049e1bc818513ee15c437440cb8c4209ea05bd0b12472049a034c0b7061e032c34892e100d22f1c0b5c37704e24a5410e826727e65162034c0cb00d202dc07581e910461be440e876902ce544c02f822720c9049e093816a816f032c03481e9103a1dd405b819b044a093a05bc0cb00d207a4413879f0d2609448d29065044e2f1c8c3951322060e0c3cc80b684a3032c03481e9103a1dd4127d0a30995032e0f4881d0ce61dd403f822500d20c6433187f90196428c9b392e100fa187c632852f18cd032e0f4881d0eea01fc112806906320c243318673138a1fe430580bf0d2201a40f4881d0eea01fc11290a326ce059caa680cb2262158caa0861704a2552c3129661105d085633d8154840718c418783a704062712034d37b00d2182c2cc40698b32085412783830d22059c03483250bda1894417921684a3188413a424f842a485c1278251170a17ca128c251042a093c136c1e9103a1f8440d8feb04da09ee0f4881d02ce19cc3fc920b0d52058a136c61f1832306c0378c2284a3094412782150d2207a4413879f0ada09b4994827b11e623bc48a9365115109ee0cd822d04a21a447728961029a1662136c30f2cc609b401b8ee484b307a4413879f16460bcc88d90ab17e108563ab887b0d2208543cc424fa6ce166210ac59926ce07220f4c21504ae07a43ab86312cd2385c7af80f70d26093c0fd93671e0d093e0f48257042a1e643ab887b04f619e40e4c6310c2a0724197945883d3095c10a827b0cfa07a45bb81fb2699085613d867d0cfe08546a882198a7234ba10ac2570c6209ec33c86932a824694919807f26ce182c10a930f2bf60864127425782ce09ec33f91071872095c0b3910706ba09ec33e867f1ab226c403f9367044a345c03e861f20a6320a12bc167220e0d7413d867f17b2076c61c4251845e49c40cd41db83b201fa08dc7910235076611286210357059c097416f82ce198413186250ed60762097c1ab0cb2198c8784005800a1c5a06cc00501b1046e002871a82073ea42de8f5080d3182c2df860b20761a44034816723262aa4970860b0206100c2058961138a479c0978b6882071a448c98aa9080601a4970840b12c227140b3860b26ce108c81d812f129e53e400994870056491c9fc83392c66076c1c182df01ee37ccaa694f70aae07ec08183b1077a11d2081c0eb05fe3494167406980d2182c08d85c080d300140b7860b0d22172421085e700023f1c03492e10b8244ec05f821529f22d2c8988fbd1c16032caa68f85020615742b182c11c363f048a18f2882df182c6fa802b0842182c9b392e10c2a02fc5a58e970b7104be097909102de01c208dc60b2b36375c7da91e726ce10bc348846d08de4b84201840b06262d2c4a78ee5023604bc09986f31dea3ca47e48fb8849f11c4970861508160c4c77285b883b3076430b423f970654b46358b92834f51849df84db034e4aa20f9c59503e508ee879908902e63434924422997ae198c4dc87970eea511c5b6422197ae188433b94ec841f1e7c4dc41b589da18847ce881701a218943b68225036906ce37c933a836319dc30184ef0231054e38c85c482330bb4b07406d88e6553202bd39b002e29c42968a66802f058c0d981191172015c0a98017027201b4408401782a6005c02b81951c7e06c40768c9919e206a466982f30c0220da0d8c19b044a06c40b3827b103a208c3ba86f92146047c6298b3304e631a20d8c20f071901b60d8806d071a4d9c107c60b10e506c630081b080db01fc11281de80af06540a983630db622e402b823300fe0aac112836303be17d430085f700da2dca0efc695103a1dd48518ac302ee31c202bcc5d03520c2c30092f31b6a207409b87750f020c64112819b00ae33420e2c0e101c6079200bc01701d6071408f81d78a7231c20e2c153002e071403f82252146414c3be861f104e06c49798373071a14e49b38d04838b204400bc0eb06f6054c1b181d718ba418c8ff8017044a07120ebc36306f609148ff807f044a07145998ac318e218040bb41c5a0a6428c30f877d25ee2d4a0a3c3fb033504660d981630232071209fc0eb190d04660ca8153023233d2056c397015a0e3c0a34119937a38fc09f89910232464c8da8d1d01a24ee46af41199a72046415594c88233))))) (q (q (q (ReplayFast.packedGroup 6 0x2ed4671813b0c4203b496c928918c21db40568bb5182622741308cef037502b605680eb18c102b60568cfb1826055c56f867701da338cadd908124f6461c66b40ad982619dc4b180ed052634040568c61052e335c15cc61f20a2034214bc963052634040568c610dba304c0ab8adf05ce33d434781c319c50a4e35c815715be304c33b802705261a0c0828c6101063c1437d4257ab76338a0abc2452349020e4b1861f04ce335a010c02103d2209c3cf881d0eea01a43478081044a055c85181ab06320c24338825701060a5c45c8bb919da15bc9ce815f0d8a217a14bd3891661020e0f4881d0eea01a4040822502ae008418f813b01062bca12bc15700d20204112807b0042020c07a81e9103a1dd403d8ad1063d055e041807b0082055c04193c711fe07a2127c69301021844127406182fa026c030947f2a2e340a11bc0412396047a010c021067609dca1c88b906f250d43478369046e33b40cd4237867609e41bc943503020c3c1d589ab0d1e23ec6e1809328fe03da010c08303d2207411b8139052e095c03f80210c422eca12bc23703d2207404182250272095c14bc07b01ea020c00e81e910461be440e87750ed2059c33982970d561fe43108b87214608943df85c0852f2e5ca2a829718b1095e3ba81f8846f020c0f4881d0eea08dc0cd822503f108de0f4881d0eea08dc355866317da095c18c423783d220743ba86730ff208dc98490a304af08940cd42378c3e305a0fcc53902c1020e04181f906fe59c20e2c1c516ed07e604186db10f607a440e87e103f20e9c9e88379286a15ec0b882370d1e1b6c368862502e207a441186f9103a1f840b3887b00f61884986864f268a1534a5d42378d7208dc00b8bc90a5a2f4211bd40d0a9907e60f4881d010621ec33981f9235a1fe40dc8b8483f3020c0a381b9a5c22ddc07084fd116905664b281e509c206e498240838d1e1b6c03d808302b23fc41c083a70da218940f488230df220740b3887b0ce608dc0fc80f501f2431c5e441f983f2120a11bc1f9010618845e341f980f6020c36d81591fe20e0443d868f00fe101c198944d219d05660fc819b010607a440f881d02ce089443d807b0ce62e1409786f104061aa432c815883f3020c0cd868f03f20c3c43d8ced0ce107e6041814784ae066c11286730eea0c6414e86630ff1020e36d887b0d261a3c0b381e91c2e20743ba88b9028e066c11292e116ee038c11b80e10da61e642bd82b90632428c0fc8309099613fc04194d1025a11ba15cc19b044a1f84097861f15622fac60c95bf183508de03d887b02ce07a440e88b9028e4b845bb819b044a209c3cf838303f607e409783b70c3e2fea0fcc19b044a1dd485193da828f1b6c03d92e116ee13f4058868f03d2209c3cf902f1c2e0384a6983e903f20e0c36886d30f32038c48c81fb028e018401489610be107e634981fb076e5472097c6730ff204bc8d6403f84ce00fa0accc01187a05645c5414586f259c2085c66d12b61b2c931400b9a2208da004d62d213a0f34085850100f600c47ef86110b8216fc10b90b3001256c4a3e40098012002a085c10b03f20f3497082b9028a0ca215cc39d0572183c9de868726d64d6caa642b9821607e41e6832882174b84764863902164bb203dc3cd073a1a3c36e807b1fb50a8e151948f216241fa158c6d309ce1b4214ecb852146552a03dc29d0d2601ec0cd807f1e4e184203dc87b053a08942de807b0bea4dec688861f025d0a7643d869326f646942e085bf080e0894688861f264e04ba14bd28b11c608942fa805e845708aca314295a0a63142004c0090b9a172c7b94293804e1604680416182c20102147d0a322cd0a0629e85371a71095e40e81e884332c9c8518b34835b48f407a41358a2608ea090c257024200c40cd8225186a08644d281e9103a1dd4851807d18fd04860d68cb9186a095c6898219024208941168b6b0502183c013861f05e64ffc40588150eea1e7c851910318fe0e0c09a4283862e09c430d8e2926450a0612b8d13043204845b58225035a32e461a861f05e6414c63f828105061aa40948d4a850708640908225186a06b465c905318fe0ddc228838300b50a0610c8121044a30d40d68cb904ae344c30f905318fe0ddc5b582f320ee3564353845107061a2c771830f1c5504862e0828315ea0a040d68cb9186a19dc12b8d130bea183c0138b6b09d60bcca3b8d9102423662141c2571a2634bc61a813b0b82183c013861f07ee274a140c5c104320dfc0d68cb9186a19dc12b8d130bea183c34d802716d64dc41798d4b0d5251da12bcc351a5e0a0412b8d5085030a0c3598d2f043204e457a89a51c4a0ea4459828118fd0a0e10c813915ea34bc09d81ad19722dac12b8d510ae6496c179828d18fd095e29c853714ea00c49478026843329d45ea82192736095a10ccbd50432095e1418030843335445ea81ad19722dac175928f068e009c61a82ff0cee180c2778d91023106b684e8031186a095c5ea837b04323544aa98d4b0d522dac3009187033608940d68d128507095c61a4219843200c2140d1611a95095e31081ab044e2daa0b5c30f007d04d61bb830f0d16016c98c8ee281eb046c65880f500d232ba08dc0f5195e095c3068435147503d608d86250c4e32cc5fe80f5174204d46588f2f074e2cf412a8c4e826b) (ReplayFast.packedGroup 6 0xa4c14682f316e90326064816903ae321a0b4c30b070e53743bb822510ba443414940c98192187c0b4830b070e055ca6e877702760894af68d3682d331a495780270a6e31c2064c6770d4e03243fc879727122cca052c02f002a047c65f80a502c629ec34782750042357a059c6d9068e1d6a052c157178a35740f48a7b0d22357c1a3944a802b029400a81630d4e02cc57f8afb02d242ac5558a9b156a19dc0178acf036a2b9c95781b1004d060e1798a9a82d30e0c0598afb005e2b3c00a816302d22aac17783b50f2a3fac3608af082d322640c140b3802a00bc052830f016605a44a0803f174906963408f8c82d3029400a80b302d22f6c4da8183861e00fa0b4c1690cee029400a80b302c60c3c0658bdf0d4e060c1dd87970f3a1fe43fb8257255e009c27791810b55060e017818282d3029400a80b3061e241401f8b8a8167058c353802f016630040ad8675184d02ce01786a70cee05a405981a5197e183c01381b116810696353815a82d3056c66040b38c4219dc3fc8797137200bc0b4811a802b1ae400b83a7014a00546af804115f63cbc3128b710c0602cc45c8bda8167089c08382c2802b029400a86b9002e0e9c0598e3f187e42ac5ef815b0a6208a2059c6b9002e13bc1d3802f277a15ec2d587fb0f3e0eec45c8182802b1ae400b83a7005e330465f8f2f09de18945a08603002a202c32980b3030500560178c010cee1dd48558ba5002a0462052c0a51172029435c8017005e06940efc53d17b5069635c8017034a14f465f41a583d2083c41340a5861e0294065d663007d02960658bdb0a662f42017d09d1c7e069403d81e902c6207c35382b9005e02943a88bda814b077c017909d034a01ec0b186a703d2207c0b38e3f057a066c1128c6b01d631a40528b98857b15cc39782bd03bf00bc84e81a503d201ec0b186a7103e38fc3a88b8a805f03ac017909d034a01ec0b186a703d2207c71f918703be49ec60d41dfa13a069401791870336089403d81630cf6059c0ef402f857242740d281e9103a1dd40208afb01d6047cadd802e857303ac15c82bda13a069403d81630cf6059c0ef822503360aee03491b485734274a3881a5857630fc15c8c87061626440d28aff1a7259cc30f91871a390aee6af82b9190e069457f82bb02c604146a642bb86f626f486e807085730e540d2cc3f0572058c00b81a52c5a062401892ed1a9a475430884131f6a0d0c03842b996ea2f7c3108e3f15ca420461f9559027d0a4e09d8d3884af188430f8bbc84931a9ca9142078cf620bc9c18c6b0dee18b4025827f21e906ee2fb8da680c30e9c187833b11f64a4c03091308347257c001419980420cd431382ba831317e42ff8030823b110c0134005839610fc267800481db10cc01340ad822a081a041c5750491009e01381a30105009e01380830c1210d44a44027804e33e41968ce0814f4e6c34383a70312029c31e4027804e095c2e48293010602f463180ed182a02b466c8297034633f2056c0bd18c604e4a5a8ae1002e458467240278526095c2e481990c3e06ec05680bd004e04e464990cb18ad009e1498199037602b42e48257017a187c01382b9023a4de215cc0830346326a08ec083070e04740d1d39b0345009e01382b926f1009e626802715910ae62e4838718ae4e24a5a87952776317205ed2e106ee3c0405e4199810642740cc4027820a009a0ccc1990cee0ae48508026833306ec0cc829285730ae431382570526172404181bb0bf60af4af782bf0332020c07686770ff2202c327939b05e647e496c8c4c857f4b841bb80bc857b0a4c0dd85fb0572189c64d82f326f2010402483832156047215cc083052606ec2fd837b0dc2189c340923b068a0afa149c5c901da0a4c1d982b905de0b04340862703760bfc16282bd033a4a9c4048d931fd6268c35e42c185260ae4177825701da06ec2fd804318290af62fd926b05fe365a15cc29304ae068c0dd8083176e189c1d985c905e64de417f8383070e2e4c34583471dc63e4496882dd00590a4e0568bf9173e095c6508677058a06ea12bc0830426068a11fd42b200506a694b94bf29c106665fc9379070642ac5f4418d85de56a20abd5c3199102b684e8083810602b40f48157103905be4ac842d0619055e33980ed2601048e113816e815b020c0568225017301a404040ad810602b405c81bb03d2209c3cf881d0eea059c11f80eb27122e7a05cc021010502b6056808325c200840f4881d0eea01a40408611044a16fc85180b920ea0ea426540b9a5c2048c03e84ca815b020c5c18021182a01a4041867303d2207c05680b917f20dec40d8feb1822009c31394ad288a0104aa98c0c81730ecc04181e9104e1e7c5f49103035102b697080ed04ce49ec60340839826020c56f818d015a327c07680b906fe055c63082652a2a59c48d2415781062b7c78080b9815a06645da815701062b7c0c680ad193e19dc07686af20a64a5c7fa877d18c20e0c13080b90631055e11381a88107020c0ab80ad193e0d34a8a81bb22061e5c3ba825682af020c1498cfb10f6055a149c083069a065c0568c9f0cee258c076815b176a0a4c14b89cd19ad0a5e33b82b88527020c0abccf522c2338a041cc6102ae020c2e283f50182338a0abc0ed0106089491e8ce28107020c3108bb4815b304c0ab8adf015a)) (q (ReplayFast.packedGroup 6 0x9f433b83b30c060bfc02b807b068e02ce6c881a880f71ae400b8603044e1884177800314f6515440587690eea0a44aac826106760a6a02bc6b900ae00ba02fc22705d619dc491403f870e081c842402f8006017c01781e9103a1dd409c8f010336089403d803f1802428c629407b805e07a440e8775000604e40cd822501660bcc03d40b39646428c599407b805e07a4413879f076a0e0c001813910461be403d8c1b04b2187c059407b805e066c11281e9103a1dd418c90a30cc6197ca918c6880bf00bc0f488270f3e00fc02f8ba527122c4a02fc02f03d2208c37c881d0ed2059c091807b0336089402f407b805e01ec091c03f005e30040918b4080f707a441186f9103a1da40b3805f044a0aea01fc13f007e03ac5f8403f807e00bc0ed807a807f00fc09f80eb173101ee0018245007e00bc01381df005e01ec01381630bfe35ba09fc003048a00bc09f9325005e01ec0b1803f027e059c88388230df220743b4807f044a2c8c0b78b8a827f00bc0b38003048a00bc03d816318d603f6112807f276100fe01780030272066c112807b02c63c04122803f220e208c37c80fd18d631a408f849f2b02189c1fa8c85261e14f401340fd90461be4001813902c6010460d84ed2b02187ca2083f5187a4c3c992403f80063c040178139033608943008b531646465c599402f807e000c780802e816f180c8fd40998bea54a2017c02f1a3a187c04c40b3a7fe005a04ccb75187e321c4c88e3f007e000c1bf802f1a3a0a5c6af85752a42463c660806502c500fe71f803f190e02640b18003016609146608bdf05de264401785e31a3a02dc275802701fa00c43138681031903f60a6860b05a2098410540b797be000c059824519820bbc04c8163007e321c01785e3133e0bbc7f386510bea08f42df936901f902ce04c816317be00fc4c8802f0bc634746af8e3f1dee03443e286f9293a11cc40083f50b7e17d40e78b74813300fc4c88bdf005e347471f8099198202cc0da8d5e81672f7c01f809919820bbc0178d1d0d72005c2758e3f1322178c4de8b7701c602cc0c4928681671a3c0e487988133000c1228c3f0d72005c5ef803f1322357c0d88b74807f2f7c01f802f1a3a1ae400b84eb085e38fc00180eb198205141018d5f0a0206240da86111b4900fe5ef803f1c7e00bc68e802709d6142c5ba8603023100fe0178023007e4c3c8c9840b226100fe017802304c2058c2858bdf0062189c71f820901d63302011c61b05a20fa4243802301321712017c00302722f7c310803f137a00bc9459367080e238c5ba8225006213ec0c185f505da189c327880b0eea05dc64390a3187d00be001803f0d7226f40598093016e321c017813f0dca01d603a817786f20c3c989836b252609dc0be80f6827f04fc05bc0b30b7e17d42e28225004e000c09c8bdf016e0df48ff8d5f09de30fc3108b7505da1ed485140b7800604e405985c5044a2f7c0bb803e8167009c001813917be00fc05b8c870166091461f949102ef05dc61f40b7800610344de8405050e0e0c05b81a5006102de0dc8003027210344de840512aa1a4405b41b9807e000c09c8bdf2b0e34e433a86210d4e21740478b74834b34e433a800302722f7c31081a5007d060e27984f482ef330417788c482d31a445a59091026606f201fc017007e02ce1408d5e807f058c0dc8002805f4d04001401589d6009a001c0150d4e00fc0598aff000600bc69c80d7928e030200ac017007e02cc06b4003800600fc00a939b187d054635381ac805f0054001802f273600fc3108bde805f00fc00a802f02a21b6c36f816315fe330461f89bd0c3e34741338293190e44041c387750f2e440c5ba4151807e00540a880d50166187c68e4151800600fc00a802f02a24e6c6604151807e02cc643803f02a200c461f8aff002a187c0ab8d1d02c6005c1498e25085e17e45ba91b50d1e184417982a512be3af20a8c03f0c3e34749b3802701af35342968d388167000c9cd8014800700fc00a802f00e2019c51f887500062844059861f14ba099c111828905e6015c4628157044a57b453e40b394ce00bc0338015007e01c40018a11054e009c36f89e90276030496c83f70165000e4f480d714ba028c13e814914461cdc00140d793d2005413e8a2314ce05242b9802f147e0bbc310806702a2035c04b80c082a300fc00a90af00e1035e11281b702a235f2059c29b01aa297201fc03f01ae07a4010816301662aac0648383070e42ac56140b3802a059c01081630d4e169c1b993fc807f035c0f4881f0042058c3538673178a02cc4c08c71061e00fc3a88bc88167059c05981770a76089403f802681af00bc07a852f196903263538673103a206c41387f91fd61e7c5b793b4816700bc60089050042058c13d8621009a187c5c583871836099c5f840a5844a187c0d54015814a00bc059801502c6008466082510a5632d200ac0a5016600bc00a8c53159e041465a40b3814a00540598ab517e230c40828531002d02ce00a80a501922b0c0598af103064f62059c015014a03240b180b300422bfa059c015014a0324052801709de058c54d82f313d202cc36c8687085e22640178afd068e2bc49ee84131f12035c7d840c98192058c00b853d02d213bc2988f5d0bea2d9c9c482f30f361e7437c87f70ca653142d54169990e) (q (ReplayFast.packedGroup 6 0x230407e8b4302be058c030811f004200fc5bd406180c252020b1c15f162a01040cd8b55044a05da0afc1e9103a1dd409c819b044a3c040b040fd808207a440e877501d6047c07e90a280af07a440d8feb10461be40b380571992189c8638b0880af19f40b38056819b0ab406682b282ab2d8463a93651a890546137817a828358ac001413f95762fdc77f8c38805f007c2428e97005e534c058847c826f0df47fe41298aca000a093c6db268d046e1748384822b19cc3fc920b2b210426358843104c9027604e82fb2859027614581a10e821d14840879d063e07041dd408f8a5a009a039c677105900ee01d9592805304247ae802900320f9c22b825c805340ac70b83470d0e00a403981291e5e40ac7ae8347213a21ec343873b011e1774123408fa0560d1c0948f2f1eba3df49de85b3024e0424a82809d05ca046a039c12702523cbc8158f5d02120d1ca828e17013a3df40fa811500e640ac7ae909d01063cbc31283470bea023c4258a0e822b3cbca6d85dd022904a67ae860f20560c947ae8109068e0c9c1c1809d213a023c01395050bea0bfc11182e500e613a404194e3141d049e81583470445045698e82412659043633b95288213171404ecf5d205616f404e810922f2029a04ec5b7011e4bbc43d86b520823d5a047c10d011e02749f585ad0dbe1adc14f8616821b027426d86df1b9616cc08b91b301f6050204ec09d02131b7c07d94c7281d027604e80a7011e16f47ae40a79c1e11ac013409d811e531c9cd84cc811f023c08a808f02f24274182408f8d0e027404782af27ee029c3a4887b0b2e07ca053c117011e07ec05385c4811f049c35a82ad0aea15cc04e810d1c2e0424094859527d62b4c047412981ee2434a6f410d8d0e04342d68e0d27d6136ca9d41278dbe08cc9cd809d0dbe4274887810d16ed029e7ae80a70237183c01340a7885e023c2ca91b72056029c3188f2f064a4f12053cf5d2a0a10bc0478595055e46dc96882e50445023e17b93ea81072ffc0418acd014e24f4047826718a21aac07a813b02a9023e0418acd17461884094808f196e04fc0d6408f8252046c3108677014e4abc013905318a2049c65e86d91dd21a1c0af8121000617e4354808f167d049e08d80a7255e009c35381368107046c05392af004e04e45d181270106083465b8cff24a62ffc09bc1b1167d049e5ff80a702722e8c0938129844e2cfa093cc51014e04e40c78ba2814f046c652861f0252202c5ff80a7159a05441128127196e020c14a4127994a04a44058bff014e2b340a8822502c632f40c186a70cee187c14b92dd15ca06dc62887e5210204dc18c865f024e000c6c580f48307187c0c141638252202c0538151044a2b345ff8ca50c3e058c0c1cf010529058e08d86870252202c0538151159a058c65b887b01060a8a0b1cca50252202c08d8b112569054608d8ca502c632f42e0860f0b8a2b3407a948d03061a1caf7887b0106523ca4b40a78252202c5ff811b194a05442e081630c1e029c65e4151844a054465e8bff0236531c053c0f502361b640538183a39232da0a8cca517fe187c0a84163abda1704090860f0a6a009a094cbff025232dc09f86772b7a3292094c6770f861dd408d8ca50c3e13b431d87f918a21a9c3548663197a000c18c86d90252089475c8ba30b8a2b341fa81c68237046c4ec8026812b428c88082250129046e65d811b004232f208dcb3f17fe060c0b18acd023603d20b1c163174632ec33d86a70272548c65241838be632ea0b1ccbb17fe089c0b18ca502ef188c0d54163a6ce51ec09040a780421a3c43d8cbb0006070c62880fb014d055608d89b6827f1a9c3548cbd024721ec001411b927a187c3108ca51746099c9388c5122c256ec001877302f643cc130826f18de4922069c04115722fd477f8c36816f0c8cb2f40b39f3e0c6a02ec56f0005015e0aa8b18805f164c0c3822a800700bc84e8003005e015c65f939b147d015e02b8027005e000c29b811a80af00bc485802f000632d408d80570a5632fa02bc0cf005d000e0018057004e00bc02e939b2a4e010202ec00300cd015e001802f251e531c02e40178bf2009a001c02f002e015c9cd8a1100ae00bcaf7800280f70e1c1324057802e015c03d80b301a602dc01340d3805e4a3c53d40b7800604e40598d1902c61a9c33b8b7105e6180ca3b40b382c602cc013800302721404a9586a70cee00bc069834714ba087c30f80b681a7000c09c81630d4e00bc0698609017a048c68d82971909048e0b186770766189c71a8fbf0c3e57945a982f31f15034e7de860316ba14b45b340b3805e4a3c0598a6680f72f6c5e4852b17a1015e017819500ae00742968d4880af00bc0ca842f2342084c0174017802e015c03d8027005e4a3c0698a7b016714ac538407b80f6180c5b8853116cd01ee0b186a70cee21e403d816305de1a9c13e802f0d160ecc00182ff1f2a0e1c09183792cca0c3c949836b0b7e17040c082791b8501ee0b186a7005e17d43078609004e01ec1c180b3070e048e08f81b1166502ce01786090d16000c1878cc325260d04581957480f7188417794e3083a13bc3138d5c80af00bc9cd801702c6015c2fa860914fa189c42540578eb200ba00bc017005e09f433b83b305fe088c17786d929e20d1c2fa80b2802f00bc35c82ef002e) (ReplayFast.packedGroup 6 0x4de0108ba6825f00845f34115804223a2083c021199904060108d2881fb008464840f18042356a06cc0211ad103260108d46815f008463640a580422e7204ac02118ed024e0108928810f0084625408180422b5203fc021158901e60108b3680ef0084582407580422d5a037c02117ad01ae0108b8e80d3008458b406180422ae202cc0211651015e0108b4480a7008457b404f80422d8a026c02115dd00fe378882d210243cc04a4023a84e000a010c04f007e008402b8c2f004607a440d8feb10461be40348c2b02ce2fb40268139182e189c664849f01ea07dc020403f80b2015c026804f0272066c112802300d200fc0b38c6b18ea018408f82452612014c07a406180b2008403481672836208c37c8057004601340278139033608946358c6521b231d202cc057009e013409c819b044a00840118069007e1804a0d881d0eea54da02bc04d009e04e40cd8225004607a440e877503f207a440e8775009a013c09c819b044a008c02b804d009e0914010857506fe1a4cab0405385e60402027c0210046013403492e10102330ca4e804f0aee2f9423f923900a60df409b81ef22223f8c0579133060e00b407883d528f1014e03480810042008c0278be50006013411281e9104a1fdc40e87750d26014c05f92130c2213a427c8161206e3552029c02300d2020491c8021009e2f946448003293a11cc1128cc303d2206c7f5881d0fc21dd40b3804d0d2619cc8988617005a189416f80f12a7a07c40b08fe5273e020ca708bd8809f0084052802380420134027807f00c215d478092e100b242c491c808702fa01ac011827904ee44c44a784ff00a607d410d87151c6501ae9708407012601d2030c693009a3c0403485fd00c24d0437281ef0332094a030c061009e01fc349804d1e024b84034802304f209dc85892392262253c11c80530e2a18544f693bf09ca04b2030c04f00fe01347808058809f01341bc80690d263c04030824f0c2200b430b80bf05be269a026c04f00d2008415f804d03360894035803f1bf601bc54f941b103a1dd4851828f04922af2037c02100d237ec02782bf009a01ac01f80210336089433992f304c620743ba90a3051e0c7c353813b24f63192026d2e100d6013c034806f00fe238c20382250bea099c0108175000601dca0d881d0eea428c08f804d00f215fc92f8c7480ef01bc03f804f25c20084203817504ce238c2fa822500d601a419882a12836185c40e86250eea428c147831f108251ac09d8ac080df01a43498611007e009c302806b009e01a42e0822500424ec48c382bf296a506c40e88270a761dd43cf80f5214654dc0aa946b24bd01ae03580eb004201a401f92c700de01dc5fb9563184501de037806b009e0dec010826d2aa6010403492c7007e1a9c2999523183101be027806b01d600840f4881d0fc201a4a5a918700063104020813f00f2497c615406b804207a440d8feb103a059c0278069057e01aca5a8003242e206c7f5881d0fc201bc0418bef070e0322035c06b0c3e0452035cc1f18462fac6648bfa809f00840278077020e00fc30080692836206c7f588230df220743f08769010252d4112800302de01bc5c4404f80ee041c07e83b3007e1804034941b10461be43fe875d103a1dd43b48081296a08940018c6b02de0c64332804f01d62e6a027c6010376497c31383cb039616142c1804f00d608d41c4878f01b20bd412f904b0ca501de083867b0d4e03f401f860100d2506c41186f9103a1da40cd822500ee31ac0b79523025d01de01f81070c0201da097c0eb1729041e01f860100d2506c41186f9103a1dd43b48081044a05bc5578b91063e04ec5e740fd807e1804034941b103a1da441186f9010208940b7877501fa2e045d09343154903f6413879f271200fa05cc671252a08741f88377043a09c49f940a583d220743ba819b044a0a740b38147022901868588c0a80af1a4c13490a300cd013629c8c78807f00fc29c804d00422d92026c04d00ae0cfc02b804d007e000c2bf9263252a087431288410bea14f40f3802680b315c40c2808680af00fc2f9862120f5013601f8539163e2cc40b38021007e14e45b2853d004e06bc635403f963e07a440e8775009a015c0348693007e2a4c02c8060807f00fc0f4881d0eea015c3e9831f220208945988097812e44a201fc05700422ce40f4881d0eea01340528673103e1d440b3813b24f62cc45b28b0f16a200fc8c380f4814b010454e8107056d015e02681e9103e19cc010805700c222145518ae50c420ea45474061809a2a440cd80a5152d015e010816700ae066c970807d161a0184ada4057804203ac0b392e1075202e4112805700c307a440e8775044a076418f813b161d01360308245009a3c04026813906fe01842ba918f03d2207c0b3867301fa000c9108b1d16b22cec01f8b2e81fb01341bf80610aea463c09c819b045e08b4972906501fa53e44a783f281fb11842da9426809b01a4026405796362cac10a8b06809b01840268b0d033603f40cd8225161a07a440e8775043204bc43d805725f504be0f4881d02ce04ba07ec0610aea07a440f8673010e06140a0408786f21ba4839404d80c21a4c010804d06f241949b384f9242646d41189131010e00b2026cb390ce607a440f86f10c422c2c58c916b009901860b386930082)))) (q (q (ReplayFast.packedGroup 6 0x5c400180850cea1aa400380b502ce015c310804326fe17d403640b59e024b8407f80eb03ae05c40018085000e02d404f8234816b19d4354937f200611cc1c180b5050d03fe0c081710006021433a86a925c2001c07f80e5017e17d440b937f0df211cc30a8625218e11cc30d826100061aa4042867501d6039440b876d000e04560b38cef00ad036e35488330fca036a07fc03904f2185c30d84e10ba9039e07f8082800f000c187814503163c04095818d01ce001c08a83a303c9062e1bc836d030205144e28f0102560634131814fa16252220a2cf01025606341bc80e701d63894097813700d200c4313937907060c3c1b68171220a01ba095c61f1e0203ac09b806905e6039c0358677028a04bc074c6a72861039e7808085106a04fa072cf0103b5036e32d8d8a813f0de4001830f0cea1aa409582ef252e1f941c1836d06d605c4130923f08e6185431288f4810b013c07980c91e02050400180850062189c0ce88091fd64ce42c181a8810b013c04282691e02050417680030d52010c0af4085810a091407a8f010282188402780030d524b841bc814d261e102c4aa805f02bd02160af80f30192000c00e857f1e02050431086a906f219dc4168feb010a11cc30a86250d8653bc1c18171275d021678081410c4219dc07980030d521abc3be80c9003a15fc06e8667288e013a001c18501e60904001809f01b6039407380e9004a021412285a080070de412086b7029e062c001866f06da0dc416b81e4800709042da80028317093c12b8084829f0de412086b701e6062c0a78257010a139c30a418b86f209dcb28836e829f1b940f1818a825b0924129825c81ff082c0cc40f39e020de4347830f0ce250d40c0818504c6452c1e140f1819214ac07840bd82fa0bcc03a4085830a090412f400583fa5484002837b03fe07ac8088190807b08ac9944005817a13dc071918706f654840e486e320c203cc15192ed03fa04b415485c514b64b44205923527ee0f448f6814f00023b1c7628ec31b763ac47608085049603fc01e82c700090a8e2ca84df1acd04b607980bd09ee038c09640f381e6038c0749236817b00c43088017017904b60fe919f025a4f3214fd4f902850646a90837b230e4bb40c892e1264207fc07b419192f20aa205ed1872a42072437180bd02461a3c14f82a50da6513c36783a103220a8c27093750ba90a965e080bc853f1a3ca90895e817b565c8c3837b2a4200c40e486e320c217049d380bd055208ac950829f12f2184c07984e703220a8c0fe814885473b5c76c85491d5d0a7e3719061045616fc8c39521039218541f485d501c607f40a4900d1db636dc313814680b3491c02c429d82ea0294912806e852b462470841c983fa427412281c88527057c0a08227009d06be0d780d90afa03c2148c25900ba517c12e8129006657d2147c0f902ce07ee0fe807081f30c0402c806b03ea03e409180870d4e53b207cc05903ea03e43cb89b900d5034e02e825904bd01660fa81fb02c60164069802f02460c02069c02f035a4ee40fd81630d5607d4416908901a5016696f879700b2059a013c437004d0a3621f8026851711240134289887a009a141c4ef004d0a06227802684f7104c01342758a62009a136c537004d09a6301802684cf151c2bc42638a8e14720c8c5470321000e2b3800284bf15a4001425d8ad6000a12cc4850005095e244800282ff05fc00142538916000a0c3c187000509462ab8002849f163c0014185830a000a124c5190005091e28d8002848315c4001422b8ada000a114c63d0595088633a9112843f4b841334059a71201620fdc8b9005d01f6877815e805f00bc0fd81ad00fa17820fdc1fb02c6021c0fa9247060215b4994821e83f7491c00180870d4e07d441987e503f6189430a84732786066210fc16700ca01620fdc00303ea491c8898198805f04e40308087035a099c0b1802f043e0102017c139035a099c0b1927100c2021c8c3802f02ce08a400141f5835a08e40cb81f50c3e0624133927103f6021c110822b005e01020fdc15f035a01c4877804103f62dda11cc061046b07d430f8139031108ae00181630c3e07d40c4822102720104030918702ce08a61c3934f033100be2b98485296a12048aa802e844307d40d6826702c604e4030821f820a0662056d0c5015902ce1138154813b0624574817d013a198c05941518a56060a017c151005e00e210dc07b00fd08661648026842b4b8414142138f021dd485191592395083e3cb864122350086010963a81a70084069420d804252ca006c0210019082e010822080e30084038408580420212063c021018d00c60108030840f008466341f9804237f20fbc021270107d601092cc83e700848ce41e9804254420f3c0212a31077e0108fde83b70084a7b41d980424a420ebc021257d073e010916c8397008487041c9804243ea0e3c02123750706010836083770084b4341b98042555a0d8c021281106be010941e835b008448841ab8042272a0d4c0211a6106960108c80833700846a94199804230da0cac02118a9063e0108d0a831b00845e14189804230820c1c0211a2905f60108ca682f70084691417980422a820bbc021160105d60108aac82cf0084602416380422fd20afc021185905560108b78828f00845bf414180422f3209fc02117c5) (q (ReplayFast.packedGroup 6 0x1840068d730145032e33b80cb00d2028c0bc40cb81fe17ec0498137013e048c09386a90c4a043204fc1c122c9024e2fd86770146032c354866302460c640498176801300240eb4011803e03fc0578163014a01e41768227002200c42fd809f019717ec1768042813f1aa433181230632047c049c1b30ef100460b180a500f2089c17686770c62185c0088261032a07743318ff4806b091c7149272803f22e404980352772007c01a9063022a099a01ac1630cee03fc00f86a90d5e1e7c0ca938900f1007e09180ff25c2032c0578163023e01e42768677003e00dc01a8253144e185401881430c4a17ec112849f10161dd4a4592e8803f4b8404f861b144e09bc00f829e813f032c091811f25c2056400fc01f048e027a0acc473015e13b403c92e101fe53e42e285c107ea17d424d87c7102609cc24f96270329032e97080cb043a0e3c18b831504a60a7a07fc61f01fd054612b945a829f07b40f089732a7e4c8207fc18f01fe048c0a8810a81ff07d430f814f15d2056407f80da82b322e40ed414f83b60dfcb3881458c3e002a08ac1ef00e1042e30f817a8213017483140e5843e05aa06ec05d04b212d206cc1cd2c01034670f85491c4103361408e04817302e479982811bb102e601380d88147028c17f81d71aea29da056c48f0c4a0d3430a86170db61a3c09386cf26a257fa055c3010db606b4055857b248e1a3c36786d305be0a3c142815881570c0409181b10d1e491c1a685d9015611cca2f937d0066098a055c12303ea037204ed67106010216042807b018a0274040817d02ce266c33b80ad0d5e0344055877d026e02e48288194815b1aac08440ab902e03443e28225093a542c12d409d818a01ec04e81890082016439b806b001a02b41778d731aea06d204ec0c500f61ad435880ab01ca0274066807e81cb047c066d3d1286a50cc3479636813b01ec06280cd0156021435a868f013a03940a080a5286e442a072c6b105de26e4072879d0af64baa04ec1c109da063c09d809c81cb1b3c36986250706252a055c085018a1aac185807b01550336062808500f60394355830b01570334b3980aa81cb0314970807b04ce039418b85e1043a094ca7c40e5818a079a05cc10b0171031611580e5021206c4062410980f61a3c4af8081037605f40ca816b0e6e4d8409b40c582120394347822b010a0454354924700f61abc3be80c5017204ae03f813b012902e605c94a30bc1031692386a90de21f54357877d211e0c7c1848225017217140628094822b0424072808500f6491c11586a90d1e257c35881150da60e0c94b86b127a2029208ac07b0e6e08ac35486b50af6404c06e84730c3618541308625041206340ba814103e63b540604109a48e01ec07940e5a48e01ec07280f381f2059a072c22b0d52491c042807b0d6a03940409053044a17042fa80f302ea4a5c0ea94e081e7414c11285c10bea09941c181270c4a04340bc40e584561aa49238085105a06c411d408580f6076c07281f5010a09c406d80f30456187c57480ffa2c2063a079c1f50d5a033405595bb0eea1e5c30f938900e903661468ddc813f1a3c04f40cd82ee0a5c574408583b61ad406681db010a05ac06d408583b608bc112868f0c3611cc0fa80e525c201ec358808504a2094c04fc9610ce1021685187750f2e1dcc87990890d1e02142bd86d3070626b48818178810b481c2a78173009901ee0cb82410aee000c04f807b010a08e406d80e501b2185c30d863708e6343c2e28225214606c48ba40e58c3e05f206cc08500f615dc0cb823903b6098400180db01b20e0c13592e100e21a3c35882b112e5036e30f80ae81b3472c3c08797076d02ae00e8297031d021603d861f0aee01ec04f8003032e02bc11c830b020205f41c381db125a09848e595250f02083a03dc57504821aa4923882d000602ac072851100f6041c0b3819513360c2c82980db0cd208941368681016901ee1208575248e027c03d80ab000602140f386a9070e036414b8086810b1aa4357879f0d6a02141da80fd010e051c1758265025d0396923809f0006090404a80f501920e1c04240ab8aea090435492470d5e1e7c358868f0156039407a801d009e10c488140e58aea090435480ab248e20b4844809f240e11cc51380e5133605540f491fa81cb1aa484a40ab80e215d412086a9248e20b4844809f00f602ac90384730c2a4b8431c863712e502ae276801c80f715d412086a9248e1abc3cf882d21e6000c2bb86b50d620624057817d02f6414c112807b02021a3c055826502120e0c0ef86d10c4a01d408685fb016b464c01840ab8aee062400180af040e414a03dd05306161ad4a75911b00f609fc0c640858d5220b47f585170cba021204fc09f0aea09042bb80ab02f615f40c140ab8c3e1ac42bd868f0da60e0c923857504821aa400186b5015602d42be899b023e099402040b584821aa400186b503320694132808281571aa4357877d105a43cc055857d133608dc0b0813f04fe400a055c199010601bc1778450813f15d40d78240810b0374ab786c280db09a400a865480070de4187806d06e209841b6838327ce000c04286750d52001c94b86a90c42205c3b6811480db05c400180850d523c04079800700da03ac07280e70156160c043809f020d01b60368f01029d01b678080eb03ae) (ReplayFast.packedGroup 6 0x1e2409e803e801f003c923803d0072001c00f8009000a4b840178095008600c40d286a70ff220fc99c857b0c4e0884011808f1c52026403c40438d4e361437c837f00f624b403c82f300da182c0a691931c5202fc1508168805f007c004802f001e00f41c386be801f00e400f800900f606347ff800f0dc900f601c801f001204dc038807b2aaa3ffa01cc0030072059c0498194807300e43538677000a53b201cc00302c6057c9e9879f0d4e0014048401f8006007c0ec803d248e00e40218167010e01ac1c39296808700f401c801f000a18ec3cb8043020e26e40974043807a001400f863b0f2e414c00181d9248e20b487992d900960c2c01c803f04aa4f4c02b403f826e046ca75806521e900e600f9247007a001401c802e807b000c04a801f0272000c0ca80a505de058c0ec803d00f24d9c1348042807b19d407e8031058a01e200fc003007a065400f837f2ce2000c0f3401fa48e0014052801f29d900f601e80ab06fe027201ec03d000a414a01ec005248e00e401e803f0d660894355924700924a5c1c193470c4a2174a704049a48e001435587f90f2e00fc3598039044a016403481d7220609a41c18f99009100fe00292470d561fe43cb8039044a59c401f89b9164201668c991b4807f491c0028039007b024c09b40398d5600fa00fc6a90246079a00dc22702f1005e0998262801b096430a861b05b201742e280dd09764a7c001815c800b4b8400285a7001a00f410f8139002e07d400d81e7234a06c4971928b047608943b98036803749c402e8259003e185430d80590072091c0988187025219c400d868f265500f600285a7028900de851812b063d005e9388033006e08b4137861b04b2098c5a591b4801b00142d3862103b62c8410688e2800b1884002800d027e003e0f88070801b000c30f813901fe042c08080db2a4205f4496838704c200348e581f4801b05f43c08072800b4b84006800f06f607d400b81f5001e003430f818f02162ba401e800522c202bc10a860b03ed005e10f91ff00fa0072007c00d0c42076c09f85730e5e188405281f503b605040ba806f22c2096471c808e801b1884356800d03b605040079367011e039a007c621001a04fc018862103b608440fa81f30d5a039c007812f0d1e257c9fd801728a609ec3088ed2801f1a1435c862713da11cc12c93c30b064e1a006c1f525c200340728075001e018403ec177023e00ee01d916100b901d6072861f0202063c06d8ae902fa56ec3ba80738f2e02f488d4061a5c20394020800f0ae6018403f8081038e01dc185807500e6185430d862504c254942c1805280eb08940e788c480e70e1c94585c52506084c15a87970499018607292e1007603f4039861b047a11cc09d807d25fe0182039d2e1007604ec288807308e601f411285c507ea148403a87d080fb0c7c3b98075a1124f0c0d24073a5c200ec30a862500c20fd490285c480c304ec28885210fa21f647f5877d0636069432f943a80b310149029488808315cc93882590896185430d826f003e01040c98249007101062b98247030e04a4a6980b1003500ee93895bb22c21dcc12c90f30c360984137924902e2007e096825d048e00e2007c0e5019203d4026809503720c2c02782f3220600ec3cb81730f0209645e994ea801b0024347821f001a048c2b9918f0362071c007804101ea0254027823b0ee61e54851801f2205010609186db0386023c0d2401f870608943cc91b4801f0aac945400d8012087c970801d033600840bb800f023e143c3bd91610fae09642908a270c360fd4137800d048e092414f400f80420ada006c05d04b2171414892cf0975002e0ba825502f1002600685a700160024355800d052e01f4006c01f001e06ac00681510082053c0384041803e002402080ff00424b62007c009003e010433b800f02f6003435591df00b2066c28980850476071c35b4059801a003c00f80090d56266c020867702f6477c87980ff20a6089402c80310d6609941c1868f02aa002435580ff0bf6043431285c50c2a581c36b4059801201041a680ff0c62185c130826b046e48b41c181c7208a074c7a788cd10ed007e36d800d04660164006800f00c2071c00481230d5603fc0d8823b00e5003e00692e106f64374038400d801e003403a8009069a03fc09181c922021de43b9877b0eda1be484487452c5a00c41228ec925da18942bd801f053a067c0bc805305da089c2fd94cf2846124c14c401f95d204d40c1400d80820724122800d003d003e00781ad008200241a68061038a0e02007c00f00eb04fc059800901fe414a007c00900ea003c049c25500ad003e07f80750cee00243559053044a081c2e080ad001d01d600486ab01fe04dc0c680ad20a608942e085f5021a01a2030c6db018a1ada00fc68f0e6e068a008c663052a0c62004c01f002200240c6818900ea018433194470eea1e5c9c480eb02f9018600481890cee0634075815b02f90026075800300120bfc030800d28e603ca030c06100120bfc33b8093044e015c0fc815b0e6e35d2049c061044a03fc09b806901261aa4091885d013d024e33b8e3680c3002417f80ff014636246c38061036e07cc17f8d891b0e018440b86f90eda29dc14c81790142024c05a806c80c301ac53b806081470e9c17f80090406030c01880cb00d6))) (q (ReplayFast.packedGroup 6 0xa0400f409d80e216ec2ba866d009202cc021809c811700b40458048811f023c0138f88811f006c00ec08f04ea0072045c0430115001e33a8677000d02f614080271c09002e0058281004e3862014c6770019000e0148002817708fc001405b80b6000a00dc01b162102d600d92b6816703ec001408d811a000a058c01b024902be06f8002815b3ba400140ab80364b52052c01b0695028e00d94c08143006c8a6409f80364f3a04ec01b28c9026e00d91f28133006c97240978036164204ac01b23f1024e00d8ffa81234abc00140898036560a043d5ed00050216af780028107575c001402580360092040c01b1f6501fe00d8a3c80fb4cfc001407b80361b1a03cd049000501de835800280eb1a7400140738d36000a038c6df000501be34c800280db1a24001406b80362192034c01b01e9018e00d8aa480c3006c102405d803628e202cc01b13c1015e00d8a4080a7006c523404f8036290a026c6090005012e351800280931a84001404780362ea2022c01b140d010e1a380028083183c001403f9eba000a00bc7590005003e00d86b901ea005c00e800f00860084448803f15d6187c31082f315c62a9c10f8abf0082160c7134043801e005c00e800303e215d436f86211ffe2832007c01b0006005c00e800f008600040f8834b0aea1b7c07d869d0b762d842fa90788087006c001800103e20d2c36f80f505e6539434e400f8036000c00b801d001e03d433b86a7007e033c13491fa807f008454c40178006003c3538001068e005c1c18223007a006c07a867705e64a5c2288a0d0c3e04e452c4017800600041a3800f002e00f601089e4802f006c00183470d1603d4353822310e20bcc01e860f14ca1a749ec86b305360c4c1b68229138a06140a68016807b006c07a867704d2003408c8a590272283201ac01b010500c600d9218801f000c000834700cd001e0108ab28003000c81580030002001c3078fbc800f000c007809b000217d4835868b086a00c400388e3006a0c4c338400f8006003c21a80030c1e0002016c68b0005003e007830f006249b4007c00f002340ac001400f9e4a006c01b958d1f460a6c1a78f8100360a6c11180631f1600441c38083003600dc07a852b148100060018a4d005a000401e8e06800300b400780430002011401f8f50808b00b421580e30e31010e0018971086900fe7aa8e8b1b3200fc08880471f1500fe016942f011100b67d8828d1c0e3d540018289051a381c076902b1f523a2cb3c8fbd1f52488c7c58d9901c251847df8103066e0004968802c801f00fc0078fb0807f00e401f81bf1c0d00fe01c803d851642cc7d44039949a000a007c28d01da381cad78fa8800f003c0034037a15e000a018c01b024a483a011c18529510086010802300064e6c00e8275251e000a017c4350005008e01780210046007400d80030cee03d411193890f2e1e7c3ba82750c1e4abc2e08a59044a522ca9a40238036000c017867701ea00840148871044629bc35380cf001a29640118621141a087c14d8041070e4d3a011c01b000603d433b802914de1a9c0068269212e54a405d8022801b09a430f800c805f019c001939b003a4a3c8df402180422d6a011c01b000603d4b118a6f14d629641c382c5008a0a6c1bb8a0c8043000c010801d27362992010c01b000603d417993890f361be401085f50c1e18248d0828302420d1c329902b0c4e34ca010c003086a299200fce191c2a15246ec401ba13a000a00ac0d11bb9003e0078df9150d003e2c1800e80230bcc523400f8afe29ca006c01523f5002e7e9828d1c410026001869d0d120862003c3911f750016069825902fe257407780f68007000c0fd8301000a002c006812b0012001a005c0eb000500260fd8002800b19dc00286ab06160024357877d0636003400181c9004100260048005001a1aac18580f1001614acb3980528017013408281a88013003433b8005001e15ec0018009001604242d381b10e0a4b8a005c00d0016003433b80050d561abc3be830b069a00dcb398292801f4bb4001400d822a000a003c00525b2079a001c00d000e000c04080f5000a003c08386a701ad003e0048083001e1aa4091852b1335003e91e8023011d003600180070cee001400f801b001a03940ec86af0efa00da006c01b003e003c0038003000a00bc03b812f018248f417783f50d5200440068100805f000c00d8005000e003c33b86a70d5e48f43cf8030803700140018007001e089401785c507ea030400d80c6805f007c0038003000a03940ec802f00ee071c10d402f800e19dc002801f01ca0764357877d001e04ec41987d7012d007e001801f005e1aa409192e2805f000c00f80070cee0014357879f005e00c64dc8174805f22e400f80030012071c7128177000e19dc00286af0efa003c01b826d00470894945401f800e003c002813b018250941fa801f25e206da00fc13b00121aa412c805d097602840d0400f803e003c0728292803f007c00780070cee001401180e90191008e33b800511720504a1886631f3e0c62007c007012a003c00fc2f3009d003e33b80052b4d001e0af81670cea03e4001c01f0012001c00280c9001e04bc00180fd010e09540a3400f8396039408381d922c60242003c039000e1a9c0029247001e02940a0806b0616024484790530f3e) (q (ReplayFast.packedGroup 5 0x88c00d86a700ce0194228829b07060c3c1bc802500020c0c1b592932a9a16fc2e080130bd24d7a010c223000a019c2e082252942007e072829a800b001400a80e500a6019c14d802d010601ac034801f00ba04e401d8058803f015c3538296800b011400a80532c46088c1628005009d007603880d48003016c000401b814a000200cc043000100460398000801700845534005809a0004002806d00ea01c402180610272000400c806d00ea01c40218061000a028c000806d00ea01c4021801108de108423886b301321ac4acb8087045e253c5a5800b048e42440de8af92266186a00cc00100da01d40388043010201840028139010e01f411791b7016e4832007c00f14dd0016000806d00ea01c40218949000201b403a8071008601840088089000a02dc8f3846f08da028c08b84a32296102401889892b363c7430d4005800201b403a8071007e010c040918500c2022405a86b30d621084987801900663be48e6802b04c6025c121800503a2008c03d4019881608c404340158002010c01f804100062522004c00100860182003c06704fa001c111800905d605249158d7d02c9002600380690446019c00480570006014c3538164801314ac01a40078012005439c89dd00ce089c175827d000e48ac50285fb058a27c405d8d8900ce005439c89dd000e085c162825513e202bc14d401580022774175885304fa02945028067044e021c8589239009a02b403e913926d627c46e186a7118a479c14d80790d66017a008d19121da027a004c09500cd0006016804b008200b402480370012028404d80110002007c8db80bc8023028402a4009802a052c80f801500121404000814b004e04747d38f871dc2191c0174009802a3d540088009003a0064013801b1c5a000200ed04f1f99006e7aa802701da0a240008fad1f563e1c08990df0a46142400d84d527ee12ea00cc01500123e9c7c4811d0002052c81680511d86007428f8ecb00690026008900f2cf24cac00440158072005400080190431005600896170a02005425181a70c29015608890211eaa02aa017c11d1f5d006600f80270032033200fc11d0502380a00ac0151c0a0a2c7d3401581da0a347014009acf259ecad7802f007216f407191a300120004047805504021acc045400b826604c43384009801205b40878077203e054a004c037001201bc005807101661794004800b00e216ec1158573014e41d400a400980e2002200ac06f0ce2452c131400b80e216ec2ba8573013a19b4024816d014e08ac0058d0f0086024a005c09d00e216ec2ba822b0ae6029c005907501b2007c00a80b9051a15247e7401f804e) (ReplayFast.packedGroup 4 0x9003200340018001009a004c0028007009e2a2c179800f0022298400e813905361ce40054011800e00340018001009a2a2c3538013009e00a4002400f800e000c54586a70026001402782f30cee28543109430801b0004026800700322a0c00c91a0801745a488d40078032001c004807e800f006400a800b000a001c0048011002e04e452f8501001e09b40068a86802f00f48d389ea802300240429682801b4de41c3801e8017001c00c8009002a547c00a81970b92055c15f829a800f001400880070022004c005800d00c604ec00c8015002e189c023400d8022003400c89de801b0024008800b2456004c2e486770276006400a814900c20bcc6be8a190c4e003475f8a0b254e023475d828d1b71004600a8019002228640098005044e188400d80130ef20c643319288803700042fa876d0df205ba008c0050022189c35380130cee006c00085f500320bcc054838705364d04a7a9528803700042fa86270d4e004c33b801924d6011200bc013002e089c0224017800217d400982c30089004600880008027006403340078032001a004c0410001001600c82228003006400b801500022a1c537852b14f1000601080090162001400a800129ea02444a44001ac46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37240 : (runProg 6 (evenMask 217) (s37240,get4 s37240 0) p37240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z805 80),(R (R Z4761 u12 12) u84 84),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1738 u50 50),(R Z5344 u90 90),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u56 Z2684 56),Z6837,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4047 u12 12),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1079,(R Z4882 u12 12),Z1079,Z1079⟩,⟨Z1902,(R Z5557 u107 107),Z1902,Z1902⟩,⟨(R u57 Z3029 57),Z6985,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4279 u90 90) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5040,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),Z5707,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3353,Z7284,Z3353,Z3353⟩⟩,⟨⟨Z631,(R Z4560 u106 106),Z631,Z631⟩,⟨(R Z1547 u90 90),(R Z5195 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2407,Z6247,Z2407,Z2407⟩,⟨Z3591,(R Z7647 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4790 u12 12) u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,(R Z5371 u90 90),Z1794,Z1794⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6875,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z247,Z4115,Z247,Z247⟩,⟨Z1108,(R Z4919 u84 84),Z1108,Z1108⟩,⟨(R Z1950 u46 46),Z5597,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7026,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z4391,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1368 91),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2161 u46 46),Z5733,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3413,Z7350,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4602 u107 107),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1589,(R Z5237 u106 106),Z1589,Z1589⟩,⟨Z2451,Z6661,Z2451,Z2451⟩,⟨Z3620,(R Z7735 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z954 91),(R Z4831 u12 12),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1828,(R Z5396 u90 90),Z1828,Z1828⟩,⟨(R u56 Z2882 56),Z6900,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z297,(R Z4164 u84 84),Z297,Z297⟩,⟨(R u7 Z1141 7),(R Z4970 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z5630,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3234 u64 64),(R Z7128 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z467,Z4440,Z467,Z467⟩,⟨(R u91 Z1393 91),(R Z5119 u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5773 u106 106),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3454,Z7490,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z716 7),Z4647,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,Z5263,Z1637,Z1637⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z6743,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3671,(R Z7766 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3995 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z4854 u12 12),Z1023,Z1023⟩,⟨Z1856,Z5530,Z1856,Z1856⟩,⟨(R u57 Z2943 57),Z6930,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4227,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,Z5001,Z1177,Z1177⟩,⟨(R u71 Z2019 71),(R Z5667 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),Z7204,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z573 80),Z4506,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1481,(R (R Z5152 u84 84) u106 106),Z1481,Z1481⟩,⟨Z2336,Z5830,Z2336,Z2336⟩,⟨Z3519,(R Z7588 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z785 80),(R Z4738 u12 12),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u1 Z1672 1),Z5291,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,Z6795,Z2649,Z2649⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z809 80),(R Z4772 u12 12),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1751,(R (R Z5353 u90 90) u106 106),Z1751,Z1751⟩,⟨(R u114 Z2694 114),(R Z6845 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4059 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1089,(R Z4896 u12 12),Z1089,Z1089⟩,⟨(R u117 Z1911 117),Z5565,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z3046 121),(R Z6995 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4294 u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,(R Z5059 u84 84),Z1235,Z1235⟩,⟨(R Z2081 u120 120),(R Z5712 u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3372,Z7314,Z3372,Z3372⟩⟩,⟨⟨Z641,(R Z4570 u106 106),Z641,Z641⟩,⟨(R Z1574 u27 27),(R (R Z5199 u90 90) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2422,Z6359,Z2422,Z2422⟩,⟨Z3596,(R Z7690 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z885,(R (R Z4797 u12 12) u90 90),Z885,Z885⟩,⟨(R Z1815 u107 107),(R (R Z5375 u90 90) u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2832 56),Z6887,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z270,(R (R Z4128 u84 84) u90 90),Z270,Z270⟩,⟨Z1116,(R Z4928 u107 107),Z1116,Z1116⟩,⟨Z1955,(R (R Z5608 u106 106) u107 107),Z1955,Z1955⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7035,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4416,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1375 91),(R (R Z5086 u84 84) u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2207,Z5752,Z2207,Z2207⟩,⟨Z3424,(R Z7360 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z682 80),(R Z4615 u107 107),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1594,Z5246,Z1594,Z1594⟩,⟨(R u44 Z2459 44),Z6717,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3637,(R Z7743 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3903 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R Z4838 u12 12),Z971,Z971⟩,⟨(R u44 Z1833 44),(R Z5410 u90 90),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2890 56),Z6911,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4182 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z4979,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z5637,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3254,Z7145,Z3254,Z3254⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4451,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1439,(R (R Z5129 u84 84) u107 107),Z1439,Z1439⟩,⟨Z2310,(R Z5789 u107 107),Z2310,Z2310⟩,⟨Z3489,Z7505,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z723 7),Z4667,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1642 80),(R Z5269 u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2613,Z6751,Z2613,Z2613⟩,⟨Z3689,Z7800,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4004 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z4861 u12 12) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1865 u108 108),Z5534,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2948 57),Z6957,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4248,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1191 56),Z5010,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2030,(R Z5673 u107 107),Z2030,Z2030⟩,⟨Z3318,Z7220,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z583 80),(R Z4519 u107 107),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1490,(R (R Z5158 u84 84) u107 107),Z1490,Z1490⟩,⟨(R Z2345 u125 125),Z5852,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3528,(R Z7592 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u80 Z791 80),(R Z4743 u12 12),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u65 Z1692 65),(R Z5328 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z6804,Z2659,Z2659⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z4776 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z5358 u90 90),Z1765,Z1765⟩,⟨(R (R Z2717 u84 84) u120 120),Z6858,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4084 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z4905 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1925,Z5586,Z1925,Z1925⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7004,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4308 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5064 u84 84) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2089 57),(R Z5718 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3380,(R Z7333 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z649,(R Z4584 u106 106),Z649,Z649⟩,⟨(R u91 Z1580 91),(R Z5207 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2430,(R Z6495 u28 28),Z2430,Z2430⟩,⟨Z3611,(R Z7696 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4817 u12 12) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,(R (R Z5382 u90 90) u107 107),Z1819,Z1819⟩,⟨(R u117 Z2862 117),(R Z6891 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z289,(R Z4142 u84 84),Z289,Z289⟩,⟨(R Z1126 u118 118),(R Z4941 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1963,(R Z5615 u106 106),Z1963,Z1963⟩,⟨(R u126 Z3202 126),(R Z7085 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4429 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),(R (R Z5105 u84 84) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2247 44),(R (R Z5759 u106 106) u107 107),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3430,Z7372,Z3430,Z3430⟩⟩,⟨⟨Z687,(R Z4620 u107 107),Z687,Z687⟩,⟨Z1603,Z5250,Z1603,Z1603⟩,⟨Z2488,Z6724,Z2488,Z2488⟩,⟨Z3645,(R Z7749 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3975 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,(R Z4842 u12 12),Z977,Z977⟩,⟨Z1837,(R Z5512 u107 107),Z1837,Z1837⟩,⟨(R (R u56 Z2902 56) u64 64),Z6920,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4191 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),Z4984,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R Z5654 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3259 u125 125),Z7155,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4467,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1469 u30 30),(R (R Z5138 u84 84) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2320 u46 46),(R Z5797 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3500,(R Z7526 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4702,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1649 80),(R Z5277 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2630,Z6757,Z2630,Z2630⟩,⟨Z3707,Z7821,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4012 u12 12) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1058 117),(R (R Z4868 u12 12) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1870 u108 108),(R Z5543 u106 106),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z6969,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4263 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1198 56),(R Z5021 u107 107),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2052,Z5680,Z2052,Z2052⟩,⟨Z3323,(R Z7250 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z599,Z4535,Z599,Z599⟩,⟨(R Z1498 u125 125),(R Z5165 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2384 126),Z6031,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,Z7605,Z3534,Z3534⟩⟩,⟨⟨(R u80 Z797 80),(R Z4750 u12 12),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u65 Z1703 65),(R Z5332 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u113 113),Z6813,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4783 u12 12),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R (R Z5364 u90 90) u107 107),Z1789,Z1789⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6866,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4092,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z4911 u84 84) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1943,Z5590,Z1943,Z1943⟩,⟨Z3106,Z7019,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z370 71),Z4374,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5072 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z5725,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,Z7340,Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z4591 u107 107),Z657,Z657⟩,⟨(R u91 Z1584 91),Z5227,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2441,(R Z6551 u28 28),Z2441,Z2441⟩,⟨Z3616,Z7713,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,(R Z4827 u12 12),Z940,Z940⟩,⟨Z1824,(R (R Z5389 u90 90) u107 107),Z1824,Z1824⟩,⟨(R u117 Z2866 117),Z6895,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z293,(R (R Z4154 u84 84) u107 107),Z293,Z293⟩,⟨(R u7 Z1132 7),(R Z4950 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1974 u118 118),(R Z5620 u107 107),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3211,Z7105,Z3211,Z3211⟩⟩,⟨⟨Z446,(R Z4434 u107 107),Z446,Z446⟩,⟨(R u91 Z1389 91),(R Z5114 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2254 44),(R Z5766 u106 106),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3447,Z7389,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z692 80),Z4642,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5258 u106 106),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u80 Z2500 80),Z6737,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3661,(R Z7757 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3983 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,(R (R Z4849 u12 12) u106 106),Z986,Z986⟩,⟨Z1848,(R Z5522 u106 106),Z1848,Z1848⟩,⟨(R u57 Z2938 57),Z6925,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4215 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z4991,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z5662,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3291 126),Z7170,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4480 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1475,(R Z5147 u84 84),Z1475,Z1475⟩,⟨Z2328,(R Z5810 u107 107),Z2328,Z2328⟩,⟨Z3506,(R Z7568 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),Z4730,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,(R Z5284 u107 107),Z1654,Z1654⟩,⟨Z2638,Z6772,Z2638,Z2638⟩,⟨Z3715,Z7830,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4030 u12 12),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u117 Z1067 117),(R (R Z4875 u12 12) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1895 u53 53),(R Z5550 u106 106),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z3018,Z6975,Z3018,Z3018⟩⟩,⟨⟨Z334,(R Z4271 u90 90),Z334,Z334⟩,⟨Z1210,(R Z5028 u107 107),Z1210,Z1210⟩,⟨Z2067,Z5688,Z2067,Z2067⟩,⟨Z3335,Z7273,Z3335,Z3335⟩⟩,⟨⟨Z621,(R (R Z4554 u106 106) u107 107),Z621,Z621⟩,⟨(R u126 Z1536 126),(R Z5176 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2396 u106 106),Z6097,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3568,Z7625,Z3568,Z3568⟩⟩,⟨⟨(R u80 Z801 80),(R (R Z4755 u12 12) u84 84),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1734,(R Z5340 u90 90),Z1734,Z1734⟩,⟨(R u56 Z2672 56),(R Z6829 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z806 80),(R (R Z4766 u12 12) u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u114 Z1741 114),(R Z5345 u90 90),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u56 Z2685 56),(R Z6840 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z185,(R Z4051 u84 84),Z185,Z185⟩,⟨Z1082,(R Z4884 u12 12),Z1082,Z1082⟩,⟨(R u117 Z1903 117),(R Z5558 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3030 57),Z6986,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4283 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1232 u120 120),Z5049,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2078,(R (R Z5708 u106 106) u107 107),Z2078,Z2078⟩,⟨Z3355,Z7290,Z3355,Z3355⟩⟩,⟨⟨Z632,(R Z4562 u106 106),Z632,Z632⟩,⟨Z1553,(R Z5196 u90 90),Z1553,Z1553⟩,⟨Z2413,Z6269,Z2413,Z2413⟩,⟨Z3593,(R Z7649 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z859 u113 113),(R (R Z4791 u12 12) u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1797,(R Z5372 u90 90),Z1797,Z1797⟩,⟨(R u62 Z2792 62),Z6876,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z267,Z4119,Z267,Z267⟩,⟨Z1110,(R Z4920 u84 84),Z1110,Z1110⟩,⟨Z1951,(R Z5598 u106 106),Z1951,Z1951⟩,⟨(R (R Z3121 u108 108) u122 122),Z7028,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z4403,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1369 91),(R (R Z5080 u84 84) u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u44 Z2194 44),Z5736,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3415,(R Z7356 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z679 80),(R Z4603 u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u91 Z1590 91),(R Z5238 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2452 u107 107),Z6677,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3632,(R Z7736 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z958 91),(R Z4833 u12 12),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u44 Z1829 44),(R Z5398 u90 90),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2884 56),Z6905,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z298,(R Z4170 u84 84),Z298,Z298⟩,⟨(R u7 Z1143 7),Z4971,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z5631,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3235 u64 64),(R Z7130 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z477,Z4442,Z477,Z477⟩,⟨(R u91 Z1426 91),(R Z5120 u84 84),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5781 u106 106),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3455,(R Z7491 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z719 7),Z4654,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1638 80),Z5266,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6745,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3672,Z7769,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,(R Z3999 u12 12),Z88,Z88⟩,⟨Z1044,(R Z4857 u12 12),Z1044,Z1044⟩,⟨Z1857,Z5531,Z1857,Z1857⟩,⟨(R u57 Z2944 57),Z6931,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4235,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5002 u106 106),Z1182,Z1182⟩,⟨(R u71 Z2021 71),(R Z5670 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),Z7208,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z574,Z4508,Z574,Z574⟩,⟨Z1484,(R (R Z5155 u84 84) u106 106),Z1484,Z1484⟩,⟨Z2339,Z5837,Z2339,Z2339⟩,⟨Z3521,(R Z7589 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u80 Z787 80),(R Z4739 u12 12),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u1 Z1674 1),Z5296,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2656,(R Z6796 u28 28),Z2656,Z2656⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z810 80),(R Z4773 u12 12),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u114 Z1754 114),(R (R Z5354 u90 90) u107 107),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u114 Z2695 114),(R Z6846 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R Z191 u84 84),Z4067,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1092,(R Z4897 u12 12),Z1092,Z1092⟩,⟨(R u117 Z1914 117),Z5570,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6996 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4295 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5060 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u120 120),(R Z5715 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3373,Z7320,Z3373,Z3373⟩⟩,⟨⟨Z644,(R Z4571 u106 106),Z644,Z644⟩,⟨Z1577,(R Z5200 u90 90),Z1577,Z1577⟩,⟨Z2423,(R Z6363 u28 28),Z2423,Z2423⟩,⟨Z3606,(R Z7692 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u50 50),(R (R Z4798 u12 12) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1816 u107 107),(R (R Z5377 u90 90) u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2833 56),Z6888,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z272,(R Z4135 u84 84),Z272,Z272⟩,⟨Z1119,Z4929,Z1119,Z1119⟩,⟨Z1957,(R Z5609 u106 106),Z1957,Z1957⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7046,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4419,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1376 91),(R (R Z5087 u84 84) u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u44 Z2243 44),(R (R Z5753 u106 106) u107 107),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3425,(R Z7361 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z683,(R Z4616 u107 107),Z683,Z683⟩,⟨Z1595,Z5247,Z1595,Z1595⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6718,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3641,(R Z7745 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3939 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R (R Z4839 u12 12) u106 106),Z973,Z973⟩,⟨Z1834,(R Z5417 u90 90),Z1834,Z1834⟩,⟨(R u56 Z2897 56),Z6914,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4183 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R Z4981 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z5645,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3255,Z7146,Z3255,Z3255⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4462,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5130 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2316 u46 46),(R Z5791 u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3491,(R Z7512 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),Z4668,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1643,(R Z5270 u106 106),Z1643,Z1643⟩,⟨Z2619,Z6753,Z2619,Z2619⟩,⟨Z3690,Z7801,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4006 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4863 u12 12) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1866 u108 108),Z5535,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2956 121),(R Z6961 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4251,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R (R Z5012 u106 106) u107 107),Z1193,Z1193⟩,⟨(R u56 Z2042 56),(R Z5675 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3319,Z7224,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z584 80),Z4523,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1495 u125 125),(R (R Z5160 u84 84) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2346 u125 125),Z5868,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3530,(R Z7594 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u80 Z794 80),(R Z4744 u12 12),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1694 65),(R Z5329 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u113 113),Z6807,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4777 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R Z5361 u90 90),Z1773,Z1773⟩,⟨(R u117 Z2761 117),Z6861,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1099,(R Z4907 u84 84),Z1099,Z1099⟩,⟨Z1928,Z5587,Z1928,Z1928⟩,⟨Z3071,Z7006,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),(R Z4311 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5065 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2095 57),(R Z5720 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,Z7334,Z3382,Z3382⟩⟩,⟨⟨Z650,(R Z4586 u106 106),Z650,Z650⟩,⟨Z1581,Z5223,Z1581,Z1581⟩,⟨Z2431,Z6505,Z2431,Z2431⟩,⟨Z3613,Z7698,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z4819 u12 12),Z917,Z917⟩,⟨(R u44 Z1820 44),(R (R Z5383 u90 90) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u117 Z2863 117),Z6892,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z290,(R Z4146 u84 84),Z290,Z290⟩,⟨(R Z1127 u118 118),(R (R Z4942 u90 90) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1968,(R Z5616 u106 106),Z1968,Z1968⟩,⟨(R u126 Z3203 126),Z7096,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4430 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),(R Z5107 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2248 44),(R (R Z5760 u106 106) u107 107),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3441,Z7378,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z689 80),Z4623,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1606,Z5251,Z1606,Z1606⟩,⟨(R u80 Z2489 80),Z6729,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3647,(R Z7751 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3976 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,(R Z4844 u12 12),Z980,Z980⟩,⟨(R u44 Z1838 44),Z5513,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6921,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4199,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z4986,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z5655,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3260 u125 125),Z7156,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4477 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1470 u30 30),(R Z5140 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2323,(R Z5800 u107 107),Z2323,Z2323⟩,⟨Z3501,(R Z7529 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4703,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1650,(R Z5278 u107 107),Z1650,Z1650⟩,⟨Z2632,Z6759,Z2632,Z2632⟩,⟨Z3708,Z7824,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4014 u12 12) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,(R (R Z4869 u12 12) u107 107),Z1060,Z1060⟩,⟨Z1871,(R Z5544 u106 106),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6971,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4264 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1200 56),(R Z5022 u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2057,Z5682,Z2057,Z2057⟩,⟨Z3326,(R Z7254 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z609,Z4546,Z609,Z609⟩,⟨(R Z1499 u125 125),(R Z5167 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),Z6057,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3563,Z7613,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4751 u12 12) u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1706 u113 113),(R Z5333 u90 90),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2665 u113 113),Z6816,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z4787 u12 12) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z5365 u90 90),Z1790,Z1790⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z6867,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4095,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z4913 u84 84),Z1103,Z1103⟩,⟨(R Z1945 u46 46),Z5591,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3115,Z7020,Z3115,Z3115⟩⟩,⟨⟨Z387,Z4379,Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5075 u84 84) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z5727,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,(R Z7343 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4594 u107 107),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u91 Z1585 91),Z5230,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2448 u107 107),Z6633,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3617,Z7715,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨(R Z941 u27 27),(R (R Z4828 u12 12) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1825,(R Z5390 u90 90),Z1825,Z1825⟩,⟨Z2868,Z6896,Z2868,Z2868⟩⟩,⟨⟨Z294,(R (R Z4155 u84 84) u107 107),Z294,Z294⟩,⟨(R u7 Z1135 7),(R Z4951 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u118 118),(R Z5623 u107 107),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3231,Z7121,Z3231,Z3231⟩⟩,⟨⟨Z459,(R Z4435 u107 107),Z459,Z459⟩,⟨(R u91 Z1390 91),(R Z5116 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2256 44),(R Z5767 u106 106),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3449,Z7390,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z693 80),Z4643,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5259 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),(R Z6738 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3663,(R Z7760 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3986 u12 12) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R (R Z4850 u12 12) u107 107),Z989,Z989⟩,⟨Z1850,(R Z5523 u107 107),Z1850,Z1850⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4218 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z4993 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),(R (R Z5663 u106 106) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3293 126),Z7172,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u91 Z522 91),Z4486,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1476,(R (R (R Z5148 u84 84) u106 106) u107 107),Z1476,Z1476⟩,⟨Z2330,(R Z5816 u107 107),Z2330,Z2330⟩,⟨Z3510,(R Z7578 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z748 71),Z4731,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5285,Z1659,Z1659⟩,⟨Z2645,Z6773,Z2645,Z2645⟩,⟨Z3725,Z7832,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4042 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1070,(R Z4876 u12 12),Z1070,Z1070⟩,⟨(R Z1897 u53 53),(R Z5551 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3019 57),Z6976,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4274 u90 90) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z5029,Z1222,Z1222⟩,⟨Z2069,Z5691,Z2069,Z2069⟩,⟨Z3341,Z7275,Z3341,Z3341⟩⟩,⟨⟨Z625,(R (R Z4555 u106 106) u107 107),Z625,Z625⟩,⟨(R u126 Z1541 126),(R Z5177 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,Z6099,Z2401,Z2401⟩,⟨Z3569,Z7626,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z802 80),(R (R Z4756 u12 12) u84 84),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1735 u50 50),(R Z5341 u90 90),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u56 Z2673 56),Z6831,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z807 80),(R (R Z4768 u12 12) u90 90),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u114 Z1744 114),(R Z5350 u90 90),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2686,(R Z6841 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R Z188 u84 84),(R Z4052 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1083,(R Z4887 u12 12),Z1083,Z1083⟩,⟨(R u117 Z1905 117),Z5561,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3032 57),Z6987,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4284 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5056,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R Z5709 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3357,Z7292,Z3357,Z3357⟩⟩,⟨⟨Z635,(R Z4563 u106 106),Z635,Z635⟩,⟨Z1555,(R Z5197 u90 90),Z1555,Z1555⟩,⟨Z2415,Z6273,Z2415,Z2415⟩,⟨Z3594,(R Z7650 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,(R (R Z4792 u12 12) u90 90),Z864,Z864⟩,⟨(R Z1813 u107 107),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2825,Z6884,Z2825,Z2825⟩⟩,⟨⟨Z268,(R Z4123 u84 84),Z268,Z268⟩,⟨Z1113,Z4924,Z1113,Z1113⟩,⟨Z1952,(R Z5599 u107 107),Z1952,Z1952⟩,⟨(R (R Z3123 u108 108) u122 122),Z7030,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4414,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1372 91),(R (R Z5081 u84 84) u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u44 Z2196 44),Z5737,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3420,(R Z7357 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u80 Z680 80),(R Z4604 u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u91 Z1591 91),Z5239,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2453 u107 107),Z6683,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3633,(R Z7738 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z961 91),(R Z4836 u12 12),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1831,(R Z5401 u90 90),Z1831,Z1831⟩,⟨(R u56 Z2885 56),Z6908,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4171 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),Z4977,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z5633,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3245,(R Z7132 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R Z487 u90 90),Z4443,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u91 Z1427 91),(R Z5125 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z5782 u106 106),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3456,Z7494,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z720 7),Z4655,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1640 80),Z5267,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z6746,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3675,Z7780,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4000 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z4859 u12 12) u106 106) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1860,(R Z5532 u106 106),Z1860,Z1860⟩,⟨(R u57 Z2946 57),Z6946,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4246,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1183,(R Z5003 u107 107),Z1183,Z1183⟩,⟨(R u71 Z2022 71),(R Z5671 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3315 u120 120),Z7216,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 Z577 80),Z4510,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1485,(R (R Z5156 u84 84) u106 106),Z1485,Z1485⟩,⟨(R Z2342 u125 125),Z5845,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4741 u12 12) u106 106),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u1 Z1675 1),Z5305,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2657,Z6799,Z2657,Z2657⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R (R Z4774 u12 12) u106 106),Z811,Z811⟩,⟨(R u114 Z1757 114),(R Z5355 u90 90),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2700,Z6849,Z2700,Z2700⟩⟩,⟨⟨(R Z192 u84 84),Z4071,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1095,(R Z4903 u12 12),Z1095,Z1095⟩,⟨Z1919,Z5571,Z1919,Z1919⟩,⟨(R u121 Z3055 121),Z7002,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4306 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),(R Z5062 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R Z5716 u106 106),Z2083,Z2083⟩,⟨Z3375,(R Z7322 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z646,(R Z4582 u106 106),Z646,Z646⟩,⟨(R Z1578 u27 27),(R Z5201 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2426,(R Z6409 u28 28),Z2426,Z2426⟩,⟨Z3609,(R Z7694 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z897 114),(R Z4814 u12 12),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1817 u107 107),(R (R Z5380 u90 90) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2834 56),Z6889,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z287,(R Z4138 u84 84),Z287,Z287⟩,⟨(R Z1124 u118 118),Z4935,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1959,(R Z5610 u106 106),Z1959,Z1959⟩,⟨(R u62 Z3181 62),Z7063,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4422,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1377 91),(R Z5102 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u44 Z2244 44),(R (R Z5754 u106 106) u107 107),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3427,Z7365,Z3427,Z3427⟩⟩,⟨⟨Z684,(R Z4618 u107 107),Z684,Z684⟩,⟨(R u91 Z1597 91),(R Z5248 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2482,Z6719,Z2482,Z2482⟩,⟨Z3642,(R Z7746 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3955,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R (R Z4840 u12 12) u107 107),Z974,Z974⟩,⟨(R u44 Z1835 44),Z5509,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6916,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4186 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z4982 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z5652,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3257,Z7147,Z3257,Z3257⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4463,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1447,(R Z5131 u84 84),Z1447,Z1447⟩,⟨(R Z2318 u46 46),(R Z5794 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3495,Z7515,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4670,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1644 80),(R Z5275 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2620,(R Z6754 u28 28),Z2620,Z2620⟩,⟨Z3691,Z7810,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4010 u12 12) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R Z4866 u12 12) u106 106),Z1054,Z1054⟩,⟨(R Z1868 u108 108),Z5540,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2957 121),Z6964,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4259 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1195 56),(R Z5014 u106 106),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u56 Z2044 56),(R Z5678 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3321,Z7241,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z589 80),Z4526,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1496 u125 125),(R (R Z5163 u84 84) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2377 126),(R Z5991 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3531,(R Z7595 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z795 80),(R Z4746 u12 12),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u65 Z1698 65),(R (R Z5330 u90 90) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u113 113),(R Z6808 u28 28),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3832,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z828 1),(R Z4779 u12 12),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1787,(R Z5362 u90 90),Z1787,Z1787⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z6863,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u30 30),(R Z4908 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1931,(R Z5588 u106 106),Z1931,Z1931⟩,⟨(R (R Z3093 u28 28) u64 64),Z7016,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4312 u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1279 121),(R Z5066 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),(R Z5723 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3384,Z7337,Z3384,Z3384⟩⟩,⟨⟨Z651,(R Z4587 u106 106),Z651,Z651⟩,⟨Z1582,Z5224,Z1582,Z1582⟩,⟨Z2435,Z6525,Z2435,Z2435⟩,⟨Z3614,Z7703,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,(R Z4824 u12 12),Z924,Z924⟩,⟨Z1822,(R (R Z5385 u90 90) u107 107),Z1822,Z1822⟩,⟨(R u117 Z2864 117),Z6893,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z291,(R (R Z4150 u84 84) u106 106),Z291,Z291⟩,⟨(R Z1128 u118 118),(R Z4944 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1971 u118 118),(R Z5617 u107 107),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3209 126),(R Z7097 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z436,(R Z4431 u106 106),Z436,Z436⟩,⟨(R u91 Z1385 91),(R Z5110 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2250 44),(R Z5761 u106 106),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3443,Z7383,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z690 80),Z4624,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5256,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2490 80),Z6731,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3649,(R Z7752 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3978 u12 12) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,(R Z4847 u12 12),Z982,Z982⟩,⟨Z1845,Z5519,Z1845,Z1845⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6922 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4203,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),Z4989,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z5658,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3261 u125 125),Z7158,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4478 u107 107),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1471 u30 30),(R Z5141 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2325,(R Z5801 u107 107),Z2325,Z2325⟩,⟨Z3503,Z7532,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),Z4704,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1651 80),(R Z5280 u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2634,Z6761,Z2634,Z2634⟩,⟨Z3710,Z7825,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R Z4020 u12 12),Z141,Z141⟩,⟨(R u117 Z1062 117),(R (R Z4871 u12 12) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1893,(R Z5546 u106 106),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4266 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1201 56),(R Z5024 u107 107),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2058,Z5685,Z2058,Z2058⟩,⟨Z3328,(R Z7255 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z615,Z4547,Z615,Z615⟩,⟨(R u126 Z1530 126),(R Z5170 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2390 126),Z6059,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,Z7615,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4752 u12 12) u84 84) u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1712,(R Z5338 u90 90),Z1712,Z1712⟩,⟨Z2666,Z6818,Z2666,Z2666⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R Z4788 u12 12) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z5366 u90 90),Z1791,Z1791⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z6868,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4103,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z4914 u84 84),Z1105,Z1105⟩,⟨(R Z1948 u46 46),Z5593,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7021,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4383 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u28 28),(R (R Z5077 u84 84) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5730,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3390,Z7346,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4595 u107 107),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u91 Z1586 91),Z5233,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2449 u107 107),Z6641,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3618,Z7716,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u27 27),(R (R Z4829 u12 12) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u44 Z1826 44),(R Z5392 u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2869,Z6898,Z2869,Z2869⟩⟩,⟨⟨Z295,(R Z4162 u84 84),Z295,Z295⟩,⟨(R u7 Z1137 7),Z4968,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1976 u118 118),(R Z5624 u107 107),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3232 u64 64),Z7126,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z460,(R Z4436 u107 107),Z460,Z460⟩,⟨(R u91 Z1391 91),(R (R Z5117 u84 84) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2259 44),(R Z5769 u106 106),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3451,Z7391,Z3451,Z3451⟩⟩,⟨⟨Z703,Z4644,Z703,Z703⟩,⟨Z1634,Z5260,Z1634,Z1634⟩,⟨(R u114 Z2602 114),Z6740,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3665,(R Z7761 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3988 u12 12) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z992 u28 28),(R Z4851 u12 12),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1851,Z5524,Z1851,Z1851⟩,⟨(R u57 Z2940 57),Z6927,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4219 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z4994,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R Z5664 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3294 126),Z7176,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u91 Z525 91),Z4494,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1478,(R (R Z5149 u84 84) u106 106),Z1478,Z1478⟩,⟨Z2332,Z5818,Z2332,Z2332⟩,⟨Z3512,Z7581,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4733 u12 12) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5287,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z6774,Z2646,Z2646⟩,⟨Z3729,Z7848,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z164,(R Z4044 u12 12),Z164,Z164⟩,⟨Z1076,(R Z4878 u12 12),Z1076,Z1076⟩,⟨Z1899,(R Z5552 u107 107),Z1899,Z1899⟩,⟨(R u57 Z3020 57),Z6979,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4275 u90 90) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),Z5031,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2071,Z5692,Z2071,Z2071⟩,⟨Z3351,Z7276,Z3351,Z3351⟩⟩,⟨⟨Z628,(R (R Z4556 u106 106) u107 107),Z628,Z628⟩,⟨(R u126 Z1542 126),(R Z5185 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2402,Z6127,Z2402,Z2402⟩,⟨Z3570,Z7636,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z803 80),(R (R (R Z4758 u12 12) u84 84) u106 106),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1736 u50 50),(R (R Z5342 u90 90) u106 106),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2675,Z6832,Z2675,Z2675⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z808 80),(R Z4771 u12 12),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u114 Z1750 114),(R Z5352 u90 90),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2690 u50 50),(R Z6843 u28 28),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z189,Z4055,Z189,Z189⟩,⟨Z1088,(R Z4888 u12 12),Z1088,Z1088⟩,⟨(R u117 Z1909 117),Z5564,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z3045 121),Z6989,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4288 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5057 u84 84) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),(R Z5710 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3359,Z7313,Z3359,Z3359⟩⟩,⟨⟨Z638,(R Z4564 u106 106),Z638,Z638⟩,⟨Z1557,(R (R Z5198 u90 90) u106 106),Z1557,Z1557⟩,⟨Z2420,Z6357,Z2420,Z2420⟩,⟨Z3595,(R Z7689 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,(R (R Z4794 u12 12) u90 90),Z875,Z875⟩,⟨Z1814,(R (R Z5374 u90 90) u106 106),Z1814,Z1814⟩,⟨(R u56 Z2830 56),Z6885,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z269,(R (R Z4127 u84 84) u90 90),Z269,Z269⟩,⟨Z1114,(R Z4927 u106 106),Z1114,Z1114⟩,⟨Z1954,Z5606,Z1954,Z1954⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7034,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4415,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1373 91),(R (R Z5083 u84 84) u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 Z2198 44),Z5745,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3422,(R Z7359 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z681 80),(R Z4614 u107 107),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u91 Z1592 91),Z5245,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2454,Z6713,Z2454,Z2454⟩,⟨Z3635,(R Z7741 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z4837 u12 12),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z1832 44),(R Z5402 u90 90),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2888 56),Z6910,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4172 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1146 7),Z4978,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z5636,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3246,(R Z7134 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R Z488 u106 106),Z4450,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u91 Z1430 91),(R (R Z5128 u84 84) u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2295,(R Z5788 u106 106),Z2295,Z2295⟩,⟨Z3458,Z7499,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z722 7),Z4666,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,(R (R Z5268 u106 106) u107 107),Z1641,Z1641⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6750,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3677,Z7798,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4002 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1047 u53 53),(R (R Z4860 u12 12) u106 106),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1863,(R Z5533 u107 107),Z1863,Z1863⟩,⟨(R u57 Z2947 57),Z6947,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4247,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1189 56),Z5004,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u71 Z2023 71),(R Z5672 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z7217 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z578 80),(R Z4515 u106 106),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1487,(R (R Z5157 u84 84) u107 107),Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z5846,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3527,(R Z7591 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u80 Z790 80),(R (R Z4742 u12 12) u107 107),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u65 Z1689 65),Z5312,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z6801,Z2658,Z2658⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R Z4775 u12 12) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),(R Z5356 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u114 Z2706 114),Z6856,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z194,(R Z4083 u106 106),Z194,Z194⟩,⟨(R Z1097 u30 30),(R Z4904 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7003,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4307 u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5063 u84 84) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2086 57),(R Z5717 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,Z7326,Z3376,Z3376⟩⟩,⟨⟨Z647,(R Z4583 u106 106),Z647,Z647⟩,⟨(R Z1579 u27 27),(R Z5206 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2429,(R Z6411 u28 28),Z2429,Z2429⟩,⟨Z3610,(R Z7695 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 Z909 114),(R (R Z4816 u12 12) u106 106),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1818,(R (R Z5381 u90 90) u106 106),Z1818,Z1818⟩,⟨(R Z2851 u53 53),Z6890,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z288,(R Z4139 u84 84),Z288,Z288⟩,⟨(R Z1125 u118 118),Z4936,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1961,(R Z5612 u106 106),Z1961,Z1961⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7066,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4427,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1378 91),(R Z5104 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2245 44),(R (R Z5756 u106 106) u107 107),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3428,Z7370,Z3428,Z3428⟩⟩,⟨⟨Z686,(R Z4619 u107 107),Z686,Z686⟩,⟨(R u91 Z1598 91),(R Z5249 u107 107),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u80 Z2484 80),(R Z6721 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3644,(R Z7747 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,(R Z4841 u12 12),Z976,Z976⟩,⟨(R u44 Z1836 44),(R Z5511 u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6919,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4187 u84 84),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1161 71),Z4983,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z5653 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3258 u125 125),Z7153,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4466,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1461,(R Z5136 u84 84),Z1461,Z1461⟩,⟨(R Z2319 u46 46),(R Z5795 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3498,Z7520,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4671,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1646 80),(R Z5276 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2623,Z6756,Z2623,Z2623⟩,⟨Z3696,Z7818,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4011 u12 12) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z4867 u12 12) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1869 u108 108),(R (R Z5542 u106 106) u107 107),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2963 121),Z6968,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4260 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),(R Z5019 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2047 56),(R Z5679 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3322,Z7247,Z3322,Z3322⟩⟩,⟨⟨(R Z596 u108 108),Z4527,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1497 u125 125),(R (R Z5164 u84 84) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2382 126),Z6029,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3533,(R Z7596 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u80 Z796 80),(R Z4749 u12 12),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u65 Z1700 65),(R (R Z5331 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u113 113),Z6811,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4782 u12 12),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R (R Z5363 u90 90) u106 106),Z1788,Z1788⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z6864,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4091,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R Z4910 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,(R Z5589 u107 107),Z1937,Z1937⟩,⟨Z3102,Z7017,Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4371,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1280 121),(R Z5071 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),(R Z5724 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3385,Z7338,Z3385,Z3385⟩⟩,⟨⟨Z652,(R Z4590 u107 107),Z652,Z652⟩,⟨Z1583,(R Z5225 u106 106),Z1583,Z1583⟩,⟨Z2437,Z6529,Z2437,Z2437⟩,⟨Z3615,Z7705,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u27 27),(R Z4826 u12 12),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u44 Z1823 44),(R (R Z5388 u90 90) u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u117 Z2865 117),Z6894,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z292,(R (R Z4151 u84 84) u106 106),Z292,Z292⟩,⟨Z1129,(R Z4945 u90 90),Z1129,Z1129⟩,⟨(R Z1973 u118 118),(R Z5618 u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7100,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z440,(R Z4432 u106 106),Z440,Z440⟩,⟨(R u91 Z1388 91),(R Z5113 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2253 44),(R Z5763 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3445,Z7385,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z691 80),Z4631,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5257,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2495 80),Z6735,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3651,(R Z7753 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3979 u12 12) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z983,(R Z4848 u12 12),Z983,Z983⟩,⟨Z1847,Z5521,Z1847,Z1847⟩,⟨(R u57 Z2936 57),Z6923,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4211,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z4990,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z5661,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3263 u125 125),Z7161,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4479 u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1472 u30 30),(R Z5146 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2326,(R Z5809 u107 107),Z2326,Z2326⟩,⟨Z3505,Z7547,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),Z4707,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1652 80),(R Z5283 u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2635,Z6762,Z2635,Z2635⟩,⟨Z3713,Z7826,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,(R Z4022 u12 12),Z160,Z160⟩,⟨(R u117 Z1064 117),(R (R Z4874 u12 12) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1894 u53 53),(R Z5549 u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6973,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4267 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1202 56),(R Z5027 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2061,Z5686,Z2061,Z2061⟩,⟨Z3333,Z7265,Z3333,Z3333⟩⟩,⟨⟨Z620,Z4551,Z620,Z620⟩,⟨(R u126 Z1535 126),(R Z5171 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2394 126),(R Z6063 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,Z7616,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4754 u12 12) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1723,(R Z5339 u90 90),Z1723,Z1723⟩,⟨(R u56 Z2671 56),Z6822,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4789 u12 12) u90 90) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1792,(R Z5368 u90 90),Z1792,Z1792⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6869,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4114,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R Z4916 u84 84),Z1107,Z1107⟩,⟨(R Z1949 u46 46),Z5596,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z3119 u122 122),Z7024,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4387 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5078 u84 84) u90 90) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2151 44),Z5731,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3412,Z7348,Z3412,Z3412⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4596 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1588,Z5235,Z1588,Z1588⟩,⟨(R Z2450 u107 107),Z6653,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3619,Z7717,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z943 u27 27),(R Z4830 u12 12),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u44 Z1827 44),(R Z5395 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2876 u120 120),Z6899,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z296,(R Z4163 u84 84),Z296,Z296⟩,⟨(R u7 Z1139 7),(R Z4969 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z5625,Z1977,Z1977⟩,⟨(R Z3233 u64 64),Z7127,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4439,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1392 91),(R (R Z5118 u84 84) u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5772 u106 106),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3452,Z7396,Z3452,Z3452⟩⟩,⟨⟨Z705,Z4646,Z705,Z705⟩,⟨(R u80 Z1635 80),Z5261,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z6741,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3670,(R Z7762 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3994 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z996 u28 28),(R Z4852 u12 12),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1854,Z5525,Z1854,Z1854⟩,⟨(R u57 Z2941 57),Z6929,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4223,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5000,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),(R Z5665 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3302 126),Z7202,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z541 u107 107),Z4495,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1479,(R (R Z5150 u84 84) u106 106),Z1479,Z1479⟩,⟨Z2334,Z5821,Z2334,Z2334⟩,⟨Z3517,Z7586,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R Z4734 u12 12),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z5290,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2647,Z6793,Z2647,Z2647⟩,Z3733⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4046 u12 12),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1077,(R Z4881 u12 12),Z1077,Z1077⟩,⟨(R u117 Z1900 117),(R Z5554 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3021 57),Z6981,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4278 u90 90) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5034,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2074,Z5700,Z2074,Z2074⟩,⟨Z3352,Z7277,Z3352,Z3352⟩⟩,⟨⟨Z629,(R Z4559 u106 106),Z629,Z629⟩,⟨(R u126 Z1546 126),(R Z5192 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2404,Z6245,Z2404,Z2404⟩,⟨Z3589,(R Z7646 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4759 u12 12) u84 84) u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1737 u50 50),(R (R Z5343 u90 90) u107 107),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u56 Z2683 56),Z6834,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37240 ok37240)
