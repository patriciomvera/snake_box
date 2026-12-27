import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s35033 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375425) (lf 7453115184498247565320) (lf 90117)) (node (lf 2214846491) (lf 954868683179196480) (lf 7969786164642314584102) (lf 2214846491)) (node (lf 869299194036617376) (lf 954875276826345512) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101305037) (lf 900825485704495168) (lf 15101305037) (lf 15101305037))) (node (node (lf 79790579942186610048679940) (lf 3506539) (lf 891813890416492552) (lf 79790579942186610048679940)) (node (lf 125905692565667) (lf 1008926172358901850) (lf 118760409858116) (lf 125905692565667)) (node (lf 48933166948361) (lf 8412580083304722071596) (lf 48933166948361) (lf 48933166948361)) (node (lf 134155788124324) (lf 8486484170782192386124) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 10805715081) (lf 83572212711448) (lf 828747003763834900) (lf 10805715081)) (node (lf 846773498580074636) (lf 864774695634239512) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695949) (lf 1026926274868150324) (lf 1695949) (lf 1695949)) (node (lf 958549) (lf 1103469879031496716) (lf 958549) (lf 958549))) (node (node (lf 48930482233367) (lf 112159246352436) (lf 7453232287984164061210) (lf 48930482233367)) (node (lf 105015777091751) (lf 1035911484293300248) (lf 105015777091751) (lf 105015777091751)) (node (lf 122059885166742) (lf 918834386655871030) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293455) (lf 1103475378334548006) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597573) (lf 3260747) (lf 7231799291609604079624) (lf 1597573)) (node (lf 14966579355) (lf 918844284206678088) (lf 96768432144426) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 1026943867054456872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321375) (lf 8486484164185122619456) (lf 15101321375) (lf 15101321375))) (node (node (lf 1269899) (lf 3539321) (lf 118756383326216) (lf 1269899)) (node (lf 56628540203047) (lf 1035951066443415563) (lf 56628540203047) (lf 56628540203047)) (node (lf 50032947060803) (lf 8486421102795223040044) (lf 50032947060803) (lf 50032947060803)) (node (lf 127008761233574) (lf 9150566961834990714964) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 10403094675) (lf 116557292929064) (lf 909828289731313684) (lf 10403094675)) (node (lf 11745452199) (lf 8412535036313332006936) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 1035940071326974004) (lf 6107586627) (lf 6107586627)) (node (lf 136905573990584) (lf 1103486372243030036) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 101715094462601) (lf 126453166161972) (lf 90170691190816) (lf 101715094462601)) (node (lf 136352328261814) (lf 100059182432296) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368537) (lf 9150593966940080570422) (lf 14564368537) (lf 14564368537)) (node (lf 3244315) (lf 972870986255499306) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 7305631303900850290696) (lf 4630585349)) (node (lf 10805780625) (lf 954875280248963148) (lf 104465416306736) (lf 10805780625)) (node (lf 117111747322053) (lf 981879282806980652) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315872) (lf 8486421118188385828936) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 647185) (lf 126452897726475) (lf 7231844329804901122060) (lf 647185)) (node (lf 1400875) (lf 1117019160485757030) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 1008900881645305900) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693613) (lf 1026940568922259546) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268876947) (lf 819749699509993516) (lf 6125057705276382412822) (lf 10268876947)) (node (lf 12953460911) (lf 8486367048604578218008) (lf 12953460911) (lf 12953460911)) (node (lf 51133264076821) (lf 123152416636980) (lf 51133264076821) (lf 51133264076821)) (node (lf 15973728446) (lf 1103469879971020826) (lf 15973728446) (lf 15973728446))) (node (node (lf 7969822186296669536392) (lf 981884783653765174) (lf 828753601907441700) (lf 7969822186296669536392)) (node (lf 35738356244511) (lf 981884780365135912) (lf 35738356244511) (lf 35738356244511)) (node (lf 136903761928345) (lf 1035937872303685690) (lf 136903761928345) (lf 136903761928345)) (node (lf 3457321) (lf 134703731900490) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 7231871349203642138632) (lf 13221798021)) (node (lf 11476983971) (lf 981901276059746388) (lf 972886383511928902) (lf 11476983971)) (node (lf 56630151028807) (lf 9150404810258172526636) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789635) (lf 1008916274808094792) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433735) (lf 900803497418096664) (lf 96766418878476) (lf 1433735)) (node (lf 26941055082509) (lf 1035911484024356888) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1116992771199516724) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 1103464381204840456) (lf 1007715) (lf 1007715))) (node (node (lf 87421443301523) (lf 94565113888779) (lf 891813891356016662) (lf 87421443301523)) (node (lf 12282388627) (lf 8043735262827291246616) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 8043645207327418089526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 1103489671583268896) (lf 3383707) (lf 3383707))) (node (node (lf 12684845197) (lf 116557561364538) (lf 7969786163542802956324) (lf 12684845197)) (node (lf 175926223028256) (lf 918839882200645672) (lf 175926223028256) (lf 175926223028256)) (node (lf 999920078253801626) (lf 1026940568519524410) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473717) (lf 16443293766) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 6051198663690790535176) (lf 548871)) (node (lf 2080595991) (lf 1008911878707740736) (lf 999900283486847014) (lf 2080595991)) (node (lf 5033730115) (lf 112157300195368) (lf 5033730115) (lf 5033730115)) (node (lf 1810637) (lf 8265060184905422045248) (lf 1810637) (lf 1810637))) (node (node (lf 110511187435657) (lf 3482023) (lf 7231979435594699227144) (lf 110511187435657)) (node (lf 1026915284114751620) (lf 1026940571136852058) (lf 118760544075846) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 7527172396562072010796) (lf 119310502125765) (lf 119310502125765)) (node (lf 65427854647335) (lf 8486511192379956658252) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1319057) (lf 94567060045864) (lf 87970862596116) (lf 1319057)) (node (lf 4228259887) (lf 981868287690702872) (lf 4228259887) (lf 4228259887)) (node (lf 1679561) (lf 918844280247222324) (lf 1679561) (lf 1679561)) (node (lf 2007253) (lf 1103489670241091596) (lf 2007253) (lf 2007253))) (node (node (lf 48929945329673) (lf 116553870114827) (lf 7305703371390492999706) (lf 48929945329673)) (node (lf 105015642841239) (lf 819749693805658152) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 8412670160794827784246) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 1103489671985922086) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3391821) (lf 82472499068936) (lf 1597575)) (node (lf 1318945) (lf 954873081494143048) (lf 972878685991010346) (lf 1318945)) (node (lf 46734412161093) (lf 1035953265466703912) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827035) (lf 8486511185782886891584) (lf 1827035) (lf 1827035))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 81373255860236) (lf 9887652990688889487364)) (node (lf 819750800901554310) (lf 123154631311456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416455883) (lf 8265096202707324796972) (lf 120410416455883) (lf 120410416455883)) (node (lf 59930565173291) (lf 9150593983432754987092) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 12013723795) (lf 123154631229480) (lf 104463537258516) (lf 12013723795)) (node (lf 16040452263) (lf 918817891968040984) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1008922871206674484) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 16442884116) (lf 1007725) (lf 1007725))) (node (node (lf 101715631349909) (lf 136347495333899) (lf 7969759139746015428640) (lf 101715631349909)) (node (lf 34638576050203) (lf 112155286732840) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 9150620988537844842550) (lf 16711885001) (lf 16711885001)) (node (lf 3178785) (lf 101166881923120) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 6125057697579801018376) (lf 2483200005)) (node (lf 15100813457) (lf 981896874993221643) (lf 7453376415266868084784) (lf 15100813457)) (node (lf 125908377247941) (lf 94565113954348) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305049) (lf 8265096218100487585864) (lf 15101305049) (lf 15101305049))) (node (node (lf 385055) (lf 774702701744422923) (lf 7969732107153134878732) (lf 385055)) (node (lf 90068884478223274941366282) (lf 136348770959466) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601103884) (lf 9150611975841031946284) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1958119) (lf 1117012562409242714) (lf 1958119) (lf 1958119))) (node (node (lf 14295441557) (lf 864785690750451723) (lf 6494001593950499291158) (lf 14295441557)) (node (lf 12953460881) (lf 7822320290746845429784) (lf 12953460881) (lf 12953460881)) (node (lf 102762974708232082422267924) (lf 126450951569460) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3219847) (lf 765696607303057434) (lf 3219847) (lf 3219847))) (node (node (lf 10404224882845061103626) (lf 1116992772206690358) (lf 91270471270436) (lf 10404224882845061103626)) (node (lf 11732412989545260630046) (lf 100062672109608) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 51133398278171) (lf 981896874993221690) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244331) (lf 2007224) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3457381) (lf 91268592222216) (lf 319495)) (node (lf 15235113123) (lf 1008922874092453972) (lf 972888582535184458) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 954857684640153644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1035953273856082082) (lf 9150611991234194735176) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1695919) (lf 954846692946640920) (lf 972878683977744396) (lf 1695919)) (node (lf 97318390292645) (lf 6715389545532692463640) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 116553870164020) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 1103473177297993736) (lf 811059) (lf 811059))) (node (node (lf 10671562903) (lf 1116987274916986924) (lf 8191237156723686408214) (lf 10671562903)) (node (lf 1387172460461703188) (lf 954846691000483864) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14564352151) (lf 9150449851752004452406) (lf 14564352151) (lf 14564352151)) (node (lf 3260681) (lf 134702523777060) (lf 3260681) (lf 3260681))) (node (node (lf 14832378005) (lf 123154631229498) (lf 972878685588357156) (lf 14832378005)) (node (lf 106115691421873) (lf 1026926274868150312) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510321755) (lf 1026943867054456890) (lf 6510321755) (lf 6510321755)) (node (lf 3408183) (lf 14496522328) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 7305577260705321746440) (lf 286739)) (node (lf 6375596055) (lf 1026926274868150283) (lf 107763280150566) (lf 6375596055)) (node (lf 13624713411) (lf 1026937269984591912) (lf 13624713411) (lf 13624713411)) (node (lf 1576312652513787934) (lf 8043735284817523802176) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 900803497552822404) (lf 3162487) (lf 7453367386077380771848) (lf 900803497552822404)) (node (lf 1368103) (lf 119853881704459) (lf 130856380121176) (lf 1368103)) (node (lf 14564270277) (lf 8412616112101741101100) (lf 14564270277) (lf 14564270277)) (node (lf 13208400238163494748198) (lf 9150611993433217990732) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1812111379) (lf 100064618266664) (lf 7010501419716539875348) (lf 1812111379)) (node (lf 7449468971) (lf 83569997676568) (lf 7449468971) (lf 7449468971)) (node (lf 1679505) (lf 1026930672914726964) (lf 1679505) (lf 1679505)) (node (lf 1684412239321022518) (lf 1103464382010146836) (lf 1684412239321022518) (lf 1684412239321022518))) (node (node (lf 10330573015638421438472) (lf 119856096297012) (lf 972878684917268506) (lf 10330573015638421438472)) (node (lf 828762948696850582) (lf 918828887084204072) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769417) (lf 8265123229802647207990) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 1071947979034574886) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3342675) (lf 84671522357256) (lf 1335443)) (node (lf 10625612834976808763408) (lf 1008916277022687304) (lf 107763548586026) (lf 10625612834976808763408)) (node (lf 46734412128261) (lf 1117019159478976552) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827023) (lf 9150611986836148224064) (lf 1827023) (lf 1827023))) (node (node (lf 11611021453) (lf 3506557) (lf 828744804203675660) (lf 11611021453)) (node (lf 8486322024707295297670) (lf 1117015862219309152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 9150539918246993887276) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609002) (lf 1035944469642133588) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 29138736029715) (lf 126450682626059) (lf 118757188632596) (lf 29138736029715)) (node (lf 35737416605737) (lf 1026904284635545624) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 1117009263874179124) (lf 1728659) (lf 1728659)) (node (lf 2007229) (lf 1103473178237517846) (lf 2007229) (lf 2007229))) (node (node (lf 119309428007061) (lf 864791193073483830) (lf 972878685319921696) (lf 119309428007061)) (node (lf 11585104751532957843482) (lf 125351036878888) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136904298930389) (lf 1008911876090232890) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195173) (lf 1103490772168654896) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 7010501413119470108680) (lf 10000343173)) (node (lf 1335331) (lf 1026932874287022156) (lf 118759067680816) (lf 1335331)) (node (lf 8412670172896167502018) (lf 7379517379178834346028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764448) (lf 9150539933640156676168) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1187975) (lf 819738704125280280) (lf 91268860657676) (lf 1187975)) (node (lf 94569476931722) (lf 83566776352792) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713566560397) (lf 900819985864507444) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 1035951066711900256) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 918828891312324652) (lf 7453250300183650320406) (lf 1237015)) (node (lf 3959857203) (lf 8486403077401597247512) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 918834384642457654) (lf 119311307530389) (lf 119311307530389)) (node (lf 3285391) (lf 1103500666297057306) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 105562444922938) (lf 7453250307880231714852) (lf 14698111123)) (node (lf 12953575599) (lf 112155286781992) (lf 12953575599) (lf 12953575599)) (node (lf 104576584825608357357961242) (lf 112157300195386) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457325) (lf 16443228222) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3408231) (lf 93467615510536) (lf 1368199)) (node (lf 55528894275619) (lf 1035944471588290644) (lf 1071975470918910040) (lf 55528894275619)) (node (lf 15503794375) (lf 1035922479140782124) (lf 15503794375) (lf 15503794375)) (node (lf 13134604257418382426148) (lf 8043735291414593568844) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 3288473613) (lf 981868290979348504) (lf 108861046964236) (lf 3288473613)) (node (lf 103915728511141) (lf 7822194189957278826520) (lf 103915728511141) (lf 103915728511141)) (node (lf 1958095) (lf 126450682773556) (lf 1958095) (lf 1958095)) (node (lf 2007251) (lf 1103486371437723656) (lf 2007251) (lf 2007251))) (node (node (lf 12282159251) (lf 3892740107) (lf 8781559988681230073878) (lf 12282159251)) (node (lf 34638307581975) (lf 9150566928849641881624) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005383) (lf 8265042165009354391606) (lf 14967005383) (lf 14967005383)) (node (lf 3244301) (lf 1103489671851704356) (lf 3244301) (lf 3244301))) (node (node (lf 14832279693) (lf 126453166161978) (lf 108862657576996) (lf 14832279693)) (node (lf 106115691323553) (lf 918844280247222312) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321741) (lf 125351439925306) (lf 6510321741) (lf 6510321741)) (node (lf 3391803) (lf 5534653800828964536328) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 5903633718300100444168) (lf 1106053)) (node (lf 12819112095) (lf 1116998269764829248) (lf 122056931524646) (lf 12819112095)) (node (lf 14161600707) (lf 1008926169741606952) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 954868681233039424) (lf 15101321435) (lf 15101321435))) (node (node (lf 221195) (lf 3424633) (lf 7453376393276635529224) (lf 221195)) (node (lf 56628003282983) (lf 1117012563684425818) (lf 56628003282983) (lf 56628003282983)) (node (lf 972888033719779464) (lf 7822338316140471222316) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 127008828350631) (lf 8265123246295321624660) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3422740499) (lf 105562176487464) (lf 91269397528596) (lf 3422740499)) (node (lf 11879702699) (lf 7527091320773662916632) (lf 11879702699) (lf 11879702699)) (node (lf 1843345) (lf 954875276826345524) (lf 1843345) (lf 1843345)) (node (lf 1693419988264583256) (lf 1103473178103300116) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 119307280507029) (lf 125351036878859) (lf 7453376403172240179226) (lf 119307280507029)) (node (lf 136902151184567) (lf 1026915279751708712) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691792317210304249880) (lf 9150566945342316298294) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3408153) (lf 101166479269930) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3473749) (lf 6493974564656153624584) (lf 1089541)) (node (lf 12953329823) (lf 109960223342664) (lf 891813893100847152) (lf 12953329823)) (node (lf 125907571876035) (lf 864785690750517292) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018337) (lf 7822338331533634011208) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13758734477) (lf 9060024331) (lf 6272586616372495335436) (lf 13758734477)) (node (lf 26940786647049) (lf 1117018059967332363) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 981879283881033772) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 8486511200076538052698) (lf 7315742821) (lf 7315742821))) (node (node (lf 46732801122309) (lf 136347495235595) (lf 7453178242589612261398) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 7379562404179991855128) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972369429) (lf 119853881704500) (lf 48933972369429) (lf 48933972369429)) (node (lf 1949918) (lf 134702523662358) (lf 1949918) (lf 1949918))) (node (node (lf 119309428007049) (lf 918834388870463542) (lf 107762877497376) (lf 119309428007049)) (node (lf 1548461) (lf 864791188308672552) (lf 1548461) (lf 1548461)) (node (lf 136903762026649) (lf 954873077803057210) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227943) (lf 1071953476592713776) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 6272640657369000624136) (lf 11074117765)) (node (lf 11208532131) (lf 112159515033676) (lf 972881985465417790) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 8264961094718503436332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 981894677043822664) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302667) (lf 83572212318232) (lf 8191120057635816423436) (lf 1302667)) (node (lf 26941055131661) (lf 954846689523728408) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738445) (lf 1008906378532012084) (lf 14832738445) (lf 14832738445)) (node (lf 1007735) (lf 1117018059967381604) (lf 1007735) (lf 1007735))) (node (node (lf 10256524826167014998022) (lf 1008900883859898412) (lf 7969786155846221561878) (lf 10256524826167014998022)) (node (lf 3691405347) (lf 8043699234030272217112) (lf 3691405347) (lf 3691405347)) (node (lf 119311307415701) (lf 1026920777309962294) (lf 119311307415701) (lf 119311307415701)) (node (lf 3416479) (lf 1103475377931894816) (lf 3416479) (lf 3416479))) (node (node (lf 12684894363) (lf 112155286781963) (lf 7010555471708161441828) (lf 12684894363)) (node (lf 864796144030826654) (lf 126450682773544) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245001371) (lf 1026937269984591930) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 1103503967650562116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40133852209157) (lf 3359083) (lf 7305703361494888349704) (lf 40133852209157)) (node (lf 29140078338053) (lf 116557561544788) (lf 118760007204926) (lf 29140078338053)) (node (lf 1646665) (lf 7527136367765052981292) (lf 1646665) (lf 1646665)) (node (lf 125909316706469) (lf 954875278302806092) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9731940489) (lf 1026904286984699928) (lf 828744804740546580) (lf 9731940489)) (node (lf 846773498580123812) (lf 774702705905336344) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972615) (lf 918839882200645684) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 1103500665089097736) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 105562444922932) (lf 6272631660065350516762) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 9150593950447406153752) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060287918278) (lf 8043699250522946633782) (lf 122060287918278) (lf 122060287918278)) (node (lf 3162383) (lf 972867687720615972) (lf 3162383) (lf 3162383))) (node (node (lf 990895282853200012) (lf 136347495383051) (lf 7305676356389798494246) (lf 990895282853200012)) (node (lf 106115288670369) (lf 1026930672914726952) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832853205) (lf 7822320312737077985344) (lf 14832853205) (lf 14832853205)) (node (lf 3522875) (lf 6272523563778688778248) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 8190984947447971807240) (lf 155653)) (node (lf 2214846487) (lf 954868679756480523) (lf 96768163708966) (lf 2214846487)) (node (lf 869298094524989600) (lf 981896874993221672) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1843421) (lf 9150485886046581620800) (lf 1843421) (lf 1843421))) (node (node (lf 79791760533807327459983364) (lf 3539307) (lf 909828288926007304) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 1008926169741606923) (lf 122058944790596) (lf 125905692565637)) (node (lf 1477229061188665412) (lf 8486367059599694495788) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1892455) (lf 981896876067078220) (lf 1892455) (lf 1892455))) (node (node (lf 11879456905) (lf 1116976278524854279) (lf 828750302298767380) (lf 11879456905)) (node (lf 1433647) (lf 900803493190074392) (lf 1433647) (lf 1433647)) (node (lf 15101190345) (lf 1035933474257109044) (lf 15101190345) (lf 15101190345)) (node (lf 958517) (lf 1103472078054785036) (lf 958517) (lf 958517))) (node (node (lf 48929945346057) (lf 112155286732811) (lf 6494019610548032061466) (lf 48929945346057)) (node (lf 105015777091735) (lf 9150620972045170425880) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 9150503894947532996662) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 1103478676869480486) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138823) (lf 3293515) (lf 7305586267904576503816) (lf 1138823)) (node (lf 12819095703) (lf 918844280247222283) (lf 855785095679164458) (lf 12819095703)) (node (lf 1613893) (lf 1035951066443415592) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 981890278997311552) (lf 15101321423) (lf 15101321423))) (node (node (lf 1400971) (lf 3187075) (lf 122054918258696) (lf 1400971)) (node (lf 88858040197222780681601030) (lf 1035951068926492768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 918828889097732140) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857387475110) (lf 8412724220483030745172) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 12013707411) (lf 116557561364520) (lf 972878684514615316) (lf 12013707411)) (node (lf 12819226795) (lf 819738702179123224) (lf 12819226795) (lf 12819226795)) (node (lf 12470404363979179180050) (lf 112157300195380) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1007723) (lf 1103489670777962516) (lf 1007723) (lf 1007723))) (node (node (lf 119307280507017) (lf 9060565044) (lf 91270202834976) (lf 119307280507017)) (node (lf 136351858475160) (lf 3892740136) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101272265) (lf 8486529194683838267446) (lf 15101272265) (lf 15101272265)) (node (lf 3277083) (lf 16443064362) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 7453205256490795139080) (lf 1409392645)) (node (lf 12953329817) (lf 954875276826345483) (lf 7305793455477668479024) (lf 12953329817)) (node (lf 125907840344261) (lf 1008900880973856812) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401323098144) (lf 918844282260521032) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 253963) (lf 83571943735320) (lf 87970325725196) (lf 253963)) (node (lf 58827831877675) (lf 1117019160754192486) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124504285601153092) (lf 9150593961442522431532) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315497005) (lf 9150612001129799385178) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235091) (lf 94561892663307) (lf 6272631657866327261206) (lf 117108257235091)) (node (lf 106114751766673) (lf 864774698452910104) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 1117015860944044084) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 738675009538785306) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576584) (lf 1008906381149601846) (lf 7010510435711887654948) (lf 7969822190145161576584)) (node (lf 35738356211759) (lf 1008906378532012072) (lf 35738356211759) (lf 35738356211759)) (node (lf 9150593986187708924056) (lf 109958276907066) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3522857) (lf 134704671424600) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1105927) (lf 3375461) (lf 7305658325498614562824) (lf 1105927)) (node (lf 12013854883) (lf 981901273039798283) (lf 999907981276201030) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 864785690750566444) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789603) (lf 9150593976835685220424) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695879) (lf 900803497686532120) (lf 855785093665898508) (lf 1695879)) (node (lf 11068532859376786292772) (lf 83569997578264) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 105557411708980) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 1103466580228128776) (lf 1007699) (lf 1007699))) (node (node (lf 100615582834835) (lf 94567328989228) (lf 972878684648833046) (lf 100615582834835)) (node (lf 100067571941522) (lf 8265096191712208519192) (lf 100067571941522) (lf 100067571941522)) (node (lf 9003002018649834291348) (lf 8265006136212335362102) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 1103500666699710496) (lf 3178761) (lf 3178761))) (node (node (lf 14832328845) (lf 119852807700491) (lf 96768029491236) (lf 14832328845)) (node (lf 1441187619047604256) (lf 954868679756480552) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 990912328639266970) (lf 1035947767908483130) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3506485) (lf 1103500669518282826) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 6124985639985762959368) (lf 155659)) (node (lf 4228112411) (lf 1008911876090232843) (lf 12349390886) (lf 4228112411)) (node (lf 5570601027) (lf 1117004865827602472) (lf 5570601027) (lf 5570601027)) (node (lf 1826911) (lf 8412634137495366893632) (lf 1826911) (lf 1826911))) (node (node (lf 684626317392527492) (lf 3359091) (lf 7305766411889671651336) (lf 684626317392527492)) (node (lf 125355399856260) (lf 1035947770123173978) (lf 122059079008326) (lf 125355399856260)) (node (lf 110514274869385) (lf 7822320301741961707564) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208400242012121219142) (lf 1008918473831350348) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1450129) (lf 94567328481320) (lf 6125057704176870785044) (lf 1450129)) (node (lf 7449485359) (lf 1008889885857579032) (lf 7449485359) (lf 7449485359)) (node (lf 13758963857) (lf 954873077803057204) (lf 13758963857) (lf 13758963857)) (node (lf 8121147495) (lf 1103490769752735756) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233353) (lf 116557561364532) (lf 7453277323980437848090) (lf 48930482233353)) (node (lf 105015642742935) (lf 94561892663336) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 8486457137089800208438) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 1103492970520854566) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3457357) (lf 5903651732698609958920) (lf 1204363)) (node (lf 53328528744465) (lf 981894678989979720) (lf 12349423658) (lf 53328528744465)) (node (lf 55530505183301) (lf 125351439925288) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 1008911876761583680) (lf 14967070879) (lf 14967070879))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 6051207673089068548108) (lf 9887797105876965343236)) (node (lf 1035923583015338118) (lf 1117015860944044039) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 8412670155297269645356) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076801099) (lf 8486529211176512684116) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14161240211) (lf 125353386082344) (lf 107762072190996) (lf 14161240211)) (node (lf 16040583343) (lf 954846689523875864) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1026937269984591924) (lf 14295916691) (lf 14295916691)) (node (lf 893021) (lf 1103466581167652886) (lf 893021) (lf 893021))) (node (node (lf 119307817394325) (lf 136348770959412) (lf 96767761055776) (lf 119307817394325)) (node (lf 32439015923739) (lf 116553870114856) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564270233) (lf 1116992771199942710) (lf 14564270233) (lf 14564270233)) (node (lf 3211553) (lf 1103486374122078256) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 6272631650169745866760) (lf 4630683653)) (node (lf 15101075617) (lf 981896878281670732) (lf 7969885249331675054128) (lf 15101075617)) (node (lf 117111747289221) (lf 1116987273641361452) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961569) (lf 8412670170690432434248) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 647215) (lf 774702708119928856) (lf 90169349013516) (lf 647215)) (node (lf 90068884532267569981440010) (lf 774702701744554008) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980293) (lf 9150620983040286703660) (lf 13758980293) (lf 13758980293)) (node (lf 16040911023) (lf 8486529217773582450784) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108257235077) (lf 864785695783780396) (lf 7305658333195195957270) (lf 117108257235077)) (node (lf 864788446912544912) (lf 8043681219631762702360) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726246480931749908) (lf 1117019159478976564) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227907) (lf 1103478676064174106) (lf 3227907) (lf 3227907))) (node (node (lf 10404368998033136959498) (lf 1116992772475125814) (lf 6494019616045590200356) (lf 10404368998033136959498)) (node (lf 106115691372719) (lf 1116992771199516712) (lf 106115691372719) (lf 106115691372719)) (node (lf 51133398212635) (lf 1008918473160097850) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309867) (lf 134706147819630) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3506533) (lf 6494019600652427411464) (lf 581639)) (node (lf 8338730055520019054755) (lf 1026937272333533268) (lf 999910180299456586) (lf 8338730055520019054755)) (node (lf 13490512067) (lf 981879282807029804) (lf 13490512067) (lf 13490512067)) (node (lf 1876069) (lf 1035937872572366920) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574581133446) (lf 954846693215076376) (lf 999900281742016524) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 774702702684110872) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 119852807700532) (lf 1695947) (lf 1695947)) (node (lf 679987) (lf 1103475376321282056) (lf 679987) (lf 679987))) (node (node (lf 12282175639) (lf 100064618266676) (lf 107762206408726) (lf 12282175639)) (node (lf 11363716796102272647188) (lf 9150539907251877609496) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967054535) (lf 7527172402059630149686) (lf 14967054535) (lf 14967054535)) (node (lf 3293449) (lf 101166076616740) (lf 3293449) (lf 3293449))) (node (node (lf 12684894349) (lf 125351036928011) (lf 12349374500) (lf 12684894349)) (node (lf 106115691421857) (lf 1035933474257109032) (lf 106115691421857) (lf 106115691421857)) (node (lf 6241869909) (lf 1035951066443415610) (lf 6241869909) (lf 6241869909)) (node (lf 3424567) (lf 1103512765085892696) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 7969660047360073564168) (lf 548883)) (node (lf 6375858207) (lf 1035933476472012864) (lf 108862791794726) (lf 6375858207)) (node (lf 14161584323) (lf 1035944469373550632) (lf 14161584323) (lf 14161584323)) (node (lf 1576312102422429726) (lf 8265096213702441074752) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 900803498022609030) (lf 3252619) (lf 7969876220142187741192) (lf 900803498022609030)) (node (lf 25841275035683) (lf 119856096428122) (lf 25841275035683) (lf 25841275035683)) (node (lf 13490495625) (lf 8486403088396713525292) (lf 13490495625) (lf 13490495625)) (node (lf 13208400242012120989734) (lf 1035940071595622476) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 3422724115) (lf 9060171816) (lf 7453223277486374420500) (lf 3422724115)) (node (lf 4228243495) (lf 1116976278525083672) (lf 4228243495) (lf 4228243495)) (node (lf 1843401) (lf 1035937872303685684) (lf 1843401) (lf 1843401)) (node (lf 2039929) (lf 1103466581033435156) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929301) (lf 123154362794036) (lf 999900282681540634) (lf 88520954929301)) (node (lf 855785096552431766) (lf 954857684640038952) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332287234073) (lf 8412697182392592056374) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 1103478677137915946) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3375445) (lf 6051252706886319079432) (lf 1597587)) (node (lf 10625756950164884619280) (lf 1026930675263766600) (lf 7969903260431649685546) (lf 10625756950164884619280)) (node (lf 97926681079912863791333380) (lf 136347495776296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 1035933474525855808) (lf 1826975) (lf 1826975))) (node (node (lf 13758505101) (lf 3539325) (lf 7305586270103599759372) (lf 13758505101)) (node (lf 26940786663461) (lf 1035953267681312868) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982156300426) (lf 8265123224305089069100) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 109412288176133265261412394) (lf 9150621005030519259220) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 46732801122323) (lf 126453166161960) (lf 122055723565076) (lf 46732801122323)) (node (lf 35737416605713) (lf 1035911484024504344) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569923) (lf 1008926169741606964) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 1103475377260806166) (lf 1810621) (lf 1810621))) (node (node (lf 101715631349897) (lf 900819990092513334) (lf 999900283084193824) (lf 101715631349897)) (node (lf 11585104749883086422042) (lf 7113965608) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622493337) (lf 1026926274868150330) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260709) (lf 891809491497566256) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 7453223270889304653832) (lf 11074084997)) (node (lf 2617548835) (lf 1035940071326973963) (lf 8781623053369664536624) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 7527091331768779194412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 8265123239698251857992) (lf 1859683) (lf 1859683))) (node (node (lf 1302673) (lf 819738704393715736) (lf 828755799320117260) (lf 1302673)) (node (lf 95668988559498) (lf 864774695634141208) (lf 95668988559498) (lf 95668988559498)) (node (lf 121509793849485) (lf 918834384642424884) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 9150621011627589025888) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238247673875) (lf 954857688331354156) (lf 7231916392896497319958) (lf 30238247673875)) (node (lf 3557187619) (lf 900803495471939608) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 954863182198292534) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 16442933274) (lf 3293443) (lf 3293443))) (node (node (lf 981871590588432522) (lf 109960223064122) (lf 7969759141945038684196) (lf 981871590588432522)) (node (lf 12953575583) (lf 116553870164008) (lf 12953575583) (lf 12953575583)) (node (lf 104576584825608357357895706) (lf 1117004865827602490) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522861) (lf 1071961173174108222) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3457383) (lf 828759097586614280) (lf 1630343)) (node (lf 29140078370853) (lf 1035944469373550603) (lf 14899675230) (lf 29140078370853)) (node (lf 15503777987) (lf 94565114003500) (lf 15503777987) (lf 15503777987)) (node (lf 13134604253569890156580) (lf 8265096220299510841420) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 2214731785) (lf 1008889888475185176) (lf 118756651761676) (lf 2214731785)) (node (lf 97318390243469) (lf 8264916047727113371672) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 7114014772) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 1103489669972656136) (lf 2007219) (lf 2007219))) (node (node (lf 12282224791) (lf 9328607284) (lf 118757322850326) (lf 12282224791)) (node (lf 11437260579116744491030) (lf 8412724187497681911832) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967005335) (lf 900819988146356278) (lf 14967005335) (lf 14967005335)) (node (lf 3260685) (lf 1103490771363348516) (lf 3260685) (lf 3260685))) (node (node (lf 846764701211852940) (lf 7114014731) (lf 118758262374436) (lf 846764701211852940)) (node (lf 106115557171377) (lf 954873077803057192) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241820749) (lf 1117018059967332410) (lf 6241820749) (lf 6241820749)) (node (lf 3440955) (lf 5903588682303826657288) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 6124994647185017716744) (lf 1138821)) (node (lf 14966595743) (lf 1116998268757737483) (lf 828759099868315690) (lf 14966595743)) (node (lf 15235342531) (lf 1026940568519524392) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195679) (lf 9150539929242110165056) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 352267) (lf 3449251) (lf 7969885227341442498568) (lf 352267)) (node (lf 56628540153895) (lf 1026943869403299936) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 8043699245025388494892) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 8412697198885266473044) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570224147) (lf 109960223064104) (lf 6494019607249497178132) (lf 5570224147)) (node (lf 11879702695) (lf 7822239225953552613400) (lf 11879702695) (lf 11879702695)) (node (lf 1008919579920498832) (lf 981896874993221684) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 206716307144792) (lf 1103475377126588436) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 88520954929289) (lf 125353654517812) (lf 7969885237237047148570) (lf 88520954929289)) (node (lf 136901614297241) (lf 1035922479140667432) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272277) (lf 8412724203990356328502) (lf 15101272277) (lf 15101272277)) (node (lf 3490073) (lf 855777395943653418) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3490133) (lf 828750301493461000) (lf 872488965)) (node (lf 15100813471) (lf 109958276907019) (lf 972878686393663536) (lf 15100813471)) (node (lf 117111747289283) (lf 900814488306352172) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457348696) (lf 8043699260418551283784) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7527046280383705464964) (lf 112159246352395) (lf 7453178237092054122508) (lf 7527046280383705464964)) (node (lf 1333091880732508196) (lf 1117018061242564708) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 51132458688581) (lf 9150566939844758159404) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742797) (lf 1008926170412744794) (lf 7315742797) (lf 7315742797))) (node (node (lf 10182836929063844724740) (lf 136348770959400) (lf 828750302432985110) (lf 10182836929063844724740)) (node (lf 11215908654132681310224) (lf 7822284261949826400280) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995625029) (lf 1117012562409111604) (lf 51132995625029) (lf 51132995625029)) (node (lf 1949886) (lf 1103489670912180246) (lf 1949886) (lf 1949886))) (node (node (lf 6789122479188201341064) (lf 954863185621057590) (lf 108862389141536) (lf 6789122479188201341064)) (node (lf 1564735) (lf 900819985864507432) (lf 1564735) (lf 1564735)) (node (lf 136904298930377) (lf 981894675969933370) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260711) (lf 134702926594110) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 6494001586253917896712) (lf 13221601413)) (node (lf 11476967587) (lf 1117004866834595916) (lf 12752191550) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 8412535047308448284716) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913024067) (lf 9150566955237920948296) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433739) (lf 864774700399067160) (lf 93467883945996) (lf 1433739)) (node (lf 59926672416811) (lf 981868287690604568) (lf 59926672416811) (lf 59926672416811)) (node (lf 990904631520952460) (lf 1026920777309929524) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 1117019159479009382) (lf 974947) (lf 974947))) (node (node (lf 10256632912558071889926) (lf 1026915282100977708) (lf 96767089967126) (lf 10256632912558071889926)) (node (lf 3959840803) (lf 8265060162915189489688) (lf 3959840803) (lf 3959840803)) (node (lf 9003002018649834406084) (lf 100062672142390) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3449251) (lf 1103478676466827296) (lf 3449251) (lf 3449251))) (node (node (lf 14832378011) (lf 112159514787898) (lf 7231916400593078714404) (lf 14832378011)) (node (lf 1581121) (lf 7114014760) (lf 1581121) (lf 1581121)) (node (lf 120410684874907) (lf 116555346772026) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375413) (lf 16443277380) (lf 3375413) (lf 3375413)))) (node (node (node (lf 22541666230281) (lf 3391851) (lf 7453277314084833198088) (lf 22541666230281)) (node (lf 55528894341157) (lf 1117009264881107028) (lf 8191246189211708604484) (lf 55528894341157)) (node (lf 48933166964805) (lf 7822284272944942678060) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155788370116) (lf 9150539935839179931724) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 10805715085) (lf 1035911486239457304) (lf 7231799298206673846292) (lf 10805715085)) (node (lf 792728653582860428) (lf 9150359763266782461976) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 954868679756480564) (lf 16040714439) (lf 16040714439)) (node (lf 134155586912434) (lf 1103503963624030216) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 13745439023113) (lf 109960223064116) (lf 6493992588950267789338) (lf 13745439023113)) (node (lf 11437512784544503480342) (lf 8486529178191163850776) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060287918230) (lf 8265060179407863906358) (lf 122060287918230) (lf 122060287918230)) (node (lf 3211535) (lf 16443015204) (lf 3211535) (lf 3211535))) (node (node (lf 990895282450497676) (lf 136348770959418) (lf 7453250308979743342630) (lf 990895282450497676)) (node (lf 869299194305118384) (lf 1035937872303685672) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832853197) (lf 8043681241621995257920) (lf 14832853197) (lf 14832853197)) (node (lf 3162431) (lf 6493884492663606050824) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 76974940848136) (lf 286725)) (node (lf 4228128799) (lf 954868683447631936) (lf 8781442903887011250214) (lf 4228128799)) (node (lf 1597507) (lf 1008918473160097832) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 7822338327135587500096) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 972878683709308936) (lf 79791760605864921497911300)) (node (lf 94569074278532) (lf 1008926172627337306) (lf 130855037943876) (lf 94569074278532)) (node (lf 1477229061188648968) (lf 864785693569187884) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 56631493189671) (lf 9150566957436944203852) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187977) (lf 1116976279532273688) (lf 7231844334202947633172) (lf 1187977)) (node (lf 3288719403) (lf 918817891967991832) (lf 3288719403) (lf 3288719403)) (node (lf 1695945) (lf 105560230330420) (lf 1695945) (lf 1695945)) (node (lf 2040053) (lf 1103478675124649996) (lf 2040053) (lf 2040053))) (node (node (lf 18143619751945) (lf 112159514787892) (lf 7453250302382673575962) (lf 18143619751945)) (node (lf 101717107859607) (lf 1116976278525526040) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 8043735279319965663286) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 792724802137096230) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3342667) (lf 7453160220494521352200) (lf 1204359)) (node (lf 14966579351) (lf 918844284475113544) (lf 891813892698193962) (lf 14966579351)) (node (lf 46734412128323) (lf 123152416636968) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321375) (lf 9150566950839874437184) (lf 15101321375) (lf 15101321375))) (node (node (lf 1663115) (lf 3219847) (lf 130851011411976) (lf 1663115)) (node (lf 88859811084653856798556166) (lf 123154362876000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 9150503889449974857772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071983720075411622) (lf 8486511196778003169364) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161191059) (lf 119856096297000) (lf 12349243412) (lf 14161191059)) (node (lf 16040452267) (lf 9150404799263056248856) (lf 16040452267) (lf 16040452267)) (node (lf 1745107) (lf 1117004865827602484) (lf 1745107) (lf 1745107)) (node (lf 1007707) (lf 1103490770289606676) (lf 1007707) (lf 1007707))) (node (node (lf 119309428007063) (lf 9329000500) (lf 828755800662294560) (lf 119309428007063)) (node (lf 1116998273120780440) (lf 105557411659816) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711950553) (lf 1026920777712959542) (lf 16711950553) (lf 16711950553)) (node (lf 3293467) (lf 1071950178057830442) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 7969714090555602108424) (lf 2483134469)) (node (lf 15100813465) (lf 954875280517398604) (lf 7453367408067613327408) (lf 15100813465)) (node (lf 125908377215173) (lf 1026915279751774252) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321433) (lf 9150503904843137646664) (lf 15101321433) (lf 15101321433))) (node (node (lf 385035) (lf 83572212170776) (lf 7231862344203410636812) (lf 385035)) (node (lf 58827026554915) (lf 136348502524010) (lf 58827026554915) (lf 58827026554915)) (node (lf 12249124504285601153036) (lf 8486529189186280128556) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 1035947768177016922) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 94567328596012) (lf 6493992586751244533782) (lf 14295408787)) (node (lf 12953460909) (lf 9150449835259330035736) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632900) (lf 125351439925300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3187075) (lf 1103473178505953306) (lf 3187075) (lf 3187075))) (node (node (lf 7969822190145161560200) (lf 1008906381418037302) (lf 7305658340891777351716) (lf 7969822190145161560200)) (node (lf 34638576148527) (lf 1026920777309929512) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794139) (lf 1117002666804314170) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 118759604838488) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3391845) (lf 7453232278088559411208) (lf 73735)) (node (lf 15235080355) (lf 981901276328181844) (lf 13289062470) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 900814488306401324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 8486529204579442917448) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433759) (lf 918817895927611416) (lf 891813890684928012) (lf 1433759)) (node (lf 11068532857727317475340) (lf 1116976278524985368) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989319) (lf 109955995090996) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 1103469878763061256) (lf 1007667) (lf 1007667))) (node (node (lf 10268893331) (lf 1116987274648551468) (lf 999900282413105174) (lf 10268893331)) (node (lf 29140480991253) (lf 8412670144302153367576) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967054547) (lf 8412580088802280210486) (lf 14967054547) (lf 14967054547)) (node (lf 3211529) (lf 16442982432) (lf 3211529) (lf 3211529))) (node (node (lf 10805747853) (lf 119856096297018) (lf 882806693040783396) (lf 10805747853)) (node (lf 175926222913568) (lf 981890277923356712) (lf 175926222913568) (lf 175926222913568)) (node (lf 999919527894007962) (lf 119853881704506) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522869) (lf 16443326538) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286731) (lf 3195205) (lf 828743704423596040) (lf 286731)) (node (lf 6375596059) (lf 1008911878976176192) (lf 7969849215037097885734) (lf 6375596059)) (node (lf 5033746499) (lf 981901273039798312) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034767) (lf 8486421113790339317824) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 7379382255801213173892) (lf 3391859) (lf 104462731952136) (lf 7379382255801213173892)) (node (lf 1026915284114751620) (lf 1035947767908483083) (lf 118760812511306) (lf 1026915284114751620)) (node (lf 14564270279) (lf 8043681230626878980140) (lf 14564270279) (lf 14564270279)) (node (lf 13208400242012121219110) (lf 9150593979034708475980) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1204243) (lf 9060122664) (lf 6272631656766815633428) (lf 1204243)) (node (lf 3154468903) (lf 1026904284635496472) (lf 3154468903) (lf 3154468903)) (node (lf 1843405) (lf 981894675969933364) (lf 1843405) (lf 1843405)) (node (lf 8121147447) (lf 1103500665357533196) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330320810210796666888) (lf 119855827861556) (lf 7969786158045244817434) (lf 10330320810210796666888)) (node (lf 855785096552530086) (lf 864785690750451752) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48933972287513) (lf 954863183674900534) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 1103500667102363686) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3490125) (lf 7305604282303086018568) (lf 1335435)) (node (lf 53330676293657) (lf 981894679258415176) (lf 7453340383171314171946) (lf 53330676293657)) (node (lf 55531042054213) (lf 1117018059967332392) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070927) (lf 9150593972437638709312) (lf 14967070927) (lf 14967070927))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 6272568601973985820684) (lf 81000834017446539126980612)) (node (lf 1035927981061849222) (lf 1117015861950873696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439491) (lf 8486457131592242069548) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 1026937270387376212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7748434236364146507923) (lf 125353654517800) (lf 108861583835156) (lf 7748434236364146507923)) (node (lf 1450033) (lf 981868287690752024) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 1035944469373550644) (lf 1794259) (lf 1794259)) (node (lf 1711434936395595868) (lf 1103469879702585366) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101715094446217) (lf 100059450884107) (lf 882806692772347936) (lf 101715094446217)) (node (lf 11585104751532957909034) (lf 119852807651368) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711884953) (lf 954868679756480570) (lf 16711884953) (lf 16711884953)) (node (lf 3244321) (lf 855780694478536752) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3342685) (lf 6493992579054663139336) (lf 4630814725)) (node (lf 123708011454609) (lf 1008918475777507404) (lf 108863462883376) (lf 123708011454609)) (node (lf 125907840311429) (lf 819749694074175532) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101304993) (lf 8486457146985404858440) (lf 15101304993) (lf 15101304993))) (node (node (lf 81605370723245044590002182) (lf 83571943833624) (lf 7305658327697637818380) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 83566373699608) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738507) (lf 1116987273641803820) (lf 14832738507) (lf 14832738507)) (node (lf 1958095) (lf 1026943867457142880) (lf 1958095) (lf 1958095))) (node (node (lf 14295408773) (lf 900814492534374444) (lf 91269531746326) (lf 14295408773)) (node (lf 1466419) (lf 8265042148516679974936) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 136347495776308) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3252619) (lf 792718205067329562) (lf 3252619) (lf 3252619))) (node (node (lf 10671579283) (lf 105562176487482) (lf 7010528450110397169700) (lf 10671579283)) (node (lf 106115691372703) (lf 105557411708968) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909840411) (lf 1026932871938015290) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 130854232744046) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122439) (lf 3539301) (lf 7305676339897124077576) (lf 1122439)) (node (lf 1351717) (lf 1026937269984591883) (lf 13557497930) (lf 1351717)) (node (lf 127007083520195) (lf 1008900880973905964) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930162520133) (lf 9150620998433449492552) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1140957193) (lf 981868290710913048) (lf 12349177868) (lf 1140957193)) (node (lf 95119232770189) (lf 7379472332187444281368) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695943) (lf 123151745237044) (lf 1695943) (lf 1695943)) (node (lf 111830139851395718072385586) (lf 1103478674856214536) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 100615985488019) (lf 100059182432267) (lf 108861718052886) (lf 100615985488019)) (node (lf 1387172460461588500) (lf 8265123213309972791320) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967054487) (lf 7822320307239519846454) (lf 14967054487) (lf 14967054487)) (node (lf 3178765) (lf 1103486373316771876) (lf 3178765) (lf 3178765))) (node (node (lf 14832377997) (lf 126452897726522) (lf 7969849213937586257956) (lf 14832377997)) (node (lf 106115691389105) (lf 105560230330408) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869901) (lf 123152416636986) (lf 6241869901) (lf 6241869901)) (node (lf 3522871) (lf 16443490398) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 81372987424776) (lf 548899)) (node (lf 10805829787) (lf 105560230330379) (lf 111061815083046) (lf 10805829787)) (node (lf 15235326147) (lf 116555346772008) (lf 15235326147) (lf 15235326147)) (node (lf 15101321435) (lf 8412670166292385923136) (lf 15101321435) (lf 15101321435))) (node (node (lf 1138699) (lf 3375481) (lf 8191237149027105013768) (lf 1138699)) (node (lf 30239321546787) (lf 1117012563415990362) (lf 30239321546787) (lf 30239321546787)) (node (lf 119310502109321) (lf 900814490588217388) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407143526599) (lf 9150621000632472748108) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570207763) (lf 3892641803) (lf 828753600833699860) (lf 5570207763)) (node (lf 7449468967) (lf 819738698957897752) (lf 7449468967) (lf 7449468967)) (node (lf 15101141137) (lf 109958276907060) (lf 15101141137) (lf 15101141137)) (node (lf 1693419988264583256) (lf 1103469879568367636) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84122774184073) (lf 123154631229492) (lf 12349292570) (lf 84122774184073)) (node (lf 855784546461073558) (lf 981879282806915112) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769369) (lf 8486484158687564480566) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293463) (lf 792727001160351786) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3391829) (lf 6125039683181291503624) (lf 1597603)) (node (lf 10625756967207516176400) (lf 1026930675532202056) (lf 111062083518506) (lf 10625756967207516176400)) (node (lf 97926681115941660810297348) (lf 819749693805723692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 9150620994035402981440) (lf 1843297) (lf 1843297))) (node (node (lf 11610988677) (lf 3383707) (lf 82472767504396) (lf 11610988677)) (node (lf 22542605918217) (lf 1035953265466703883) (lf 22542605918217) (lf 22542605918217)) (node (lf 981896882577490058) (lf 8412697176895033917484) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288167125515646877738) (lf 1117009263874359380) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 29138736029701) (lf 9060565032) (lf 130851816718356) (lf 29138736029701)) (node (lf 35737416572945) (lf 83569997725720) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698569875) (lf 1026940568519524404) (lf 14698569875) (lf 14698569875)) (node (lf 16376365244) (lf 765694408279801878) (lf 16376365244) (lf 16376365244))) (node (node (lf 119307817394313) (lf 900819990360948790) (lf 12349341728) (lf 119307817394313)) (node (lf 12953559213) (lf 136347495333928) (lf 12953559213) (lf 12953559213)) (node (lf 136903762026697) (lf 105560230330426) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162407) (lf 972874284790382640) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 7969732104954111623176) (lf 13221568645)) (node (lf 2885984291) (lf 1035940073810214988) (lf 130853695766576) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 7822239236948668891180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 8412697192288196706376) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433745) (lf 83571943882776) (lf 7453250294686092181516) (lf 1433745)) (node (lf 1417261) (lf 900803493189976088) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 954863182198259764) (lf 14832738501) (lf 14832738501)) (node (lf 1958065) (lf 1117015860944126048) (lf 1958065) (lf 1958065))) (node (node (lf 30238650343447) (lf 981879286095626284) (lf 7305703369191469744150) (lf 30238650343447)) (node (lf 3557187603) (lf 9150485864056349065240) (lf 3557187603) (lf 3557187603)) (node (lf 121510599237829) (lf 981884780365168694) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 1103472079396962336) (lf 3318163) (lf 3318163))) (node (node (lf 10805797013) (lf 109960491499578) (lf 93469494558756) (lf 10805797013)) (node (lf 12819292335) (lf 123151745237032) (lf 12819292335) (lf 12819292335)) (node (lf 104576584816600607743361050) (lf 981901273039798330) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211569) (lf 1103490773510832196) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3506535) (lf 7010555456314998652936) (lf 1122313)) (node (lf 55528357437477) (lf 116557293109332) (lf 15973417070) (lf 55528357437477)) (node (lf 15503843527) (lf 1116987273641410604) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076771388835266596) (lf 8412670172889455689804) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288473609) (lf 1008889885857349643) (lf 5903633724897170210836) (lf 3288473609)) (node (lf 103915728511117) (lf 8412490000317058220056) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 136347495383092) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 1103490769484300296) (lf 1859795) (lf 1859795))) (node (node (lf 6715326495144419672198) (lf 105562176487476) (lf 122055857782806) (lf 6715326495144419672198)) (node (lf 11437512784544503578662) (lf 8486511163792654336024) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14161600663) (lf 9150485880549023481910) (lf 14161600663) (lf 14161600663)) (node (lf 3293453) (lf 1103492970386636836) (lf 3293453) (lf 3293453))) (node (node (lf 990879889287708812) (lf 9329000506) (lf 130852890460196) (lf 990879889287708812)) (node (lf 106115557171361) (lf 981894675969933352) (lf 106115557171361) (lf 106115557171361)) (node (lf 12839366271999406669900) (lf 1117019159478976570) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3473723) (lf 6051162634893771505672) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 6272568599774962565128) (lf 1204357)) (node (lf 10671579287) (lf 1116998270033264704) (lf 7453277332776530870314) (lf 10671579287)) (node (lf 14161633475) (lf 119853881704488) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 8265123235300205346880) (lf 15101321423) (lf 15101321423))) (node (node (lf 614411) (lf 3473785) (lf 108860778528776) (lf 614411)) (node (lf 30239724199971) (lf 1026943869671735392) (lf 30239724199971) (lf 30239724199971)) (node (lf 50033081294923) (lf 8265060173910305767468) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857387704518) (lf 8486484175180238897236) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 5570256915) (lf 109960491499560) (lf 93468420816916) (lf 5570256915)) (node (lf 12819243183) (lf 8043600154838469885976) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 1008918473160097844) (lf 1728595) (lf 1728595)) (node (lf 16712106200) (lf 1103478675661520916) (lf 16712106200) (lf 16712106200))) (node (node (lf 101715631349911) (lf 126452897726516) (lf 7969903251635556663322) (lf 101715631349911)) (node (lf 136902151184537) (lf 94565113888808) (lf 136902151184537) (lf 136902151184537)) (node (lf 14564368585) (lf 8486511180285328752694) (lf 14564368585) (lf 14564368585)) (node (lf 3162395) (lf 1103489672254357546) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 7010483398720960593928) (lf 1409359877)) (node (lf 106113677910169) (lf 1117002667811340360) (lf 12349472816) (lf 106113677910169)) (node (lf 125907840311491) (lf 918828887084269612) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517664) (lf 8265060189303468556360) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 139275) (lf 116557292929035) (lf 6272613637970259607564) (lf 139275)) (node (lf 1333088032240467976) (lf 126450951569419) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 59928551710789) (lf 8412724198492798189612) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742765) (lf 9150593986731289870426) (lf 7315742765) (lf 7315742765))) (node (node (lf 10182981044251920580612) (lf 94567060111404) (lf 7969714098252183502870) (lf 10182981044251920580612)) (node (lf 106114751783085) (lf 8265006119719660945432) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 1026943867054456884) (lf 46734814781461) (lf 46734814781461)) (node (lf 1818814) (lf 1103500666028621846) (lf 1818814) (lf 1818814))) (node (node (lf 7969714099905612644488) (lf 954863185889493046) (lf 118757993938976) (lf 7969714099905612644488)) (node (lf 35738356244535) (lf 918834384642424872) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622395033) (lf 1008916274136809530) (lf 123709622395033) (lf 123709622395033)) (node (lf 3309863) (lf 134703329247300) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 828753600028393480) (lf 11074183301)) (node (lf 12013838499) (lf 1117004865827602443) (lf 999906881764573252) (lf 12013838499)) (node (lf 1630279) (lf 8486322023603420708908) (lf 1630279) (lf 1630279)) (node (lf 106993846205060452603936802) (lf 8412724213885960978504) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 1695883) (lf 864774695634010123) (lf 7231916387398939181068) (lf 1695883)) (node (lf 24741897609229) (lf 1008889885857480728) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1035927976698888244) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1103458883646619656) (lf 974931) (lf 974931))) (node (node (lf 10256632915856673923078) (lf 1026915282369413164) (lf 8781442895090918227990) (lf 10256632915856673923078)) (node (lf 3959840787) (lf 8412634115505134338072) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834406036) (lf 1116992771199549494) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3514795) (lf 134702523744288) (lf 3514795) (lf 3514795))) (node (node (lf 10403094669) (lf 116557292929082) (lf 7305703376888051138596) (lf 10403094669)) (node (lf 35738356162593) (lf 136347495383080) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253867210) (lf 1117009263874179130) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391797) (lf 1103512763743715396) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852274697) (lf 3441003) (lf 7969786148149640167432) (lf 40133852274697)) (node (lf 88255274378863047984037892) (lf 1117009263874179083) (lf 108864805060676) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 8043645201829859950636) (lf 40136939708425) (lf 40136939708425)) (node (lf 134155788370084) (lf 8265123241897275113548) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 11879456909) (lf 83571944275992) (lf 7969669061156398088212) (lf 11879456909)) (node (lf 846773498580123788) (lf 819738698689445912) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040845519) (lf 981890277923356724) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 16442785800) (lf 991349) (lf 991349))) (node (node (lf 48929945346069) (lf 109955995041803) (lf 7305649328194964455450) (lf 48929945346069)) (node (lf 105015777091763) (lf 1026904285038542872) (lf 105015777091763) (lf 105015777091763)) (node (lf 118761350283414) (lf 8412634131997808754742) (lf 118761350283414) (lf 118761350283414)) (node (lf 3244303) (lf 1103512761596231716) (lf 3244303) (lf 3244303))) (node (node (lf 990895282853150860) (lf 900825487650652224) (lf 828759099599880230) (lf 990895282853150860)) (node (lf 869299194305118368) (lf 109958276907048) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1810651) (lf 8265042170506912530496) (lf 1810651) (lf 1810651)) (node (lf 3309887) (lf 7231754255613330292744) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 548869) (lf 3506497) (lf 5903624711100845686792) (lf 548869)) (node (lf 6375612447) (lf 981890277923356683) (lf 972878685722574886) (lf 6375612447)) (node (lf 4765294659) (lf 1026932871938015272) (lf 4765294659) (lf 4765294659)) (node (lf 1810645) (lf 8043699256020504772672) (lf 1810645) (lf 1810645))) (node (node (lf 79791760605869319544422404) (lf 3309935) (lf 12349145096) (lf 79791760605869319544422404)) (node (lf 125355869642914) (lf 1026940568519524363) (lf 111063962566726) (lf 125355869642914)) (node (lf 13490512069) (lf 9150449846254446313516) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 8412724216084984234060) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879587985) (lf 1116976279800709144) (lf 7969714097152671875092) (lf 11879587985)) (node (lf 3288719399) (lf 954846689523826712) (lf 3288719399) (lf 3288719399)) (node (lf 1843407) (lf 1116998268757737524) (lf 1843407) (lf 1843407)) (node (lf 2007269) (lf 134702523580428) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233365) (lf 116557292929076) (lf 7969759136447480545306) (lf 48930482233365)) (node (lf 105015642841255) (lf 94561490010152) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 8265096208204882935862) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 134702523793446) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3375437) (lf 7969669054559328321544) (lf 1335431)) (node (lf 14966841503) (lf 954873081225707592) (lf 909828291207708714) (lf 14966841503)) (node (lf 55531042021443) (lf 1117015860944044072) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070927) (lf 8412724209487914467392) (lf 14967070927) (lf 14967070927))) (node (node (lf 1155085) (lf 3375485) (lf 6051198665889813790732) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 123152416636939) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 8043735273822407524396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084363) (lf 1008922871877861460) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10403111059) (lf 123154362794024) (lf 7969849205141493235732) (lf 10403111059)) (node (lf 12819226791) (lf 900803493190123544) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 981901273039798324) (lf 14698586323) (lf 14698586323)) (node (lf 1007675) (lf 1103500665894404116) (lf 1007675) (lf 1007675))) (node (node (lf 88520954912905) (lf 136348502523956) (lf 7453250305681208459296) (lf 88520954912905)) (node (lf 136352328261784) (lf 109955995041832) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101272217) (lf 1035927976967716918) (lf 15101272217) (lf 15101272217)) (node (lf 3326235) (lf 101166881873968) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 87970057289736) (lf 4630618117)) (node (lf 12953329809) (lf 981896878013235276) (lf 107763951239216) (lf 12953329809)) (node (lf 125907571875973) (lf 1035922479140732972) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321377) (lf 8043735289215570313288) (lf 15101321377) (lf 15101321377))) (node (node (lf 647179) (lf 774702707851493400) (lf 7453223273088327909388) (lf 647179)) (node (lf 90067113590792198824411146) (lf 136347495776267) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 1026915280154820652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503516619794991923246) (lf 9150621008329054142554) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268876933) (lf 864785695515344940) (lf 90170020102166) (lf 10268876933)) (node (lf 11879686289) (lf 7527172385566955733016) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 1117018059967332404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195139) (lf 1103475377529241626) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 100064887128118) (lf 7969741127546529169444) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 1035927976698888232) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 51133398278219) (lf 954875276826345530) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195179) (lf 134705074077790) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3424613) (lf 7969741112153366380552) (lf 188423)) (node (lf 12013887651) (lf 1008922873824018516) (lf 1071965575314260038) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 918828887084318764) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007331) (lf 1026930673317609544) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695903) (lf 918817896196046872) (lf 909828289194442764) (lf 1695903)) (node (lf 11068532859376786243596) (lf 774702702281457688) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731143) (lf 112155286782004) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 1103472077786349576) (lf 811091) (lf 811091))) (node (node (lf 100615985504407) (lf 1116987273641295883) (lf 12349259798) (lf 100615985504407)) (node (lf 1387172460461703204) (lf 8486457120597125791768) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14564352199) (lf 864791191127326774) (lf 14564352199) (lf 14564352199)) (node (lf 3227913) (lf 1103475378200330276) (lf 3227913) (lf 3227913))) (node (node (lf 12684894357) (lf 123154362794042) (lf 891813892295540772) (lf 12684894357)) (node (lf 106115691421881) (lf 1008911876090232872) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810525) (lf 1117012562409111610) (lf 1810525) (lf 1810525)) (node (lf 3359031) (lf 16443441240) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 7010429355525432049672) (lf 548875)) (node (lf 4228112407) (lf 1026926277217255488) (lf 104464745218086) (lf 4228112407)) (node (lf 13356277955) (lf 1008922871206674472) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 918839884214009920) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 900799099506311300) (lf 3424627) (lf 7305793433487435923464) (lf 900799099506311300)) (node (lf 125355869642884) (lf 1035947770391609434) (lf 122060286967896) (lf 125355869642884)) (node (lf 13490512009) (lf 8265042159511796252716) (lf 13490512009) (lf 13490512009)) (node (lf 13208364209366475784230) (lf 1026932872340865100) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 1543675923) (lf 9328558120) (lf 6493992585651732906004) (lf 1543675923)) (node (lf 4228243499) (lf 1035911484024455192) (lf 4228243499) (lf 4228243499)) (node (lf 15101173905) (lf 1008916274136809524) (lf 15101173905) (lf 15101173905)) (node (lf 7986798647) (lf 16442818572) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573011789929414664) (lf 119852807651339) (lf 8781442897289941483546) (lf 10330573011789929414664)) (node (lf 855785096552530070) (lf 900814488306286632) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 66526426865689) (lf 9150539923744552026166) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 16443031590) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3277139) (lf 7453178234893030866952) (lf 1597579)) (node (lf 53330676293649) (lf 1008916276754251848) (lf 7969849217236121141290) (lf 53330676293649)) (node (lf 55531042086981) (lf 126450951569448) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070879) (lf 1026926275271098432) (lf 14967070879) (lf 14967070879))) (node (node (lf 9887797121270329483274) (lf 3473789) (lf 6493929530858903093260) (lf 9887797121270329483274)) (node (lf 1035927981531652230) (lf 1117015860944044043) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 954857686116761644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609034) (lf 9150611997831264501844) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1220629) (lf 126452897726504) (lf 111060607123476) (lf 1220629)) (node (lf 35737416622125) (lf 1008889885857628184) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 116555346772020) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 738672810515529750) (lf 2007261) (lf 2007261))) (node (node (lf 119307280490633) (lf 100064886734902) (lf 891813892027105312) (lf 119307280490633)) (node (lf 11585104751532957909018) (lf 123151745187880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709622493385) (lf 981890277923356730) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277089) (lf 1103489672657010736) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3162463) (lf 828752500516749320) (lf 9463472261)) (node (lf 8265006124671624741008) (lf 1008918476045942860) (lf 7969903263730184568880) (lf 8265006124671624741008)) (node (lf 125908377182341) (lf 7084369473998944649260) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101272225) (lf 954873079279550536) (lf 15101272225) (lf 15101272225))) (node (node (lf 1187979) (lf 83572212269080) (lf 7453232280287582666764) (lf 1187979)) (node (lf 95669055742090) (lf 819738698689347608) (lf 95669055742090) (lf 95669055742090)) (node (lf 13758980237) (lf 864791188308672564) (lf 13758980237) (lf 13758980237)) (node (lf 1958063) (lf 9150612004428334268512) (lf 1958063) (lf 1958063))) (node (node (lf 954846693886673028) (lf 900814492802809900) (lf 6494019608349008805910) (lf 954846693886673028)) (node (lf 3691421747) (lf 8412616101106624823320) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 864791188308705334) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 134702523695130) (lf 3260675) (lf 3260675))) (node (node (lf 14698143899) (lf 105557411708939) (lf 7305676355290286866468) (lf 14698143899)) (node (lf 12953575607) (lf 109955995090984) (lf 12953575607) (lf 12953575607)) (node (lf 104576584825608357357961290) (lf 1035940071326974010) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391789) (lf 1103500668712976446) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3359079) (lf 7453250292487068925960) (lf 1237127)) (node (lf 29140078338083) (lf 1026937272601968724) (lf 14497022040) (lf 29140078338083)) (node (lf 13893181639) (lf 1026915279751823404) (lf 13893181639) (lf 13893181639)) (node (lf 13134604257418382426180) (lf 1117002666804592712) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 2214731789) (lf 981868287690473483) (lf 107761535320076) (lf 2214731789)) (node (lf 103915460059277) (lf 7527046284777389129752) (lf 103915460059277) (lf 103915460059277)) (node (lf 1827023) (lf 125351036928052) (lf 1827023) (lf 1827023)) (node (lf 2007267) (lf 134702523547656) (lf 2007267) (lf 2007267))) (node (node (lf 10671546515) (lf 100064886702132) (lf 8781541974282720559126) (lf 10671546515)) (node (lf 1499191) (lf 8412697165899917639704) (lf 1499191) (lf 1499191)) (node (lf 14564253847) (lf 8043681236124437119030) (lf 14564253847) (lf 14564253847)) (node (lf 3195149) (lf 855774097408770084) (lf 3195149) (lf 3195149))) (node (node (lf 12684796045) (lf 126450682773515) (lf 107763145932836) (lf 12684796045)) (node (lf 106115691389089) (lf 1116998268757737512) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321749) (lf 1117015860944044090) (lf 6510321749) (lf 6510321749)) (node (lf 3359035) (lf 16443621486) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 5682272789415183171592) (lf 77978150488493595035746308)) (node (lf 10805829783) (lf 105562445267008) (lf 118758396592166) (lf 10805829783)) (node (lf 13624729795) (lf 1117009263874179112) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 8486457142587358347328) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 106507) (lf 3408249) (lf 107761266884616) (lf 106507)) (node (lf 30239724216359) (lf 1117012562409111563) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270217) (lf 9150485875051465343020) (lf 14564270217) (lf 14564270217)) (node (lf 131407143526567) (lf 1117004865827848268) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 9328607272) (lf 7969741118750436147220) (lf 1812127763)) (node (lf 7449600047) (lf 7379517368183718068248) (lf 7449600047) (lf 7449600047)) (node (lf 1646737) (lf 1117002666804314164) (lf 1646737) (lf 1646737)) (node (lf 206716307161204) (lf 1103472078591655956) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 101715094462613) (lf 125353386082356) (lf 107762474844186) (lf 101715094462613)) (node (lf 106115288719513) (lf 1008900880973791272) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426767385) (lf 981884781439172662) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326231) (lf 134702523826218) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 6272613635771236352008) (lf 7158066364012550996100)) (node (lf 10805829785) (lf 1035937874518523976) (lf 118758665027626) (lf 10805829785)) (node (lf 117111478853827) (lf 94561892728876) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690051105) (lf 1116998268758081600) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 13758472325) (lf 83571943604235) (lf 6051225687487578062860) (lf 13758472325)) (node (lf 26940786663433) (lf 1117018060974129252) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982089117834) (lf 8486484153190006341676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176132714901618730) (lf 8412724223781565628506) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 46732801155093) (lf 136348502523944) (lf 6493947550754970746902) (lf 46732801155093)) (node (lf 11215841098488869093392) (lf 1116976278525132824) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 1035947767908483124) (lf 1744981) (lf 1744981)) (node (lf 16040845503) (lf 792716006044074006) (lf 16040845503) (lf 16040845503))) (node (node (lf 119309428072601) (lf 918834388602028086) (lf 8191237162221244547104) (lf 119309428072601)) (node (lf 1581245) (lf 100059450884136) (lf 1581245) (lf 1581245)) (node (lf 119311307448473) (lf 918844280247222330) (lf 119311307448473) (lf 119311307448473)) (node (lf 3211559) (lf 16443113520) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 90169080578056) (lf 10000375941)) (node (lf 2886000675) (lf 112157300195339) (lf 909831590682116158) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 8043600165833586163756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 8486484168583169130568) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695889) (lf 83566776221707) (lf 7969759128750899150860) (lf 1695889)) (node (lf 26941055131685) (lf 918817891967893528) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758931085) (lf 981884780365135924) (lf 13758931085) (lf 13758931085)) (node (lf 1949872) (lf 9150621013826612281444) (lf 1949872) (lf 1949872))) (node (node (lf 84022336846697872777953286) (lf 1008900883591462956) (lf 7453277321781414592534) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 7822338305145354944536) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237781) (lf 1008906378532044854) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326211) (lf 1103473178908606496) (lf 3326211) (lf 3326211))) (node (node (lf 10805797005) (lf 112159246352442) (lf 828759099465662500) (lf 10805797005)) (node (lf 12819292319) (lf 125351036928040) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 1008922871206674490) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 1103500669115629636) (lf 3244337) (lf 3244337)))) (node (node (node (lf 22541666164741) (lf 3539303) (lf 7231916385199915925512) (lf 22541666164741)) (node (lf 55528894308389) (lf 116555346771979) (lf 107764890763326) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 7379562415175108132908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134604257418382180388) (lf 8486457149184428113996) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 3288604689) (lf 1008889888743620632) (lf 6051207677487115059220) (lf 3288604689)) (node (lf 103915460010125) (lf 8486276976612030644248) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 900825483422728244) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1103492968507588616) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 105557411659787) (lf 7969714100451206758426) (lf 1253401)) (node (lf 11437512784544503578646) (lf 1008889886529028120) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 7822338321638029361206) (lf 14966907031) (lf 14966907031)) (node (lf 3326221) (lf 1103500666968145956) (lf 3326221) (lf 3326221))) (node (node (lf 990895282853200020) (lf 136348502523962) (lf 6494019617145101828134) (lf 990895282853200020)) (node (lf 106115557105825) (lf 1008916274136809512) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101305051) (lf 136347495776314) (lf 15101305051) (lf 15101305051)) (node (lf 3506491) (lf 6124949611188743929864) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 828744803935240200) (lf 1335429)) (node (lf 12819095707) (lf 918844280247222279) (lf 7969786166841337839658) (lf 12819095707)) (node (lf 15235375299) (lf 1117012562409111592) (lf 15235375299) (lf 15235375299)) (node (lf 1843423) (lf 8412697187890150195264) (lf 1843423) (lf 1843423))) (node (node (lf 1155211) (lf 3506553) (lf 111059801817096) (lf 1155211)) (node (lf 56628540137507) (lf 1035951068658057312) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829174317131) (lf 8412634126500250615852) (lf 58829174317131) (lf 58829174317131)) (node (lf 130857387704486) (lf 981901274113589332) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 10134659219) (lf 112159246352424) (lf 96766955749396) (lf 10134659219)) (node (lf 16040468655) (lf 8264961083723387158552) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1026932871938015284) (lf 6107603027) (lf 6107603027)) (node (lf 16712106168) (lf 134702523645972) (lf 16712106168) (lf 16712106168))) (node (node (lf 119307817394327) (lf 126450682724363) (lf 118757591285786) (lf 119307817394327)) (node (lf 105565532897432) (lf 1116987273641295912) (lf 105565532897432) (lf 105565532897432)) (node (lf 16711885013) (lf 1008906379203444790) (lf 16711885013) (lf 16711885013)) (node (lf 3195163) (lf 1103500667370799146) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 7231844327605877866504) (lf 2483101701)) (node (lf 123708011454623) (lf 1117002668079775816) (lf 1071957878195994672) (lf 123708011454623)) (node (lf 125908377182403) (lf 954857684640104492) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457348640) (lf 8412634141893413404744) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 253969) (lf 123154362793995) (lf 6493974566855176880140) (lf 253969)) (node (lf 1333091880732491784) (lf 126453166194790) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 42336231399437) (lf 8486511174787770613804) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 8486529214475047567450) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981059645284720644) (lf 94567328546860) (lf 87970996813846) (lf 10182981059645284720644)) (node (lf 11879702701) (lf 8412580072309605793816) (lf 11879702701) (lf 11879702701)) (node (lf 51133264076869) (lf 1035951066443415604) (lf 51133264076869) (lf 51133264076869)) (node (lf 15973728446) (lf 16442900502) (lf 15973728446) (lf 15973728446))) (node (node (lf 7969822190145161576596) (lf 981884783385329718) (lf 6272640672762163413028) (lf 7969822190145161576596)) (node (lf 35738356244527) (lf 954863182198259752) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930329) (lf 1026930672914726970) (lf 136904298930329) (lf 136904298930329)) (node (lf 3408169) (lf 134703463465030) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 7010510420318724866056) (lf 13221666949)) (node (lf 15235063971) (lf 1117004867103031372) (lf 13154844740) (lf 15235063971)) (node (lf 56629748359235) (lf 819749697295401004) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504023779) (lf 8486511190180933402696) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302663) (lf 864774700667502616) (lf 7969786150348663422988) (lf 1302663)) (node (lf 59926403964941) (lf 1026904284635398168) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302214727) (lf 100062672109620) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 1103463281693196296) (lf 974899) (lf 974899))) (node (node (lf 10256632915856606773254) (lf 1035922479140667403) (lf 882806692101259286) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 9150503878454858579992) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 7822284278442500816950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 1103486373048336416) (lf 3547567) (lf 3547567))) (node (node (lf 12684845205) (lf 116553870163979) (lf 7453277329477995986980) (lf 12684845205)) (node (lf 175926223028272) (lf 900825483422728232) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253867162) (lf 1008926169741606970) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424565) (lf 1103500669249847366) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134926082057) (lf 3457387) (lf 96766150443016) (lf 40134926082057)) (node (lf 88255274414891845003001860) (lf 1117009265149542484) (lf 111063828348996) (lf 88255274414891845003001860)) (node (lf 48933166964745) (lf 8265006130714777223212) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099004218327990436) (lf 8412697194487219961932) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187981) (lf 83569997447179) (lf 82473304375316) (lf 1187981)) (node (lf 846771849111306380) (lf 83566776451096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101190349) (lf 1008911876090232884) (lf 15101190349) (lf 15101190349)) (node (lf 958565) (lf 1103512759717183496) (lf 958565) (lf 958565))) (node (node (lf 18143619768329) (lf 109960491499572) (lf 7453223280784909303834) (lf 18143619768329)) (node (lf 101717107957911) (lf 9150611964845915668504) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060287819926) (lf 8486421108292781178934) (lf 122060287819926) (lf 122060287819926)) (node (lf 3260687) (lf 1071946879522947108) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 900825487919087680) (lf 7305703377987562766374) (lf 1302559)) (node (lf 869299194305052832) (lf 1117002666804314152) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101305045) (lf 8412616123096857378880) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 7305541231908302716936) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e269c48080a6530b541424193842e01bc0c99328a75702649d553b78fc21f4644487d0a76b03d49a641f5876a0be20f9c1f50e6607ca38ec5a90e394d76027806f26b94e06105806906e24e02995c11700ce4caa412c7ff10494b7602992dc8117014404553b391461e729d8c10f02f2055a3bfc2772541183e01a8458819b03343bf888510a2183a952c0a325494aee02a92baa75f01b4029808ea75b1dfc066535d83424d72964c05325914eae08881c8a753042c27680eaa74f042c9d2c4ef01d51d563aa80ac81170654045478b910a1e2a9d1c0ff03f91d463a88762a7430c3498e539f831608ca9cec0a3063203aa259c0a509654e6e1a380ea8f5303ac04f81f88f1b1ea43c644b7814a12da9ccc071063603aa3b5c3710ed54e5e01d80aca72b03fc18047838f0603320acc06502fe05623bcc77901990a3e14782a4911b22ac44686eca67f096c180532780ca0ad401f80808f7b02e417f476b80ca1dac42987bd0546004400293268ed701943b58795267d4e4e3c887a08e93005c06687490e8d1f2e42987ca901f028c407538b84b64e2a1e3c20b01320f1a9c8c28705164e3e12d82fc90331ffc40c47fd872a0e8a1e3c3c703921e963fe88530f491d563aa80cca71b0164176825b05091dee3bd80cca6e3028c9b8538b81460ba41685389a6ae08c29c3c34505f94cde12c9336a70b019407680a901064e0e9aa8770a703045c0ab42c787520b1a9bfc5ab03794c660389318a6fb026c163537b86620f923f8c8ab0fe14de63c887aca6ef123c2be537581fa0bcc1a55373913220129b8c26106420b4a9b7c71726db1cb444b88ab11511f0644487c0a6d7090c1fe47198dfa147c2c785eb0e314c6618d9318a6d34b8c31e532ba6561f22421c8ab1085226644d88988f031e0406653678b3e0e9a41ac8ab10691fbe381835106d11d861ef87610fdd4d961a883668337066c9ac536389e203aa9a8c70326a14d660369358a6c301bc111838302e94d461a89350a6bf228c3e2535d81f2022a9adc2570d0e0a9a3dcc8930f714d66082808aa6af1eb49aac8930ecd4d3603482b726994d4e03381588e9b019c3a6535186ce4bb41d7534f916a1fba3eac1090c9e093a3e3c70306ce4c2c38b43378f8e1f5419b534d807a02023b7c8a50edd4a9e376872d254e222a9a5c8a50f8d4d261258402a68f08049a2c0cd01561d563bc88a30ed91d1607882e1066d001e3da87bd0e8a1d543b18817000d1df63be80cc800f001c04248139126204a9a1c7bd10a6205a9a0c25705494cfe040800302ad4cf63b787d5914a1f5299dd33b01991f663ec80cc8f23224c3c8533b8f22224c3be47d98efe4b5c0ab474d819a1df43a6879102bd0ce619c87550fb1001e0038464a673228c3c6531b8102033498d8762a66f0c9c038838105511e8e44287a2a6474c8c3da53358412055a999c32707214cc645187b4904301b4045479f914a1e7a407c25b05a51d46451880e8e9322943bd400983961e7c3d187490ea21dec41080cd001212923d4c7450f5208ca997c0d306954cb6066877d26571d343c88158a653047c0ba47938f2622143dd532782ae0204992c78d2647228c3b15321914a1e1a98fc7550f7921ee455887a851f1ef406687550f010a1e143801f051d074e05081d2a63b095c15141d3824e074a98dc8a30ef14c6612c82a8812301b404853178ab2053a98ac021006a0a1295ec0552579229e453872ca62702840e953118d921cea97fc39702d60d7c1c747ed8e121104302855a8ebf1d7c3f652eda5fe1fba390c7090b3e1c82131c26304ca1bea3aec3b70c124bb238cc54710761c643ae889ea61f05ac1c847598e5a1d64454530d8e161c5297bd2f70fdd4c2e44b87dd91561f723adc8990eb620141ef53098e0a0e6439047598eb2215c31d530784be00da3b0c76110014c1611683e0a6070f841bb88010fcf22d43f353018e1214942d08607029215723efc7df07c21d6c40252ff916a1f6a97ec6070e694bee1b492d18e5a4b443ef442188e61082447c88f0dd920de44d88368f371d743cd52f99066210645a8840a5ef22d444a52f58e0a1c72979c89b0fbd4bc61ff834186920d040754669806200cc33452ef84d20c9416652ed848e02cc0fc52eb8dde4ab2974c3b70e694b9e19082cca5cb18ec971c8991136216233dc7070cf54b8600e803308a54b7e19182cca5bb01b4081808aa587105c96152db814a13cc20b84b68ff7228c3fd52d9876a1cd296bc8850f254b5606e80e3006d4b4e396886725a3226c456425f84ba097c37d52cf836e170a966c4fd01d54b2e37a857aa593040403681b30115213e451884ea58f1c1439052c580da040c04752c3814a13cc25752c18c9a1cd295cc0a508224ae295fc4ed00e6121c2078476a57b01b40828493011d4aee03681050926023295cc4cb09d612ba95bc72d07be22a44558802a56b1c342ca8718a5671824958c3b90e694abe37892ad876e4aae3048734a55317b439284a30d76173c3968841254f22d445352a5864a0b3a951c7250d76128c35952a18dfa1c5c338929f912e21964558864a53b0b8c39687d1111222ba94dc6010e694a6639285ed0946175228ac69b2525140e281851501d54a5e37e870d0e3114a6294852b006d4a563938357077a0eb2949c26106420ac238ac6fd0e29) (ReplayFast.packedGroup 6 0x267c4af89ef06a20ecc49887f4a88f511c55e87230132027404d872d114e1fe443786b5289f1ba41d989eea89b1cb436c871492631f4417282731261512e4538351269e0ecaa24c6290e79511e381899ea88b026404d83b113dd510e1a883b2a88316d497a543f864a096c166543d813a026ca19543b8dfe20c2a1cd36d0e2950de27794358a3203aaa19c6570d6950c628f85d4902f01a440b8813263e1df400682a4a85f0274271877881f7027c07d80eaa85b007414247a98c121d741db87a8a85717ec2f1542987520f22a13c05d05151d46232875101094e9610d810927495096021806701de02a444493390ed9508e383828aa843180c0fe541f8c4e507629685dca7c702a49f18232a837065c0ba541987ba081498e5417841e0dc40ab54158a5a17dc30a85dc866f0b5c19b5413892e024a34ac6950df54e0615a92e690a34a4c0f9441b8c1202ea20cc41b08321bea3c9c37127021e4c151461190a21842a08c8b508a50fde1fb873483d707b40f58734a81f13b423b540d829e181c0fc540b8a4a156aa04c85d108a173aa03c6cd0e714c8e129932726460a8aa02c06f044603aaa01c647049d0fce1f98734a803187c39e53ff81064e0c05553fd844a05d29fdc103279b01449e653f98bd220ba9fbc4b901554fd6074851aa7e7041c960851aa7e3089c1ec53ef8c0a1cd29f6c3a9041607229f5c31d044e4e9a966c22725991fb62ce85250fd94fa62038462a7cf0ee417f4521844601bc29053e5846602ac9f1c76f0f554f862f9872ca59b0cac96647898f121dc2995d32b05914f7e9d981caa7bb0d441d653db892a02429ecc03505154f5e276851aa7ab0bdc39a5351a6a21d8a9e9c40f08a54f463b487af04654de631c823326f24d4a9e7c54302794f360d68820a7974d4c9c981ca916322c43c253c98f161d3a9e3c02705094f161d592a6a7874c8c97353c180620a129dfc6ed0fb54ef60298820914b22943e453bb87b20cac39c53b184464ea608f8174a74320243965397808602a29c4d2d30ce94e1642085cea6cb1e440ac535b840200f498e5351a67205629a6c0ff09ae02ea9a3c40f08ad4d0e3b893418f224d4a19bc30504aa0cdc16453358e5a20241f048b5882a104c37d48b38c3e1ce2458d33926a522be3f387da915b04040d38051104122ae084851a915320b443047bb8ede02a20afc7bb25ae057a452c7b925cd228e0bf92de91374d0c2324893822e057a004c09d00111d5604b8754851f01a4147489181de4d1a003c06b000d0b1e04d82c6911f01ac9ad488b812e4e12444c2032761221e03993a882b3080c0ac4885812e4e5a43fc72726a1219e02e8284810b0194042408180ca0202043c065010d020e03280828d6f1c8c35b46b38e461aca35ac7230d691ac639186b08d5f1c8c35745d38e4a174a2e7c7250b9d19ce37f86728ceb1bfc33a41c981320722151c069054502b604b80ac8593026c16441cb8132072a232c06b08c902a604b80a8894f0274253446380d6118a234c06b08d1119e0358466854f01a415342a580d20a920afc06702bd056e033815a82bb019c0ae415780ce055a252c09d094902ae04b80aa815f025c057436b8e060daa1b4c70306d10db6381836c8a931c042a4454d8e0215322a5c7010a95151e380854686cf1c0c1b342cb81360b2a38bc6fd0e2d0eb639383ac8bab1c942ea45d18e4a17421d9c72707650ec639383b0875f1c9c1d7471b8dfa1c6a2a2c7010a8919de37f86768cdf1bfc33746718dfe19c238ec7050e39022e037808a90bb226c44747eb91361faa426c89b10cd20a6455884c903f22ac41447cf91561f3a3a5c8930e951e2644987888e23228c388465d914619723bcc8a30ef11d0e45187429017228c40f4809901620223fcc80b0ff11f9640587e48fa7202c3e947c390161f0a42dc85d10b5212642e88489077217441d482d90ba20b243cc88910fd21ce444887290572224415481d91122072434c88910d11bb645a86ec90df22d443c47ff916a21ba2fac7ff0be9148e3ff852290a7214c4434757910a1d5a428c88510a120fe442883e8f5f22143d74747914a1d1a406c8a510191ec645287b08e5b22cc396486191621cb2426c8a90e5920c6457872c905f22b4396471191221c42376c88b0dd91976430865c8beb21342fa45239062148a3abc82f0a45005e3ab80168ea71d4c00b474f8e9e005a3a5c74b002d1d1e3a380168e871d0c00b531d81e601949c452ef86460b4a973c06927414b7e08b806726694b1610093aaa52703e402788208f8b1c0c9b247b581464bba3cec0a325cd1e1e05192de895f029425740bb813e02ea33ec7070cf914560388514855301c415444b1814a12c225ac0a509690ac603882b0855b01c415642ab80e20aaa157c071055d0b4e05182d2859b028c16642cf81460b3a168c0a305a11576384855c88ef01cc23b417580de05d2046c06d0119024e03680928d031c1c340467f8e0e19fa2b1c7090ac5157e384855e8ab71c242ad45618e121582047c06d011d1c7e382871e8ecf014c962465b80e24a4a290c32b26c50b6e15b80f70402095c04c830700d204440c2803d269a1d8c3b287671146229444987430f3a1ed43e287870f5a005c9d581cb26824c74164813d0466196c29083ab0e1e0b6c2f792a6a77301bc10b819d02e9)) (q (ReplayFast.packedGroup 6 0x1af416183b30d62536e43c87f4a8c720c4434866ea77321e435853a185fe4e1e00d802d0515267e4cf86b0a107420c38b52598e66495e04f80a3270d179605280a10a5a18a42f252298e4e20a2911c72729b5439e38690e6a1d31f94a7350e786ee1c54841c75f1141271e30f865093731af44e348af86a24bea218c0a501420b7e29685e2833f00ec0419383110906660cf802b01b205d40a8819921060b7c21882df0dfa00ac06c81752602067c0a880dd01b6008c04f80a107760f641db82430f5226d40f981f9025e179c2fe88af137a27144dc89c10a3e161c2a3883b21ce271a457c6fd115e262c4c289951322147c2c3854710762694873c7270d762182457c70d06ae0da44578376a1c7293c2c38a4493ff29e42c38aa8886310c4260c3b726d510c605286fd26021c9c04f80a321ce10c41dc82fd05fe26d4196826d21d227fc87192571f761cd41ef85e70c12200c95b87dd09821f144c24a0d937a161c4e249ff940a161c50649b5813e0284301824503f110c68739301136a10c450285870b16283428989fe88631c341ab809f014602841de84312446438c1bb82290fd21fac0f987dd100a04bc1ef836905b224fa4dad301137a161c2c589c50a2626d2874d0e90b0e28141de89bca1d328341de89c4a1cf028c050919124520ea492c44318e1a0d5c1de930285bf00ac06c8175210606640cf80db05be0ee41db83d90861420e04f80a1033a065c0f9443181464b1c4e58a1d12d20ef491182c315910b7e01580d902ea0664980819f0e4e036c052809f01420b7c114824303264ee41ec81fb0bce18249638a5f139629fc50e8701077a438c92b83e109824e8216fc02b01b205d40cc930102ee027c05081f303f204bc0cb81950bce18242fe92c714be2a6453f89ab0a3e029404f80a30fde1f8c41d854b085210c456484a321ce420c91382c31115067e01580d902ea06640cf819729e200ac06c8175033e064c097930113c226bc04f80a10e1a0b7c0fc85e70bfa180c4f289e90a3e161ca3142df805603640ba819f12e626bc1a7812f2602278406d83b706d20f643f288a1252e161ca72419f805603640ba81992602278438089af013e028c05081f3277209144f485ef033e0ee44a292c713f6161c94b90e924523f1444b82df1051067e04f80a103f618242fe89db13ca1c940cf94f1a58e27ea0cfc5ef0e02029404f8587252e43a49348897098220a20ccc09f014206640cf81f2a9df0ed41a28402a89f161c28f944f105d53b6a428544a9d70a1434054e98b5a4b1aa73c8a10e2d5396a0089e8a9c70c8413082aaa9c30c6ca6b54df80b602eaa6ecc11180210ac5f954db8d7a0b0c453934f0759536613382690df5535e12c82aaa9ab0ee4a4354d380d2094c3a154d1820e0fe41a554cf89c61034343846888cf1a1c23354cd896212dc2fd895ea99702742708778a9930c4c109877c9fe703c407b8ff2a98f060c0ae54c5820e530e10c80eaa983041c10d80eaa77b04049de54bf80a60232a5ed291242e1a1c94454bba53e1c5aa5cc06f2971294632b8674944352ec510842d14a152ee2178429146552e6039857e86f713ec39c437386e61b7c1bd54b780ba053a158c69b056107261048117039152d618e834aa9671dbc05554b190b621829fbc0ed0076191c9fb851aa79f012c9e754af81460c8c07554ad8c524c4aa55c7470ec91eee3dd8764a65b019c99647a184124d043d081c8a953095416e937ca94f10242039248a91b13cca46533b84064cec0ae54a58bde216431d54a38b36168c22954a1a5e62012a4fc2f905fa07b49ea549d8c1202e40fe549b8caa19c2a4cc6030ca1525e2ff8734a92b17fc2ad54938cf6108c2a254918a4e156aa47c7050e69523620b8476a917213443e548981720c0222dc36b0dd219d2228c4510042116aa43c0ff0175521641d8860a90720ac26354818bf2149c2ae543d8d7250f2a3fc83510ca19bc3738544a8fb17cc21784c6a8f714942cd855ca8f3149c2b0547788921582359c6bd114e21bc359547582d61602a39c44528e314942af546f906221e435a44138dea19f433d80610826114aa36c5250ab951ae43787cca8d3112433f54678fe64bcc3f7546582d60e3aa31d4570a8d209e4378826a8c3108c2ad545f82d616842bd545d888a19eaa2dc663006d516629286070ab5515e41d889f0e29515604c809d2862147ca29c845289f20dc2a35445912e1c5242cc85710b220d49cdc8990a8e1b7438a4abd829a158255ac6630cc200da550c5870a8e04bc0fe8a8d8452190a539c5270bb9257e29685de926324c4550861f12bd294e19f939a92bf257c5298abc92bf257c42587f90e7e0eeca224a5392be211c43c884b0ff2026404e809b0d8a513c35b495f92622a8404c895f0a3a2af45398a8d253214345294a738a5a257e04c809d156a29cca18895f151950c62f5943092bf24c4550861f12be230404a85df28a3073ca1ac7390d9e1b34a1a54478d9e03aa9b9d37307c12ad64988aa10c3e1ce436686cf12be230404a824913df166c3284249849208ec075499f90f220c24afc099013a179c2fb85ff133d24c64af89310c12294c35d8abc933f2a34a188a7292bf24c44af8ab50d722af24afc9310e0e1cd41dc895f0d7a2af2498c099012e026ca2385e70bde29cc38487350772) (q (ReplayFast.packedGroup 6 0x26f44fd86fd135e25144b9898b13d2429c0c6889710520a2639189f4831b17bc2f489e1201e2792011c98b0046063405280a3137a25a4144900f1532239c52f92271591239e30288e689431c3c32c92a68513008c4de92a3156212840c68a7f258e17bc4b48509147e16141448ac923ca006c0168545084653aa8f2c2c306ae20e44198879269e47941d68aa987761cea144c93b147e29fc4b4802f003600b455d8457051210b455451e58d8a0b0c35e91e50d614b1e05280a10a3a147ca158a98a547008c4de896909422b24161892914be2ac453f85ef0e020d5c39392c725461b5c196929ca5470b0c0c686c50daa0edc1fd83bb0e6e0eb44a087f5153221e495152c7804625a4a7b893aa3cb19643648ac2955309d48f249c584ea19da4e0c6bb2a0926f60c6871e9373195437f92a69283029405085fd0bc11286011818d1396262c25085e51381128639084a091a752c431e44a1928226f41db89c501ba033ca7492c711a616a425089238c12146a250c7010bd226e4393809f014207ec097948529f1008e0c689230942008a53cc5250c3e15ea011c98b138a23ac011898b014a028c53c86090bfa293c5428aa9244f0b0c2519226a45b20ec2a24a79876e255604f802b003602840a781fa8943248c25088eb8c0e239e1db944e8943128447385e70bde17a42188a6491cf18d4011872711ce23ac2c3895491d723ac35e8a7892ab08a44aa8a0d90b6190a473c63500460edc8bc402386ae1bf439380dd01b60364011809f01420edc12181f903e61ea42f385fd025e239c1b487e50e5a24a63618928894318d437e8727013e02844dc83b7094228344de85ef10c220ec42d949f11a6090c0fc81f30bfa04bc916549f8bde027c05094fd045207e40f985fd293d53f62f78642a93f04bca7c89c089430edc04f80a10c0e07e412184a092ab1bf4393889f10c24a5c4dc49239282248c4aa51518b5615ea4aac95512a526d62fb89b492ab1c341db898b12b2161c2f78715112e227c41a885b151a2552491c941013e02848a886071245454630388cb0dfa027c05083b7131607ec4ac812f256a24fc888c8970fba1fba491c3b7029207ea0c6c18d22a2248c8899110a8f70eeca00544f8e121cd29cdc7e511421c5292bc8590c7944464a0870d076e262c888895912a617bc2c38715112e20d4a7d8955813e02840fc81f30bfa04bc92c8954a43b1aec4b151d98d8a1cea8e6c09f0036028c016828b05fd470e04f80a305f946fe2d7855aa24f19c488bc8690fc1444e1da9256a1ef0d3c1b44923831a454449189af076e262c4f490a72222225c87b89e0a223027c050860703f605241d1498b876e027c050898aa1ef20d41db89730dfa17bc2c38829013e028439286e313ca151c2fe90b7825e07ea853c70d0e2d25ce35e89f492df17fca3d44a18e4e1bf44dc896f138a234c88b87ef12e61f944de872d201e17a44e0449d893a12843a44923831a248c8a85051a5a21f12805c8970fba1f12487c90f04e609ec496490f921e09d44cd4a598cae19c24dac0a5014218642f0498b8c06092c0fc49738bde1bf42c38861105e20ec9cd48eb8dfa23ac4de8a6926da4ad2494c6bd14b1248e1db80dd01b60364011809f01420e8c12189b503e607e43d4812f0292179c2fe88e70fde1f8c3f2883b1246438c52292591495248e39386fd214d239e39386fd132a26144c589910d86513a0c6c19901b6033c052809f0036028c0168705073a208415483b722f20fe41f7824b224e06344b9890f12460a1449f88e7134a0b0c39a86090bfa26144c884a321aa0b8490e48e78146239a491c3f9076e028ca4f418d873a0edc8bc83ef04960fe438292fd0319239e85b88e70752470c82882b723b1239e8e6914306e246fa0c6d1790452027c015801b014600b4050814f03f6179c30485fd05fa0a140c6892514ca23c44aa813704e643dc8858371222106361a7818d11b227844f4813706d245eca7c418d869e033c00d882112461f8c473879b107623dc4948a6912b204dc28f8273031a151c0c190f692471fbc1b38923026e231413988ca9247248c139895291cf1c9438187e52016239c09b8a45214e254a473c7e50e4a239c46590a78d861cb2805c7e31076033c00d8821014a027c80588c511d6239c465851f04e6152c88984bf214d402e3f1883b0f360634a7c892312a601fc1398a2921ee16a480554f98b12496628f8546a24f027c015801b014226bc469896f138a0d4488b83690fc620ec893814f137a07ec2c485ef0bfa48b62a3851f1381449e38292fca22f027c050812f026e07ec30389bca01f029405085f929fd402e893818306e2445a0c6c18d201e0dc48055127a01e060c8935151833227ec4e580db005a53e415494fd22a249644b451518bfa2a643048a5f014a027c051802d01420b5443381f307de2b2416184a322a248b2a7cd4f912d224eca7e86090bfa297c54c80a5014626ac5648273058647ee25191d0a2a345441b891faaa0b195c161950389461ad2a80c547281b0da48bdc7e5107945e604f802b00360284a0681f2a16f027c05180a1216e45e416c917aa9ff149c2f154fd876e027c05081f929f7090c1d154f9876e027c05182fea9ef09cc4d554f5803600b414254f380760202a78c3b5013e006c051802d25b2539ea1182fea9cb) (ReplayFast.packedGroup 6 0x4a3c037847d0d56018c0bf94a50d0e4cec948873724f1529656088fb294a052453846aba2e655648b546a7a35a11e403e80e301a201c4ab7847d08fe3c8c88c912b0a36132c26b84d5097244bc854809d09be103401d80ed026255d489a83150d0e1b1c56086a70d56529438d8a71112e1124432866f156555d6898806f21fe01c488c95738daa447c39a82b7060e0cecab591088677018c19d8203263555c63ee836caadf01cc896556d8c0a51b2aabc0df01a2555a791c02900321c2438384571e4555ae0db88daaad300ec98d51ada24a46b4ab481ab235d55a60399565a4de11fc93251af88f201f40399568a35b11e403e806f2aca05dc2c991af08fa55ac2e1855922be05fc8d6556ba2c605fc8d8556580fa01bc0369565038624142c8926eaacb11e403e80732aca55a62e185592acf497c23e9264aacb160c2d0923908fa11e407180d10a3655940388019004e482c92f8fc9056a0adc26a91eb247a1cd41788284aacb01f449b94a5124148e60399264a44b489416c9238aac7025c01d80ab0ee21db49aa87910ef2020414b8156aac31c1c39a555faa1e1c6aa3bc5250c0a51daaaec72b0bce17bc47485250ac2112447c866f0cae23f2aadc2f506954cee1b88313267555660d885590b85555e0db824eaaab1034252555381be009498955518a3e15144198841269e17449628231077e0eb2aa7c8972a9b1f741b3554b84ee1f12888d1110e3555261b887d8aa8f037c0688177049e44a23c4c0ab0f1204f23a8c5ef0c79001600a80050ea15516219880d0ec9271636089c4a25301bc03691288e9305540a98748aa870e6438f5541826e1532507c97504ee283aa9fc07300e201b483191c5057247faa9ec07300de15f29dfd3bf06cd41f615982b520f954ee88b8366aa6b54eca9c9534aa7723cc47095390b0a23a203ec07d25e954e6039806f0a4a15f2a9ad5350b1a1624517553594ce164c513552982fe251a4e1c9c3153e0a6c49349479186251c468549da10a060480f5129a20644a4806806f00da472e0bc901ea25301bc881806d2075440e881817f030a43e2881d10302f644ea0afc15f054d25ce0128019029d236e06f80d110eb0edc1274871856641fa3ebc3b929390f8e3ee8368867701bc0bf818521fd0a8651788e1045a27f2098c07300e21b24351407d8b5a21c448688c300da009400c807d0b3e24840a78137202901f6438871d0e3e160c2d683e32a521b5c364892f126a1964362891b124e230c03c807d07322444387890d11720f6c2c1807300de018c012801910ea0a8414f88db22b645b419d845f0fae1d2c2cf8131029e43fa46dc3991222230c012801902fe05ec1b8859f029e44241f7912890eb01c4037914d0d1a05fca9a887490e31c7c2c185ad0e3a0f8c1cc807100de236ca9486d70d8a1b248e5807f136625ec51b8a39069e0a6c3878659229a480c346817b057225cc43851cb81c6034428d95290e0a01c40368019004e41fc83482b320ae0a1430492d891b7236c4684947853623ea46dc8e10e0a038c068807300e201b428d95290dae1b2447d829b242641a423e83b72422235626a873487c71c1407180e101a20064013953b07c6236c4a3851b0c121cd446683b906960a1446382cd11aa0cc413991cb058623f24a3c22d145e01fc07180e101a201b400c80270a36182439a899307720d2c1428957066209cc82648db81c603444fe88db00fe146c0368019004e182439a897507720a144a3827320ad0f8e06f80d1049e01b4a9e83e313fa54e446d553daa7a23ca1f1c64110be20241f1553d80da28bca9cc07f208d0f8e038806d208e468ca9c82b707c61b54554553b9186249c48c822d0c82215c42f87dd1012249c48c88c3045a034407180e100e201bc013851b121a0e7c1f283e112260cb41dd87c5072a09b437b82d30cfa489c4cb8908aa7301c4036885390a6411aa9bc8cd0f8a2352a9ac85b0c8154ce2fe8734aa6345ec3f751af80e601bc0369161210205fc8d751d7856e0ad48eb552f80e601c4a96c65f0d41479e039806d21020ad48f3552b80e201bc1e78392aa531b5439d83ed0e3d539e39894e6a64b4c940ae5527860e0a3a003c00705494c0e104820b260509ae37a86f904d554962fe81fc811b013c07c808ca7b701549ed44fb89f611da429d1ab056e468a2ebc5d72625208e13182a88d8f129c36388531045224e1048892aa4714bc20f86faaa430c34153551f8bf612a4a0f551d8412045c0bc93caaa3703e40475519845a545e9b9871a94f30ee40fc94210d2b0484989438989ee107c25841938c3e22cca00859b12de271c53c81930712149438485790ab61a5495f5515906221e4357551390de1f6a4cbd513125609cc4cb551384f609d4486551180e20aac01680eaaa1f225c432866eaa1b1b2439c550b8d86130aa84c5250df553ae35f94ea88b710b422d85490dce1bac33a911706d1116e41c883d10d21f9422d5507885a541632b866eaa0305ac8a894f6a9ff1b7436f9500a9fb0f3c39e54f78a5a1774a468580a9d710ac337549f8cbe19ea963c6550d7e19bc26192a3905a21aa913c3b901720bf28f2c439088e00da558c6c104ea0cc41734a7f8e0641424f0c29b241526f632f84710d4126be889802292e71f741b54945905e239e9798366831b111424c40238046)))) (q (q (ReplayFast.packedGroup 6 0x405481481b1223a0844823906904561b5483f8973060e155c39a81ef200a077c04b8047112240c2115c07300e201b435190a500c60c543438a9f11f62304234881304561df28b4c605225b14942b0512b800650ba2a8c00300da1544843510580e601c4350455180061544ac74a6b88f229aa353c06d004a006438486a71dbd3c8e28694d48aa301b47919014800701cc03880032426441402080032b1e06ac03985510c6a19243279135040e44b47df873500de01cc8b080f30032009c1dc912b050a479a896c64900e63f84896873503624a444b9513580e646ea88ec1b1223944be30485608aa311e400181192b1e06ac039956700e644b430581b10aa2167c4b94551836201cc0378550a25705fc9e8511f85c202b2882c119000601cc93e50fb913a1c6a001d11f000611f408c958f00de193c89590fb02fe4412895d58f223e000c0bb91aea23f000c0bb847d023201bc895911f02fe45aa88fd1bd237244760f495748007046403995672b1e046423e8003036244aa001c1ab023211f488c821109ca22dc039807100c6484400192470daa1a8c98b92848aa3170c2a88580a23301bc8b54119ab1e046423c80290032038c068833ba946146a08cd1b72b1e009400c916902310a7e037806d040e084480c41198a1a06ac8c98479067501e618382b701ea018c001877d02ee01e4409811908d2004414f874c8eab0c543aa433ba67612e4272920900e201bc031911921fe135426584d7042244bc854809d007603b488e94cf226a1b5488f82b7060e000c19d81772aea442288ec0ed013a01c488c80e100c6009c40888130ede1df4442830d05aa0b3488e559787725582acac2c32529564e039806f2adf1bd42c052918b624a428c9d1b72326563aa52c60b0b01464e8c9956ea36f48e4a1781ab09ca11e401480192b26114c26b84cb2b1e01c40378063224a49b48b3920b21da027410880ed294a48f40018177236d5296038920b00de459c014801908a6132c93680630daa49d44b98315299e05dca525593ab1e156489255918df21602ac7c1ab2b1b182ca5c558b8e2e4c2c1b4400381ea0adc1838779265a1d8c0018080ab1349f42409288ab0f11f423f9280ab0b0f9c1ec53d1a7a20202ac1d1170ced55ee9048fd6aaef1cdc36b5323856a4c8aa93c32d056e54fa230c60108a506ae23081ab2737187ca5c53178d0e23ea93dc07300da427423d9096a4d70064a6a8734a4c71494a4a525da1d243da904c02900321c2438384568357118403681ab0c8a428a8dec02500321c240a74a6b944229042158a6aa1d717ac92c4f23836246ba0d5c4611e4606ac2cd847d00e619148759262835711847918645035546be2cd89728a934e6c3f741ab8a9246bc0d591b78ab225ca0d5c1b1035646ca8d7c64f236d464e2ac90ea8a9301cc01280190a9249ec93191698ab21a9e0d8814e8a93152423c86490b361a9c92e90eb836225ca353c0f300e201bc03180290032115c22987070972132c26b89730e6a06c40ef91932412459493590eb022e0824abc4549804a00640bb931700de1914327916902fe46da230cf230d4e01f4556952708c2160c0988a9f0e161c5444b87dd106a55dc23e91bd235e160c2d08a670a921bac1b48992aaef01f42308f2308f201b484381b12aed46f60d8957a88c354e4353807d155a299c2c588710d4e01f45568a670b16549c45f8f2308f201cc038806300520064abf845708a61c1c25c9565242e04c454f84d709aa52f423090f30daa00ec4b9873524a206a40ef8307237a22448cf557f88fa4a02a93c6a700fa2ab479180732a4e299c2c5928900fa11e42e181b12471549ea93957f0d4e1684abd55279e4655fc2ab870900fa01cc03690810362549aabfd57f08f2038c068851b2b031814a05557f8d4e01f45568f2308f255fc533858b2b02556491c558180e64a22abfcf230ab254e2abec6df06d155ce44b87dd21ed44ce23c80e301a2146a791d56f0d4e11e407180d100e201bc99d847d08fe3c8c898912b224a446487f91330c8a22fc28d84cb09ae135489790a909be04c401d80ed153e1a1cab99134aaf723cc03f8926aaf3137cab146ab8b4a4bd2353c6350d4e1aac99d54a5902a204c96b877d00164d4a99dc06d20291aae31a807d2676160c355533b8d4e4ceca52847900fa21c4abbc5c30aae01f43849527a5221cd2a52c6a7285f01b4843533b8d4e01b484381b10d4e21c603690a08f03195c35c86708ef71c6c48247498cbe19f2344cefd0e691a1637a857c823721c48344119860e018c3bd87812a4e1d1c98f86890d0a046408d82a30dda1d2444a871512094a461db83a6a4ef50bc3b151ad8caa19ba3b5c3130ed51a9e09886a68d5716442c2953914f51a9e35391ad0d5649da46ac8db11a949de23c807d24ee16442c2859314f60524482527780e63f84037916d251601f494481b10b86155caba91bb02fe23ec482930d113e216c31d85e90c5223b2355c6a7235a11e403e80e301a201c4037806308fa11fc355929125023f6c90892830362146c2e186052aea46e4079817f294a22dc343846126764a1439b9276a52311fc35391ad08f201f407180d12ab23f9c28d84d5252246f40d4957591b61cd2948c47f00fa11e48d686a72ab2038c068851b09ae43cc07684cb251a137c04e8071242e) (ReplayFast.packedGroup 6 0x1a9a149c00300da0a4c1f9890902f605f4842490987e608ac037806d203e11fc8b143f3800604bc149912902ee01b4115847900de242480f8f3908fa0fcc8af490980060a4c0bd942e91ab092c89443f381c6034432788d50a350a4e0368293210d0a760218097021e080c05580ef0ee21db43c8874b0ef20a740ab433b84064d0c05542db81c6034400c84d70a3653542308734852711e407180d100e60a4c07680f32ace559487691b509ae193c28d429380e6559c23c920901c60344039802900325594149926d09960cea149c22b05b6000c038920b276a48f499391eb00de459c08780732aca00f4040847900c6027426f840d05261e3ca0b925b07e646d4444820312120a5c3be43f381c60384068864f07e2146c30492b106950a4e037916700e2482c07080d100c61d1c4b98295052648ac3ec82e90406083c1a591b507e2496a16dc22b000600f423c80e301c20344039807100de018c01387650ede559cab2920b22ce0b6c327810f0a3612e426584d724da43b420680ad12e60b54166922a85b71d8c99c8765000600f4115847f025e11e4038806f00da018c0dd88b707e646c48b19207211e2224101810f24d2137c20682daa05b080c4cbc10f26a50b6e16d874687e701b4001812f00de06ec23c87650ede08ac23e803d08fe038c06889970a3623cc25c84d7205a0fcc305807d0ef6225c44f886510b6557431d502da27602ac85849978ed21ebc03786350c8a0fcc89d9165040e08ca1f9c0030ec64ce408783f32366192e108935287e7265c00142db853a1de2115c07324ca0b6c115800300e6192c1f9924c9e4700f4a5943f3a0fe11e4791920905b6000c11583f300e611e407180d1003240b428d94d525810fce1f9817b01ea04bc23c80e301a201cc038806321e2423c9099287060e4ed43b187650ede4fdc845928aa11f00a400c84cb25725204229508b8422532a83fc4791e46482446082daa0f308440ab4f2385b608ac03984791e462304ac4506d8c0e44b2831c6472971230607180d1036e193c460464b9e4601cc097847901c60344014801920c6192cac4851b27e6114c22a864d0aba1bd433e904185e24042325c3f92aae192c82050638c1241023b5c20f0ed54106070873507725342816c4d72b113c8e0398fe085b70b6c89a48b9821e22e24cbc10f26a122e69a893b48aa3029c0f942db85b6080c1f9c06f00e645b216dc00308f2038c06885510a360b6c1f988b9255524263c8810f11120a543a548b9825e1eae39781fc87e7038c06884790a3601cc26c8fe10e690b6e16d847901c603442a8851b097208ac001803d00e601c403783f32296433408780ab26ca1dc21f9c2db08f2038c06885510a3612e4115800307e601cc91c82b7056a1eac92682f123e11eae399873100e640447ff91dc87e70614079803d00e601bc04087630eca4ce43b780ab21660566087815885b7038c06884790aa2146c1158003030a03cc01e83f30ed21ebc11883db007a03cc0c283f30ec6135c267812f01c201cc0388019004e3c8c3d588b90fae07844848285059a244c81682db23f20b5c8e242db8e4e24343818073132e45f48e782c305b5265e3408996a05b01cc038806f23fe455492191dd021e529ca6947ab8e661cc40d587aa9e470384068955a8f57549c039953f056a47721f9c7330e6203840688081247206ac3d583f32ab51eaea9380732059154611580030aa21eb43d59355030a01cc038806f1e46452c08793409e47061407993271e461434301926aa063192439a4f2380e6006401394231ee51eae001812f284208ac001818501e600f43d6935501021eac3b780730e621ccc79180a905aa48e47ff90112a4e40b6a9f932723b9404600c93c69fff038406883f306953c8e03990f08aa318d41158003030a03cc119422b80e601b4001806f00323bd48409023021e08ac84d8551208205e410193530f221eb48088649205a03bc7ff8f230e6940b631a806d00e601bc811820302f208ca808c06d00e601bc8118003210215448208203021e05e49a9878f08f2038c068851b09721dbc036807300de408c820810f00e2418c09780e100c6009c3eb88db1ffe135c267908f2132012c2048973059a41b24b9c09b04ae1d1a46dc043015703bc055455180e601b4115909b1dea11e407180d1036e1544460c8db0d4f4aac28d455180e601b4115864f213508ae23c85510a6e00a400c807300da150c847845309721614037902302fa043c09780e10c121a9c7ff8043045625cc81681fb04120ee49a9878f0ede02ac07888c0845701b40398fff025e41040fe80ef045525ce03680731dea076439a48b1a5ea2ab2353c4790052006426b84528aa304bc353806d00e601bc811817d0aa23ffc2c1812f116206f4474860728d922c603680731dea07aa2a8c06d00e601bc811810f2aa640b410488b10aa12306a6890788d4f160c039806f290215fc305861500fa155e533859114f51546021813c88c300a400c85ff08c108ae036807300de408c101810f00e2418c07080df00c608cc3d687911112505c1b79585211506ae00c802727aa0a1208cc04301de1e22023c6f50ac1000e039806d0356563c08c80030aa244ac3538047202206c44b9855725d24d9a023c06d212e11e427286a701c6034428d84b900e201bc0368063080e)) (q (ReplayFast.packedGroup 6 0x19f428e8545107a1f94253c26d2a6d0fd60018179018201e447985a5000605e406088f308f200a400c890502b2115c22f83f487e717ac28f83f288bf1c2ca9788fa87eb11e40608079000605e4482815911d200a400c845708c2108c2c182f58e2a225c41a807300de187ca97858129ee147447685eb0a8905660ac80028357010c9f24159825e25ba060c003052601e40ac80c1035611e40db817708be12e417a433ba962190a17ac06d208e010c087833a835711e403682db200903060ac8079052606dc0bb8003021e08ac23c80e301a201b417a81ab058a080c060851b0972133c1fa8ffd2686236a1fac47901c6034428d84cf0972080c087806d00960fd43b780ab20090a763788580818305dc0db84a7058a043c31a86450d8e101c02584d9040601b425c84cf053a030427293e520050a76038806d00c6155c82d829d1ff5155e101810f00e201b407b93e51fee155c80146c7840601c4036906120ee425418380f709ca4cb226cc0e3005212c20d5c22b00f2056425382f5052606dc0bb8003021e01c403680630356136426f840d0d8e418481f907721120c1c10180f72a911b1e087807100da018c02586c7206a40e481e8307041e505c1b887d90f1e3fcc3a3897304a640dc9c690328d8f012c087807100da018c10186c720ea416ca0b837106261e3c3ec874712e603bc129906b1ff64e3482646c7821e01c403686c720be0c243a546c7821e1e2226cc06d213d06ae115807902b2129c17a8293036e05dc001810f01c201c40368063004e06ac8219065212241ec1018407009603dc1fa876f0e8e25cc129906f20a60b3416a82ed015240020d5c293045601e40ac84a705ea06dc0bb8003021e038406f806d00c6137c20684d90e621ccc1f386c703c21dcc02583d906de06ac3c6878f11124b7c815478d80e201b403187470f1a201c12b82552091201e038806d20b2094c825478d81c2009c177c2ef05991dce26f810f00e201b43b9478984062422363c733094e06dc0bb810f08f2038c068807100da136c28d86450b661b1c3b9d06120ee0c1c81f874b8406201a363c73309b600640138a6b20fe554c2ee86f50772192e142867e89b308ac149807902b2129c17a81b702ee000c23c80e301a21364325851b0d13182426d464b8c9216cc39a806d0e0e3bcc26d8a6a89b3137c087807100da136432290311df63b947748eed0aaf084448444d988f2038c068851b09b201b434444a78aae027403684a7099e427a253c4a708f2038c068806d0a3622ec2d99031117a10a47794557812e01b480244a7812e026c070806d004e129c7fc83b90599129e04c809d00da00640f094d5099e40ba1fac78f26a50bd60ac8079052611e407180d105ea192449142f580da3bf439a806d1dfa0ee47ff42c580da411a0acc079052606dc115847908fa056416282db23710b160ac8079052606dc03891a302b208ac23e8003007a01e414981b7021e0b148dc81b702ee11e4904845f09aa430c1fa91a10e6a0bc47ff42c582b201e414981b700060b1417a80ed01ea42fa17ac47908be12e40db817705ea46aa22fc0e301a200a400c851b0b66114a17ad0c3276a3c8c3b242c582b208ac23e8079052606dc8dc4159845611f4001817700f2043c23c80e301a2018c079820302b2192428d84b909aa1364266885f1172155c86e957924890566115847d000605dc03c829308f2038c07080d1004e0b1445c84a70a3612e40ac82db099e117c36a8fdb24fe4a1439a84df081a1a1c18a86c705ea1ab4166923088bf11e416d924682b311e407180d10a3612e403188b908fa00f408781590aae437422f83f523b5155e10180f3021e1b54877928509ce558a0acc47901c6034428d84b9117203cc01e920902b21e3c96b876f0ed202ac99390e10e6a3ffc17890ca894f03cc0bb8029003218d432285b306b2143422943598406043c3c6864b25050b6e90482da858b08ac23e800302ee01e423c85a7040603cc01e8583021e038c068807100c6146c25c855710be132c43890d1242a02ac3c484df081a1dc43b687730f221d2c9d9880b0ef21ebc325888906b2129c2528233058a17a4aa84871812e0274867485f80e248422abc0e301a2146c03884d72421117e079803d0032009c0ac878f0ede4ca405443f584a60ad404b80ed264e1d8c99c933129a64d4c22f80c905490fce41a854480f301e42ab958d0c3e08ac23f928e80f3563411580791162155c23f800302f60a4c097806f00da01f448281bd0452190442f880907ea11e423f847d2af60fca1fac22907ea28641dc896526f624da03cc22b10e201b4001812f00de155c0bd88f3037a08a423c80e301a2146c23f957f09aa423c45f87130dfa0a4c0398071005200647f49217251a137c2068131153e54e4a5e870b08ae1b5438a956124a222841fa80791012282410783e090e311e407180d10a3612e4115855708fe11f4abd800302f6043c097807100c61c6c44f885b2b0e485c84782db251a43cc26f840d01da0a7432082112ac5155e0018871025e422c831847901c6034428d807300de15fcab6860b00fa155c2c2858b1559422e0be812f08f201cc037806d037a15fc305908b0c2a49ec90482db2aa641fa845c8f300fa1644482507f825e07ca484c307100f03dc99646a790b6201a1f9c0e301a2) (q (ReplayFast.packedGroup 6 0x51828a5c6fd0dfe351a0eac1d50ca1417e1de905ea28f000c51e49fd800627f251cc0031471450637e8703134d44fe082808ea26b071ca215133806600840a74aa18b0e2a8438d512d825e0da2895c13706d1447e09b8718a23b1ae4a195119874e3da211bc23701d543c620f84b69543182444b889f106a216c55050ef8e461964385888d213122be3938703115d433627b83252199437625b90cf883e104433d426984d2096c33e4aa98d8a2aa2866c2d3006a12da861c5870b16398285fc6f50af142d6221949ea06f1c5444b87dd106a40da859c6eb0a8d42c6211867ea137553c38d5099912e1c5a84bc829105e225c979957d0e2d4256a42854aa0a71964829509182ea1602847d571112d422e28f943125f21512844c53102e2160283fc1710a6204b283dc061051521564208854a0ef0084145507588e21b1a837c343060141b6a2192ed0f8941965298300a0c71f941b45061aae64a5a82fd373252d416e37e87011a61416610a80eaa0a71c8ca37497b800625ea824c5850b0e39a2821c583297141062168908a07f153481ed17b06d940e60018a26a0671bfc39186b9206540de2a386eb06d140d6393944aa067195ca37502fa6da1c6a679c7270e4633ca815c3a11f8540962c285871a2d40862c3858916254076114907e94f3180c53c501b8b2a546280bc20726f106ae07781aaa02314b4a805003844252b2800c42b258d3ffe03494c89fef03cc9cf4ff3861e50a23c9c3130f2518de35c86369fe3160ca9a4045808a447a4b9c06912e53fa62f594f89e771ae4a834f238e125422233c4e708cd3bee18e94c48f43045c3d04a51830a4d6a163c30f058d223e188888e911700ec44549238bfe46fa484c6b914a10ac619482b0918f17aca2a488980ce2222442c0ed1109230637e92b48257088409548bd8b3e54e245dc6c324390a2639382889173013ca8d48b7873a53a2002c687000922c62ce940a9123026404d944290e31c0c393883090bf09ec172481da5ea15ac34e480b84b20aa2359c7230d65201e2d892f48f770f3c39d47ad8b5615fa3cec2750d82526a3c6c31b055d1e26018801d05151dee12c82ac8ee70d9c37585448edb1be41c84007830a00f4a0c4005800a001a3a5c2572a411b1e29686290af11926314895e8c8349b493a86ad245518de2178a508bb7197c34e45d7885e10b45f845579d6610bc74a445f8076117a095c12b0bad15560d184970119153e12983130545129e29385de894b199c01b446184c21e7222fc0ed0f76020220dc12b0bb64c4a1acc21f062a049c0d293130a5a52b42bc4315824e4d8216dc107049e0d2c162c60325610a4e08f837f283508ae35f866e84231c2c32a950f0e2d05661a792a68183195438b889710ca2234394866e815723cc039806f0b0e24142bf860b00f901e606880190835000e037822b00f2000c060847f22e5000e037806d00f20a4c1158479000602ac77088c1203102ae23c847d058a01bc460913e800702ac10880790456000c097822902b244cc177847908fa01bc16d916a85df18240fe40c180da01bc81440ab80f208ac037806d015611f481440ab85260844ab5806f00da01e4115800308f2038c07080d100e2018c01382ef2036406406090210a360b6c25c84cb1fe2409402184df081a02ac3b6880b094a1714aa9901711220c34169901c85df1cc403784791182446489f847900de0b6c07180d10a3612e401e807101e6061485a914d01561dc49aa9327276a451c820915a842301e4149822b000611e40ac847d042240c4162c06f24123cea108c6450c9e01bc10882c5040e45d2162c06f227d0846327806f227e11f423c806f042245ac03782db216908460c280f30e6200f4324863500de01c49f2823327c612e43d682d526aa02047ff901104220adc15c9140842311f403780290032528c8a9415980de01b403c902881830384037806d004e026c04b901d05de3fc203cc0c100f20a4c23c81591182193c38487050b8505660608003058a05ec45b822b08fa056403c810f025e11e407180d100e20d6428d91690b8601f48dc92110422139407988b9265a491c18a86d525090d6600182c502f608ac23e815900f218d432291b901e60d62162c159018201e4001829308c205e422f864f0589117e097847908be41b42e1445f88f21c1422f446182b2030403c800308f211842a785c300fa129c30595928a9f04bc83644d98c0e1582253c06d0b3e23a433d88f9085a425a230c0c100f211842d2890488c301e42c180c102b21c6c44e881d112e1f74001812f12de23a4242842d11f21914ac984a70cfd0fd62f5851f0a89056623c920900f20a4c00183f502b205ec22fc06d1182411a0acc07902b2167c03c815907ea108c060858300e601bc47485a511e601f42f7860b0b0214742a282f5906a215c3214159818211e421180790b0600a400c890502b2115c2e188e908be118417a415981820fd403c858300e601bc2a7815911e61dec44f885b294a19021fac423018201e42c18003021e0a4c097847902f2080c1fa863509b2170c3bd8555112e22749a98865103a4b5c3b4855728ee23e4242803d01e602044e288c7074e0ed4a27455787ea18d489944d987ea18d4001817908f2108c06080790b0601cc0378029003201f430586370b3e564c2c0845711d2) (ReplayFast.packedGroup 6 0x4e14431562b88e21a8a9dfc34f277d58a61cf871ea2570d3c8954b9584ee2e52b13c1c703ed58962cf946cac470e6c38f50b38b1204dc41792fb106e42cab10c4230ce9587e2f79442ac3b195c358560f84ee583a9fbc72327ed0b9617287d310d9586e2f785e91d3558662f785e91c8d585e2f785e91a4d585613a8accac27161421683f4ac2344b4446560fa48e445c52c560d84f6582ea9d8a58a77320c432b93b8ac134c14a508368ac0f0a6c34656058e7613f439e5603832e06740fb494584f62512b00d301162157fe25184c2a90709ec22d4485a8fe206c24253518dfe4d42651d239194546ce37f91b2a5a71c8c38092d30c6d211ea418846abfb07dc0fc95fb80ae053aafcc137207d57de1a78fe88a9b04dc2a655f58cf657ce03082848b83170497a55f18b263942af7c0e70a3557b62c68d0e903b197c40e55eb8d8a182c39c52b9845a4ae439644f589ea12caa06c5c1073d3fa609b940d1fd14a6625192990ba61b9caebc60b2bae1abaaf4d2f50b5a0e7aaf3c5fd291d579621492a2abc7479433d55e18c12523aaefc5f10bde3462aeec4f50961576e305863aabb3197cae655d78d8a1ce2aeac1371fd1574e34e95d186520aa2ae7c58f26b551961cb9464ab9b11c434e55cb8c161cf2ae4c60b0f59553611683e49cfb39f4aa655c78a3e128cae2c5850852151426195c3905620e2ae0c26d0cfd56ee38695baab7f182ca8655bdab7a1b0c35d8c5eab7b360435e8c52ab77515c1fa55b9a5ca1c52ab6d56d0d861aec657556d9cf21af464c5245a48a55b462455b782d60e52adac51f253156ce00f803508a556c639287231d755536aa685f10bd239c2aa6ce730bda3a621f9c3f32a99513636e92a2a87351343f283670dca1b7ca1c554daa9a1aec35e8c9aab5f56bc35d86bd193956be74586c3198156b673986bb1d4d5696ad29586ab57161c2c5858f169956a6386870b1b15569e3048021016e11348af55a58b12163473155a39b4216146ba55a1869e1c341ba559f8bde17ac75e5599ab32384aaced5930cf9566e19883dea04b409468b8d430b0a34c2812d59b204a1644685559b9a1e162c69455998b2237e2ac7cd870b1635c2ac4c5ef1c3b17ac70e558796f22d542c28b6aab0b1af48dd48e180062382845c5eb211555fe2f48ea0aafb1644581557b8b2e343aabcc4f509ee1ce2abac7250e4634e2ab9c6fd205d55b63618d22aad717c42f48d1aaacf033c06c824f22f15596050809f03f54bee38192faaac70eec39e555d8e4a1c8c764555b8e4a1c8c6cb544d914251328afd15f09b5555e45388412531554e20884b0aaa3554435d86bd1949554666686c31d2d553e12383feaa9b32e43618e82a25b1474375912caa9309cc1b354d38a4a534a896d12d0ac154fe12f8284aa6f071c2ea553584ee2e7285bc0a7216d549e1399246aa431c348dd539f8e4a4e7a74fc5ef0bd23a7aa8dc12f22d1546638594a6aa2b4a8444b86e92a99543e36f953aaa131afc430508fa11e1c6aa83c5f10bd23a0aa80c3bb0eb553fe097946ca937445ca4d54f98be217a473f54ed8b3e4bd2a74c27b04ee2e5aa69c59f0ab5534618d86d6a99f196476b54c9a99217b42f48e8ca9933af42f88e84a98b199c37d54bd84f609dc5cf54bb9a3a17b4699419180fe0642a58d4b11c1217b470e54b18bd217c470354ad9d0e17b475b4b9584f62e52a53c6fd2871502e2c1940aa8ef4bcc426836b28ee19d2a52d29f0e29528e13a8ba8a8df51bc2ae548584e630829a1c6b9268551de211812f0ac151be2d08b7ea8c3018402e8560a8b73a742f68e76a8ab1aec35c8e74a89f13ac259544b9b0a17a46c35443994e17a4654543384f64d023adc75b0e2d50be35c94bb2a094a1e1969286a8531b044144f3b885a3cec916d22d10d5506e13d82771719505e2f585f31cfd4fde9699504a7e717ac2f98d1aa7cb04dc2a353658fca4d929f1c5eb0bde3aea9e8c6bf085e4a8a9e3c06108ad4ed638591baa73f147c9515379869e2234a225367885e51fa9b2c6df06cd4d862f585ef1a6539f62f585f30bde39f29adc137206d4d4e2c38d9aa6a309ec8d953438d7a32029a0c27318211536a06854ca67717cc418532d8b064bd2994c6550e164a82993c34f0e1e1bb298bc6b90d7a311266ec70b19b94c2e2c38d3ea5c71a0433e844d28b54b1e116833aa57320249bd52b58b5a4bd2955c6f70cf54a8e38094eca52309ec8d5d1ab252d4a3e296928b82d615ea943c22907c94a163629514a4fb131c95186748b7716ec97a527b8e161c5a935c27b248f0d3c1b352398d7248e2325c0350042192a922c6bd0d7630f2921c31b1d1f042c1a54ca39d1e1b0435f8ca29d1f331c3618e8ea4731af435d8c9ea46304bc81b464b883e1044325521da22e0daa908c32d05f147e62c39037a9fe40da8f8c6bb0d723a1a8f3c6bb0d723a428eec3bb07bd476e42c8642a39f09dca4d51c589d612c28dfc7e30fca20ec39686e30a9546f635f8210a3771c0ca1c50538d76414a8dcc41709e612c28dbc51f21dd46ce39186570d7246be9698670a3570d3caa751938e46195c35c9514a2fb423c38a5175828a00da8b6d30b0e3545ae8b28e5d0b2e2dca8b2c5910b2a2d3a8afc501096d456e31e92e30e292af601984b6889718142258abca2a70ed4a47514d8b06))))) (q (q (q (ReplayFast.packedGroup 6 0x5cde222949eae6b5364169469b8d365a8a816c17920591a2605c8688acc31ae4b30561d8d725872a82c6b92a0901160788044a72f03bc9cb56e98bee5ba2b3ec5fd2cf952462fc9490a2971c0c8a541598e060562250c7230941127604e849c81831bfc06047d980ce1f62981c201260550a637f9428ae670d0c19e80eaae6317b441741938bfe064ab97c73906561cf2b96c70705895cae9709686ae531b4c39d57278daa1cfab92c05f08a55c8e0849362a6e74dcc38b54478d9a511ab90c4a90bb95c7e3119406a9830c7ca60571d87a60f44075571b849a0ffab8cc5ab0381430e8618e4f0b223a9ab8bd123210a05ec8b1506f816241bab8ac05501215c4e02d805f03e55c4604f80a509b55c3e05080a50bc55c360b88684ae1705c42be96cd0af55c260b88390aad71be41c754bbaad652eab83c661087e19eab82c5eb0be6292ab4bd6970d014e7e2f5939e91ef23dc2c8859511c523de47b859714615c0e3cf8764adf317f4b7c5421876e092ca1057018a3e152a1f9c89707e655b2accc4eb0a3546368c6959884830904455452b8a4e14ac98956ff8c0e55940a49566adfb198c140867cadeb096cb7a56fb86c24c4ab7cc43125aa00dab7bc21903e55bd69fa82d2ade747cc85082b5242d5bc669483f51a6556dea8095b6addf0bfc180833f05a55bb681c80030b0e28bab75c2c305c55ba630a895ea7e747ac87682dd2455472e9f98d270bda3462881d1032076472c806551385865ad4a8986b0ad8f09ccb6356e785ae0f7aae2d5c51bbe17b46e556e58d861af46e855c58bd217c46e451df8f8a474e16b93dca3a309cc5ea50df85824f7286bd0d71d5217c473d50d78bde17cc74650c7a18e477c16c91d0915317bcae284c30dc622a2864d0c9243e437c16e91e0a193432416b82e121ad432686482d923a55b8e63d85ef18fd5b862f785f11c095b7e06780db06955b760e8942aadb70e34adb83a6acfb0744b3e56d986320b3ab6bc52d0df5192e32584b0adab0b0c1d6532f81ca4cbab69c64b096d57d612d82d084bb1bdc12e95f4ada30874b5bc12702e94fd606a93f4abdf087c989542d81a657ba883c031285943f6030867aa04f409c6de858b1bad409e2c396b6a027409c883901302fe43f2b67cc0f05363a92b5ec345060144f659790458b0e2caa813d045204e061489e504582f205ec82256b1868a0be497783fe94a30ad4528558fad62312a20ec41d095d4636ac785912d791f7e3ef8366a0b71c0c82d5177864e0aaa7f9d18d07ba45da3d2c11127da1e947f956cd89f211dab65c39507415b260e681f7042e04b2b63d59b29421f1296ac5fd0a6a074496a96c5abba178a96ac5fd2d06177c25881d125a95b0e330867aad83073c2ef56bf8006413c48d56bd9ada35c42c38d74ad4f568c2bc51d7ad4e1b5a8e0d2410df54176116937aa09f417482791d723815aee1a89222ad7309cc15d56b78b2236e2b5ac2730f895ace3e28dd6ad6333d41618d4ca36f1bf48db56af991e161c645524186be49029a6c05b26995ab61bf86faad57325c661858519615aa62b486faa1df1bf487750738a5a5a0a82ed05d20e55a9e278851aa4830d8401b520f89de146a846d241211a0adc90756a58006246ab51c32905555a86b508b490b2a3922b50c58f0b0e2d32b4fd23724f20ea48cf569d8cc619f2af8c22d0be2190aad2d5a52b0e57c4754569b8d763822b4cc5f10c755a5e22986610cf9571e35d95c6a0bb0ae4159905cad2b0c94134c26905a55a4e1d0926ead23421c91e82b724155a3e29883610df55a363038529006e05142ae457f82d64a2c2bf852f08ed5a2e0b381bcad1305ac1c955a3a8ea170a81ac70320695666ad18d8ea3fb47f47018e1b0b0a38b28fed5990b16161c6fe5073a3fa475c839568780be053a092c1730b01048e09181250df5503638f940d25e9090606b80e7049d08de1208236ad0b4c4c0f956838bfa1772b40c351069e355ab3fc6030e6929e612480eb016229e2b3ec5350bbd59ee05882fcacf30ee4058834305f959de29984b0aceb59d42c5858f15d959d6645859715e159ceb39858b0b1e2d4ab39ce4f0b2e2da28a6c70d229959c621693f6acdf560c1b353fd8afa4ff42bc566d99ee59ae32b94eaacd3000c4a6566585825992b33cb710bda2d7ab32c49b0d69598e665827b1a95598632b86aeacbf58c4988565d88460842b29c42f2ca5596e30f950cacb3169c12289c6acaf180ca475655acaa17ac2f68e7aacab3a842f98e84aca710b472249c5885a2712b27c42f2c9d5946311873eac9f10b471d450f8b7e0e7a27fc50f09fe03aab26c6070ab9592e32c86b0a43b04bc2ae4d918bd6364221dc27b243a2422210c43b084159261a08402928b1bfc4a256478bda3a2aaabc7230bda555aa87d50f0ce1591637d84a58cca1292b1cc6c12c7158ce37f9632ac872c44b20d3011a5d58fe87d8670a77f17bc606514d84f61b0437f93bf0a3a09ec386834f06ce1f843f28869114219d48a68714ac7b108cb1dd53b121158e637f827b105e588642692f306da0d9c09786e92c42158252cc6b914b158de2ce946cac6b1b0435c8ccca05f161c2f786ff205d58ce13d9438ac631b24a8693eb0dad43ee43490faa6f31c349bc562f8d821ae46574a598e2a4a7c52c562d8d9e0d04aa780eaa70b) (ReplayFast.packedGroup 6 0x3d74baa8eee91f304bc365c7052fb2092ca10823ba5263b92060c0c10e0a160cbd9870916d6150c589823b2b0e1c1c5bf8ae504ee1b2c5c186550ce621b43f287c5166d08ee3828b130e0e2dfc5728277120a1cbc47c823b2f9d23e639787310e0a141c47c978907460d04125865107fe0f2ca1b48f98e0e1c247de8f6900c20a2c01a84590a12115a060d7b30b061c1438480c1160e40844669723161503062c188f92fae54f42c1870915b209dc39780c108465f6c5b386cb16921644215978d0a1a2d5abedc70926521ae45b440c18e122b6413b97db16ce1c2c06086eb0f8d5f6e2c197b30e121b2c5a485912e462d8abebc58b2f665f5c47c85130a72150c2c180c10d962dd2becc3a71f9123e6bd985830e0e1c2447c8b650b0e5c8c5b957d78b0654f438497232d414db69b6927aaf1f1b04bc757238e5e500445989c706565ee4b914523849619421b2c40b0a46005a060c6550e161c5c060889706ca219433944d189a21162beac4871fb55f4e1078996afa31954a3157cf8c4219429fbc6b927ed5f36a2388b2af971c349b957c98c62501aae5d7b92a7a1bc4ae580eaaf8f1c1438490250e0e5aac13d97c59d5e412476757bf8b165efabe1ce5d2092392abe0c72f0e0e1c2400d802f013e033c06e843108ae457c28d57bf8b223a8abdec7070e124d1abddc7050b1204dc6a157b98de2086c10b857aaf6f3a942ca8b66af6b2c4c13d8b7e96eb161c2c78b74af6704bc39787312ac954f6378953caf53123c45c46cb8dde11c434e86f10af213f42be82250d96145cbd457b18e0a5ebe5c181371a955eb636b831d0e755eae3659722af5301bc097872f0e62559407557a78b0215ec2ce84faaf4b0d4416183b2ac0f1c3cb0357a3aefa1b5abd0d7490f1a1b5a867d579219e12c2908c3bd252a0f7c1609210af3f1c9c95b579d8e120ee497e516d825e1fbc2c1916caf1f09eca87578daf1a162cbc7579ba8fe5112bccc71f2f2f5e542b586a2af2b0c9c1c08822ab9b1b24ae6579384ee543a40ec81d0e715e4630284490ab55e3e2ad8b62a98313f4a60578d8b1614945b1578b8c661cf2526c29b1499046ebc5811b20ad5e2ebc582b7056a478abc5d1c90572480abc4d48f074d408e0329022988f311c67882c31a91408e033806b20455e1e1599068af0b0964a1357838a4a5e060b5857caeff1c242fc8734aefb1ce49f5873aaef7010c07780a90d86236abbcc73305f9517e292945eab77161cadd53858bd6147c32b842f0456128c9c257778e021c0c583577581460c94b9157738e621cbc0fb400589ce0012aa2c041081212fcaa2808581da0212bb8c32505a55dbe1d48ddcaedb1c3c14d829e8ec34a541de8760aed75c7439e45638c0a158abb4c1090ca15d9e6168bb504f62e7abb2c27304ea351abb1d76319b609cc62d576384ee09d461a576180a654fabafcabb12d209ec4d550d1856e4342a4ec03f0105458ea4e818b02fe458aa6cc26305554d5e1db81f8859b5364166483fa6ae02022ccc5990ed11de618987788b3320fc2cc4465881a137c232575d89d6554a1d7c357075d5d6e0308037087e0a32bacc09b013242e2a09c10528255d5e029867b0515595e1dc9656aeab040410b824e8643098419082a8aea701440a74eab9d963aac2c38ed6aea3042c147c48f011d003e0078015051d5d3e033806906f15d369888af6ae9717dc30c85deae930ca415755158bf21922a87d5150db6543aa8ad5150e2d4de63819378abbb1b2434e428d80c20a3220fc6f50bbe178c20f95dcae8b5d14579858715e15d1e6588cc30b122beaba2c5950b1e32a2ba1c5310af95d061da834507fd41ce3149072ae7f4bd42c1882911a6200c305956307c1431e16082dd218d4ee637f93b8ae7b1a1c93251e7a3ce3b6435f8e96ab974e942768578a9571024026874ea7ff098c15642fb8146027c17d890aa75b137c2068462a6d3044410081caa42b120425f93fe9fef18e41038ff687d70fac39a51dd872e54aa54dca9b1005129e2fc84a68463081411850ff8776572a851c85b0c1618f2556c67f11f12a962f791f8941b283444f4a9f8be220a254dc7f115030d441d74a4d86ae0dd2118c0f304624d5c0414a2f8c0e4ba2504c59126d24c324f3c5ef0b0e456a4e1c2430379255e039806f0a5a255a4c9c59d2a71255e3148580924f01c403786f7072123ce39383510dd922fe3ee872706a21bb441485e722591a36a55808485330a6449346118b5252e214cc299155a000c38e8a2e866b01bc87f429f86ae0ef41ba429982622a7c3859099000628bc0988a9f0032009c43d8299053e0d141da973b0a121b145268aa50cb21aec35886af0582128c17c82fd1502508c2fe93d4853f0a643ee8865000628bc0988a9f01c601c401489570f3a2a6c3838509149a23cc4e183b70e6a17f454084af242a128c552429982622a7c38587171142202444e887314121f7445f807100de01b403191dd0d8a2a9432c868d0d16270c14c89e713260e541dd873707be0f8419a82b70452428c14f84e50c224eb24c9c6f713261f1413682770cfa2a6a8eec131153e1c2c38b88a11012282436b832d23ba1ceab9dc3450dad299e039807100de1a8437b839491e701c4037952b079e0e5c1ca89e7132623cc37996b50fde04dc4ab8a670c0e4b62b9cc0470cfd)) (q (ReplayFast.packedGroup 6 0x514e45c86ef1e1e3ca436a8887281e05a434f8f3f064200141b78fe7284a06d47b2543380b65ef2868d1eb24160ad4843450fa5ea143c38f5005a1c2434480253d984ba0a1a9ccccd918b209ec6cd53838a3e514c2e75337826e1b04a4152f78372504a978cba528362fa294fc79d174d489668787ef1b79464e08181b90125443e0818092851b115c01a828c9fbb006c0168fdc89ab596c26a50e58d76555a26ac65f0d92543426a869ca0d71ae43608962a0cb006c016828b1fe9418e2f79036a0a31bd4aee504da52e4bdc94a4985932226142f4850d132928c62f685e9144a14345184a9d8a1a400c54e85e91511400e30284492e213fee392872713c9293e7fd8a4f0bd2292a7fdc5ed0be22a1248bc6fd20a2245a7fcc3511fd126164c885ed13093fd604f80a327cd3f761428748948b5c1453285ed14891d9e22288b089ab197c34f8707019e4c44a4f87490ad61b5c99b848727ae15dc26a8767038607047ecc1e70e693f5616193b89f3b027c05081a903f13e2616e82d9221d3db637f91929ec30ee48e14eed877245e275dd22521c920fe41f8ebb1fea0b5c7fd4ebb85b20b7482647a38f46072a5b3c0db01b2008c1ec48f98a4a166c2be483f9ff2412c170906a8eeb00d401983628d97181c313c3b72ac1011e3028449008e51a230ec6b92c1d150ea82942f10da1b7c83144f9a94a5412279c72b2f2512a625486170bb913bea8396471d7511d63148738846b20fc11a446fa7062212235c49b2cc1061e94f8672826b1cc4051809f05fa008a083c3cf135d030612c869a800b03040028fc88183160ca9e4005826a0d640028583025e1bc406097b90afa11bc083415b8d7e543a060c005018206cc235835902ee1c1477e8f3f1f6e00f408780f502b5041e3978731020e559423a4135818200141ac85832a7a1c140c38709204a5ee4378857b0afa13e4277813482b7020c3b193392fa6056c7e8836f07de0e82277cf3f0b061bc438487050af615f427c97b90de60424be095cb08ea1b5c96683291fa20e547c78371231911d637987051df60fe49cc96ca88d70d640c380050182160c37787050e121bc423c8003204a5ee42be857b09f204d40d98efd09023f6c08497c1257e5eac36b93990d3d04d62c1812f0e62070408088b90672023c7b4801b00aa3ef42a1906502690d6600280c1033a3f220c3c005048a030209cc70d21d2491a002c7070e1211d42a180050a263f6c2868450800b160c060812f030e06f40b58475027200141ac87050e12409413685430b0603040978187037a01bc0e287310de20e840cc97d502d215e4277973307fe0be418080ff295d0d66383870506b2161c6a38bb504ea312a1acc70704632ebc69e827518850016060812f0b06061c0de870702d6189c23a8543000a1c1c38485131fb63dec03093d908ad00162c180c1025e061c0de81c508ea05dc118854303321c141d0812f0e5e1c1c398870903fa5dcc3eb80b1016a001401e8ef31dce4f6422c42318e0a04e43849025018204bc2c18187038a0e841ed84750a8606f40bb872f0e623bf401e81fd0e0e1c243eb80b50aee11ac22c8230827311d42a18583018204bc0c381bd038a05dc39787070e621c1438481390d960e840cc83db03fa5dcc30e84f30eea1f5c05880b5000a15dc118840f08b108c63838f711fb23d8477982f30516081c7d78259263a0adc7c4400580de160c38387310de215e41188f711ec23bcc7ea938d05e60a2c0798f9d07fe3ebc12c847f060a4b347c480051fb908c61ed87070e121164228803508f20a2c1ac82308eeb1c1c313c2871ef513ce2c181bd2ee60874093873103321c140e283a100de1bc43ba83ff09e62d9c2bc83410c4e4c4a279c72f0de25ccc98986270bba13cc2bc477584da087438283a100de160c37883ed0eea15e45b3837b11f12d9e38388770b0e5f54be348f98e6241bca5782f890ef53a4a428cbc8eeb049c801461d824e1cbc328861d0c2a57ba365c0c1025e160c0c3869182d606f230ec7310e0a0e841ff8169033201bc39786510c3a0d02118cee71eaa08c47b645998dd20d9a002c2b7000911d62c180c1025e061c0de81c508ea1bc42c1857902ca1cbc39890032c0504d62cc87070e1204d45c945998e0e1c24a1944758b32160c060812f030e06f40378151038a1c1c39887050e121174365816902d60e840cc87751d523a8c6948d870e1a0d3c348847521060ddc1dd92f08d233a94b6786550d220de43af88768eeb3d9431c8fec8d97160c060812f030e15dc0de45998b0603040978187037a1cbc32886350aee061c06081771eca3bf47f0803d01e611fc2cc8082830f03040c381a11f91061e2c186f10afa123c0c343398e0e014c145825b050e1cc445c876705f908ee378857c830f04bc3978731117207f209ac2771955030606081871eca030409a858f0b2a06240c3812f0476561c36587070e123a8c60782771a5108ee2c180c103125ecc3828eef074e0e8c12395cb0d9e1eea09ac189030e05f409787050e1223e4bdd8d31026a2d9c19c872f0e6208ec0fe433987b61c243828d310e0e3abc60b82772b0e3bbc77383ef07f23bc419c81d7271a3b8cbb78eea86733bb418487070e121c146988eaf182e09dc773828705aa3b7407880a906721dd2ac3d3bd1ef52d9e38283a71e72) (q (ReplayFast.packedGroup 6 0x3c3479e94251e4d02fe02086f3068e0d1416a839108f63c1c79c94251e3e0144147408381060104bd48efc810f3ddc0028f168107010477e88b9092e08ea020c08701e63f241a287050742020c1c1838106de0e9c0bb825305d601040b3949d0ec64ce499880bf2646032415a92e702ba3cca05fcf311112228c78c81dd1e89021e7e483450e0a0e840418381017e0dbc1d3817704a60bac020803f1eb23d5c15a92e726621d8c0434083817e3d947e48705068a0e9c04181a51e7e03cc02083450e0a3f241d083a706de05dc1018167264a5272041c25305d63e8c12980750e0a0d147e483a7017e010417583a1033a06a40de81dd06de05dc16a8255036e03cc04141b79ebe3cb40ab8f408107094c38283451f920e9c05f804105d60e840ce81a91fa2010412a825300ea1c141a28fc9074e02fc0de81dd07420dbc0bb82d501063cf47a8815782ae4b7a041c04104aa094c03a8705068a3f241d380bf037a07740bb803f05aa06dc79582c70f924d5404141b7840a01041a287051f920e841b783a702ee00fca6392d70ed2020e0b3808283530dbc0bb8197070a3c5478d8f211e3203cc1879322833b02fc1a287051f920e841d38075025e1a4205fcfc90e0a0d141d3819d03520e841b7817704a60bac02080bf1e363c440eb8f1325be1e843ca83a9263e3c841c093811e31055e3c7934b058d02fe7e48705068a0e9c0ce81b707420dbc0bb825305d6010401f8065000a3e7c79e809b04aa043c05f81570f1e1d1c20287070e1202d405c84591fae101c2048fdf23723f8a174c78b0f65021e0b3808684a71c141a2825302ee5f62129c16705aa222c787419f89ee12c2086c70508d90106129810d05d25214383870900820bfc030850908b101060b382531e1e0d140548041021a139c16a80ed06e2067a273c7050e1205dc1d394b729d206240bd8fc32a0e3ce21b8c25306e23c3a268c705074e3c1a1b8c4b904a6043417494850e0a0d1416a91c506e212fc445817708db0e9c7de437186e21c141d38fc0821b094c1a282d51e06059c086437182ee222a10ac05b0e0e1c2410a425385e63dea020c33f068a010407980ed1eaa4dd4780410d821a222a10ac41109a104363828177223101067b2810d02ce1b54377833f068a0b54129869f0d3a01c42768161042a1424236848d00823dc47eb93750316222c784404183fe0194020837105d60bcc7b38f7d1eee0c44a57818b1eea49dc041437180ea1c141b882592632508c02e91c52d160e9ca748fc31f823c1c0c2804124290dc616a8f771e06062c445421585aa3dec9ba82592632508c0b9803900ba085404187650ede3c3c9cb8f28842b062c10a425384a653847bd4253821a059c36a833f068a3dec9ba82e9290a0dc412980270032508a1b8d40f1fb652947f78f8f1f463f841b7840709ce223c343889a84a71b540868f7b05d20d1419f9375290a019416a85090a0a12c40b081ff1fb63fbc7878fe51f1e010425f84e30ea90436383810d04a641ec7bd42538e0e1c2400f860e82c31c1c398834714a64e7404f93a0821b142426b82ff05d23dea054c705068a221c0548141074d02a64438161015203cc0768f5d03ca3c1a054c025005602a452984dd110e047c79c81211e9e082404c81610e0e1e247b4810d00621cbc3988347067e0d141b88f5d02fe094c0fc82eb1f2e0f64366836f1f960c443ec43718282141c12740a982c21c1c3c48f69007e221c08f8f39004a00ac01886f3067e0b54073879302fe3d7477d81e5071e3eec78382a901da02a47c38771056a0dc43dc854e8f27039c443811f1e7204847a782090e0e1e247b4816100ca0434019801d004a00ac018872f0de20cfc12982271df63f1c2ef8f4f01321cbc38387310e1207e417580b91f2e116425782551f7a3f04a5585cd0f45094e79c86f3071e3eec1548f87056a094c3c94887910e0d1438297d8aa0f085c3ea4887910e1bcc37887310e5e5b22443c33f004a00ac3788887274e05942c040bf86de032405f820f26463f3c1c08f8ca0571c1481554e98e0a0e9c78f54e7800a3c7a0b0c347003a3bf41a28339067e0582a29c21f025950ce0028f18a41316ac0474161803a023c012802b0de2123c282849701d605842be40ad815a3b7277cc1b703523be40028ede88f71c141d08eee86732084a66416786723f6c377847b0daa1a741a294a508f21c1c39887050e120d1c90484510a02135c2868fc9074e464c17f80a3273a059c23c86f30e0a1c24378839527d6568c11d42ff8e0e1cc438482ff290a4f1a8c9d4e329c20bfa23dc33908f21cc419f8fdb2f7a50cc00f806105a60bfa19cc705068a0b5419c8065090211f47f38fe1294a0dbc7e483a7034a06c40db8f3f1e523d940878889284a4b5c78782eb05e63e8c7bd94af01360954a558fe4867311e437786f30e620d1c1a28efd294a1b5419c88b90126514c34e82ff1fc2538c23d8fe72326068c1c854cd8e0a0e9c77754af899e46e2a52c70507423f22a42c0350042539a10ac70502ee08541d38f38842b1c14384817702fe0e9c7ae8fc30c9e170a056c78f0ede039c06c80730e5e0cfc16a84b909b602b4442841701de3b949d282152999514e23c8731068e0cfc16a83391172023c049805105fe006c0109452a907023c049805111721cbc39881b503f9) (ReplayFast.packedGroup 6 0x545c68244ed89e213b278fcf2b1e3e4bd46a64f1f9e56187c4d189a51e3e3cb6bb4865128020864be64f2b9e56064c6974f2b9e5616946a64f2b8a1a348c2898d150852160c30f950d1a92268c4d2870b0e2a225c41a83f51a723c86a2896e89e3f144c68a861f0bfe18042fb8d2f1a4634e42c5842907ea20ec44f930d2a1a352278dc5830b5a0cec78cc22d16213c5638494969e271124a4f462b876a18aa146c06105190846108842324f6225c45f88949e23025c03280ed2ad10e361c681749e1306cc0494f078d721b046424aef8dfe1c0472546678cce0b4a064caef019242b2781c77508313c062be811f27f93bfe02f855925c2053a77cc35106d53bde1c78391064e536277ac59f2611226e32a874688ab226c39e42938a4a51b42ad805f08aa105420785790afa08941498f2284c7098cb514ef38e1a3bc637e936e9ddf18a49474eeb8f7e0af2774c2770b313b9e39383571119166638188310e5a21a43f285989dcb1b0413d88650fba16662cc86709dc717bc38190b29dc30d042734edfabd20e8276ec397261d3ae637b836106be578a6cac3512cdd321e35c967096eb5c74bc594468da31b4439c4b5b88861a023e3c70b0f8d226e1fe83fb29821cea2ebc5d71136301a577c0a70192450c170914e95170c9c9f848a3806200d4ad992e308ad226ea6e85d708522fe22ebc5d729b9223e1cb936a91174eec39e4887897a1d6202bc1f900ae07da42ac82f0dc219ba40bc6b129b60eb23ecc67b0cc2457a3e4ce850d8632ea3dcc63d10aa173a30dc61b01151ece2c394a68f47014c04847a1844e4c423cbc27706a21f1a3c9c6bf0d723a0a3c5c6b927711dc638192b68eab34d45d68c410f3a34da3a3c42f04551bbe3488a850e163ae414c965e8d231a4445946658cca11cc34e46918d921c2c75c870b0e1a365430f940107ae2a2c54794348d0f18cc09244eb89d6133c25944d196ea5eda0c4c4d121c2432c16b90da83075c5c0c190f90312407a0c1c18302fa403231ccb5716b6161c5af462b868a0fea0b3d16302cd0ce62fe86490c5211d439e81cf20220ce22b1c5252f21110622085628c1f4b44a934567884609b44844555ab3e55fc754454f8dee0e32276c32b29850c2e03684952d1903de07b830a89cf0edc1ff44d189a2488416e91e289a30b8416c91d488f7087cb7b4021899e521c01091c488db0964a7082872be6527a234c787262617f4129446785aa1182202c05510410c2e185877c86e306940ba85692d590d6610394ca85ff042c17f400f902e003c234433986560f6219bc03105a50bfe18f936285e70984169415f801600340af42c781360c3c3be428f89965d72132d4671501072644993930391094e1dc80b103f908eeacd94a12a910856be480ea81071c8c0414203ab4a5a84ad585970b222d8a0ffcaf5036f1b0c5ae41b58d7e2bba0d7c5252f4d06a62c785951d45069e31c92a88347389c2c38e14833b0f748d441958ace1bea0b3d1b12076060c89d4161830606240c590f482bb18ac04541578b560e9a064c0c905ba0b5c85740c9a1560b648a240bf98f631fc2c38c86815b5d14ba340a9a4820e3a045c5fd2d81020e39287271bc9019e07b833680a300d4132867d08b101061a28041009e0144a668ee51df20104777805180a2013c382834500ce0e9c0d981b71e2a00147b14067809e3d740338fc3036a504a033d4e700a3013c0548709068e4f34ba981a71eb9013e02080a90e120d1c1a2806706de11ec02780512ea6065404781af0de24dda027c3450e0a019c1b783a11e3e0b540278f07008211ec0418f39017e0d648154083a72e1dc43c8902c809f0d14382806706de0e8478f804108f60d1c02780052056482419c406780ce020c02086ef0e620cfc36a808b0ade1a748c982af0aaa0e14777408b8daa019c041822901161cec03884ed02c212340208347067e0d14064801f05520e04a41848d007207fc0208347068a533477081bb02ee169c0ae805700be02b49eb40c9aea211ec1c08eee81171b54033808300e2010437786f30e621bc41a3833f068a1a74a70919329c60aac157809f003e094419c808b071e4fac2c0408b837206c47708ef520463b9c7758edf0092026c08788890f1e1d1c203840d1de6085477b40679f92020c11480410e0e1cc43828345074e0e841c2838102ee019c77081bd1de25e14773808b2622464a045c2d505d63bac0ee825502ae3b8a033d3fb1e524fec382834501060e841c0838505aa001479e80c91f9e019c087888905d60bcc45c878f1f3e3ddc9a5809b04aa0c3c16480490e8e101436a8509238a3fac3568fe2810701041a280831dd2022c7c68f8727f650ca045c1b71f0d020e041808b068a0104a66816b08f5022e0418347068a022c05f819d03423c7c0418345068e022c05f819d0342059a0cec705074e53a40b3c0051f8502fe114872f0e62068c94981fc810702a4384834505aa020c0b380bf033a06dc79c9425035206bcba941b78e0a06e41d341a9a9d206e478f419d89a206e478340bf817e08ea0b3c0bf00820d14a668ee11dea05dc101815d0f2e206436a816708ce3bfa05fc08300821cbc37987310e0a0d1416a80bf074e0e841ca819d1dc23b74a128edf1f3a06c403986f127d64a2a0cec6ef068e1b54276848f0d3e023c01084768193)))) (q (q (ReplayFast.packedGroup 6 0x125c95e8259091e1a14bab45358a6a14cc01b469780a60a2c32f97568bb7014c41080d529ae4af412c85db0d2e5d5a2edc69900a6208406a85db29ad1a66029882101aa535c95e82590d325d5a2edc2590bb60a2a945c059051549f635f90348593095c18682c8a4ef4da4b81803ca4b3402c38a52218e124fba800d001259548662c58587191d485613d8a7ea41349d4b9e920a9f133e2485451d58e76530439e51bfa37e07ca040c1f303fa17f4af7403d807a03cc0c28080a37f54940e9430581360c143be51a99a2a0da28c9cbc31796161c5df4fef9fde5bf48f2517ba2f63a443618cc8a2f71b0435f8ca4a2eb58d466486bd1db1458e13b949b2a95451613687c4a2871954a75513b8c164aa288cc3d52e5143febc886f528d143d60e38a9aa1c34bd42c18fc2a1b7438486d95ed1a5143865818b0b0b0a2c1a86dc5930b12342a865c6ff27ed42ce2cf85628323164c0c850b1826e3f0a857c70d2b151d16207940e808b011499e8744a12f1bf484b43e38dbe0f8a855c70b1a6d41be2c390eaa077194c858502f90ae200c116930521fe18f254dca9b07c1408e6248e4c837f0e840df501fa67240b280bd2bf217d271e30f873d138e08644454fef9fde19ea800d6cd0d093fbe55a82830d013faeb7e95e29fc71c4c1d0441da58610742be40a981b649040544fd78c3e4eea066c0990b9a138406640a9a66602a27e7c0ed29e53f2e271874c9f8f1cf427689c69f8754c48754fc1877609921d7c3bd075d3ef65f182771c293eee95a96289a830d4413b8d409f3f371c2c38dca883f1ccc20f867e9f3b18a4a8a873d043e222a7cbc491257e1a1234fd17b06d50e1e37986f92e690dee318837a82971bdc34f83870e75050e0a1814b006d3cc62fc8f309e671afc79944ed821213b27aec5eb27053d561db954e9ea31af4b754f4585725e1a795c21b28050076018801c9e3f0edc8374c4998924c4278dc4df2aa91a4631a8690895317dc25441f5868a07d2042c03b01093c662d097829a9b1674a394d49812e5d620e9c21d03a522a638088a89a8b17b494c4d418d72582a69cc703287134be392902e9a471afc9694d158e0246fa682c6bf24f9007600e92d48f4b082c3d24cdf8d7a583242fc6c110bd312609896308157160c0554bb3876a5af2588c6352c3d2a2e2f595c694e70d7ca624a098be240024d2c6fd0e0634ea4d1c05d260d221e0c09016867305340a284a4864f0c9c15742f5aa1a2a2c98841698be210bc2c3979a828f1bf42c3851f10c24e7c42488870b9d013e17a8d4d1e3e35040b48d2f0b0e051c1dd804f19be3caa0b4c14707760bd46a68f1f1a82337c682930120362c420a3c04f05ea353478f8d4113462694bc5873b26221cf4a238d490c1618a469c85e91412145c68a404f809e3c7c6a083391a5e17bc17a8d4d1346269467987b32cbe1c2c6a4404f82d2351466f8d051e3e35041168b1104521afc3608d2318921f5c05c92b30772051c027939106010ce666f8d051e3e3504116960082d33c6c41a8f1919be341478f8d41045a2c441148f51260234bc7a28d4914e6227c450885b101205a468a83391a720fd492c8429025e348c3eb8c490c76182c39e83bb2b362eca0b4cf191e8a3524539889f10b63c7c6a08cdf1a0a08b458893011a5e3d4478d88351eaa576c2d5928b0af605a44454f558a3a1bd4a494f4593462694b2f4f1b9e32268c4d2889714e63d7278cccdf1a0a3c7c6a0822d16220bd47aa8d4c94e70bd49868d4c8e4318a42fc86c7237229ca149c59f05261c8217ad2f529da34bc78f8d4105ea348c2f88f450e0a337c6828f1b1f2e34e428f85a91a2a10a42a2883510ae16b478c86429e370bd469194ed1a5e33cc3808f1f1a8217c466f8f1b1a093e5e2fe92b124890bd617a94ed1a5d3e1e0ef962485eb0bd46a287051f0e1b049598c489f0f0bd46a2871d1a2a10b478f8d410bde33cc37f8f4510624a8c43486e70cdd0bd638e8f451e3e350466f8d051346269495a8b11045a3d3c69785ef05ea1c7c4d289a31e9e34bc3048f452f46597c7c68d392b4e0fd421186092ac219ec37a86f71f0e1f6455a80b303c204b40b794469f1b18a4324873d062a53da7c3c60903de077c32487d89e9f1124b83867b0dea198c26c844b22e93d1678f8d410e3a34542c985852c8529363878a4c9e7b16ac83a4cdf99be3cf46a64cdf9e8a182c4d189a50e3a22dc68a8b11176601fcbe4950d29fa5cbcbb58d4919be0abc14d810520d13d1679e8d4d076e2eccaa18cdf13462694be4965f2f463524bd08b7505360d24aa7873724313cf679e8f87076e3d3c7a24f7d8d921eea7a2ccf3134626947be965f2a32352279ecf1f1a823cf468a871d1e8a35327c3c9a513460edcbe48f871f1a5d041e8971d20de203cb3c4f8daf920edc1f782392c5a1cea7c3c345076e0feca7782472e393df662492450d821824ab08d449eef096cbb84f758c5a501a7b8c60711613da61e783fa9e7b3c7c6a085910b263cf46a6480b8bb654b43a4832910153d7e3e882e69ebb597c6a44f59876e5dfa7abc3b9291d223e1db888e9eab161cb204f519e3e35042f796409e9f0edc78f8d410bde17a4697977f1a713d162c385952c853d061dc94889e7b22dc5884f39825e589a799c5f326cd148e30185229e6352441478a729e57) (ReplayFast.packedGroup 6 0xee43a841578772055c0c6822d05321d460f480412cfd07a60be807100da0064013811b03d2508c162424f80de01b40bc8185205107a60c6817d0256055c06f80d100e201b414c824f045a214a0c6c18d015604ac47081e9074d063635582a082fb000c48d818d02fa16a449b42a182560e9c055417da5ea063449b416180de01b40b0901902fa401a0f4d31900f9070e1de96e725290636055871302560e9a098c1f729aa07ca095c12b0b560a82095c18d02620a8405581e9073645040958937121a24ac497927b0e16195444a89130e4e0d44376851d038504ae0f480ab073604ac038806f0542070c37c8395077601cc78c8a7b0a5a2a542f587252a7a063455b89a702ae1d443cb86df1dd208ec35f89652566296a095c751004e00640f4818d05160a840ab80e100e201bc93d870b1142202409581c30df20e541dd959b0eb6256c19683b905a60be2095c75124f6225c432879d0caa20d438582a103d201cc03787ad1e32070c296860b11f20a643cb893d130e2634095874713ce41bc80e80b913011d460c68131054202ac0f4839b156626745608751112e1f74aa589ec8f2f07a415080ab0736195413b88fb0ce21afc2848a5b0f2e275a47dc86d10d21f9444e954b24f627da47cc51305411d46039806f0e361eb478c861f11f229c20c6c131054202ac0f4839b031a1d4449b892f12421c2c47d826d16b6247c49a85f30e461aec4e694a691f702ac0f4839b126e04c4497870b054206344908513121a0a642c387152016244a3a8c2a10ea21bd40e1475180de07a447d875101560e6c1508707228201cc37d867b0a3a110c52d87ad0a5a182c54a92a915891d463a882a091f70a840f4807100de23ec1dd87510729249e02789198d763bc247dc2a1031a23ec196807300e201bc03686d7211a1cdc3d648fb82ae04c415083df100a226493d8a71139a1c6a47cc58705311d4637c81c2854302ac0f4839b0006451c48d897b0542000c13b8a3304da055c038806f00da3d1433e87490dee28dc1ca870b2a010a8605581e912f60e6c8a3800312360a8451b927b112e1f74370c7c513a50a86001952f146628e427991b283d3000c15081e9256a28f22dbc7252e610636039806d0b6e0632353c34f215d19b639686e10ce918fe35e84a08b7b2a340de41698d7e05a2150c0ab0b820e820f4cfe30155070e039806f0b5615f2055c8f90156070c3a888e8838707a40e1829901560a84039807100de16ac3d681c125be182c114812f130e15f44ab876d14c226ec2f490f70fc6216c31f41c3854216dc0a492de81571c7c05589a7015623e446681c3053207a615085bd03d1070e05588f90542070c05588f9119a0a842c385ef00e601bc2d587ad25be182c0979256838708a446681c180de01b42d581c2815723e4150871f00de01b40e0812f12325c6414c807300e201bc48280ab0cda182c353870d0e16234447d8393124e1cdc35246a78bde56e2336c5ef0e0201cc03786a70b02564c468851d0a5a1c341a791ab252e23b413688970e4a56ec414888d084619b455649198b464e6a0f4c06f00da283a0e0c71f054223e448c806f00da54f45098905038607040f48fd8942752e4552861f0531283e12281c29233160c2d585a3120a418c14c48f982ee0a84037806d004a00643a8814f0306168caa3475193260a82353c07300e201bc3b6858085431a9c4fe812f0e3e451c037806d004a00644bd82a12072053c0e1858314250a860ab897b0d4e1c7c8a3800302ce1d441508ff111f2283c4d9475180de01b42d081c282cf01bc036816711c216cc0e1416780de01b42cd81668d4f1c7c8a3815701be034435388e1049e1d4411480032072163c47c8a19136523e6038806f0726249c1dd800300e601c41f0880511321a8438a870b146d1a9e0ab871f228e01c4037806d11f240e451083930eda0eec48c82992dda17bc353897b2462070248cc919144308a438f91470006055c4d98a211432160c9cd4a218e3e451c47c822902ae5bb450cc97b141f4a5c450880923560f94136832d136123e60018a191366283c2d092de8ea301bc03988f88d4f160c81c822900e6091414c95a30c160f843538750943301cc78c4a13a06e17bc2d38298941f04bc38f91470e1a49744bd4a0192ae28aa4fec06f00da06ec88188e0936301c403696be92eb28845358a26923301bc038876d00e6187ca3a415792ea284c0ab8019004e54bc145415782ae01c403690d1123125d60ab8975136127362c38513053126c60398071241125d60ab807300e201bc4ba89b107261db439b858092eb055c03889e11231055e48c9307053227f40ab92f5143225d40988a1300e201b493d83a7112e1f744e687ef0f8a04bc1368a0f259628042c396f2a633182c308415793fa16a40ab530f8572419a983c51313f94b7e036806f03814b561918386a12b0d5c1a88cd89a2b34541b486e50dd64252969d7a1053641a2968c72b207d4b2e2db9472a563198c12c867ca5330f5cbc54b7596ea5c7439d528faa0a44fea45966090ef3b341618de8846321dc11850bb87720be282cc0a120b11f4e3e98f509ebb4864b5547ab8e621eaa34cc3b90601058e0298163227d1a5e04b809d2175176e2518f5c82c74af412c85db0d321a5c12c805300da1dec15581630516036c55a97568d33)) (q (ReplayFast.packedGroup 6 0x140482c400380061aac0144003805201f43058611005201f43058027015601c403680250032018caa1871f073a000c4bd96a511c222f4ac98a33144e046c0a78277026e0fe480482a12215018e014807d0c165674013c02900c6009c45e815680c71c7c0144027805200640139657050900a601480732d4a018c01280191326053a031c02900e6230c055812b11aa04ac0398063015601c403783ed01a21bcc3fe412b805201cc49b96a51186018c14c85950256167449082990bde00a403988c3126e243409b91f8825702ac037806d03060fe480940df869e01ee097958a80e700a403940798daa1cea031c02900c601ce49b80730b565a92039c0730a265a92039c0ab0532477403c891112421c342c385ef2b1a56e2031c02900de01b4012801900f601cc06f88c300c6060ca9c814e80c7243446180ab004a00642c1859d029e24848948063026e08a414c85ef23b501ce03d8029126e243446183a300e6167449081370b462a9414c40739186144c14c85952a7201ca071c6bf0b6d037e014893680f700a4b524063876e4d22014c063228e038c14c802900c6037c03d81770156009400c83a3029e092c4fe40e38052018c06f807b02ee01bc0368025003218d42e183a3029e060a06fc0290006018c03d89b301be0a6446088970fba5e74b34952712f5037e2ff80ab0e1201ec014817700c60e8c0be89b107ee059a03dc02900c601ec3848a2f015501ee0bb80df28020f3c0554073815601cc038806f00f615f437c828b0ed9037e055807300e201bc2e1857d0df204aa03dc17700de01b40128019029e404a014c06311c202ac01485a72a7a01de1db967e805301dc03d80630156000c01491dd136500a614c90390bde5bb400180ab00e601bc0148019252e225c3ee883501be25eca93894d0486038ca5c95930b0206c428e87d70a8a114c4ba867f04da1b82071c2990bde1c3407140dfa52e225c41a90390006037c8378a0081c7182cadc40df815604bc12189fc80f7018c47080798b4254e203bc8e100c7255c289807700c602ac1cb81610bce0a644c98079134e261c4b5898d0b0e4a5c44b889f106a216c837812f0b5601bc03685bc80f301dc8a08161015601bc0368079152a01ec3ed87e325e6210441d80df0e4a29ec28f85e70a8e152c821860b0b9e182441784bd14b501ee03c807b0fde27da03dc0ab00ee090c037806d025e4dfa03cc063015601dc1cb81610a260a6403d807902aa054c0718609148d055630489b682a74a5c2c385091481038e289816100ee01ec03c8897106a0a64055806f00da16ac3048243148206f4097906e81bf04bc2d589c280f701cc03795c880f301dc05581610a26018c1cb85e7053201e44df8a610e1a161cadc407980ee02ac0b085130486450414c85e700e601bc03685ab037a15f4097851d23f24aa453a407780f2018c8a081610746264c03b88e911da1824472851f015653f430592a911f901e6031851302c2179c14c80ab01be009400c81770746264c0a78077262601ec4d38987131a165428f860913020f3ca7e860b00f208a43dc84a3009d01e639980ab03e60ffc1a2807880f7144c0bb8063074601dc4c981610bce0a6403d89dd14f6165407180ab29fa182c1e7859514ce29c4385824f22b5038e05585490e1629c41e78a6680f7162409b91f913ee3f0c54a40778bfa0582031c51302c2179c14c80e300e201bc03680630052009400c81c102ee264c0a7912903b618242fe84af078a06344e489a714f6296c54a8137201a445487c912100f601dc14b829502a6055424e418d82ee00640128993029e44a4114818d130e0b6c4b5418d82ee038c01484af00de01b400c80251326053c0c18583225208a40c6806f00da060c2c19129045226ec4df813710b2448488085cd0c79070628981610bce1ccc14c80ab1326070446688e9120a161c2fe88ed0e4a147c19a83fd07760f14468929726f2225432987e72b4244144a343c5aa5602aa19ac299015608a416d952b11a10b6e2c3818c838302ac12181c082c3264c0b042a180e601c488483350d4254a2145c3ef07290636506929682c306342898299051629ec16d80ab048624142f785890452255c54a816107e20a8439e416181560edc038806d0032009c0b0904e85b70a2c289829914f617bc055818d048624142c4822907de255c39e8a950543182c31e8857106a57544d3428b81560634289828b07f202ac1db807100da0064013816102350a2e055824304520a64039806f2a560a2c47489bb0b2a4a5c44f885b12ae29842f4863d0c16160439e86f107d50a2e14c85870bde02ac114807100da05f482783f10e361cf4851889e831b02ac1db80df004a0634afe89572625063605583b70b5606320bec019004e05f414241e986ae0a5c1e28374831b54f439a417d81560ed400c802702c3508c39a40d18156034400c83b728420b1494d80ba82af02ac1ce8399000601cc037829900fa182c3088581207226cc4bd88e10a5a57dc515412b879e0e52070c5f928f102ae0138019015605f4038806d01a203841a58285023502ae3a8817d01c204ac0f480df00820b6c0ab879701560a8403e860b2f3a1f5c037818d00da058480980730032009c14585a908261602055c12b01560094a5b88bd074d1e5e038806d2342411c15a91a28ea3) (q (ReplayFast.packedGroup 6 0xc22a48c180063d3a45ec0031d71228e00188a2894b000c252485d8006591242cc0031dc1215e0018b7485ff000c17f421580060852429c003238120e60018ab49067000cbb5480180065e8a3fec0032eb51f4e00197748f73000cbe647a980065cca3cbc0032e391e2e00194468edb000cb7c4237800608da3a8c003286913fe00184fe8dc3000c92046dd800629e2356c0032c591a8600196488d3f000c971468b8006479231ec0031df518460018a5281f7000c07d424980060922300c0030f51173e00193a48b9b000c96645bd80064faa2d8c003274d0d06001834081d7000c07545038006140a01bc003006d14a600185288b4b18042a3c0030c3e1694796408b885e2d1a031c6192e9659dc2f040178116005c1fe808b002e17f429686290e7a543403194f707061c7a045c0030116151c00b85fb255e5c3c7ba851116e9022e00b84bd0a5a18a4839808b2a1a52342d845478006151c00b85fd076e14b431485e52f9241cca8694fd2cfa022cbb591b929ee091c3638175034a59222a3c0170a8e14b43149073011646e42d8d6a711150fde1fb97a48a8f12f400b44c180061cf41eb9434897b000c4da86191e41127629694010c363f5a213c2c3102d0ff61db95e687ef071c32443c587be0b04196922687571b14b30435ba5461b74a5343358c5253f216dcdc104571b2423a40738be610bc0b486db0dba48b411540679e66511200bc01700e6019c0aac3b72bc1054e1368bb280cf01cc00b80671b72392c0018a292cbe393438292b31a16322c1508bf280cf01cc382801715de009c959850d05b60cd40338c8d1ca63434360815480cf17ac1ad815300060d442f5851f004e31dc4a78c8f2cbe3fa46498aed00ce588c62840678caa0d441de870f264e26e442e87db10021ae43f9954b248e0f7c1f0806707590d6e001802712fe30ecb2f86c11a2620bc426929e866b009c72a8c911a2217ac5fc8273064629fa16dc003004e27546df8dbb18ca597c2f586c11b8220bc426879d179d0a86aa591170f3905862f5851f026e1a7c9f2415384f61b042f5815280e701cc6dc8e4b1ca20a846458d0b14520d4413d87c72045055e013950d0e72324c73586c51fa901ce150816100e6395472d8d0d191a394c360827b2c32161c69c407382ae0a840b08aef004e17ac03990251eba0b6c360921485b7412472e407385b6059c2f5802700e6345c90a8c9680e717ac013882f10c2226442d930d066a34bc03943359a1e344cadf863a85b717ac7348c911a220b6c191c6bd1ccd0b6e51a8027276a312473242a1802e0a669598041052f3d04913825b044f0b4cbb883230e7506361dc80b90d1207ec24d953682cf1b0435c8c9482af005c6df81571b890586286801682af36ec2868dbd1a5e1ae46e1415584f6586453f4153804e29fa00bc00315de005c382816102a6390c71d8a251b6e38e471f81551ad60e641e784550e664ba20aac0030bd6147c51281551c825434988871f07a60f44a1b839d1c7a2d1cafb8d0882ab059c35c8657004e055c38781550d8a1cec1dd822682a7005c0b081531c96393caa18bf31ada187468541578cb2055a0b0caef02c238ec6db8e391c7e390c5f886b90bd60632127c79d04ea0cc43e9886c831b009c41792f30319058600b870515de054c7238e4b1c9e093c28e81611c9a4bd4364950d2f324c42145d7950d4505866dc8df909461afc2f680270516588c5a481610c3e39241168831114e414c99a887910820ea46a2428b9b7237e40138d6d105e1facbb68bf2849f44ec25185ed02c30a2c39c415786ae1c3c42e940910fa575a0a9c01715de055c0a981611cb1054e21786bf02a5055e72a851f02ae543430592a91ccd055e72a851f0be63994733865902ae44ec39c415789461aec0139284802f2bbc0ab80171c71089e32b802710ba1fcc0aa86ad27ba34220b3c3511a110556013885d0dda21f4431961d0f020b04161826d03ea322200bc0031c7617ac71f8db7144a391401380170d92543498883bb044e390c35c88a7269e055436f870d075a488c6b582c119120f54be483b914a659ec07540179c8a147c2f58e3f1446287c0138e410caa1c2c72186b923664fdc43088a7137205540b3804d084e21243ff835d06b61b1400b85d50d1620649d641c1901e0bf20abcaef02ae3954723964f0be64fdc72c415795de17b40ab86bf049e28a472881c12045093e577824f0d7e0584a86860b0bda009c73781472cb63982127caef049d0a2e3628f6c849f10bc35f85ed049e4e14af581da849f009cbe88e6a83b7128c94741c1804e4db20abc5ed02ae2bbc0138e4b1cd2147c73386bb09464394954860b2a1a39943858659278a414a0dec0032ef9055e6df8dc51b7636e421785f30d7e370c251939f02ae3db20c6d54b1a1105f625185ed085e147c97a858307ea20e4419887910825984af585ce82cf195c0138155254e1b141d5878a82c310bc2f993f682af1b14459902682ab009c3d988b31c79054e996939e82574a0c93f85cd232d034620985dc81573944b298e6880fb2c0c13d8b4e80e758cc64740718bf216c40018619136a3f1c30c873880df0f3c260406d8c321942031c08b111500a6314857a804f1c9c3918dc2804b1cf439c83bb0d8a0eb437486b08033000c05c8f41067e0d1c30487d703f6) (ReplayFast.packedGroup 6 0x33462228680825b5bbc0f886f50dee04b41128c9584461cf2649c70d0e16368a648c0eb280a18cc2bd4c8f8cb25392645c3a30d430edcbe4885701a6091c35044898af612242c04c898e6e55bc33d4c77af161e2c39d4c65a82e39d42f68e9a98a337642f98dcc9877389c2f78e14985f26cc314888a980b1c3466e48ed8e6e23b25fccb1f0b1e361a4dcc91f13723a1a5f5d30b1a5927566ce85871b1506a60d489d497b311c42ce85251e0258da5e3d5df1a5217cc68e4b8f971e35ec2f98d869737367c2f78d8c971f17c42f78d7696eb26cc296967d21210bd636482f52c552c465888c5b0d72317a588c6bd0d823692577cf07268638ba562d62f19561af475644c7ab86131a560cc2f178e2e6c5ec8a7117d52ade71986bd19052ad630196589567180c3134aad97fa1af45c74aa5876a0d14b7a8a9facf6475a54ac5f12a412a361dc8f14929f37a42f88dcc839f253c0e7861911151dce38a8897106a1f7432f867b0e92108c136877286b729e41ad4a7b809e1af461f4a798dc6151253ac32d0d8a1b5a538c2c32099176e09b85da94d7165c2c58b6494cf1c9c3918c7294c35bec1ca4a5b8be617b46534a539622510c2f58cb2948f016402e81fc833b48bc0ce921e939327240754a418c0e1d9a51ed2991462264a51cc68b293d28de31485f929ed28d651889ec946728c494c89ec94630f54517c6cf0e7514a621f8528945718a4a0e49dd93ba3a242f98ea4945304dc2c7917c944f2fd48588bce944b308c2f78c128a53197c2278528944720e433d4a2185565a8ca684a1fab5e161cab64a198d76013a509c6e11e450e3e37b838e84bb1bdc12e4a0fa10a448c0c291b0941b1e8cb8a868094035a8ca7086d6887b10f433d469f8d0210f434f425d84ba19f2334d73b09da18aa1c7c3910cd20e3a0a1c663028527f62d0856293ef198480049ed8a2214040754669a56245da091c669024525361eb894c93cf147490e49dd8bde17c473b49d78d7e1ae474949d596e6161c5b249d38d7e2a7a4e6c5f70e692446393891093930d047aa49c38a2e215a4dfd56b29b126ee2928580937317cc75149b784720edc2fe81cf00ae02ec9ab49b38a5a05724d8c3b72a49269e2f785f31809268e5ca8bac8abf14942ce855e933b1c2429386fa8a531c242948852932714144c6c51701d5261e30386f5067215724c0c2f925160bf22b8c6f50ae21a72470c5eb0bde377a30bd317009d13f6a7e84fd0f751776393942880df0e5c03744ad8c3e2382254c6170bba12a425691c492ff0f3c4bf49758bde573a48fc5f10bde39d2489cfc5237524463918df0921b11c478c4905865a0eec3ef48fb884623e62cd926291a743dc67b485d877202e430481f88fbf092c27347c79ada163c58b418d8c12063203ec6ff28c5005e03e94ed002d0eae36092b886470ef421342db87565cea108c6570d821fcc3fa884d0fa221e433a885f097e1ad20a5c34f0f8d01f603e88eb002d01f603e8e6902962d5400b88fb04221b0435f8c9705b63912108ce632f3a23e468b81491b8a0d440138a7f0bd2396c29384d92c7a39ba0abc6550e161bf4108407d920a052c00b8b4f160601f457681570d7e2d1c16dc3b92441055ebc98ad480fb238c5a786c100fa4ca46248b50829723ec0ab8017123e5e740a58e03192e23e468b8e631b8a1f141a8822d0fc21f7c43c83bb0e7639bc36281af858658720a5d79d0bce009c469814b06de3e744899291229a165432b8e6082975e7446982db0a4a179c39581af04f61f1499496210fc21f9443e88691142052ca3685610b06108c38a86db0ce9052e29283230e1205140a6885d1f3a41cc23a814b09361b14b308e6a90bb2444486814b8d92052c42e49119ae217a46b741afaf3a234c67b8d0f12263344488822d20e611d431495152442013c25592a50d921cf40ec82c3035e0e0c8d242db8e5633946de827b0bd24ca416d8dba91a731dc61d8c8f18ca08b42f488d31919247e00b88fb02ae37fc72e8d11045a17a472a8dbf11a718a4a8a891f0e79172e2e5911c8647403c5188a2c82af23ec0ab4167845a417a0abc0172f3a055c0b383231921055e00b979d0c0e05dc8a5802702ae160c4ba946d0a4a04bc39687e511a6165491248d3804e325cb1c8d1682af005c8a589812f3a181c0138829112e149446989872c72345c986815691a7009c63b963919ed055ebce8607004e261cb1c8d0f19ca08b4469860b02ad261e01392c7191d26060138dff258e39724bfc39708a925ee431886f2c392386470873892eb39a48b28e5c83ab17fc29394812e9618640ea496baee20bf24b2c63101d5256e1f888d092af0f3c5b38796929f57bc989894d8c4a1cf24a3c6310da124f6af7978b2625188e311862507a21b7249bc42328e124d6136891a925f491c87b826d125704bc48d4921884644b49bc491f838e0eec54d491b8fae4a1c7a049139a1e17a468649119a1e17c4684490d9cbe17a472b4905a602005a47cc8f91a2d1ef61dc87bc91fb088c2c048fb8326005a47cc27b192d23b631288e52e361e2a472c34911c923a61a48857af92215a472c3410f16594229ac5230c4a16c2001c0030a6923860018fc691ab000c4d148d1800647520a1c003028523360018fee8153000c05448c380063faa19cc003067113b600184ec88ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12763bd89e1188d05460868713074a05443ab8713074a12720a8c10d03e205423a7c14d028a20e20a8c10d19a21c4c303874902ce00cc1d2815123d21d3c3bf920727ea0aba3a7c70d0e2a225c3ee88950e462b0415a86591cce279c87b4151821a334438986070e92059c0198707074a1494be493ff0ea61c4c3868715112a1f9c44b87dd0e460e9437e8ac1056a19641a790f7152a04bc9ed81510e9e25d65688a71159505460a8856d2ac60dda3a7c8ab2205059e019870d0e2a225c3ee8713074a059c13695f5248e338c61c82c32455059e3868715112e1f74019810d0e260e943a481670e9e170c8f4876d0efe5e84903476d97c62b4c8958ba48e9f19f43408b5b0cc619842238c790eda38e20b3c033021a059c0f8c04728d205340a290031071059e3918c792ae626eca5840338e1a1c544508809112e1fc40868713074a248401981f1093a09b409c82b519ba1dec4f08cf1161e059c69f42b597462b340b38bae83e30ee4383874924221d5cab085c323d25a74b7782ad252607c40f59207210a283c15a8ad080671c4c08683b92ace24841d289752b2e17f4304849d021a1c4c1d288cd006612d466e926d0ef63cac386874f13c2340c5a0911f1c4125d61dc87070e921d5cab085c323d25a74b7782ad252607c40f581e3240e421489191b114a24642490c3b90f97181cab0477f856a0acc842910f24751d5e93784910d011d4e937868127b643423a7cad3174a447c5f2449d8b8649ba086c7570efe1c3438a88970fe21d3c24e8921161a1d4c69e8be10b4614346888d2b1a3e1144214810d05891d4e116905f19dd12763a787570efe1c3438a88a11012225c3f887dd248e2d743a9850d0e1a1c8c91c91bb093a31923a9c2310f9625d43a98dd896bb491c1368723077224bc9088c512a421aeca2a912b16b9320648f8ea28eaf1c3438a889710ca1e0435c877f0fe21c8c3a78311190255cc3ab80670bde1724286823099031dfc3a783110e1a1c5444b887b09f2228440488650f0209b43f883b9242233a40338ce68e9f1dfcbce874e86231c3438a889710ca1e04a82887b0d7222543f387f10fba1c8c8dd926b1e0e0c4254ac7dd069e58423bfc713074a1dfc7268e151902382c35d8a949903149459f8be90fda112c6ff809100fe421a54ac77f0e1a1c5444b88650fba32041dc8f151c4e34043918a948eff1c3438a889710ca1f74640887b0d72195c3c0950504da108c725877f17c2168c7e34be1a0560b123bfd5050846195c35c870d1f8e3dc45f0877f19fe33e40b48cfa97c32f8c0338be09f8f195c35c8fc70efe59b467c4fc797c259ac5ef4c819f8e2fa464095271a013f1e3c08f9da8364bc413a8c389edb26cc30a93a90af53d7609b91109e9f17bc9cc4f2d9cf217c47534f2b9c0a128c7084c798d7a1aec63c49bb803a26cc839862902ea26ea70ed4a70f663872790c35719c53c1e35c9297112a1c8c386834f0a7646ea726c70d0e2a225c3ee8b3f225634026dfc87b0fe231ec6d682c30bba44742f385cb093628aa685c6031a151d5e3918ef30e1a1c5444a87e7112e21ec3f887dd10ca54143c08757187e56546744757a4d60c423a7c70d0e2a228440488970fe21f743a7875712433114aca8cee8eaf1c8c38690f7025e25bc3e587530eae561463747cb95ea565459847578ea63e746df475394e20ef49828cbc8e9f181c3868715112e1fc443287230d7254144908ef30846395447c874f18865654676474f845a17a482f8f9d19d517267268c3c8b8f126c8394311809a50f432b87230e1a0d3c87b827126f25d3c20581150ea61d3c3e587570b8e1724b30911d075e0c449be49658c66259227cc6b909f13bee3d8827c9dc333546c4978f18a9296635e86bb18a513e652c865709f23ae613684231c953a7e2f88ef29d2719647334e779c96334a73ad6e518e527de32f89f691e71c0c47940738b0e01ca00cc3b90031007e016801e82bf03140af405184b2014226ac4d5189139ae0848f2a803b00cc00e443d8cc210f234bc0990d2d22fe38188be954317bc55041478bd2051a4cfc723133d215637f88549cd3019498d468d80ca1a32356c3b70d591ece2f787b288d3087c234430b80aa0c2a11ac0f3046922a621488a891470ed4b58401f803e228a0afc0c302bd014600f8050953b403c54e4e678e064c9a732c1092b95398605390c69cbf1c9c53f4e5d9c825aaa691c5f31a45230680188c09cab2b9caca8afe9c9b56546734e4b8f7a59943444e43877a31ca490c71b112e1f7443287230cae2484a824e41ad5e48642c88ca89c7f38fc2c7858b167138fe59d85971bf126ee8dc89ba89df13bca8294f9295938e60418e7d2ae538ce02f845896af10b42158b568ddb293cab9453b8dfa195ca17853b0dd9370e6c485ef1b35370665e85ef195535be9f18d6e9b7f37a42f48de08b970d5caca82c30766172c7084db99baa17a46eb4d91a89617bc6c84db78b46271a6d1c2d72c39362eb0d8ea29adf3a7c753418d884606326b6cd8d19aa3154bd28d529a8b2fe458f8cd926b6361a600c5ff17b126de06989b6934f269c60785f1180134be4de95d12bb134b669f85ef1a59342e2d184ac9a132ebc2c38baa97f32fe42c385951635063e0a8818e99ef33642c38cd499cb5c9c1ff4cdd88e25bf432f95d31379) (ReplayFast.packedGroup 6 0x36043b384231b4e46f46d240ad80a200cc06f80ad16d259cc2c3851316ed037e01985950b1e165c02880ad1c9e144c75340ad8066014438685830a4a181c2ae80df009d01460198051015a059c58d858b162e144c5fc416780a202b439180330b06059c2b18b190d76160c2b18b190a4a181ca36876715fa04bc58b90970b2217b458f8f6d1639059e02880ad0066160c59085250c0e51b42ad816715f902b6019859700a202b45fc85130f8d02b601980510b2e165430380ad03261d9c6b840ad8066181c02885970b2a064c0564167825e108c2a140ad9b3635c435c8bd9116259746ce407b8e463bc2028c05102ce01ec386803303021c5c44b87f1015a12742c582952b2a2c9c3018db6893b2bc4aca8b2a852b59d44658d0a815b1c3438b88970fe21c4c0569595227906060288167006638fc31c88df1a1501460b380510eda00ca028c0330b1e059c03d870d18f61c5c44b87dd00a233ea0b3c1670066181c0c9849c82cf01ec01985970b2a0a540b3818103261c8c2c185632b5e36f43b385e71de5059e14a80330b2a165c03d870d02ce17fc4b78767025e1c5c44b87dd11a5059e3918c7f02ce1af42f38ef08c732cec2c38b3c88171c3438b88970fba43dc09c88950fce0d3cba7840a80f70ee4019858300f61d4c3bf86390c062554256488d8e0e59fa205c0490e2e225c43d87230dfa195ca1e942f04e2223408a840b27924f3a31cc63912432c1c2c38b0a8c731c3438b88a11012225c3ee87230e2643dc49786390d763bcc2a085f116c51dfe3038a8d093b1c3438b889710ca160c24e8b0b0b221494581855b088a108ca828b0c893b1c3438b88970fba160c24e475380f600cc3a9876d83021dfc301876c8eff16542c78dd683031c3438b88950fce0d5c1de837703025f2a3b6c583138d1d4e019870d0e2e225c3ee83b90e12181c14a967f0b2a165c2c187671a1e1276a7f90f6852b181c0198597052a0a7e2898016852b16543868717112e1f7443285830a4a51b42ad812f084643dca828d3c80f700cc03d88df2f3a2cec71f85871a162cf203dc0330b1e165403d8e3f140a342c709407b924200cc2cb80170a2601ea0f4c34f1e4101ee01986070b2a1c342c18cff1b62425403d946c82cf1d9c6fe40338066059c5e48d67164607a462f8753009d07a6019804f0066059c6ad8b2317921c6c44b87dd2a963d746d289211b19059e019870d0e2a225c3ee816715c607a424e8af883d300cc0b38b4315c60b543868715112a1f9c44b87f1166a0d5c1de83af053e41340f4837726060a5499547198a3e56ec81d937882cf1c640b3870d0e2a228440488950fce225c3f887dd0066013c3abd2470eae0434a938e428eaf2e740e18bda8e3300cc02781670e1a1c544508809113e216c44b87dd006624bc89587192e5a248475395f11cf11c663868715112e1f7489580332f3a3ab40a88c1482cf1c3438a88970fba00cc5f68167190a1276a93804e82cf00cc3868715112e1f740b38e2f1242013c8958e1882cf00cc5f6870d0e2a225c3ee804f02a309dc92340338066059c567815115d21c6c44b87dd15fa5ad458a41518066059c56787230772054459083e32ae61aec58c82b58c1255820a8c15115f9059e0b38033056a127438c86bd0d762e2461a8c5311821d5a3a9c71b1142202444e87c10ed91c6624e87232ae61c643a9875719aa17bc2f98cd90a1a334a3abc71b1142202444e87c10eae1db6198937b04e60afc0c2908e8eaf31547ae8c4c8ea72e845db8f5d177d1c6615a849d0e36228440487190ea630d49bd959b045a0eeca008cd88ea7064c39195730e36228440488970fba22543a9909b0f8a5a0482e8c4c8ea709b4139874918ba3164626870b0cb217c445f844918a51c6639195730e36225c3f887dd11321bf45c48ba1176e0d443f787c52f4a04bc13681c7008e1d245de8ac10b6e17c48778bc117861474ba5449d9772333c627871b112e1f74b5a8d4e856b0ad438d8897113a228443287dd0f82202424e97630f02316c66d833126f60db40c282be893b2f145c4978f17410ad65dc8ccf02a235920b3c2b502ce1c6c44f885b00665cb449083e31a8a08b432143e38772179cab042b580660ad4bce83e319b636247ae8d5887c71c6c44b887b10ca1ae432b81512c7e541466a826d08463ccc73b42b58e36225c43d88650e461bf45e286b90cae58fca82826d084620a47258bbd2cd617c47998bbb17862efc2d78be082cf00cc1dc81671aca24846678d5f0e3604dc44b83e30e3235840c1c5fd2ac1059e5dc8ccf02a3195c35c82772c7d043638692470eb60accad04051aa4e2f8a019c10d0e1a1c4c1d28715112e1f743f880332e5a01441369107248e064ca5b81511caa059c3d197c9116650043678b671fae0924111910282cf168c93741518e1a1c5444b87f119c630e41ab82c328f60eb2028c10d00661c4c1d2972d0e1a1c5444b87f10fba05440c180510e92059a028c97500a244ac5c9959517a5060e0a88713021a0e9401987490e1a1c5444b87dd0eda059e45997490ea505460c9803280a32e1caca8ba280671c3438a88970fe2043438983a50066059c0a8826d220e04e415a8e550eae52dc02885c30f46060c507821702e90146afa922b093a527c85a89bd00a234ba3abc7070c0e149412f94610509)) (q (ReplayFast.packedGroup 6 0x19e08e8ee680930124033804f0e1a1c5c44b87dd1142202444a87e70fe21d5c642952717d907a679685f30bde3a2a0c6c717112e2264432885480db17dc03640298362065c296802882d31c9c779406780921c340338717112e22843ee880902d224bc0274169809a00cc024930102d209547458e790b0e17bc027813903d209b4394818d03063a0a12ac04900ce1c3438b8897114220243f883b9009e095409c826d242237b212ac2550e5205a4019804900ce1c3438b8897114220243f883b9009e04e41369211052a06346178de4852b4c046ed4255809200cc98082551d4e17cc0b482951de6430c21895b084ab00cc98080490e1a17c412a8587052b1c3438b8897106a01240198713009e54841ad8429004e16ac1d0891282d301240338169009e1c3438b88a11012225c3f883b9027209b49088dd082d300cc98080490e1a1c5c44b8865113205a47668ea70d7e10bc2f9885482d3019c0248169009e1afc38687171142202444b87f1077204e413692111be105a62f880332602012438681690b0e095612a8ef082d317c401980490e1a0a540b489112376013a14ad301009e548412ac7271bb507a6a9087271ba1019e02483b90e1a00cc9808e1903d2143444685131c1e38bc700858b00cd07a602481e90532383a0f4c70d00921c4c01993011c3238ac2c38715112e20d41dc80671c5e1f1c7009561085217f41fa8e22831b161c38c411d8ca619fa06fd0eb07ea04bc0c6404983d200cc024829513fa1c3406f8717112a1f9c44b87f10e4605dc286850904aa30bc26a8311093a3bc435e8e41023a31b224eca532b2a2382188c70d0e2e22543f388970e46161c3d986bd023a30dc1a78310823b1fc41de83af20be080408e431198e246dc635425583d200cc024829513fa143438680df0e2e225c3f885c90cd61c8c0bb8509185e0c4477886bd14f6390412a431194a617a4aca8dd4823b1fc43868357075e1aa41bb811d0a3e4f2a14ac0330092143498080df03d21c3438b88950fce225c3f887dd052a1ae435e8617158a32f4637834f21ee161c1de83af20be1aa446f8376852b00cc02480df03d21434980870d0e2e225c3f887231de613e43d982951bd2565465e42958e1a1274188829489f300cc024850d2602037c0f4870d0e2e225c43d87f10b9217a46178dd5194e172c74d41e98532012206fc033009213e44fe80df0e26142428691fd09aa30bc0f487230e1a14ec70e86bd156e46dc63e453b8e4631ec7098e110d7a17a477944f981be2bbc02487230e1a00cc980850d0e2e07a47788897112a30ec29d8dbe81bf037c024840b87720ad206fc04900661c34980850d01be1c5c44b840b1c4e387c70a851f0159102e43d871309f214248fe40df8772473438689b32a3e18447a0826d0e2e225c43287dd0f02491c68040498092013655a80328093037c024870d00664c040268717112e1fc420585c90a7e150464e45c9995256546eb440b8e1a1c5c44b87f10b0e102c64c8541ab2a3e7a06fc03326020124391870d02ee1c5c44b88950fba037c2a085c90b1614fc71e8d1d19ba43dc74485391d251726386871711321bf473986bb0b6e060c74c454180660124980804d0e1a1c5c4508809112e1fc41dc85870816346409c826d24223e7a205c7230d763a7a06fc70d0e2e225c3ee872301be47c47798bc7081643dc2a08ea281bf1c8c2c394551de62f1c205891e809b012401993010e1a1c8c38b80df112e161cb4d88ca809300cc980877f009a4a5c44b87f10fba05dc469866b009217241a790f712de30bc71c496fa52e225c3f886bd2ada319c1de83af20be1aa487388df8a3e5472024c7230d7614fc7798bc70be201246eb48d39946237c469477f806601343bf83b9252e228440488950fce225c3f887230e1a55842f385fd09aa529c35d896f17523484bb68ce692df135498083b90e4604e413692111b8e373c6e486590a3e399a3bfc03326020ee402692971142202444b87f111a614fc46f86b91a3e04e413692110efd237e29f87230e1a3bcc3d98bc706223a1a29fc7230a7d234e39194551de62f1c1888c80809b00cc980804d18f21c34391871501be225c465c6fd10521ecc2f98e08916300cc38987c78b565a4a218c5fd086200744664365a0e646e436340df8e46384c70286bb0be23bc2026c70d00664c040268723030652c4a5386bb1c0a33e4703851f01bd09c67fa8611272a03aa0c1c3b9030501363c287230e1a013461d89191c1501363868715112e21943c086570d7219bc026887b287a22543f38723294e52c45e385c5069e418413893792e9e14ec08a83648f0b4c04019449d8e461ae424e942e8eff1ae435d8dcc8d531c3437e86a88ee7362cb0d85eb1d6d1aa682686a91dcd1db6bb892d50e751d9e35d8c668ea71cccb9c4543a01e293a29fc6bb0be63bca174c5f3193909f661f85ef188509560248c68821b17c46e3404982721c3438b88970fba43dc024834f112a1f9c3f88a71077a0ebc826810d06ee045c12a827d05d204f224ec53f1de10a563868717112e21ec44a8723178e13e40c0835714e214ec61f418199d217bc67640ad877202b20b3d3df0f09037e386834f0ee643bc70640ad81722a82028c5272d8a129a019c03300a202b459185970b1e16546b98d8d1b3e1fb42ff88f91802) (q (ReplayFast.packedGroup 6 0x153a0f5c0670e2607ac2c1806f1566080c47b860728160516a36814505e91d9e292843f2e160bd6227843f05e91bb6a2f8f1902d65b344fb843f0cfd07ae1db87cb03d60d1403381eb00de0f3c1db87492d3a0d2451086ed0d0219f41fc94df2e561bdc8df83948ddb0f3c3dd96a30a9e19f217dd5b30c7107ae3a481ea85a3403c14486ec83d71b2c1db82d106021c1cb4e81ea85a3019c16883b71ed10b4655980670e260e5c2e1969d05a228c41e794fd05563d54273821b042a024c17d438f871e19f22a0c3cf08a914f6980957d1615019e03386cb0065019e019969d0a82019c3838033076e54ccaad8749111a2e3cade88de80cf00cc03380db8e0e4b645d9969d03da228a033c0330d961d245d08ba3111a39f4041870d0dfa1c5c46f925d112e55b43b38a1f106a036c211853d00cd2e86446870d248a2e825d2c5fd0c4d2e8e2fe862700652e866798bc71de12e1e1ab83b2911b22341db803296ef181c33f874f2e712dd66ef83f51bad07ae0f588a296d334a468e8d0f08525bc2472c723123118966b586bb1ae5172e28385ca8207040c180424d91ca1894b93423f847e09325aecd130b2234fa237c46f1f9d29e61398138938f29e441440db938e55b41fa8c9b0d7632e206cc44f087e0bd406c96df01b52d3e35f86c117211d9e73a96e50ecd2d265cc86c3180d2d0ebe489650c2259ea59ecb970bde2e4a58fcc2715ca162460b453f81b2036e05180cf01b60374a888821163d0bee04f853f05f52c8e0518b1e85f7432417d4b1f813e2c7a590c6c918925b7c36b4b1f8312046c17d416d87ae05b41ca4b1ba5264b7417e4b19872a15b439e4b1796e2128c5af4af1834a1602577ce911d86128c76c497b92f61e02574c75d01d52b4e2f885ef193125d6839862912e92b3e1618ac1a4462aa44cf4ab78b2a411255ac8290fd25db246fc8df2ae52a8613a91b2952b4cfc1134a7b87a25ca246fc8df1de129c62c78b2e94b309d43944a518cae19646144a1387a20f4c4c949fda5620ab24f3d21723e65bcc15993fb24a12756085851a938f55b436186bd07ea3a0a242c42d090902ae3bf80aa93771bfc9c4441f883e19fc050883890ab215476c4975a3722dd24b7c7270e4637da45dd2a5117511ee23d978a926b0c3c186920c925f3e248864929929a1e2a2bfc61f0afd247e3858b7a8aff169c2bf4913a8b617ac2f98e8091bf1c2c38689d491a717bc6f448cb9b6217bc6d6483f8be6375a0bdc5f327a10326064817b107d22eeb6c86d691631464a5f408b9692022c5a74889ada215b425348559be60b0c66442559de609523c2d7c32f7e5f123bfc77f0f0a3aba3e3c929117625423c2c429085a3a423bfc42b085a39ea3abc969058627ea0dbc6c1036d13462688b828e531bfc8d7418b831646d238cd661299e1aba0bfd087236a05fc8b346a98dae1444280832b0a42514c07545938b262b942c88adc8b27165c2c98c268cd3181c30484508c73198c33f45cb8f2e339227cc4f929dd172630284da8a8307d4bb8973a8a7f14fc83e9055056e478229fd201261e471a29dc05f08ad0936126878a89f3444c33444cd899a5662260c3d10429127689f87808863041404940638bee018a208c6ff190d0f8e3df82be87bb1c044188869085a19bc37392a286b741cca4686c68623187c26042f59072284a14ac3dd11124522147c44f029a038213cc8f9051e5052028c52700a210442f140ad9e821ef418c9734809b0ae473440498c7216542c78e128067013402480ad1b3e00cc9808d8d0b0e09e46c08d5b0532013c1a88c5f213609cc5e44279809202b46cf8033260236342c380731b4a09e46b9842909aa369c9868897106a0fd46178d9684f300cc9808049015a367c6c68587116102b602680ac823b169c25640ad823a01240198713015a4c04284918c82cf31542f78c58815b0a54056811d00921c6c44b87dd05ea059c13c85ef062109e666a87c51aa5059e0568049023a0a5417a803307c636442e2871b112e1fc43ee817702ce17bc66c8c5904e62f0a0b3cc551abe33546a98d6d04f20d443f782c3075a04440b342f580921c6c44b87dd006611240a4804701c209b417a85e9062333643e28d5685eb335c3e28d54852b02b4395804900660a5417a93011b8633dc7708f4f2a1d0bd614a80ad0e56012401993011b863b8432b8f4f2c7d059e09e83c102cd0a56056872b023a01240198713052a4c046e18cf72f26464a14ad3010e36225c43d88650e56370c32b963f1d725412056c0ad0f0a047402487230e260a542058c590d7a55cc778918d0e1642d44ea42958f0a02b408e80490e461c4c14a82f52ae63bc48c68587216a56a217ac04900661af462a8c35189a0d4426a8c2f18ba46dc62b4295877202b415a811c815b1e1402487230e2602b412a8cf70d723ba48c940ad8f0a047402487230dfa1c6c44b88a10fba20a440486b9162235946cd8cdb1b1202b481b86eb025e24d41b3411d809200cc17a811d0e4601243c28311052a1aec02480331de21c2c26a89d4862300cc024811d0f0a1c8cab986bb14b235dc66983b92ac213542fe8d511afe35e41a891b6823b0124019811d05eb4c045c742959aee161c6bd4255a6a6362208ec049023a1c8c38986fd0f0a20bc44c87172ae61c2c8c682f513a9047635c86bb1af9) (ReplayFast.packedGroup 6 0x4a4c081809280d701940359080837b1b540de4a8181da52cc3db406783e2019a538d0e906d91d5ebda8afa8e671d5c564468b8e065aea21cc0a50146190456440a9888e10e4054868a88d311a40f9438f888a0e3c33d42f78e660bdc26d40a982e2245c05482aa94c30b044cf481786a2205a52cc7052565293e1b0907e8287517496597070285287e39287588a830edc2a04a198e062ec2509c7010e0634aa4fbc2771861274e37f89d2938f3ad42f78ed4937f309c2f78c16936f26dc60785eb183126de2f493be93470ee4af3498d84ee46ca4b2ce170bde38a24adcbe30bde2f9a49fc04f04ee24da13ac66b046217bc4ad8275127d256e59e827704f9255e4d18b9504ea310249fc27b175524de027827b17390e4e38289bf072524868548f8905c2446a48fcad7085e2b623b6c76d159609dc573491786c25c22487d523096923de31794fc91db3b4c2f88e9491bf1c9c3918b34917f350c2f78d30911f386c2f78e2c8e531b04394488d81f60bf2394c27b0e510ba656982e9195121de4ca85e913211db613d96148a7b14f42ca957a8d3705ac3dd83cf25fe5a24ab5869b2f011156ac484548d4338642f78e2a8c6319ac7ce421185860844bd243d787ae27b2147c28f134d18b600d802f08ae5c42311d1b3009d18062f98e128b6300a401944559c2217a4709437ba6c2585c69441418c5a5c8203ccabd262500a60148709255a1a82014c6a100521824a7892d901720a5c1a1895b26ae0dec3cb85b080531a8430483b70e2600a411c8243048e25541d184c108a900a63508609076e1cd4389862308060e8c03c8b6707a60f44300837b12ae02cc177814100510dee318951f06f6074c14e4601876e100c304875d0c02580c4b2837b05391b4631686d08c4701e41a497c912ad01e61db807907fd00a601493128b631cf439d8221063e16c21a0c9210b1e1654694433d8c460cf41a04753806a41da3a7cab714e2375a311c24b1316148c3ef806d0c451cfe3f78f3915011a86389866b028e172c9c38345047e0b445098aa48b970a1c0a3454b8d82296229fc6ff0d8209ec94e43f387e61c5a29ad113189114a6217854a831b1bf40c686db0db2518a227ca191a3d10de393872881172d5c04543cda12e1b64372958a84cf1cfc3238400841b099c3b640518bf201420b6c36102d9033610680cc86cb1b34356421184f608421a0c98b0a690c2e21b830a84ab006c29f416983fa0484af74147876e051c1e784fd146205a4ba0823904e105a606d814709fa1eec3628f7d079e223c2e592a502d212cc12a834125321ab21a0c0831946293c1a09793121609ec48b4341927e013c487874e84ab020c06d8ca30ea653e4ab98ef10b2a247a0b4c3b7136e17f4356900f12a9051e3898147068a444c78f82d107a61e2cb9d41478b96036c0a3834104aa020c36489af19461c4c35083a3260239f40b48c051de10d060a380db0b961b3c1678ca30d921b344888c9304aa12cc43b4255935e1b341db8713136e17f43c586ad0682091c39b8403074628ac296836523722bc20a3c5cb01b611d412a80230e261a8439c83a30c164c0473e814702d3328c294844f02d2337c1e6452999465e4a0a3c0831946013c2948e7d15422eb45d78ba9028e2eaa43bc75329f23bc212ac0db0e26172c23a80830046328c35083a3260239f412a95728ea708c465e8e871d6e3b3443b91fa8b9722cc4c583b711da262c12583b70a32172a11fd1132e761b3411f97410a321e5a3a7c97b093a0b0c67384a319d514a66218c3d00e630fa0b4cb8b02d22e22227c34f06a22eda20fc583126d0fcea178897112a108c45f43cd984a30240398c1486b71b14b2542d1876e139ca7d83fa851f26e42798bc6829709dc0a54237969e2d220ffc32b07fd06de3ba9522836b07fc0db81b4839b0edca99412d8e0e403c293949114e614a206dc74900cd03662fe83cc80cf036c06c80672d3a19f47fa88cd077228c4ab0850504e2073409640db8d02019c06c80db2d3a19f42238a21046e5b7c44642378a0a1bdc518883902da263206cc0d92f3a02d6b4e83b92dde02d4b4b40d980ce237c11b87cb051e020c06c867f0ea60e3c09785430f8e1d3c16840d980ce08dc46f835b01b2160c47b876681b31c4c06d83a7089e10fc46f806705a21b84383852501b205c477b435ba60208da168c7c705a10a3e00e900f051e20e420f899d087e1b8211bc8df046e0d6c34087130406108c1f9435b8e26237c11b85c306b508de34089c711be019c38384230e8a0fcc9708a310b065e04be4893d0df208dca0843f38e360fcc71c4237803608dcb8949c79eea192c83949b599e655ca46fc5130326019c188801b2d2d1d464da86190ea11d3e84b8ef10e162d72376c5a10dd90fe637e83f9112e1c5436c944c87f320d44e343f18e4e1c8c6ed43cd8c52404206dc74901b507ae1db83970486100a06dc1eb1482036a1c7c6f50e9e136206dc0db11be0edc0f5806707f20f341f683f122f20edc28b86812d3a0e3ca6f868b023e46fa1e6c067079a0fe64fb88df03d60fe4033454f83a629821fcc3b70cfa145c340969d0a9e288437b94df07f20e548df81712d0d27de7aa88df03d61a0442b84470a7d237e033839702d60e3a1e6c1eb07960f34340969d1442264c446c4931645153e33e969d1442)))) (q (q (ReplayFast.packedGroup 6 0x12e42e285e70e56142428886d5275e08bc4ac85290d5e126c05b8285144620e412c934d0a46401420f8f1b104a1ddc05780f101de0f92294c9590cb2312465f422f85d2144428493af0daa09f43e287dd10061f8443c8a530a062cf436285c50bce1cac2f78953045e1abc32c8c49195908be9ec91070972126c05b8285144620e412c934d200a148c20f8f1b104a1ddc05780f1045e0f92291c705032a4bd205bc0b7089a136a281ccc10bde32ba1aac3b90dae5b7c4004205877206ae63485ef18d90466aa4836d06aa0cc440487c32b364dec15f8185040a04642f781aa879733ec2f78cfe84d70f4cbc54003a85609ac001420d806638dc6d583bd1bed063e05c8bb280db01b41a2922680db09a4192973a80af37d4106818f0c6a015c71a8d4b041a01b46d483bd048a23b474a8a1305b501b6106829900d90f161368809125501b676d8e950d7608341dc8d4b00ae38d40368a3111da397c13682db07761cec366929904e10b6e38187270e5a1fe472f826d0ee24f7419682c121750916122812f0fde1f6c3ee934f10060f149ee42458c1202e41dc87d703f608a487a420d9996352c02b8e35186218c476d418f9da601b6a3d806c81771c0468a406d951a3acc3808df50e4e0ee430182c52b2e352c76b806d048a143474a85f30d7e229c396934f0fca1cfa036c0411d665ec43f787db269e4f7416090bb244e09b474a85570d7e02ea02bcdf51a9601b40c788eb1d66015c6d483b50e0e59fc76981831d8e57dc5c18243056a3a54561974107a20f4c4c98e6d15163b6a0c7cd4b1dae3b6c475818f093627dc03680571b520d5cb1d84230d12155a0c7ced71db601b40c7887d05b5063e9798d4b00ae36a40a88c3080db01b46a540bb8be61f843f18869107619d43738529000a1512036c06d126e332a036cccb1a961c0c0368e950d86015c6d480bb1dae1c1c0c792f30b6e073476340bb8176332c6a5870300da3a5436188ed00ae36a4b31855724d61f843f288690cd9063ea938c308177332c6a5870300da3a5436188ed076e015c6d48edb0e4620bc979926b0f963b5a036c06d19963b6c6a5870300ae36a435e8723105e4bcc15a926b1dad01b676985e90bde083476340579bea015c6a58243072e0edc201832d068a332c61885531db5015e6a585611bea1fbc3f1883b06a2015c7598b83076e1c9c0368ed30bde575476392fb2a661c1c527406d8ac237d43f787e30f3602ec763824b0c0615845c1861500da30c42c185a31cda53dc03f818e817715846fa87ef0fb6210402b8eb317062b0c2f58fc30a3e160c2c685230c4239b430585030ba20f2c0e380ba80af158434380571da637d46a583510e4e4bec2f48f591d8d015e2b08d4b0c0e1c2476d805725b2332a02bcdf50fde4bb402b46879db61aec35e86b91d2a332c2058ed68ac304bcbd78eb30c0e2b0c29296370ac20f3c3dd87450d0e0d92527ced70d723b6a509c6bb1db508367ac8eb281f74dc4518820d09fa53f411388bb072a089412d974101f62eca49bcedb1bea0d4402b87f325e65524618405786a20b0cbd283ad038e0eec02b40bb9a96015e3ef824b0c060edc0fb812f03f203f40538057065a0d146188ccb017609cc55e836d1dae1f843608f5e925f1c0c914445b826e4b4422d410182023c22490c6ff142503260648921125d242e485976690ef52f443b490b90ee5d94a5e8c4a90ef30b4bb28cc88a7b1c4c29e42b5876e0ad229ec53d20491d6e8e9875a90a71cb49b28ef08527181c14946eb8bde04dc2c4902f06d31f7441a83688a8f180c2a3454187321502339c6bd2a251996136814686d30da437593e48c630cc42a943238d7a0c8a2a9c2731ea24edcb5a428385060a0401b44a5821e41e2225caa517f2363c2c48da088432b9456892591599107e926909d056e484a19cc67b0cc2471213cd2f725e904860fe81f902425d4a0f3c22d2e7d053665593411a55052698080188123018402d96ee80335e743358019194602440a481e70cd60534391830b0be217b4118827912ad0c2e0c6841f2ae5079e0f394a31879079ebc79793172105360279793126d052638980190cd60a1c0a383a723d502460a4814d07720edc0f380910e260e9c335828723d646d4318876d045a23e4118409182921c4c0a683b7074e19ac1dc828703ce16c438485530ab229cc04891eb24de421c0c5876c829b1c2497e4091829205344108091019e0c2a0c3c665006d006638480190a4e3d64807844b0066061c42984ab0841061e00c900f1eb200cc293844b094a0ce40e88a4e8033242c37a865325d621dc4c383390b0644bc2118673003209b40c3871a8ce7160c33986c12abd19ce2c190fb2a0a19cca9a804e90ef181c28697112dfe108c1dc906b010621dc03e490b8c0e19ac292850d169e10845ab80a32e22108c9c387bd12152d5e225870910a616c25a7c0a51891242e835818d10ef21dcbc797931215209e35c86ff219646cc418842304da21e472544c98d7e10bc31b826d2e7607d45d986c50582029cb0e882709912d26380933a823b180c08e4ad384da397a55ec707253514ae13d83510cae071c29597a528ee1fca55bcafb05862cda2c7cab70b2a163c6074ab795b2161c56e4aa597f22c92550c0d501a60f6210cc21904361cf2257d5232389040ea9184ae8127) (ReplayFast.packedGroup 6 0x27c87680ed01424654052926d00d21c74b4886d5021a10e4320856f0aee240493792730b2a03320b2c0a5014624cc55f96910daa1902035c119015e11e412c81650d0611c4697836f00d606ac05080a3013e02948769087245649b4932919501da119426f881510264b5c44991670716496c10582c683571c1c0b2865f02320964697968f1471059608c8259140104660b2867d0cc61a043a48b5b015e1c7451090d10232046a0cdc0a3013e2b2452f85e515324f9c25187332469046695f84911f2e1b5485f86c70e760fb41c181190b79059633e8681088e33443a48b5b01b602bc38e893b10724afc24885171f2e144cb8690bf10ae059408f83a51cd62b9458f8a0e816f046c1319255214a0ae48fa40af816e1a0433e848b088e1254342819b015e20e40b2811f024e2142057c0b70d02125433e848b0d0a2d6c06d871d014600ac04f93e7015e25a40d093f283030ee436a91c2823302941d0803324da2a6456484a314bd02de05b8053023220e4249867a8233014c0678821091e16ac95e867b0dea1a14bc08198821b5cf493a40b7892602dc2d581650cf6123c34240b780a64d62057c6810cfa111c20280cf107101b6323920e8093407c3b1401faf92146a004cf290e69000e004806d015e000c024801f05861d8419683570dae1b1419186590d9234b2057c01f02190126027801f80da007c00182d5015e01244ad8b210aa602dc19686590dae1b1433940af80da000c00483bd2d8e00240368357003e000c16a82751642289416186590ec229d4191406d80120dbc00f8c2f015d002608c8009000601b45cd841f0c62081208cc009003e08ba05bc01f12c9012600f86a08013002402488bf02320dea024c049016e046405740b7803e000c05b81198e3e0e6c00182d5003e2c842f3871d1f1902de22a8d6f0c6226da024c01f0006223c0d589c70c6226fa004c049136e00241158a2480131c2c38b88970fe21f740018049136e002400f895b016e1f143ad802587765122004c04f004a225c450887b00110096684871a80131fe4404802500060dec0c082c30b8a043425c872b02320eec1ef83e1075a0ec419782010dd20d7435886b509c60ccc004411980060604161872b03a10126001872b0092060408683310232225c450887b10120f7c1dd804f05860746988873b06b634b208cc71306f649ec38d850b1a59043600f83ca80931c4c01284b9003e000c395979304e6043422a8c3b11961f143f288a10e3647f402490b501b10436139872b0662043438b927b0dbe55243f087c10fa25ae415f82e305ce1d2c01d8a80821b0cc4139872b112e22843e787dd02320b9a012c003003e07444d381e9021a18c45e3401f803e0ba400185e70c4e26e4bc78bc6803f140c00f800305aa0ba42f3872b056a29ec36882ff004600a413e8dc308d61c341ab82c321321b4453d87f110f600941d9862f038e2ba217fc3b711ee0f3c3dd806f12aa03ac17f8f548a07140c00f85e7255e5c3c29183cf051d148e2f3801f2e1e0ba4001802904fa370c64983570e2e0a3c44b846b07761fc4b6a45038bce189a174c2e9117e0ba40aa8bc6883f33642f78cd485d3179c31382e9083e05544dc446b9d9a17bc75642e9800609ec2f383b7003e523ca99800305aa06ac4e382c308d61b5cb6c82e888d7000c16a81ab138e0b0c95282e9850e3d9a147cf750e7605743564275984a17bc60a40b797aa17bc5e9406d9aa617bc6ab401f876e179c00f948f0aa9007e73e846b056a1dca001c01f051e155400180b704ea01b42358772851f02dc13a80030bce4b64a7886f1028205743d4829684fb234c6ec4275803e09d400185e7167a09f427986271b81007e14780030e0a0edc00f428f8006179c8a940b780060ba42f38f5721ae02dc29188970fba04345e386650f8902de0148b8f1372036c1368139178d000e05b810d000602dc2818523051e225a291ce7d21ae1c5c38d870b13ba142e2c18eef20ea080a0fdc1fb058244d2147c7dd21ae2f1c3e2826d01b60a3a281c0b7000600cc86b446b8e560decbc989b688875e4c5ea40b7853202da1e2c3510e36444484d83c51141107e75785ef1d9d0ebe1de8244835737742f78dee816f0ba400183af1b8209d413e8a5303560d442f3841f0886527c2859711016e140c01990ef0a3a05740a0844d946203aa20fc00304ea00cc2f3800314a60ba413a83af1b8209f40d583511cba426c1368749016e28c428190ef0a3a5c3c1f2c15d13d90ebe13a827d0e565e4c59e435586de00ca13accb10bde330a117cd5f0bde358a102cbbf0bde2f0a0e8d6e10c023822086c10d107e372a086c5ef0219059e7a08f77244d000e38285e700063d5c00f40af91c236e200fd53314a5000e1dc80031b820d54362820504fa294c59e954b0fc221e405781c70a5a007a05bccbf0bde32b2057c3b904fa5b8c0018dc1040a2cf4aa587db269e1cac8b18275075e21fc0b383bb2c462c84ba68cbf0dd632b200fca530bce178c235850280070d541dc82e914a65b8c2f392a5015e09b4340874916b619f4226801f2d461bd4b87869f03a2132c00140af8772294c17485030d8a081413e85e70e561f143f08879015e19f437a86532e1e1abc34f849b2db902be10283b927b2441c13e87c50fba200c3f0887914a60ba42818b3d0d8a)) (q (ReplayFast.packedGroup 6 0x2c2c1228b050d7605fc5848a8b031505fe382817e839f1b343c5862f106505fe0e681e880c70344031411f8e26047a031c063161e2c1435f88070d9208aa031c063160616ec0318b03160a1afc37f8b1302fe46f444c842f0b6e2c1c58485af03a9018e582914310d222740bf870500c60b14573417fa4f62c4a031cb052286218c43780631612013c4e08afe80c75c7c30c806302fe59f40e7418b8e3a2c0a068c66b048a0344582417f929a01543a8804f16122c3408f8807160e05f40c541318c6a013c09886c5043104c65858aff0cae1ae437f813103d205fc4cf85f103170914582417f85865e745734131919e150208fc1311626047c385826704020914582842f2f3a2c1a08fcb130e16013c32b86b90b624a8493d826d112e21ec3dd86c50d620b0457f81af03ea2b9a068cb0d023e0344583411fa9da047a068c0d1026307ec587411f961a12e45898029028e059414340d18caa1afc2f9874710d22bfc393943a80ab14343838055139a50541dc85070c9501de5a58b5309462d1a02ac6ab00aa0a3c3838077074d015602a850d219e04c4147851301a2421c8da926d05fe05fc0c5818524de449477f811f0d02064ca5b42ff962e2e12098c50d01b60a3c30f80d1156600cc39c85191252028400d802b0c0604c4328859b296d0bc62ff89ee85d32dc4750858d1cb50a3e2d3828e85cf43f433e428f8c3e0344a4c40558a26187c28680d10e0e0a3c173867d0d021bdc02a94110bfe16cc32842e78a26014c28c808e851f144c45892bb0d010a1632c867281a3193c32386ab050a09b411487070a1a144c283864d01a20b9ca0083bb07d60ba436284ed06560ee43e3965b051e0bf438582f126e6285a17eca8f134229544f885ed1cbd0bc6385865926e6252c4e8897906a2109a147c0571592196414742e98c9a1c1c173940107d60a1428c86d705e252d2173c7072581034679880d0855f198433f40d1a19e0342147c6c504921cf44d58ac913f61ccc1dd8816850b1d2432786470cfa405c340427d8d8620ba054c76d01510236046812084cf50bc0274245848a233c5194245848a233c13e8c49050a2c3c57e8acd07460a6c90582af064e5d2406a80e507f610041338874850b09f40198b1284fb1c7c28888cf10ae0e7a131c73b0a2214043cb4245919e06f2117d7a12d2107a658081e915fd08ae40e8b0d160e1c74581842d116611d486d939f16110866467880084031c5c44b887b009e195c35c8ae704021ad41618afe8403013c019942f0e2e225c43d8ae70e4650a410086c5119e12ec1028b04840306bc57f41fb919e31220f4c003160e2c2c39381e90e3a436cbbb8b0b00061c9c19d8003160e2c2c39381e903f64bd20f4d02103d107ee116858300061c9c0fd85a903d107ee001822d2eee2c1c2c1872710c2216c58181fb160a0f7458687590c121c9c430883b119e0f6c305820116124e7c8758423025e1a0433d87d90e7a5cbcad386f50dee4dd435488388403102c57388cf0e4e59f4027869f05862b341368331253907ee21495e511525a649cf851d0936182cb418b0883d355cc58941d184321f5206fc51f01bd06ae30483b9017207ec3de41199a5206ac6eb81731c2604646548003048a56b416d41ab83d23a9408c8ca903560eecb0281d10e0629a438e83b92f161844115417382e6074660781191952361c11783b504c65b3c0e88ea31a5209dc1a282012f4247220e8c1191952361c60782632d9e06ac11783b503a22d8c38e8e4900fe5bf4156906901271e8c04941d19b0e098cb678119195208bc1da81ab03a20e74905865b0f1a0be2131c1ab0e3a04646548ea71a52098c7518275a93e1d244058061081e102c22942639b0e1874607422f9f7606aa115c119195229a400186d72f9228cc362851b1d4e39cc07f86590d76298417e42019d4a06ac10083ff080634a41dd83991b0e1c3cb67834f06ea1fa43ee96b2840305cc6078d870ef65b3c0e88b63277a0804724807f20d1080638e81aa83a3361cb67877b03560e7490541ab8356080475141ab9d5206ac06d826d03a2361c09c8d2884033aa42d881d183a23a9c53482010d7639cc102ca3107ae1cea100cea70e463aa40018ef10e163a940f4ca691891074675387231d52000c0e88ef10e161b2475241d19d4e29a435d8a331ce506ae08c840b195105ce08c8ca902cb0d141da83cf09fa53f45189741043603ec44641199d4e29a46078d2904e6375c1a887c50fb64d3c62496d51d4a0eec086c65923b219ca066c7030c1d02be5fb858917e502a657a8b0d04e62b7a042c5990c4501ae6138e2d1daa330c6f786311a8500ee957815d0c125c4414785110981005601d806b24160dbc0578479210e059400a90ed021a48aa01dc0af00d6046406689170e0e016441c88c3262a0a14370825f07225aa42ba934d093100560b280af210e01ac4de8119019a482c1b7866b08f2096c9c680a921da497c01d8085271655143b18765247a49b4998880d060e0a8c00a843309720ce20b2c16502e605ac03580af2d22033448b88bd071a0c744c9416580d6033445e8390819b01ac905836f015e11e405080a3012a027c05290ed210e48ac936919501da0c340869691019a1b548b392750412045c7e5410da7860212066c16b015e01ac4de81652416028c915830d210e) (q (ReplayFast.packedGroup 6 0x2b54afc8ba6852f1f14479826d0ca6047a05dc703105e02ec97984232b820db2122cfbb2dfa0a5c12282bb881609d2122c4f9073a0d1428b8244852f5bf420582750a2e5cec27896fd09f2444c1d19153051f1e5c1a283b52e8207b44b54275ae7613c4455821925de5d02122c2d12e7613c48898796841701ec10580b5048a05dc07883a309f103c605a8d43041609d414780f11a790a3e03d820b068a0ed414b85172e76141414795612e8207b4b4a9778852f01ec05a824502ee2ebc6a18d0f0b2e01fc50690a12f3a170a13acf7d041509164ca8c4916160914105807b04ea02d403d820b068a145cb9d84f105a20a3e10589950f2d09165858245016a350c69f870b051e082c0148d3d016a350c105807b076a558430381830a7a515c5b4428f80f6082c13ac34503d509161228d3d081601ea122c0b51a86091410540b5841602d413a871d00f6082c1da8177051e4c2415d8093052d0aee3bd865b03e90a5e03d820b04ea1c746878baf00fe0a3c9848d3f19b20a6c0bb90672f3a436a147c71d1a1e2ebc03f81772826082c5d782751a7e550c9698cd884eb1c74687807b04162ebc38f92f507320e742c18063009e01fca76800302320a3c13a8d3c851f1ae424242678776293206fc8351086037a115c003105d082e4ca820b189234fa105c07b045629641058fbb0455082e0278d1d045601ec3418995175e082cb7e90cf2c462884031816d1a1e283403f909f0946060c699416d946223340b689928417013c68e822b1a7a082c08c817d1a66268c03d422b9a861bf4385820b00061c5c44b822b1a3a013c39186bb1051093e35d95028457350c3858717112e219403d840b07724acc05c8d3d00820c04136820084175e7403d42018f02013a05ac8b7161501ee03d820b1a7d01ee03d804f1a7a02d4033407b80f6350c97a804f1886019c45d82c3175e1c742d68d0f00c6283403f9070816b310c161866b0cb22ebc118879d049e25ec4318cff0d8a1f9c3ff80b50f76336203dcc430456082c69f820100f6179c1058d3f0e16310c02786590e2e019c44b88a1058621ec40486b10d8a189c67f873b0776566c5d7407b841634fc385807b009d091607880288403080469e422b8d7a013a105c995189103c669f80f10d72013a078d32904da1c4c078818f0cd608c2078cd1d1efa34fc078842f11d60462100c231265103c66a1870b04cd012e13d86570d7a0d4416187c520da58ec3f087db00961f4443c934f10be3d4435886b527ba03c425f831709c6082c9a241fb838e09920d9c70725b106be0d78aa92da902d6b038aa91499019e03380b50e3a37ba05ac3070366000c6f5870b03f631b405a8ef10e4637b20fdcdeb0e161c5c44b8865036604646768067040209b40fd8b5b048a37a20fdcdcb01b607ea100c717112e1f740d9800319da0d9c3728ef10532372c35d8dec836733b403394411bde06cc1008de9052e27a493d8c491bd5080603394411bde33b4b9b8cd11bd609b43858a708367019c4f481b3071e37a20d9c067288237bc67681b309e62f520d9c067288237bc097859d00ce1104a408dcb1bbe1afc392830a816b1af46f6406797aa08041838deb036608046f78067204e0c1c6f5870b0e2a225c41a80b5023233b494c8a3104562dd451480d9165d08ae03381191b7a27a421489ed1b95080695a80b517aa2cbc14780671b7a01fc506822b20ad02d6676826d04020a3c033840b016908068e88c6c80cf0a3ca768def060e0804136806684035e7467694ed1bde36f45ea832304020c1c6f5828f18da0aec19886cb1b610aee3858715112e1f746369549069a22743e082bb057e0a4403f8b2f06663b746d84333965e1c2c38a88970fba55241a695b6860f27a46244201a9da37bc191828f1aae1c3438a88970fba0c1c6f5865f0402047a183d4ed060d06ce0d98cec86470c8c9968dee864736f42cb9301165d0c1e67681b317a90a5e44b82452ae10a3e1478de919da0a5c6f7978f053231b214bc2971bd2550c1834297851e33b46f48dbd1b620ccc5978bd504ee01fc1918c6d06721efc15f832d052d0ce66f48ced17aa09dc43287811bd90cce6f49623060d0c8e13b83311dca0f8a147c3231bde36f46f48dcb08561afc67689e9066615046d88bd504ee19dc43687c30fca0db41479623165d0a3e03f8137057e04641988607051d0cce6de8de91b9633b46ab8bd5064f10ac35f82772b060542191cdcb19da37a435f8442836706cc6f78d5705361a0c1d08139241609dc4fe8de8836737bc6ab81b314f231b20d9cdef1aae0a6c38690832b420eec34183450c565d041d181b302725e847a29202860f33b45ea8d570c3a37b2147cf5718d9091613b8bd48457000c08c826d0e3a4bd495a8dbd0b062cbc3d18ced026e40fc2148dcb17aa2cbc03f8b2f023233b409b901500ba52dc20593c084330ed41a28a9e840309b49238cec83f7226c6f441e98fba05420eacfe108fa3f6a0e1c277183d062e13d8e5e82ff09dc57241318e06018a08fd46901b503465998e931629018e122818b161a047c58992f501a2018c585813115fa2c142f88b010d7e1bfc027817f0e46195c2da88a71606274c9a7842b10065e744dd8ae703862bfa0c5c18b119e31245878b130e1601545858b050be22394027418b80aa53b40bfcb07009e) (ReplayFast.packedGroup 6 0x115c02d830080d301a43bc438d8f1252da1bfc13720790d7631e88d086771bfc50c430d8b9a0ffa164c7ef00cd08267d392b6839330bc49e417d867e1b3c36b4131885a116a07bc7c500cd028610384e901ed00ae937836f0142028c8cf9237026245cc1c1927900561e94898402ba4de04c48b9837f014648dc1c28383126a0284b4f816b013e43cc015802d06de05f4a5b86070a4a3c8c2ad8679284d05f690b91f313ce2294a544131814648dc050919f24de0dbc44981170f1e1e7c098913102fa0e049f6927882fb02848cf88930f2a4c7c3c7876f2696082408b80a5251a027c87980a3246e033c04a802d242e0c3497389e710ce4f3416a90a1059203b4442849f0e9904c61b780a1233e224c3ca931f0f1e045c052928d013e43cc051923724de010c0e4969f0702485c4b9874b081a10243419289257e4a02068c6550e5102a6054806701a2064c59540d18152019c0ad85bb00ee015459884bd165a17ac2088b3481532cd4098833b16660e3459685e90d061c8c0ad88d901521c7403b880125ea53b42c18b2b0a3e2a2c594843d14b2569c27d8aeb00c61af4453939f143e0344211860b2112288a054c15b16620d74594817d01522caa1c6c68302b617f438e8f8d0e3d0d760ad8a5915d64d44031433b91b231220adcb3700c60d74598833b02b50deebe492990899056ebc7815b15d60a64594435d966e018c1ae837b01b609b444c92f306ce1b7c38b437b91321c5c38d870b0b062ccc2b190b51656162c03b435d966e0d741bd82b500650dee1ae8b1500c62cdc06d826d02710d7659b806306ba2cb425e806706f62ca406d85f104da060c57586c3079a34e4097858329021d3a1bdc35d165a23644d98a3486bb2cdc37e872500aa019c2f4835d08162bac41786bd16690d7659b88d918922ccc3858717112e20d402a80670bd24a64be48a3101d61c9437e8b2904fa2bac02a979d16561d3c28b83f5085201da1abc65502a209dc893407780ee2d4a149c7030ee2397c396832d04da1fe486f82f880ef01dc36288e3100101de00b829311c631241ab8aed057604c45a886590e3e0d741cf8a33004e2d1c35d88a710de1abc0c1807685775bf402a82ba86af0a4c098835706bb01545a680030be242cc5a343578d7a238c6248b510cb2267c1618b2685270a4c031433b84ee01c2149c293002e2d54471802718922d443858ef10d7a1aec576840b168d0a4e2f3801700aa5584001979d076e2bb45938b390c6201c208fd0ff01b502a638e829280e30d34056833b01522b5c2f885ed15ba01c456d40a9815a23142d2833b015a0d342f3872b00c6047c56f8add0bd22b6c52c852715a22b2c054835115c6195ca3b87f310fa06ba056cae5069a1cac031811f15be0cec384950f04da02a41ab8527097a2b742f880ad15ad0d5e19d834d15b617b41dc922115ad0cee1a68ad9000617ac19d434d918a0a2c2c1834d06ae2b942c7835b8c0612b21abd32d05150d3608f8adf069a2b5c03194ed15ca5e74054815a85170d5c382811f15be0d3456b86bf118a1c742a380af05262b742158ad928fe206c241845d06b62b8438f86c926224144145435b823e2b7c2159143141221ac24d883b20e60fd456d435795ca0d34031811f15be2b5c35f8d3901525e7456c891f07f10d36031811f15be2b8c35c834d0152397c568434d823e2b7c57186570e46209a08fc055023e0d6c46288010d9e5f2438f839f253203ac2888add023e2b8c38e80af069a0d5c56c435b823e2b8c1a68add0e3a02bc56c88c510ae14441abcad7219e2a2c8398ada869b53b408fc357023e164c52080ae823f0d5c57280630e36225c3ee811f00c62b9456884210a9209b4097804701b5047e3858ae10cbe0d3408f435795ca0d5c06d826d0b1e2314624806315c21c2c38a88970fba1f14568435795ca163c0018063056a102c1d383570b862b9485a8ae10e162d6c136842086af2b2c4628fc518922b849da86bd15c50d368a28ad0867712f456d43398bee12a20a2c5ed028901b6084806c866717acb8041418bf60502191c54300050c2e1dc8b4284e32bc42e1404d888a1d9a01fc03f009907ee1dc8270828b1aecaff40af828a02bc56a414583f6588c14b40af852e24742a38bf7015e2f7c0fd8297174e247400b86eb17e6181ca69859f028907ee0fd8bdf015f02bc1dd891d0e760afebc5836483f72eec05783bd179d02be14b80af256a2b52057c30b17ee0a5c5d380af03f62fcc303859f0a4a157477a812f17be58241a88bce83f702bc5d3830b17ee04dc15f8bf50bfa18a40fd42bf974e0a5caea883d2a8620249828bde83f707ec5d340af815e0afc39e41fb92be07ec5e742bf815e05dc14b82bf17e6181c2cf85250aba4ec42bd42bf974e2eec1a7830b06462fda057cba706160afc5f980af0c52289a15fc177052e181ca69859f0a4a1574780840f2d9a0afc00b4323826e58245ef8297076e1c14afb953317e90c2e3558297974e0c8c136829717e22ff435d8bff004e0c2c1834323852e2ffc06d80168617005c2f8805517ed0c1e37e8852852f0a5c2868bf6852f18d45d38bff060e181400b8f1308922fec3858717112e22543ee912d052e2f3a183cbff17ee009c5f980030b0e55cc00b840b15590afe3a4826d0d56527c97a94ed256a108c2c1800317e6))))) (q (q (q (ReplayFast.packedGroup 6 0x74c49e97432d1e181c238865f0f090136397800b00f20f6c01987170e1624c404a8099013a025c04d90b9230a0164269804d121d05e6005871b0b0602541ad407980f2040e0058095189249ec498407980f2040c0bc41d9813a025c35f947c82f3225c43d87f102e650f40734173933222444f54103912e1fc4081887b013a026c3dd8f7d0d8a039c49886590d6d040e3f887dd0132026c081817311222e1c4b64173928625c44d695271229040e42187f1013202744758183020622444ef943113c5040e04c809d131250c44c740e7809e22444f9407992ee01e402a8a110c6a026404e8a15074e50f44a488812f3a2124501943106bd01e65058079112e1fc41f04079801601e438d88dd0b0e4c0450140798016165438d400b801601e407387cd10de01541b040e78016039c4b3807902e6286c04b805515722ac449c40e7801627e41ee87f510f2039c52e840b06c1039e005807907ba4d3c393979d14fa1c042f988a70d7e0ec203cc00b13f205cc0058a1b1352039c4b38aaf0132026c44883cd20da1fc4097826d1006246c03c40e78016026404d89a913f241b4139893880f329742f883972069002e0b986ab0015008618c8e8e8017002c0738103117600846a4400b81ce22ec08181e12af2039c0f1800b0bb2088403c400baaf21c1405e800b012e026c39e87392e5e436410f86c507b2106c1f190d3062a0df485686fb0ca601e4a9981df03b242a485e8179110e232405488ff00c619cc14541e38e0a179c0018f870e69040e0738099013a026c08188bb2309040e073810303c31c140f081e30e69040e04e8097013622ec86a40e7813a025c04d83d71346039c08190d50d2e1cf4b9783372bdd040e10d83d701ce35244d183b92bc2040a10dc0e71346433439c40e793460f5c1dc822701a6039c110821b044a1a5c42e81f9083a16a4266422793460f5c52c84f5013a025c04d90d50d2e4c4c018822687c7025c04d839b21a50f5e4d180b907ae5e74001809901360fac1f18a4913c649f44c743e38132027439283e328610fae04c809b1486277c93e898887c71bfc42483e32a12260a1f1c84b0ff2212437f88912a1227621ebc099013a0f5c4f58a87133222443fb979d109250c453643d787ae02e4b7e8099013a026ca27822723090f864e7889112ed040e0e992c30e0a56442c0810301ce106a1ebc1e31ead05ce0b986ab158e26a41f08ab9287a0f5c44143e180aa05ca1d8c05515710e9e04b809b287a51ac42f4173874e05cc1d889f9013a02641d3817307622a5c4758a7d2862212c3fc83dd912226a21ebc7f9112227e21d8c8b707ae0f741d885e9013a02641f085d30baa1b9c30592f5013a026c2cf873913be1b1444887f510f21adc53b43e1a5ea212c3fc88910b3e277a1eec3dd076e0f84af0898287c34bd42c1809d0132422c21485a912f90f7604e80992862212c3fc8845106e575444888d687af22dc97a898f11de167c531813713c60f36a33889082e70e9c5578a8325ea160c2cf88b7016a05cc47a8137118d0e9e1fe83a687634bd42cf8988874f17f44d48ac713f222443fa8879287a189c55c43978d762b1a1b0cab9287a2b1a1afca07097a282a1a5c149197d0806211842f1ee2329a0b5d78f059205ac38d88971142219443d880906be000c1a5930100c6553480d83bb0e761b14100434b859217a41a58cfd19c6013c16185c722390d7e0b586c1136905ae0b588970592165403185872602000c2ee8ce882d70b242ca80630cd6164400b858724f61c5c386930117d633542c1816b08e21a14ae64201809e368c100434b80520b24bc7804f0e460bf438d8897285223ac00142fd8b06165403182f5872e1a6a164d78f04150aae1b68e5f166e04dc6ee428187a613020cdc0630fde02a20c3c2c9041506062d08889146d05c61dc8345222659ec42b402d87725f240164109a71e0c02064c93b13c2272a047c7ef06a21f8497d886909dd013625984f706be0d840c3402d8c220c02015c02b2f9200b4aa990730056005400d802d06f6042c07f81810336036c084810518924a6438386d70d8a19f437a84150f6a02dc04794ed05ea1bb40268b9f02e202b42ac80c88337018498a910705ea114a0c0c3b90d32558414082272ef1023e97097252d0900b600d8a31189200b415594d70c7100b600d837b021203fc38392ab005a1cf4a2483950ae605c40e9867b011e1a02016c01b005600b438392ab095e0dec0858181033605c464486d6833741ccaf7418180360dec08480ff0e0e06040b8867b0d021bd4047c661011d06060168c8900360dec08586d6811f23540f9402d80363124be480150e8a5b0c23b402b9466006e0c0840b0056033c00d802d1462005404794f506961d241558b228057444c7be9543079e0604801802d1462005415594f50cfa1bdca328b19040600aa0c0c0cf2f92146c00ac71d147a06041e7850903360f2c17e87c7002a0e9c2d5802b2f3a0ec435d89fe8797197cae6419b864602944d589fb1592297c0cd86bb15a5060651e93110e76142417e81810f8d0ec68718a5e85fb28f438e85e51ff60ec419180a505fa26ac569819a85fb0c8c7fd80db04da3bc438582fc87630c8c4f889fb13ea276c3858918874b19542a541a9805206a21d1c23909cd0e4612c928a82434a4c456812080b7) (ReplayFast.packedGroup 6 0x45ba00ec4bd1d9d0066005800f11d62d12005c00b16d62e140078b4500c60edc0188afb01520d4400e8b5f05fe17f43138b7f0eae10bc10880190876071c85b401d8c12018c00e8031170a2bec35e800f168a000c39187030e5a1f943138757055500c600580310816060c17f403196fe003c5a28063068a00c443687e5006a0b0485d826d00f100d65bf803110c64d3c0078b450016126c031803505fe17f416f9135015100d61a283b70c1202e47a084db021241ea018c00f168a0d14005849b003a000c5b58b8509922d7c30480b91e82159c26d400b80720b0401a8b6b170a018c056803116fe447413b887d109a2424820800b16a900c60078b45068a00745bc8b85120e060c2058b7116be2a2c5aa88cd00625dc436b4039801e2d1401a803904da07d201cc035003a000c0398b8508162d7c35d803880e72e145bf86b9003a000c01cc0631cbe056a01acafb00c601cc03180a9170a2bec35e801d0006397a00ec055003a23ec00e8035025e2dfc0078b45012a2d7c5c28063120e00e429383390c36025c0e380a904222bec3d48fc10fbd025eb748039803a2e145bf8657001e2d141258603076e02545af966705fe00e40fc80a71a0a5e743ab4039803a00d45bf800f168a092c04b8b85038e077401c8845109a24245d987568073025417f966716e2174c30582f0803b00d40978b7f001e2d141258603012a2d7c5c28b6b085e00740539357038e00e45b8833325f256d201cc095006a44cc8e29414803b00d404a91331c662dfc5af8b6b085e04bc0078b450496025c31a806301320074afd9753029e43047fe90c5007209dc11a409996be17cc5c286bb16e20bfc2638332806b2e145bf800f168a092c30183b7012a2d7ca1081f7014e071c04c979d16d617cc01a8b7105fe026a01ac00f168a092c04a8097282a471401a88a281371aec21788472b6902660078b45076e180c12581f7038e2e145bf809516be018c57d821102b502560008097001e2d145c280631206063c57d809b16fe025404c409b801e0ad45a2409980c6003c5a28097031e2bec5c2875706da02a455b87e10fb60d443e8934f1ea224141d64097801e2d1404b809b025e026405c9420813309b4031809910da1f9403c409b82b609b40318ef90fc221a4286809980aa2dfc5c2826d1212108c5af863711f22daa04bc055050d012e000804a812b012c05440798f8a02a2007c063170a025c5bf807916e21c9404c8b790bd202540078657104d026604c850d16bd02665c2809716fe1ae404a807916e21c9403187030bda128c418882b2f3a2dac21784c2812f025404b840b16bd025e03c8b7100aa2de42f48095170a1c940318703120e1aec45383b90f962dac28f8c490056015c7498b24812b2e1457d8063012e02a203cc15b00f22dfc0318095013204bc3f787db269e018c5c295152f3a071cbd28afa813312f45bc80630bf20384211844916be28acbce85f109362beca8586c3105621c204ac07916fe018c04a840b15f62e1404bc63115c902562fe807916fe2d7c5c2809503062bea04ac72700c612f400187030d761cb43fc83f680f319ac03c8063097a003a03cc0630bf601e429380a90e4e025cb1c8094812f018c03c80a90a4e17ec395815d0c52129c5c2852b012b5e7457d4079970a12f4001866b00c61c0c39186b90e5a1f943fc80a90556066c1368757025e06aa039c27315c9013638093e080332bec35f8ab705ca18da007cb5f16fe2e1400c800f16d500665bf86ff170a1ae45bc8b5f0be21c8c39687e50cae5e743ab836d137604bc211842b0abe2d52007c17f1a45002e217850916bd0006000804d00f2295c0818897103e002c0ec8a7680170004026807914ae1afc04c809b10ca1fc400584230cde1ba41d989f28017210c0398865001e0004026807914ae002ca4a89230b6628ec8a18019126101ce026807914ae026404e851d0a4e2a442f685d4801f0004026807914ae002c0b58aa712c201cc00740798002002ca1e887d1132213438d95050b06108c04a945900f10256000943d10fa22640bc404d8002002c026943d10fa2264426871b2a0a160c211958102f201e604e809b000640ca026c00b000201e40b58961154e025438d804d112d02560058587001d01e6026889702f101363f880e6801f5e7453b40018002002c03c83db0066003602a802a8003000444b87f102e50006005807907b600cc38b871b0e1624c40bc80010b061c4c83a8eef0a1604b48b540018002025404c809d012e026c85c84eb23090006005807907b600cc9b88001001a03941ea854e801b074c9b882d3070e00c4af7839480034dc4026800b00f20f6c01987170e1624c41b7800f059e199c00092db219a1a92000c2d5001a00040628099013a1a5c8bf918105d60a9c8c587b705663bea007c00b00f20f6c01987170e1624c41b780bd018e030c0628099013a03a41ea83190da61d040f0917f231646040af82b32272003c2bb9198809b002c03c83db00661c5c3858931009a077c12d93712bea203cbb892ef05da0394074854f0d2e078696d90f10d49077e00587170e1624c404c809d012e026c4a380951e8e42e48c293d5262a12da04ac00b0e36160c04e809b03a624f4ba192db246901360bc800b00f20f6c01987170e1624c438d85830e261cbc88c880f009a)) (q (ReplayFast.packedGroup 6 0x472c432979d02921d52026cd1b0d7e2644a5d8ef1189242aa024c0490a12005a024c509081637ec6dd8c8d1a1a1c4c72c8631052d010e06a80d70db900e62c3979d181900d665c8c9b006a08040c640358cae17c452d86ef07e500c603380a90dd63752010c29b03d209dc7754013845a04dc00987990321004e09b83688023085c3e94007830a03bc021820708be00f43b287690ede4c843d788db2ef608cc2f880210026001c27088a9027e026c38182dd0021001e0008007004201cc10380ef007a1da43d782330eca1dbc46d85f11fee5dec990845f00864c741ed876305aa3c44181832f00f2025c0248069013a49d2008c021007a1d943b7977b040e03bc3b487af0466236c2f8845f00864c74453801308f2001c039863509723fdc990876326624ce43fd806509ba032c27284e10c1a40b44549277027a04fc81a8011022a025403c83c9007200d415286831cce00c432989d5231e0264929403980ca117c1038043263a00f43b1876526421dbc46d977b01de1da43d782330be2008400984e1115204fc04a84dd08f2001c03986350972275491f403588f2275403a401380020084039820701de00f43b487af04661d943b788db0be23fdcbbd87b126421d8c998845f00864c749aa8035027604fc0098011021e04540898701009a2d24951817b0ebe21cc43c84bf04fe00e403c82d9065e1acc73484e501420ddc1b9870f0549028699882a3014100e6103931d26621fec9af806528324a7416384e500720ef416192e70143028434986db0d1d028632e95730e224a9a01cc30f05960f2425086af054a1b6c1bc4035840e03bc01e87690f5e08cc01a8007004201cc3b2876f11b617c47fb977b264220343b187fb08be010c98e83db00ca1c0c13e883125e620ac04a8079012e0124050803905ba0c3c72f9247079100e6381853f253a09bc01c40a18be20b54a85835906060c4c04ece8f00eb463c929915d00ea481201cc039002604cc21a4039800200e409e409580021c0c418882b04fa4bcc077804305c20cbc04d836706b204cc1a984c3007310943a140078002008410380ef007a1da43d782330eca1dbc46d85f109723fdcbbd93210ec6117c021931d00ca182c1148095065a0b8416c8007065e39a41ac84e50c1a49dc04d804d169222a43f2882b006a130c212803902761a341a9836680730b54099809d015e00e48f6943f033900e619580392466461c05280a080730cac051919b00724672051c0a30143087c4c9409d815e123403181a50f59026e09e813f02261c0c473827c812b025436a923c812b010c103931d007a1d94990876f11b65dec07787690f5e08cc2f8802100f21b5404a4049809200f204ac097040e03bc01e87690f5e1d943b788db09723fdc3b1933900864c749aa8229012a026c27284e1205a028489b809d1fe50286050924b2372493a050c0a101320e242b792488143455c8dc9154813700041dd933900ca3c4403482c7078647dc0ce9183094a01d48a740978002081c077803d0ed21ebc11987632766010c98e92c526d20efc3068e68812b000422f82d50f6a00f43b2876f11b612e43b487af1fee081c077876300ca025418980690ed60d6427280970136026404ec56f2311026e9258039249d0266093821d06e215bc7d84097a2ae00e48aa4095840e00f43b487af1fee1d8c99c845f05aa010c98e809709ca40b404a809b01320dbc28a856f2291025e103803d0ed21ebc7fb87632672117c16a8043263a08a40978f110786154404b84612401025e16a87b508ce025a04cc09b013215bc89b409ba40245641308385056102663da8461012f0a547c1821d024e0dc204ad24b23fe45548c48075870a0694b68402180e6081c077803d0ed21ebc7fb87630ff64d7c021931d07b64d5422f82d500ca01d4a0c8021012e1b547da809908c2025204cc00100d21dac2728f370ade3eca04bc6d50e461c9c7ca830f058e0f2416584e506de094412b8fb305620252010c7230e4e4d7c16a8fb900423e9416e830f1efe0b2c23682571f2101d6392927700e600f43b487af1fee1d8c99c845f05aa01d417082d9205a025c04d8099287e096c3c38fd281333e6c7d08f4901323cd204dcf791ede3d0c04c8f2e812f3f347b5943f1f3101d6039820701de00f43b487af04661d943b788db0be25dec021931d012e01d436a8fcc812f081c077803d0ed21ebc22f8043263a0f7c40287eb10061f3c392927700e61d943b78ff72ef61d8c427933126720f6c04b901f0dca1b64392837725ce0b8c99180cb0c25025e37286d906ea129404a80971f6a3cdc7d68f4d01330e0c0d282232d6d025e16a9242812b3e1436a8f9080e7000410380ef007a1da43d782330eca1dbc46d85f12ef64c843b1884f00864c749aa806509d20284788831700f21c943094035840e03bc01e87690f5e08cc22f8043263a01cc01a407987be20243b8804d027d01d67d4820880e70b5401e87650ede5dec46d85f1065e01cc7d48fa7256e0c4c187920b08c2486a039c30307b60b5474740358002081c077803d0ed21ebc3b2876f11b612e47fb87632672010c22f8065045204bc734835909d21394816803524c249a49388039882e067a01ac075006a06ec8b0848d00ed00d616a80a70ade15a47df92670daa3aec19282cc806313842729171291a) (q (ReplayFast.packedGroup 6 0xaec1cf407d8c6623f4bc5405d869e196431f80730a3e379a02cc00d00aa007c001807d00ba00cc76f871f20b6015c02c8c33173e2ed432c807317b90166047800d00ba00cc76f871f010201f402b80c924165f2402a80590846020c12e801f00061c1c11790d105364cbc1ae826d220e19e46c78ce1011640fcb6b80fd025e5a12047c00d00ba00cc76f871f010201f402b80c900aa482cbe480590846020c00f80030b06023c11790d105360d7433c844b1b1e33846308dab038a1af4391812f0175023e0198c17179630cc5cf8bb50e1e1c8c32c86bd069e056429c91a880bb016412e800d003e1c1c45a802310ae0354069851713da03fc9709725011d016634094f50cf6441c41c80590e0e1bd402e800d08f6022c06a808f0392222c2e781f2811f0734123968481175f24075878b2f59020e95e87070d0219ec37a976081034ac4510807d9fba312200fc07d2f92192c83986cb00aa00ac019807d29da5544a64955d003e272c4b489ab019a24ea00fc083003e10fc157401f8a4a01540158c490102020ca7697c908ee007c04593011e01022e2ac8b76803f1494b26805500561b2c1d0803300fa02042d09413003e15b4045873d02de4eea00fc241003d022e2b68c9502e9020e292870704be441c02e87fd09b1020629287071a9a0174668407d9e264884224805500565f248b485630fda0604b6981ef0b91017602e953e80f30f4451740778b22046201fc03f00aa1c6c38b870b0db21b6cb8f84bd2cb6144c0c9857f002e143453585971226022c4eb807c807f1c6c2c187170e1600fc1e784fd14623df4015929900ee165417e82f50e2e1c2c36f871b0e2613445c08b7b2f3a337c57b40779546272201fc71b0b061c5c385802b007e000c03c820b0232162c00b80771d963b444c68c2280f3000c015871b0b061c5c38587130b0e164400b80771d562fac609898d1d6101de36493112a1a11c4b158571071615f201fc02b0e36160c38b86d90e261494bce803f0b22165400b87ed26023dc4b26815b00c606d4211812f0e42023a01fd79d00561c5c01f870b0dbe082c03b8cbd1d964c441dd823b184101de0b5834a807f00ac38d87170e1600fcbce80771c4e0b2463f40778b2a4c045a08149167d00fe94c802b14621c6c38991fd034605ac05f83b9239a264a000c001007d01d60008ffe80d300043c1403580021df2018ce97194a0b0c6e9401fa20606ec00c401b8062006c00f96df037900c600d801f0cd600c467e8c41050e255c03a8bac806301a400d801f12ae00d443687e50f8a36bc00f895700d200d443687e50f8a53b435592b5006101d619891e280d31c7c97a87052a1a4c4436485712f2d01263d0950c806b1e047628cb90f3a307200dc71f02aa006c00fca59003d00b61e99740804f07ec05881c0803f003c23c8027285a4fd400f80cf021603fc1dc81c10059009e30f866b001e5e7495a873d0e3e009c1cf847907365f241dc86ab1156146c4ea80ff06021e241c68080804f003c23c80270e7a01b4ba04027a5ea0e64382800f08f20f4c1e883e707da26bc4f68027050240c413a80ff0211009e1e983d1073226bc4f6801b801e0e74a76801b085a255c335828708f211448f7402190ae05c407f880f0059006e97a800f16c22994606885700fe035400d839929fa0f3c7be856d0725006e6068d270e0a36140108e9d2a1a1b242b5856510461a8a00ac58d0a99003e00a800f002e1c7454c8ec31892015c76486b91a76307c13b91cf10da1f943e28de6801f015400d800f145a009c72d8d0d1bf6394c97a88010e061b3472c90dd006a16e45a5822d00925cfc2f888c11c75012635d86bd1c76323491081f108920bda01ace531a1a391c37592b500ed003e02a8049006a0f2c38e89a51a76015c65d8ec91c4a1964034800f0286000c6f380738d7a0d44567406980aa3af469d86eb071e3a82024c0550a122a644c88a93150a292c2e094410e461aec4788ee314c900d61e580352f42503402b8c1f074227846cc4039adfa09a4bb8833f0dad00d6b7e8a2102d9006e01a804900aa270c00d8022806b28b46868c491002395c05786c50576396464682851b75005600a8069007200d415a80da806b343401c803504da009c31382b50bce00ac18381390c4901a600a8039006a145c024802b009b008c42b40498a0a145c0d991132e765bf41474039809200e44928a8913222a4c279898c809301bc12180291836364c8538d35069e225c44a87dd0fce552465a85352e823afc1338de0807300e41e782bf0f7500e63898c8a806b015414f40158092005468680171b7638ec06d805504da394c2f88e5f0d76396200ac035002a264468d8d352aea312402a8d3729761c2c4934015806a00546f08dc900aa0f2cae28de30e16020c48c8de4802b144c01a8727002a09b406d8e7f1d6e53e475b8a891d821aec77895730e16160c2c38ebf1d36261cae640158f8a1f9445080150dde1c5a00ac7c50fca228401a835100661c5c84d870b0b2a161c00a8b6f1d36243475f4035806a33ac4f28dc92f1e31ac6248de32f3a46f42178dd4806b01a4393804d2f1e1e4cbc980352f3a000c778957300721bba034c727009a5e3c3488717112e1f743e2826d00661e4c01a8a31129a3fd4b8f86dc809b346c35f866b009a1a4438b8ef1112e) (ReplayFast.packedGroup 6 0x5c006804d00dd026ebce8002812b064c015406f80de396c00b80551cc617a404a8c9701320ee420580392ac6026a04acd170e060b540378e5b147e02546ba801700aa398c2f48c49003e015c737805d1ca10256006801680df345c00b806f192e1c0c51f80551892007c02b8e6f0006371432c807280df17f41dc9561002d00860158eaf0042025403795e8804302e423c8095182200ac7578a6f073a2d9403f88571d5a03540698dd9004232ac0a6828711760b0c218904a817300ac757871d002d0256015871f1d5d01be0158eaf2c4600ac757806f2a860202037cdd916ca04641168c111a5601bc65580952d6901be3938b65023208b40378119000600ac75789211d5a5154b9f406f80562964757406d801a0132015c04d00de01b401540b38c22028a03bc58b00ed02be488882880df01bc1dc91cd004d028e1dc967b0429009e51883b9004d01be37e806d000600fc44b80a300de1f7400680ad1052328c56280af01661ae4639893f0f8902ce4ae8c6f198e02cc364820481670d4466290ef0a3e036465a40af807e225c3ee806d02d61af46f896b5185502b6533816b1221028e6798829001a185a037c03f112e01b4001806f001a028c1a080ac814720d400180af0e4e1d3c05140af80061bf44148ac52b9e02bc0b586b915f102be57a86bd16f902b630b89b481471b8c1f893e511bd01be518806d00460ee4ab3802786f65f2494c8347004d01b6026803f112e01b4518894d2e3e015430183b903f60b148e68041049203ac52380b1272101b625e86fd062214345228ffb0f8e20a2026c023006500a6014871d00d900a639e83ef0e3d008e0148099004500a602c802384d600a401185ca808706dc25a4023804600a401d806f009900ee1db82470eba02cc34a82ee8053010c0378029004602b401d80af01765f241e880a301d602e478f40bb8e7a182cbce800301764b9438d403b807602b40a380a3017100ee12196050076139a05cc3d12f92203cb3c8796815b008c056824310ba1a543eb40ad80de00a402186092f3a000c05c8023015e1c6c44b889f10b602f4321863b0452182c056873c817b000c75b80df023102ee1058eb71d0e2dcc76685db023102bebce81a8815b0edc0b4935681470edc8e64043814602b419e898b0046191402197c91065028e2e580ad014622ca056c98b07a609341d140a384960edc051898b09fd01be0b288eb29fa01bc3dd83cf09fa0dbc1db83db0b9618244aa80ad01f6216439a822504423e8c7e88f3f1ea60c3c08b83a9078d02b611c8364814f08c4050405ba78e016a051c31f03fd00ee83287a8804718a401181c7128202b2011c03b004653f439e87390bfa029c4a080a2814f13dca0f40a38bfa0eec0148ba50f2e091c0588253025e09946ac870d069e1c5c44b87dd02a60daa01dc02329fa00a45d2899b007617ec96c86f102821cf439c87970686059a01dd4fd00522e9466d870d122212f41058d1f0be2113c3d994a71a56160c3904023897a2e94a7e8029122200ec651852d2d06008c05681c72a1a324c39c86c5071213dc05384b10f661dd44ce8d8900063bca01dd4fd174a14b40a085fd076e008c01d861716221a9c419812f048e02cc0fe403ba9fa00a45d2852d2d0612ac0a0967d0046244425e88eb000620cc12380b3136200ec778853b01465a1a056c5fd0bbe1ce42f0853309ee1cf4258875d0f2d029e7658cbd1d9a019c84a8c8e814b0cd44ba40a39e7a324a01bc05901321c7c01b839b1f7500de051803901321c7c1cf83b900aa559c01b40a3a56a53b4205867b01320b9c383871d25ea104c97093d30e3e0e7c01c8581024a0dc2048c05529da000c08c8067012219f433d826d0846082c12287c50e3e0e6c3f192f51076160caa083f513462db2048c3b90e3e0154122839b0132559c02a8245007200de01b865f0cc21c74a079088806f1984b7e8283006e0244340407d813200cc01c96fd0742028c02b82ad01921cf4550808b014a01f437a85310a5e0a0c33e40a581325bf401c80a30e7a0e8401982ad00ae032455097c902fa0294383841908ee2334298848d19210296b7e86f90dee1dd41b1867b02521224a0795908147543401cd6fd013201540be8039005618cc0198edf05520f6438f931100ae032418540a181ee082a04ecce105362ed204dc96f1c8a380c68b8e6f1b8a1aec1494099a2260d1403c979d10ae145c2058f552cf24bbc40782fa812f5e7400f4095a9424dea047c72527f102065f180971c2a0254047940d0101023e04a8d5f17c6025c70a808f1c2e0e844fe89e0812b02545f180970056385204bc0971c321e0442686b90e461bfc115809597c6015470a8095012f09dc67d40958d56386c04a8d5f007e225c43280550132385204ac6ab1c36015470a808f1c2e052c67d408f811e386c04a80551c2a33ec70c8033007e225c43280970f0102663c08e18811f025497a85bf167633ec2dd8df91c32015470a8be30a1e01fc13b878110da1f0c15e8291011d025670c8cfb000636b404a8c7b0132397c35d86b91c0a102c70a409999f609b43a48fbc812f09dc5f140958d7a397c136827b0e923852047ce1919f64bd43828a05011e38543c0886d0fca1f146d6408f8cbe54b417384730dc20652040c055256a00ac04040838e064b1a040c71f00b2)))) (q (q (ReplayFast.packedGroup 6 0x26650978f1a41001e00081cc800b002495a8007000a58a40044007800e004400b800b00124bd42cf80030026001401b800f1d36011469a8429069e0052009c009116e004c00492f50b3e2d82009c0070be600cc00d8013069900ce0048005116e2c7200dc009006e004c0038011002e018c1938b6e802722dc004400b8d560022003c00b000e055400440079ce2002401b8e7f0022346c97a8583002e22dc5ac80071805002ea768008800b0024aa180050012011c0028cfd17ca388c6a08dae800b002c0048005001f006c004400b801600242d692f50011002e004801b001600241ed96288017002401b800b00122a242a3400b801600cc01a800f0012306c65a979d2c46000c74d8b6f0b0a004a01ac037001100ce0048cb301223ada008c71d0011002e004803718363b0431880108013002401c802b012e00cc6c9803f112e21ec3f8979d196a34d40058de11d820b0c35e865927ba2aa43584033801200acbce80970066064c01a4033801200acbce80972f1e00ca005c00900565e740058149196e5e3c69b400b80720024015979d012e002c69a8e1f1b2632d475f803f2622225c45083bb0fba1fc440483df23be378201cc00900160d52019ccb90012002c019803f112e219465a95050846195c3ee802b001e53ac64d8c6b2a361fba005c023001334ec0048ec303863b240048ec30072002c7428d232f3a3a8201cc00f1a7600247618cbb04f6379c0058e850d7e10ac6ca400980163a1400486bb1d9100266f38d3b0012002c02a809900725324712956305b50026005805529921f246f3800900ae1d241368e5f1a7500260298e2511d63a843808cbb00160154a64800d1a7600246cc4053801a016a005c00b1a76379c1a880972f3a3b0c65d827b0f8a1f843ed8879269e06bc764400b800234ec00784791d42014c00582e900be4acc65d8055266e3b0a029c05300bf000c0008d3b0c121cd414c955d1bce0edc65d83511c4a016c0068ec300bb1b044a2405b9a76379c1a88cbb1b320ef411d8c1e80a72a6408e4047806e387a022c0371b25010638e8016807b047c8b68046806b31040b58d34802300dc6f0400980ba3b22003c2770261001601b8d34800300d400087311f920014383828700a6508c12d8b1b000e1bc4020810926ba45440008fc90e620014383828700a6508c12d8b1b035a0104084935d01f24e1c9648163000e1bcc2e68395002100160038001092e00240028fe68013000439787310e12002409080410e620114180803d0e0e1c1405e404580124a4c00040099f9200043978731035a0022003c001117200047e48007035a01143d54007800e01167e48101000100f6384802a802300040448fc9034206e402087310e0a06fc09a830c800f000439787310e120232000c001000e0104abb40018002010428b80110e0e31dc9c38b22806b010436b401180821b5c19482f300821cc406182f91ef61c1c3828709017d000600080351dfa143400840018002017c77e40358002160c3788007002e3bf423f803500be15f201ac0050e121c1410185771e4a065c7df40019dfa001c000856b1fcd00060008011802e1c1c384845103a9000600b81d50972001c02087070e0a1c240008fdf1f62191426b85c31e1605dc008846f05aa0b841468f72802301047d882b900c23dca000c50d0e0a1c24383872f0c5a3f9c2e18177000e15b402085110996135c06286d71f6e3cfc7f285cd09be3f44184820f000201847bd40078de200d42bc803500223bf4003850d002e1c1c38484510079001e77e8011002e00d4003803d80de3f9a003c03d006a3fb40088efd00821cbc38387310e12114426b840f097218b429d93c700b6019404380771e1a3c9c0228007060639947b1403580223f2439787070e621c1438480bb006a114426b850d2ab207f2032c2b91ef500d60088efd1fb600d43848707002e143423e8041007a1b5c7f085d7056e0ae47c780c11ef500f60208fb6806b00447e480bb0e5e1cc438287090de209c42e181b11eca00d49d193d6806b3f2400887050e12170c0d8872f0e6200247f6820700221c1438485c302ee3f2437882710ade3bf401a803d0ec64ce44cb8f3e806b3f2400886f10e0a1c24138856f1e7e12e4816878f0f221dbc46d8f0f0082133c7db8fed040e3bf40798065056e0ae47bd8707271a0e447c08f8b09c20c12008cfc91dfa031c7f680410dae1244246851708f20a7403a80691f5e3ec47d5840709ca084c231881110261e7c01a80f3018a3d6c00881e503ae3e4c78e8f4b07524eaa01ac21300ca010416380351f260e14190406980ca03d47f084e51fb63f449f48213061201a2063c6f10af6010436b85171f921cf403ac3830332148201ac041042601d401a83091f05030e02087070e62096406140bb8e0a1c2432792ce80ef005c38480772f8d017e3978731002e01bc05d805f000a0022062c04101ea03b478240c393020a1a05dc7070e12121c9a3406180c2010438387310e120a1c3a9942308b2135c084406f89023f6a034c81900d101060378041017502fe015890a80831bcc3828041063a0c6cb6d404180823a3a05ec90b1e2d01be02087070e0a0d24143802300de215a05dc6d5100200cc02087070e0a4e1c037d75f1ef5005e00b806e81731cac8e782772a75005e01b801680df) (q (ReplayFast.packedGroup 6 0x3c03a801100ee001c32b86b92296014c01883511581003e35584bd000a001c25186ab000e015400085131166003c362849c801f001c00b866b097a22cc0c980050d8a0044286809703b601d413d8076801308fc00483b5068a0264007829903d6090c168821923ae03fc78f81090f12509c2344013aa0a21ac416883b028a021cb09806e801f0ed4bce80090406170c049800f0032005c04c8015053219a400280a1212601fc02e8013007e2a2c0034009ae76444c1a285050a2e1e5cba083b5001e0e8c0f687d32ef100060048000813b002404e4031801200c200cc009003101ae004806a8157002443b40578012015a052c0091215028e004958e81430024055409f801245d204bc0090efd025600496548123002452f408f801226aa046c009139502260048a1c810f002473d407b8012360a03bc009194901d60048d2480df0024746406d8012341a034c00919e901960048ce080c300246b4405d8012309a02dc00912d1014e0048dd280a3002463a404d80123572025c00913f501260048c60808700245ee403f8012302a01ec009173d00be0048bb4805b00245f7402b80122f2a009c009182d001e004804f159225bc6fb8351000e004c006800100ba009c6664013801200ac71b804f1bee0d44106801300fa00b2009c009000e00ac71b804f1bee0d444b7800100ba333414c91e705b5001e004802b1c6e013c6fb8351000e004c106802d999a08ec61940138012004c0158e371daa37dc02780070be236ac1d78e9680570024015802d007a5e7475a402d801200ac1218ac9068a5d0401680790982028c4078f1e8057002456483b700563ad401e897f1b56008caa8804f005e1b2402b8c3306ae0164000403d8012004c76a8023009e37dc1a880191fd20294002402f801200ac75a802300263b540278df706a21eec01780191fd225d4002402f801200ac39d83bb0f7636ac75a80232aa2333474b8df7009e30ccb5a82730fc21f6c43487e7149a015c26a8001138a10bc00b867508e2194c34e402b8012008caa88ccd00263b5474b85f1009e37dc04b818b0001008e1db805e8027015400480130a1a3a5a009c0091bee013c0088ccd000209ec3e287e110d2146400980490a26015c8a180168027002456487b8800f00246fb80231daa004c2f480068047002456483108027002476a804f002600245648023004e0096004800d22e9008e004804f05b6397c666800d04f60002009c0090bce000c2f49301000a0064324822d21e90026015804d007e225c3ee800900da5e7404a80a6801300acbce804d007e225c3ee8023001200940098617005e1af4b5a8df0805f0094011802f009a1444004895d06f5004e015802f009a28c401f88971132002437e808f015e001454e801280771b14102402f8c6a013401f88970fba002437e8ca3015e17c44a78c9f2d6a347a012c01f0055008e015802f001201b45eb80250046301c2f8803b125e225c029403baf3a08da011c06d0012008c5f4802f17ae009437e87ed002e01342c8803f078a225c44c8b990fe230ac35e97a5011e071ca8a8004805f00ac04b8009176100960268025005e00244968310805f0154012c04d007e225c3ee800901e230840128067014209b401e802a804b0024610804d007e225c3ee80db04da0282004c02b2f3a16c401f8899004a219433586fd0056181c0048289201e00140178ca31052038c4c28ee512a100be04f802f0a1a457c0b584232a0a258a004c5b114660022009c52707c900262d8803f113200943ee866b0e261bf4651803b0e4e00244e985b7000a12f40098186801300ec3358ca30056052401288650012055c8d68c3d084623e40b5403b8b6200fc44c8025009619ac65186fd007616dc021404b98ce3b94673403b8cd605ac056806713a6319a012c897007e16c2009c4bd00f6019c1a88727025e1c0c2e28025004600ac026803f0a6e038444b842310ca1f743f887c5007632f47668e270d7a5e94b6a83c11052071c08881cb00261e9c25c85f4807709eca828cc0804b019c03d8aab1daa330c0258000802701440704007804a0012000cdf30002064c009400180c2000400c8d4706a2001c0028ecf1fd2016a000d3011d5e001c002851f0e4a0004748914b15763b648f38aef25522d24305887918921ce43628718800337cc0008d471c623b6414c803a80c33b640008d471c6200ee0328cc8805b08f4016401d868a028c1e983a280030f6c55d97c910ae0354069800700760004059880f03f5001e034852d000e38c46a3914b0bfa12f43148649003a37cc0e3956300c22a6c1328003045a04bca374069802a45d2032c631185901861a887272f3e397c030872d266a4d3c3f28229075a1cfc16b83b91991016ebce8eae80273abc31a801d000a17aca3d80111a8e33243458ed8800338c41db801310aa3b3c8a583b71db23a4455d88bb11d6001c757805b000a2bbc5bf8a8b0a3e25fc1218017000216ac91981a7234d018638188a680b7016c7188eaf0dd6351a02dc3b700b6017e304800e80b73abc2f7917b1a8e04dc4578df2802b0ee400a4053807e0132021c4bd000900060008042808f00040db40458002048a01cc0011e0500d600080b680670004257401b8002536200ac0012a65004e000967e80230004162400f80021cd2005c6ff0755) (ReplayFast.packedGroup 5 0x2fb436080828017000c3928033006231cc6da800b166900c61a887c50fc221a40188caf1fd22be2018c6c10f3a00c45c0403380ce3b441508cc0805f000c01782770066019c08c8351003e058457940338d721c940188a7f015100c6392808301020dfcaea402f8d72000c3928071005e0d4400f8b931fd22e5a017c06701062f32008c00925ea160c00795430e3e0e6c4908003002a001439280b50c2e013c031802f00220102017cbb1188a4ae468040118e4a00bc28f8010805f020461f800b175500b6014800f004a000c0038001014a46ca015c07700a6007c03a402980120d1c1dc91cd06f50096bce88eb001253b40128001002a0014392800f014a01ac2f4808480470034004401d800e000402d804b003e023a00ac009001a00540048a31003222ec23a92990bca512429686c50daa27b404580ff020a0a1c01a801d0e3e41cc1be8032803b062401e400980123eec00492f50b3e008c00492f50072007497b8030803b00e4004802900f226bc1db84e707a65f24075802b003a02c454a402b935e00e4004802909ce0f4c01680792f9203aca27802f076e00dc22880192f420a1c08d85d7005a0014004803700321b5c015873701fe00fc989812a807f011429891bf0b0100e64d788e8805f1c74004402d805a00bc8394031876e00a4201402f808e4712016c009006e17ec28480310a2230bc0e78262805700e427d401f84f61f143f087db10f24d3c1a881ae80270284009400980325e8400f82990011007e004801900ae007c04e802d2415007e00c8057000e1964015801f000202ac04f912700dd00ae381801900ae196400780030056010c039803c8057002400c8057005601244f0802d80460e82015c01900ae002435e802b011a0134318828500c21b14131402b8032015c1ab80590001002600c8057005601d401f805300f600b44f083a1001201dca9387db0fce29341dd810d000d00b600c97a0805700ac03e80588057006402b800122961afc02e80a500120154015827700ca01a40368727156900ae004802f008600ac01683bd05b5017600086bf0032015ca4d80010d7e006402b8655001e017410580690be210da02ec00100ba054402f405d80021afc00c80570caa19c4434800f00ba010c2f8887080df01bc3e2804280df187402fc7c50099006636480190dad0156007809a8033015438e832d00324c441dd800f18920c8c0478091000e1c0c39186bb020e4adc044405580aa4c442de950c80ab006400780cf01ba146a00cc299003100c6807862c80334c4400c831d00be0fa474740198d921b5a008c5eb1e75003e28681930d5612f404a80550002))) (q (ReplayFast.packedGroup 4 0xe042b2873c800f001c008c0090002550c38f839b25ea07447768026800f195c35c86ff0012000438f839b2a8600dc0068015000a1c9400c800f050e09540088013003e0b0c05a80630bd2079c003899f007633e2009c725002617a41058b97197e0d4405c40138dfe1cb441787e5109a029c00981e718722e348e78c828027018c03891cf15ed00460048001006e0a1c35c92f50b061c7c1cd9543002a0014392800f00ce02a42f4801118c6020c61b40118012000400c871f0736003412a8013002a001400780670bd21c940038010802728cc004401197a20e946e74007802a001439286ff0d72229c4378861105a195c00684b90946093ca278e610989000600a80050e4a00640078057004600040088013000e019c02885e901a1001e003802300020044009801f0d72006402b91630079004e00a8005001e082c2f4801101460024011801d000e000435c914b0032015c32c899f20661b1425182050055004600680091ec24a6400480230002001c00a80051462003c4f68993002e5e74009400d8012003400a8005001200640078025005200b4aa192f50e3e0e6c2c18011000600840058031026e00bc8708066806302a40388af50c622cfa017cfe90dd60d446d9400b9be22df47fc8ecc8007000c392802f127e002c5ce8071184a) (q (ReplayFast.packedGroup 2 0x1400080372a861c7c1cd800700224bd42c1859f009e000c0058eac800f000401b800700220a1a003c0070012000438f839b2a8600dc00a80050032003c006833b1762294456f8c2117d22f5c37585e9004201ccbce8b98801b005c00480010e3e4bd40068a310032046c009801a802f000413c871e8027) (ReplayFast.packedGroup 0 0x640078009002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35033 : (runProg 6 (evenMask 217) (s35033,get4 s35033 0) p35033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h78 h84 h90 h93 h104 h107 h116 h117 h118 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35033 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z6725,(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z4430,Z7584,(R u7 Z707 7)⟩,⟨(R Z1657 u128 128),(R Z5138 u84 84),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 Z2388 126),(R Z5594 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z162,Z3808,(R Z6841 u28 28),Z162⟩,⟨Z897,Z4622,(R (R Z7813 u52 52) u116 116),Z897⟩,⟨Z1833,Z5241,Z1833,Z1833⟩,⟨(R (R Z2612 u116 116) u118 118),Z5727,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4036 u117 117),(R Z7058 u28 28),(R u71 Z365 71)⟩,⟨(R Z1128 u118 118),(R Z4786 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5346 u90 90),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6042,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z553,(R Z4270 u90 90),Z7326,Z553⟩,⟨Z1372,(R Z4894 u117 117),Z1372,Z1372⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5460 u117 117),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3388,Z6402,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3666,Z6756,(R u65 Z23 65)⟩,⟨(R u71 Z746 71),Z4470,(R (R Z7641 u52 52) u116 116),(R u71 Z746 71)⟩,⟨Z1706,(R Z5172 u84 84),Z1706,Z1706⟩,⟨(R u107 Z2434 107),Z5627,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R (R Z6879 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z935,Z4655,Z935,Z935⟩,⟨Z1876,Z5263,Z1876,Z1876⟩,⟨(R (R Z2663 u116 116) u123 123),Z5766,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4150 u84 84),(R Z7131 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z4807,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),(R Z5368 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3120 u123 123) u128 128),Z6134,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨Z580,(R Z4296 u90 90),(R (R Z7409 u52 52) u116 116),Z580⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5073 u84 84) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2272 107),Z5492,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3445,Z6479,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,Z6786,(R u1 Z39 1)⟩,⟨(R u78 Z795 78),Z4514,(R (R Z7703 u52 52) u116 116),(R u78 Z795 78)⟩,⟨Z1749,(R Z5200 u90 90),Z1749,Z1749⟩,⟨(R (R Z2479 u40 40) u64 64),Z5658,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3955,Z6938,(R u7 Z306 7)⟩,⟨Z1023,Z4702,Z1023,Z1023⟩,⟨Z1934,(R Z5294 u117 117),Z1934,Z1934⟩,⟨(R u62 Z2790 62),(R Z5824 u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u78 Z467 78),Z4196,Z7202,(R u78 Z467 78)⟩,⟨(R u120 Z1217 120),Z4833,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2149,(R (R Z5399 u90 90) u117 117),Z2149,Z2149⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6234,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z596,Z4340,(R Z7491 u28 28),Z596⟩,⟨Z1556,(R Z5094 u84 84),Z1556,Z1556⟩,⟨Z2288,(R Z5527 u93 93),Z2288,Z2288⟩,⟨Z3512,(R Z6546 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,Z6810,(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z4558,(R Z7750 u28 28),(R u65 Z849 65)⟩,⟨Z1771,Z5220,Z1771,Z1771⟩,⟨(R u121 Z2541 121),(R Z5689 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4002,(R (R Z6990 u52 52) u116 116),(R u71 Z328 71)⟩,⟨Z1088,(R Z4763 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5325 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),Z5962,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z520,(R Z4239 u117 117),(R Z7250 u28 28),Z520⟩,⟨(R u121 Z1277 121),Z4860,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z5435,Z2187,Z2187⟩,⟨Z3341,Z6318,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z686 78),(R Z4384 u93 93),Z7518,(R u78 Z686 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5116 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2345 u125 125),(R Z5560 u93 93),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3568,(R (R Z6646 u52 52) u116 116),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,Z6734,(R u1 Z11 1)⟩,⟨(R u7 Z716 7),Z4442,(R Z7594 u28 28),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R (R Z5144 u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5601,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨Z185,Z3830,Z6848,Z185⟩,⟨(R Z913 u84 84),Z4628,(R (R Z7828 u52 52) u116 116),(R Z913 u84 84)⟩,⟨Z1846,Z5247,Z1846,Z1846⟩,⟨Z2633,Z5733,Z2633,Z2633⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4122 u84 84),(R (R Z7080 u52 52) u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1137 7),(R Z4791 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5352 u90 90),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6070,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z561,(R Z4275 u90 90),Z7346,Z561⟩,⟨Z1379,(R Z5058 u84 84),Z1379,Z1379⟩,⟨Z2255,Z5467,Z2255,Z2255⟩,⟨Z3415,Z6418,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R (R Z6762 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z758,Z4476,(R Z7648 u28 28),Z758⟩,⟨Z1723,(R Z5178 u84 84),Z1723,Z1723⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5633,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨(R Z268 u14 14),Z3874,(R (R Z6899 u52 52) u116 116),(R Z268 u14 14)⟩,⟨(R Z964 u84 84),(R Z4660 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1899,Z5270,Z1899,Z1899⟩,⟨Z2726,Z5772,Z2726,Z2726⟩⟩,⟨⟨(R u65 Z427 65),(R Z4164 u84 84),(R (R Z7143 u52 52) u116 116),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z4815 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5375 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),(R (R Z6162 u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z584,(R Z4307 u90 90),Z7430,Z584⟩,⟨Z1461,(R (R Z5077 u84 84) u90 90),Z1461,Z1461⟩,⟨(R u107 Z2276 107),Z5501,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3469,(R Z6495 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z6793,(R u1 Z43 1)⟩,⟨(R u78 Z799 78),Z4523,Z7712,(R u78 Z799 78)⟩,⟨Z1755,(R (R Z5204 u90 90) u117 117),Z1755,Z1755⟩,⟨(R u104 Z2491 104),Z5665,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u7 Z314 7),Z3983,Z6955,(R u7 Z314 7)⟩,⟨Z1046,(R Z4716 u117 117),Z1046,Z1046⟩,⟨(R Z1950 u40 40),Z5301,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z5833 u117 117),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u78 Z479 78),Z4203,Z7216,(R u78 Z479 78)⟩,⟨(R u120 Z1228 120),Z4839,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2160,(R (R Z5408 u90 90) u117 117),Z2160,Z2160⟩,⟨Z3320,Z6247,Z3320,Z3320⟩⟩,⟨⟨(R Z620 u14 14),Z4362,(R (R Z7499 u52 52) u116 116),(R Z620 u14 14)⟩,⟨(R Z1579 u63 63),(R (R Z5098 u84 84) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2302,(R Z5534 u93 93),Z2302,Z2302⟩,⟨Z3521,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R (R Z6816 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),Z4564,(R Z7755 u28 28),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R Z5225 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2556 u117 117),Z5696,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4010,(R Z6997 u28 28),(R u71 Z332 71)⟩,⟨Z1103,Z4769,Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R (R Z5330 u90 90) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z5978,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4248,Z7269,(R u107 Z526 107)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4864 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2219 107),Z5441,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3355,(R Z6362 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z691 78),(R Z4396 u93 93),(R Z7527 u28 28),(R u78 Z691 78)⟩,⟨Z1634,(R Z5121 u84 84),Z1634,Z1634⟩,⟨(R u62 Z2351 62),(R Z5566 u93 93),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3574,(R (R Z6695 u52 52) u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z6741,(R u1 Z15 1)⟩,⟨(R u7 Z723 7),Z4447,(R (R Z7610 u52 52) u116 116),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5151 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5609,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨(R Z191 u84 84),Z3850,Z6857,(R Z191 u84 84)⟩,⟨Z917,(R Z4635 u117 117),(R (R Z7851 u52 52) u116 116),Z917⟩,⟨(R u104 Z1855 104),Z5252,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2637 u52 52),Z5741,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4130 u84 84),Z7086,(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R (R Z4795 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5357 u90 90),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R (R Z3043 u43 43) u63 63),Z6102,(R (R Z3043 u43 43) u63 63),(R (R Z3043 u43 43) u63 63)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4284 u90 90),(R Z7358 u28 28),(R Z572 u28 28)⟩,⟨(R Z1391 u123 123),(R Z5062 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2259,Z5481,Z2259,Z2259⟩,⟨Z3425,Z6447,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,(R (R Z6777 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R Z779 u14 14),Z4488,(R (R Z7665 u52 52) u116 116),(R Z779 u14 14)⟩,⟨Z1730,(R Z5185 u84 84),Z1730,Z1730⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5641,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨(R u78 Z287 78),Z3878,(R Z6907 u28 28),(R u78 Z287 78)⟩,⟨Z969,Z4668,Z969,Z969⟩,⟨(R Z1920 u117 117),Z5275,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2741,(R Z5779 u117 117),Z2741,Z2741⟩⟩,⟨⟨Z443,(R Z4171 u84 84),(R (R Z7168 u52 52) u116 116),Z443⟩,⟨Z1193,(R Z4820 u93 93),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5380 u90 90),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3206 126),Z6182,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z588,Z4318,(R Z7449 u28 28),Z588⟩,⟨(R Z1471 u30 30),(R (R Z5082 u84 84) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2280,(R Z5514 u93 93),Z2280,Z2280⟩,⟨Z3489,Z6506,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,Z6797,(R u65 Z63 65)⟩,⟨Z811,Z4530,(R (R Z7728 u52 52) u116 116),Z811⟩,⟨Z1759,Z5210,Z1759,Z1759⟩,⟨(R Z2503 u128 128),Z5670,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z3990,(R (R Z6969 u52 52) u116 116),(R u71 Z319 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4754 u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1957,(R Z5315 u90 90),Z1957,Z1957⟩,⟨(R u127 Z2868 127),(R Z5843 u117 117),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z493,Z4212,Z7232,Z493⟩,⟨(R u57 Z1242 57),Z4844,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,(R Z5420 u93 93),Z2166,Z2166⟩,⟨Z3324,Z6278,Z3324,Z3324⟩⟩,⟨⟨(R u78 Z632 78),(R Z4372 u93 93),Z7506,(R u78 Z632 78)⟩,⟨(R u127 Z1588 127),(R (R Z5104 u84 84) u93 93),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2318,(R (R Z5538 u93 93) u117 117),Z2318,Z2318⟩,⟨Z3531,(R (R Z6594 u52 52) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3786,(R (R Z6827 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,Z4570,(R Z7765 u28 28),Z873⟩,⟨(R u107 Z1799 107),(R Z5230 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2582 u52 52),Z5709,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4020,(R (R Z7020 u52 52) u116 116),(R u7 Z337 7)⟩,⟨Z1113,Z4774,Z1113,Z1113⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5335 u90 90) u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2952 121),Z5994,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4259 u90 90) u93 93),Z7282,(R u107 Z535 107)⟩,⟨Z1358,Z4881,Z1358,Z1358⟩,⟨(R u107 Z2226 107),Z5447,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3375,Z6370,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z696 78),(R Z4404 u93 93),(R (R Z7550 u52 52) u116 116),(R u78 Z696 78)⟩,⟨Z1640,(R Z5127 u84 84),Z1640,Z1640⟩,⟨(R u62 Z2362 62),(R (R Z5573 u93 93) u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3591,Z6714,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z6749,(R u65 Z19 65)⟩,⟨(R u71 Z739 71),Z4462,(R (R Z7630 u52 52) u116 116),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z5165 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2430 127),(R Z5613 u117 117),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,Z6863,(R u7 (R u1 Z205 1) 7)⟩,⟨Z924,Z4644,Z924,Z924⟩,⟨(R Z1868 u116 116),Z5258,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2655,Z5761,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z401 1),(R Z4138 u84 84),(R (R Z7105 u52 52) u116 116),(R u1 Z401 1)⟩,⟨(R u71 Z1158 71),Z4802,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5363 u90 90),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6118,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z576,(R Z4291 u90 90),Z7377,Z576⟩,⟨Z1427,(R Z5067 u84 84),Z1427,Z1427⟩,⟨(R Z2264 u43 43),Z5486,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3433,(R Z6455 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z6782,Z35⟩,⟨(R u78 Z787 78),(R Z4498 u117 117),(R Z7690 u28 28),(R u78 Z787 78)⟩,⟨Z1741,(R Z5195 u90 90),Z1741,Z1741⟩,⟨Z2461,Z5653,Z2461,Z2461⟩⟩,⟨⟨(R u78 Z293 78),(R Z3903 u84 84),Z6920,(R u78 Z293 78)⟩,⟨Z982,Z4687,Z982,Z982⟩,⟨Z1924,(R Z5288 u117 117),Z1924,Z1924⟩,⟨(R u62 Z2777 62),Z5818,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z460,(R Z4183 u84 84),Z7182,Z460⟩,⟨(R Z1206 u56 56),Z4826,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2140,(R (R Z5393 u90 90) u117 117),Z2140,Z2140⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z6194 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z592,Z4328,(R (R Z7466 u52 52) u116 116),Z592⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5089 u84 84),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2284,(R Z5522 u93 93),Z2284,Z2284⟩,⟨Z3501,Z6531,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z6806,(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R Z4540 u117 117),(R Z7737 u28 28),(R u65 Z840 65)⟩,⟨Z1763,Z5215,Z1763,Z1763⟩,⟨(R u57 Z2518 57),(R Z5683 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3996 u93 93),Z6979,(R u71 Z324 71)⟩,⟨Z1079,(R Z4758 u84 84),Z1079,Z1079⟩,⟨(R u104 Z1965 104),(R Z5320 u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2938 57),(R Z5858 u117 117),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4228,Z7244,(R Z515 u43 43)⟩,⟨(R u57 Z1250 57),Z4851,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2177,(R Z5425 u93 93),Z2177,Z2177⟩,⟨Z3331,Z6302,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z681 78),(R Z4379 u93 93),Z7513,(R u78 Z681 78)⟩,⟨(R Z1600 u93 93),(R (R Z5110 u84 84) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2336,(R Z5545 u93 93),Z2336,Z2336⟩,⟨Z3550,Z6618,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z156,Z3801,Z6832,Z156⟩,⟨Z881,(R Z4576 u117 117),(R (R Z7792 u52 52) u116 116),Z881⟩,⟨Z1818,Z5236,Z1818,Z1818⟩,⟨Z2596,(R Z5713 u117 117),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z361 71),Z4026,(R Z7043 u28 28),(R u71 Z361 71)⟩,⟨(R Z1124 u118 118),(R Z4780 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2021 71),(R Z5341 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z6014,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,(R Z4264 u90 90),Z7308,Z547⟩,⟨(R Z1365 u28 28),Z4887,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2236 107) u123 123),Z5456,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3382,Z6387,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z702 78),(R Z4415 u93 93),Z7571,(R u78 Z702 78)⟩,⟨Z1649,(R Z5132 u84 84),Z1649,Z1649⟩,⟨(R u126 Z2380 126),Z5588,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3596,Z6719,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z6728,(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z4431,(R (R Z7586 u52 52) u116 116),(R u7 Z710 7)⟩,⟨(R Z1658 u128 128),(R Z5140 u84 84),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5596,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨Z163,Z3809,(R Z6842 u28 28),Z163⟩,⟨Z909,Z4623,(R (R Z7815 u52 52) u116 116),Z909⟩,⟨(R (R Z1839 u40 40) u52 52),Z5242,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2613,(R Z5728 u117 117),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z366 71),Z4041,(R Z7072 u28 28),(R u71 Z366 71)⟩,⟨Z1129,(R Z4787 u90 90),Z1129,Z1129⟩,⟨(R u104 Z2061 104),(R Z5347 u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6046,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z555,(R Z4271 u90 90),Z7332,Z555⟩,⟨Z1373,Z4896,Z1373,Z1373⟩,⟨Z2242,Z5462,Z2242,Z2242⟩,⟨Z3390,Z6406,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3668,Z6757,(R u65 Z24 65)⟩,⟨(R u71 Z748 71),Z4471,(R Z7643 u28 28),(R u71 Z748 71)⟩,⟨Z1712,(R Z5173 u84 84),Z1712,Z1712⟩,⟨(R u127 Z2435 127),(R Z5628 u117 117),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R (R Z6881 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z938,Z4656,Z938,Z938⟩,⟨Z1879,(R Z5264 u117 117),Z1879,Z1879⟩,⟨(R (R Z2664 u116 116) u123 123),Z5768,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4152 u84 84),(R Z7133 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z4809 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2105 u43 43),(R (R Z5369 u90 90) u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6138,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z581,(R (R Z4298 u90 90) u117 117),(R (R Z7421 u52 52) u116 116),Z581⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2273 107),Z5494,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3446,(R (R Z6486 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z6787,(R u1 Z40 1)⟩,⟨(R u78 Z796 78),Z4515,Z7705,(R u78 Z796 78)⟩,⟨Z1750,(R Z5201 u90 90),Z1750,Z1750⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5659 u117 117),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3978 u84 84),(R (R Z6944 u52 52) u116 116),(R u7 Z308 7)⟩,⟨Z1032,Z4704,Z1032,Z1032⟩,⟨(R Z1945 u40 40),Z5296,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2792 62),Z5826,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z470,(R Z4199 u93 93),Z7203,Z470⟩,⟨Z1222,(R Z4834 u117 117),Z1222,Z1222⟩,⟨Z2151,(R Z5401 u90 90),Z2151,Z2151⟩,⟨Z3317,Z6239,Z3317,Z3317⟩⟩,⟨⟨Z597,Z4342,Z7492,Z597⟩,⟨Z1558,(R Z5095 u84 84),Z1558,Z1558⟩,⟨Z2294,(R (R Z5528 u93 93) u117 117),Z2294,Z2294⟩,⟨Z3515,(R Z6554 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z88,Z3775,Z6811,Z88⟩,⟨(R u65 Z851 65),Z4559,(R Z7751 u28 28),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),(R Z5222 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2542 121),Z5691,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4004,(R Z6992 u28 28),(R u71 Z329 71)⟩,⟨(R Z1098 u30 30),(R (R Z4764 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),(R (R Z5327 u90 90) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),Z5966,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z522,(R Z4240 u117 117),(R Z7253 u28 28),Z522⟩,⟨(R (R Z1282 u90 90) u93 93),Z4861,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2188,Z5436,Z2188,Z2188⟩,⟨Z3351,Z6334,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z687 78),(R Z4391 u93 93),(R (R Z7520 u52 52) u116 116),(R u78 Z687 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5117 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2346 u125 125),(R Z5561 u93 93),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3569,Z6658,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z6735,(R u1 Z12 1)⟩,⟨(R u7 Z719 7),Z4443,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),(R Z5146 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2401,Z5602,Z2401,Z2401⟩⟩,⟨⟨(R Z188 u84 84),Z3833,Z6849,(R Z188 u84 84)⟩,⟨(R (R Z914 u84 84) u90 90),Z4630,(R (R Z7830 u52 52) u116 116),(R (R Z914 u84 84) u90 90)⟩,⟨Z1848,Z5248,Z1848,Z1848⟩,⟨(R Z2634 u52 52),(R Z5734 u117 117),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4124 u84 84),Z7082,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1139 7),(R Z4792 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2069 104),(R Z5353 u90 90),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z3020 57),Z6074,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z564,(R Z4276 u90 90),Z7347,Z564⟩,⟨Z1384,(R (R Z5059 u84 84) u93 93),Z1384,Z1384⟩,⟨Z2256,Z5468,Z2256,Z2256⟩,⟨Z3417,Z6426,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,Z6764,(R u65 Z28 65)⟩,⟨Z776,Z4482,(R (R (R Z7650 u28 28) u52 52) u116 116),Z776⟩,⟨Z1724,(R (R Z5179 u84 84) u117 117),Z1724,Z1724⟩,⟨(R u107 Z2440 107),(R Z5634 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R Z269 u14 14),Z3875,Z6903,(R Z269 u14 14)⟩,⟨(R Z966 u84 84),Z4665,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1902,Z5271,Z1902,Z1902⟩,⟨Z2731,Z5774,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z431 65),(R Z4166 u84 84),(R (R Z7150 u52 52) u116 116),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z4816 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5376 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3191 62),Z6170,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z585,(R Z4308 u90 90),(R (R Z7442 u52 52) u116 116),Z585⟩,⟨Z1464,(R (R Z5078 u84 84) u90 90),Z1464,Z1464⟩,⟨(R u107 Z2277 107),(R Z5504 u117 117),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3470,Z6498,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,Z6794,(R u1 Z44 1)⟩,⟨(R u78 Z800 78),Z4524,Z7714,(R u78 Z800 78)⟩,⟨Z1756,(R Z5206 u90 90),Z1756,Z1756⟩,⟨Z2493,Z5666,Z2493,Z2493⟩⟩,⟨⟨(R u7 Z316 7),Z3984,(R (R Z6957 u52 52) u116 116),(R u7 Z316 7)⟩,⟨Z1049,(R Z4751 u84 84),Z1049,Z1049⟩,⟨(R u104 Z1951 104),Z5305,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2858 120),Z5838,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z481,Z4204,Z7220,Z481⟩,⟨(R Z1229 u84 84),Z4841,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2161,(R Z5410 u90 90),Z2161,Z2161⟩,⟨Z3321,Z6250,Z3321,Z3321⟩⟩,⟨⟨(R Z621 u14 14),Z4364,Z7501,(R Z621 u14 14)⟩,⟨Z1584,(R Z5100 u84 84),Z1584,Z1584⟩,⟨Z2304,(R Z5535 u93 93),Z2304,Z2304⟩,⟨Z3524,(R Z6566 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,Z6818,(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,Z4566,(R Z7756 u28 28),Z859⟩,⟨(R u107 Z1793 107),(R Z5227 u93 93),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2560,(R Z5698 u117 117),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z333 71),Z4012,(R Z6998 u28 28),(R u71 Z333 71)⟩,⟨Z1105,(R Z4770 u93 93),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5332 u90 90) u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2947 57),Z5982,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4254 u90 90),(R (R Z7270 u52 52) u116 116),(R u107 Z529 107)⟩,⟨(R Z1312 u28 28),Z4866,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2220 107),Z5443,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3357,(R Z6363 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z692 78),(R Z4399 u93 93),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u78 Z692 78)⟩,⟨Z1635,(R Z5122 u84 84),Z1635,Z1635⟩,⟨(R u62 Z2354 62),(R Z5567 u93 93),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3575,Z6698,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z6744,(R u1 Z16 1)⟩,⟨(R u7 Z725 7),Z4450,(R (R Z7616 u52 52) u116 116),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5152 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2427 u43 43) u63 63),Z5610,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨(R Z192 u84 84),Z3854,Z6859,(R Z192 u84 84)⟩,⟨Z918,(R Z4636 u117 117),Z918,Z918⟩,⟨(R u104 Z1857 104),Z5253,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2638 u52 52),(R Z5743 u117 117),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4134 u84 84) u93 93),Z7089,(R u1 Z395 1)⟩,⟨(R u7 Z1146 7),(R Z4797 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5358 u90 90),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3071,Z6106,Z3071,Z3071⟩⟩,⟨⟨Z573,(R Z4286 u90 90),(R Z7359 u28 28),Z573⟩,⟨(R Z1392 u123 123),(R Z5063 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2260,Z5482,Z2260,Z2260⟩,⟨Z3427,Z6450,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z6779,(R u65 Z32 65)⟩,⟨(R Z780 u14 14),Z4490,Z7674,(R Z780 u14 14)⟩,⟨Z1735,(R (R Z5188 u84 84) u117 117),Z1735,Z1735⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z5643 u117 117),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨(R u78 Z288 78),Z3879,Z6910,(R u78 Z288 78)⟩,⟨Z971,Z4674,Z971,Z971⟩,⟨(R Z1921 u117 117),Z5285,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2743,Z5781,Z2743,Z2743⟩⟩,⟨⟨Z450,(R Z4172 u84 84),(R (R Z7170 u52 52) u116 116),Z450⟩,⟨Z1196,(R Z4821 u93 93),Z1196,Z1196⟩,⟨(R u121 Z2126 121),(R Z5390 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z6186,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z589,Z4322,(R Z7450 u28 28),Z589⟩,⟨(R Z1472 u30 30),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2281,(R Z5515 u93 93),Z2281,Z2281⟩,⟨Z3493,Z6507,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z6800,(R u65 Z64 65)⟩,⟨(R u1 Z814 1),Z4535,Z7729,(R u1 Z814 1)⟩,⟨Z1760,Z5211,Z1760,Z1760⟩,⟨Z2507,Z5680,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z320 71),Z3992,(R Z6972 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4755 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1959,(R Z5316 u90 90),Z1959,Z1959⟩,⟨(R u127 Z2869 127),Z5845,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z496,Z4216,Z7240,Z496⟩,⟨(R u57 Z1244 57),(R Z4845 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,(R Z5421 u93 93),Z2171,Z2171⟩,⟨Z3325,(R (R Z6286 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z651 u93 93),(R Z4374 u93 93),Z7508,(R Z651 u93 93)⟩,⟨(R u127 Z1589 127),(R (R Z5105 u84 84) u93 93),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2319,(R Z5540 u93 93),Z2319,Z2319⟩,⟨Z3534,Z6599,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R Z6829 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z875,Z4571,(R (R (R Z7766 u28 28) u52 52) u116 116),Z875⟩,⟨(R u107 Z1805 107),(R (R Z5231 u93 93) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2584 u52 52),Z5710,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4022,(R (R Z7032 u52 52) u116 116),(R u7 Z339 7)⟩,⟨Z1114,Z4777,Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z5998,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4260 u90 90) u93 93),(R (R Z7288 u52 52) u116 116),(R u107 Z538 107)⟩,⟨(R Z1362 u28 28),Z4883,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2228 107),(R Z5450 u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3376,Z6374,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4407 u93 93) u117 117),(R (R Z7562 u52 52) u116 116),(R u78 Z699 78)⟩,⟨Z1643,(R Z5128 u84 84),Z1643,Z1643⟩,⟨(R u62 Z2365 62),(R Z5575 u93 93),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3593,Z6716,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,Z6751,(R u65 Z20 65)⟩,⟨(R u71 Z740 71),Z4463,(R Z7633 u28 28),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z5166 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2431,Z5615,Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,Z6865,(R u7 (R u1 Z206 1) 7)⟩,⟨Z926,Z4650,Z926,Z926⟩,⟨Z1871,Z5260,Z1871,Z1871⟩,⟨Z2658,Z5762,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z402 1),(R Z4142 u84 84),Z7107,(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),Z4803,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2078 104),(R Z5365 u90 90),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6122,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z577,(R Z4292 u90 90),Z7379,Z577⟩,⟨Z1430,(R Z5068 u84 84),Z1430,Z1430⟩,⟨(R u107 Z2269 107),Z5488,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3437,Z6459,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R Z6783 u28 28),(R u1 Z36 1)⟩,⟨(R u78 Z788 78),(R Z4499 u117 117),(R Z7693 u28 28),(R u78 Z788 78)⟩,⟨Z1743,(R Z5196 u90 90),Z1743,Z1743⟩,⟨(R (R Z2475 u40 40) u64 64),Z5655,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩⟩,⟨⟨Z296,Z3931,Z6926,Z296⟩,⟨(R (R Z992 u28 28) u52 52),Z4688,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1929,Z5290,Z1929,Z1929⟩,⟨(R u62 Z2780 62),(R Z5819 u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4184 u84 84),(R Z7192 u28 28),(R Z461 u14 14)⟩,⟨(R Z1207 u56 56),Z4828,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2141,(R Z5395 u90 90),Z2141,Z2141⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6202,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z593,Z4330,(R (R Z7472 u52 52) u116 116),Z593⟩,⟨Z1553,(R Z5090 u84 84),Z1553,Z1553⟩,⟨Z2285,(R Z5524 u93 93),Z2285,Z2285⟩,⟨Z3503,(R Z6534 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z6807,(R u65 Z68 65)⟩,⟨(R u65 Z843 65),Z4546,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z843 65)⟩,⟨Z1764,Z5216,Z1764,Z1764⟩,⟨(R u57 Z2521 57),Z5685,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3998,(R (R Z6980 u52 52) u116 116),(R u71 Z325 71)⟩,⟨Z1080,(R Z4760 u84 84),Z1080,Z1080⟩,⟨(R Z1975 u118 118),(R Z5321 u90 90),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2939 57),(R Z5864 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4230,(R (R Z7246 u52 52) u116 116),(R Z517 u43 43)⟩,⟨(R u57 Z1253 57),Z4852,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2183,(R (R Z5427 u93 93) u117 117),Z2183,Z2183⟩,⟨Z3333,Z6306,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z682 78),(R Z4380 u93 93),Z7514,(R u78 Z682 78)⟩,⟨Z1606,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1606,Z1606⟩,⟨Z2339,(R (R Z5547 u93 93) u117 117),Z2339,Z2339⟩,⟨Z3563,(R (R Z6622 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z158,Z3803,Z6833,Z158⟩,⟨Z882,Z4582,Z7800,Z882⟩,⟨Z1820,Z5237,Z1820,Z1820⟩,⟨(R (R Z2607 u116 116) u118 118),Z5715,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z4030,Z7045,(R u71 Z362 71)⟩,⟨(R Z1125 u118 118),Z4782,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2022 71),(R Z5342 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6018,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z548,(R Z4266 u90 90),Z7309,Z548⟩,⟨(R Z1366 u28 28),Z4889,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R u107 Z2238 107) u123 123),Z5457,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3384,(R (R Z6394 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z703 78),(R Z4416 u93 93),Z7572,(R u78 Z703 78)⟩,⟨(R Z1654 u128 128),(R Z5133 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2382 126),Z5590,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3606,Z6720,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R (R Z6729 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z4432,Z7587,(R u7 Z713 7)⟩,⟨Z1659,(R Z5141 u84 84),Z1659,Z1659⟩,⟨(R u126 Z2391 126),Z5598,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z164,Z3823,(R Z6844 u28 28),Z164⟩,⟨(R (R Z911 u84 84) u90 90),Z4624,(R (R Z7817 u52 52) u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5243 u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2629,Z5730,Z2629,Z2629⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4042,Z7074,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1132 7),(R Z4788 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5348 u90 90) u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6058,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z557,(R Z4272 u90 90),Z7337,Z557⟩,⟨Z1375,(R Z4899 u117 117),Z1375,Z1375⟩,⟨Z2253,Z5465,Z2253,Z2253⟩,⟨Z3412,Z6407,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,Z6758,(R u65 Z25 65)⟩,⟨(R u71 Z749 71),Z4472,(R Z7645 u28 28),(R u71 Z749 71)⟩,⟨Z1717,(R (R Z5174 u84 84) u117 117),Z1717,Z1717⟩,⟨(R u127 Z2437 127),Z5630,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R (R Z6883 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z940,(R Z4658 u117 117),Z940,Z940⟩,⟨Z1893,Z5266,Z1893,Z1893⟩,⟨(R Z2665 u123 123),Z5769,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4160 u84 84),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z4811,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5371 u90 90),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6142,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z582,(R (R Z4300 u90 90) u117 117),(R Z7424 u28 28),Z582⟩,⟨(R Z1445 u84 84),(R (R Z5075 u84 84) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2274 107),(R Z5495 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3447,Z6491,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,Z6789,(R u1 Z41 1)⟩,⟨(R u78 Z797 78),Z4516,Z7706,(R u78 Z797 78)⟩,⟨Z1752,(R Z5202 u90 90),Z1752,Z1752⟩,⟨(R u104 Z2485 104),Z5661,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3980 u84 84),Z6951,(R u7 Z309 7)⟩,⟨Z1036,(R Z4714 u117 117),Z1036,Z1036⟩,⟨(R Z1948 u40 40),Z5298,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2825,(R Z5828 u117 117),Z2825,Z2825⟩⟩,⟨⟨(R u78 Z473 78),(R Z4200 u93 93),Z7204,(R u78 Z473 78)⟩,⟨(R u120 Z1223 120),Z4836,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2157,(R (R Z5404 u90 90) u117 117),Z2157,Z2157⟩,⟨Z3318,Z6242,Z3318,Z3318⟩⟩,⟨⟨Z598,Z4344,Z7494,Z598⟩,⟨Z1564,(R Z5096 u84 84),Z1564,Z1564⟩,⟨Z2295,(R Z5530 u93 93),Z2295,Z2295⟩,⟨Z3517,(R Z6555 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,Z6812,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),Z4560,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u65 Z853 65)⟩,⟨Z1788,(R Z5223 u93 93),Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z5693,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4006,(R Z6994 u28 28),(R u71 Z330 71)⟩,⟨(R Z1101 u30 30),(R Z4766 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1995 7),(R (R Z5328 u90 90) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),Z5970,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4246,(R Z7254 u28 28),(R u107 Z523 107)⟩,⟨Z1296,Z4862,Z1296,Z1296⟩,⟨(R u107 Z2216 107),Z5437,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3352,(R (R Z6342 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z689 78),(R Z4392 u93 93),(R Z7523 u28 28),(R u78 Z689 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5119 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2347 u125 125),(R (R Z5562 u93 93) u117 117),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3570,(R (R Z6666 u52 52) u116 116),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,(R Z6738 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),Z4444,Z7601,(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5149 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2403,Z5603,Z2403,Z2403⟩⟩,⟨⟨Z189,Z3835,(R (R Z6854 u52 52) u116 116),Z189⟩,⟨(R Z915 u90 90),Z4631,(R (R Z7838 u52 52) u116 116),(R Z915 u90 90)⟩,⟨(R u104 Z1849 104),Z5250,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2635 u52 52),Z5736,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z387,(R (R Z4126 u84 84) u90 90),Z7083,Z387⟩,⟨(R u7 Z1141 7),(R Z4793 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5355 u90 90),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z3022 57),Z6086,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z567 u28 28),(R Z4282 u90 90),Z7349,(R Z567 u28 28)⟩,⟨(R Z1389 u123 123),(R Z5060 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2257,(R Z5469 u117 117),Z2257,Z2257⟩,⟨Z3422,Z6434,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,Z6772,(R u65 Z29 65)⟩,⟨Z777,Z4484,Z7654,Z777⟩,⟨Z1726,(R Z5181 u84 84),Z1726,Z1726⟩,⟨(R u127 Z2441 127),Z5636,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z270,Z3876,Z6905,Z270⟩,⟨(R Z967 u84 84),Z4666,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1908,Z5272,Z1908,Z1908⟩,⟨Z2735,(R Z5775 u117 117),Z2735,Z2735⟩⟩,⟨⟨Z436,(R Z4168 u84 84),(R (R Z7156 u52 52) u116 116),Z436⟩,⟨Z1182,(R Z4818 u93 93),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5377 u90 90),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6174,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z586,(R Z4315 u93 93),(R Z7445 u28 28),Z586⟩,⟨(R Z1469 u30 30),(R (R Z5080 u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2278 107),(R Z5511 u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3471,Z6499,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3749,Z6795,(R u1 Z45 1)⟩,⟨Z804,Z4526,(R (R Z7716 u52 52) u116 116),Z804⟩,⟨Z1757,(R Z5208 u93 93),Z1757,Z1757⟩,⟨(R u104 Z2495 104),Z5667,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3986 u90 90),Z6964,(R u7 Z317 7)⟩,⟨(R Z1072 u117 117),(R (R Z4752 u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1952 104),(R Z5308 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z5839 u117 117),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u78 Z484 78),Z4206,(R (R Z7225 u52 52) u116 116),(R u78 Z484 78)⟩,⟨Z1235,Z4842,Z1235,Z1235⟩,⟨Z2162,(R (R Z5413 u90 90) u117 117),Z2162,Z2162⟩,⟨Z3322,Z6251,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z626 78),(R Z4370 u93 93),Z7503,(R u78 Z626 78)⟩,⟨Z1585,(R (R Z5102 u84 84) u93 93),Z1585,Z1585⟩,⟨Z2310,(R Z5536 u93 93),Z2310,Z2310⟩,⟨Z3527,(R Z6567 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3783,Z6822,(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,Z4567,(R (R (R Z7757 u28 28) u52 52) u116 116),Z864⟩,⟨Z1794,(R Z5228 u93 93),Z1794,Z1794⟩,⟨Z2566,Z5700,Z2566,Z2566⟩⟩,⟨⟨(R u7 Z335 7),Z4018,(R (R (R Z6999 u28 28) u52 52) u116 116),(R u7 Z335 7)⟩,⟨Z1108,Z4772,Z1108,Z1108⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5333 u90 90) u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2948 57),Z5986,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z531,(R Z4255 u90 90),(R (R Z7276 u52 52) u116 116),Z531⟩,⟨(R (R Z1314 u28 28) u30 30),Z4876,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2222 107),Z5444,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3372,Z6366,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z693 78),(R Z4402 u93 93),Z7535,(R u78 Z693 78)⟩,⟨Z1637,(R (R Z5123 u84 84) u117 117),Z1637,Z1637⟩,⟨(R u62 Z2356 62),(R (R Z5568 u93 93) u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3579,(R (R Z6702 u52 52) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R (R Z6746 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R u71 Z733 71),(R Z4455 u117 117),(R (R Z7621 u52 52) u116 116),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R (R Z5153 u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2428 107),Z5611,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z194,Z3858,Z6860,Z194⟩,⟨Z919,Z4642,Z919,Z919⟩,⟨Z1859,(R Z5254 u117 117),Z1859,Z1859⟩,⟨Z2651,Z5745,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4135 u84 84) u93 93),(R Z7097 u28 28),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),(R Z4799 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2074 104),(R (R Z5359 u90 90) u117 117),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6110,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z574,(R Z4288 u90 90),(R (R (R Z7360 u28 28) u52 52) u116 116),Z574⟩,⟨(R Z1393 u123 123),(R Z5065 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2261,Z5483,Z2261,Z2261⟩,⟨Z3428,Z6451,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,Z6780,(R u65 Z33 65)⟩,⟨(R Z784 u14 14),Z4492,(R (R Z7676 u52 52) u116 116),(R Z784 u14 14)⟩,⟨Z1736,(R Z5193 u90 90),Z1736,Z1736⟩,⟨Z2454,Z5645,Z2454,Z2454⟩⟩,⟨⟨(R u78 Z290 78),Z3881,(R (R Z6915 u52 52) u116 116),(R u78 Z290 78)⟩,⟨Z973,Z4675,Z973,Z973⟩,⟨(R Z1922 u117 117),Z5286,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2744,(R Z5784 u117 117),Z2744,Z2744⟩⟩,⟨⟨Z454,(R (R Z4174 u84 84) u117 117),(R (R Z7172 u52 52) u116 116),Z454⟩,⟨Z1199,(R (R Z4822 u93 93) u117 117),Z1199,Z1199⟩,⟨(R u121 Z2128 121),(R Z5391 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6187,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z590,Z4324,(R (R (R Z7451 u28 28) u52 52) u116 116),Z590⟩,⟨(R u126 Z1541 126),(R (R Z5086 u84 84) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2282,(R (R Z5517 u93 93) u117 117),Z2282,Z2282⟩,⟨Z3498,Z6519,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z6802,(R u65 Z65 65)⟩,⟨(R u1 Z817 1),Z4536,(R (R Z7732 u52 52) u116 116),(R u1 Z817 1)⟩,⟨Z1761,Z5212,Z1761,Z1761⟩,⟨(R u57 Z2509 57),Z5681,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3994 u93 93),Z6976,(R u71 Z321 71)⟩,⟨Z1076,(R Z4756 u84 84),Z1076,Z1076⟩,⟨(R u104 Z1961 104),(R Z5317 u90 90),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z5848 u117 117),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z499,Z4224,Z7241,Z499⟩,⟨(R u57 Z1245 57),Z4847,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2173,(R Z5423 u93 93),Z2173,Z2173⟩,⟨Z3326,Z6294,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z679 78),(R Z4376 u93 93),(R (R Z7510 u52 52) u116 116),(R u78 Z679 78)⟩,⟨(R u127 Z1597 127),(R (R Z5108 u84 84) u93 93),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2320,(R Z5543 u93 93),Z2320,Z2320⟩,⟨Z3546,Z6602,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3791,Z6830,Z141⟩,⟨Z877,(R Z4574 u117 117),(R (R (R Z7768 u28 28) u52 52) u116 116),Z877⟩,⟨(R u107 Z1808 107),(R Z5233 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2585,Z5711,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z340 7),Z4023,Z7038,(R u7 Z340 7)⟩,⟨Z1116,Z4778,Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R (R Z5338 u90 90) u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6002,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z540,(R Z4262 u90 90),(R (R Z7290 u52 52) u116 116),Z540⟩,⟨(R Z1363 u28 28),Z4884,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2230 107),Z5452,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3378,Z6378,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4408 u93 93) u117 117),(R (R Z7566 u52 52) u116 116),(R u78 Z700 78)⟩,⟨Z1644,(R Z5130 u84 84),Z1644,Z1644⟩,⟨(R Z2370 u14 14),(R Z5579 u93 93),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3594,Z6717,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,Z6752,(R u65 Z21 65)⟩,⟨(R u71 Z742 71),Z4464,Z7637,(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R Z5168 u84 84) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2432 107),Z5625,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R (R Z6867 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z928,Z4652,Z928,Z928⟩,⟨Z1873,Z5261,Z1873,Z1873⟩,⟨(R (R Z2660 u116 116) u123 123),Z5763,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4144 u84 84),(R (R Z7116 u52 52) u116 116),(R u1 Z405 1)⟩,⟨(R u71 Z1163 71),Z4805,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z5366 u90 90),Z2083,Z2083⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6126,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z578,(R Z4294 u90 90),Z7384,Z578⟩,⟨Z1439,(R (R Z5069 u84 84) u117 117),Z1439,Z1439⟩,⟨(R u107 Z2270 107),Z5489,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3441,Z6462,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,Z6784,(R u1 Z37 1)⟩,⟨Z790,Z4506,(R (R (R Z7695 u28 28) u52 52) u116 116),Z790⟩,⟨Z1744,(R Z5197 u90 90),Z1744,Z1744⟩,⟨(R Z2477 u64 64),Z5656,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3935,Z6934,(R u7 Z302 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4695 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1930,Z5292,Z1930,Z1930⟩,⟨(R u62 Z2781 62),Z5821,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4190 u90 90),Z7198,(R Z462 u14 14)⟩,⟨Z1210,Z4831,Z1210,Z1210⟩,⟨Z2145,(R Z5397 u90 90),Z2145,Z2145⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6218,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z594,Z4332,(R (R Z7484 u52 52) u116 116),Z594⟩,⟨Z1554,(R Z5091 u84 84),Z1554,Z1554⟩,⟨Z2286,(R Z5525 u93 93),Z2286,Z2286⟩,⟨Z3505,(R Z6538 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z6808 u28 28),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),Z4547,(R Z7745 u28 28),(R u65 Z845 65)⟩,⟨Z1765,Z5217,Z1765,Z1765⟩,⟨Z2530,Z5687,Z2530,Z2530⟩⟩,⟨⟨(R u71 Z326 71),Z3999,Z6984,(R u71 Z326 71)⟩,⟨Z1082,(R Z4761 u84 84),Z1082,Z1082⟩,⟨Z1977,(R Z5322 u90 90),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z5954,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4232,Z7247,(R Z518 u43 43)⟩,⟨(R u57 Z1254 57),Z4853,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2185,(R Z5429 u93 93),Z2185,Z2185⟩,⟨Z3337,(R Z6310 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z683 78),(R Z4382 u93 93),Z7515,(R u78 Z683 78)⟩,⟨Z1614,(R (R Z5113 u84 84) u93 93),Z1614,Z1614⟩,⟨(R Z2342 u125 125),(R Z5549 u93 93),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3564,Z6626,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z159,Z3805,Z6835,Z159⟩,⟨Z887,Z4583,(R (R Z7801 u52 52) u116 116),Z887⟩,⟨Z1822,Z5239,Z1822,Z1822⟩,⟨(R (R Z2608 u116 116) u118 118),Z5725,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4034 u117 117),Z7049,(R u71 Z363 71)⟩,⟨(R Z1126 u118 118),(R Z4784 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2023 71),(R Z5344 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6022 u52 52) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z550,(R Z4267 u90 90),Z7313,Z550⟩,⟨Z1368,(R Z4890 u117 117),Z1368,Z1368⟩,⟨(R (R u107 Z2239 107) u123 123),Z5458,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3385,Z6398,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z704 78),Z4422,(R Z7578 u28 28),(R u78 Z704 78)⟩,⟨(R Z1655 u128 128),(R (R Z5134 u84 84) u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5591,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3611,Z6723,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3618,Z6733,(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z4439,(R Z7593 u28 28),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5142 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5600,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨Z165,Z3824,(R (R (R Z6846 u28 28) u52 52) u116 116),Z165⟩,⟨(R (R Z912 u84 84) u90 90),Z4627,(R (R Z7821 u52 52) u116 116),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1845 104),Z5245,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2632,Z5732,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z368 71),Z4044,Z7078,(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z4789 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5350 u90 90),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6062 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z559,(R Z4274 u90 90),Z7339,Z559⟩,⟨Z1378,(R (R Z5057 u84 84) u90 90),Z1378,Z1378⟩,⟨Z2254,Z5466,Z2254,Z2254⟩,⟨Z3413,(R Z6410 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,Z6760,(R u65 Z26 65)⟩,⟨(R u71 Z751 71),Z4474,(R Z7646 u28 28),(R u71 Z751 71)⟩,⟨Z1720,(R Z5176 u84 84),Z1720,Z1720⟩,⟨(R u107 Z2438 107),Z5632,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z247,Z3873,Z6887,Z247⟩,⟨Z943,(R Z4659 u117 117),Z943,Z943⟩,⟨Z1894,Z5269,Z1894,Z1894⟩,⟨Z2722,(R Z5770 u117 117),Z2722,Z2722⟩⟩,⟨⟨(R u65 Z424 65),(R Z4162 u84 84),Z7141,(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R Z4814 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z5374 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6154,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z583,(R Z4306 u90 90),Z7428,Z583⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5076 u84 84) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2275 107),(R Z5499 u117 117),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3449,(R Z6493 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R (R Z6791 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R u78 Z798 78),Z4522,(R (R Z7710 u52 52) u116 116),(R u78 Z798 78)⟩,⟨Z1754,(R Z5203 u90 90),Z1754,Z1754⟩,⟨(R u104 Z2489 104),Z5664,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u7 Z310 7),Z3982,Z6953,(R u7 Z310 7)⟩,⟨Z1044,(R Z4715 u117 117),Z1044,Z1044⟩,⟨Z1949,(R Z5299 u117 117),Z1949,Z1949⟩,⟨(R Z2848 u56 56),Z5830,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u78 Z477 78),Z4202,(R (R Z7213 u52 52) u116 116),(R u78 Z477 78)⟩,⟨(R u120 Z1224 120),Z4838,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2159,(R Z5406 u90 90),Z2159,Z2159⟩,⟨Z3319,Z6246,Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4356 u117 117),Z7497,Z599⟩,⟨Z1574,(R Z5097 u84 84),Z1574,Z1574⟩,⟨Z2300,(R Z5532 u93 93),Z2300,Z2300⟩,⟨Z3519,(R Z6558 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,Z6814,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),Z4562,(R Z7753 u28 28),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R Z5224 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2548 121),(R Z5694 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4008,(R Z6995 u28 28),(R u71 Z331 71)⟩,⟨(R Z1102 u30 30),(R Z4768 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1996 7),(R (R Z5329 u90 90) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z5974,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z525,Z4247,(R (R (R Z7255 u28 28) u52 52) u116 116),Z525⟩,⟨(R (R Z1310 u28 28) u30 30),Z4863,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2217 107),(R Z5439 u117 117),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3353,Z6354,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z690 78),(R Z4394 u93 93),(R Z7524 u28 28),(R u78 Z690 78)⟩,⟨Z1633,(R Z5120 u84 84),Z1633,Z1633⟩,⟨Z2348,(R Z5564 u93 93),Z2348,Z2348⟩,⟨Z3572,(R (R Z6694 u52 52) u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z6739,(R u1 Z14 1)⟩,⟨(R u7 Z722 7),Z4446,(R (R Z7603 u52 52) u116 116),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5150 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u43 43),(R Z5604 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R Z190 u84 84),Z3837,Z6856,(R Z190 u84 84)⟩,⟨(R (R Z916 u84 84) u90 90),Z4632,(R (R Z7849 u52 52) u116 116),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1851 104),Z5251,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2636 u52 52),(R Z5739 u117 117),(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4128 u84 84) u90 90),Z7084,(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z4794 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2071 104),(R Z5356 u90 90),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3033 57),(R (R Z6094 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4283 u90 90),Z7352,(R Z570 u28 28)⟩,⟨(R Z1390 u123 123),(R Z5061 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2258,Z5471,Z2258,Z2258⟩,⟨Z3424,(R (R Z6442 u52 52) u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,Z6773,(R u65 Z30 65)⟩,⟨Z778,Z4486,Z7656,Z778⟩,⟨Z1729,(R (R Z5183 u84 84) u117 117),Z1729,Z1729⟩,⟨(R u127 Z2443 127),(R Z5639 u117 117),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R Z271 u14 14),Z3877,Z6906,(R Z271 u14 14)⟩,⟨(R Z968 u84 84),Z4667,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,(R Z5273 u117 117),Z1919,Z1919⟩,⟨Z2740,Z5777,Z2740,Z2740⟩⟩,⟨⟨Z440,(R Z4170 u84 84),(R (R Z7161 u52 52) u116 116),Z440⟩,⟨Z1184,(R Z4819 u93 93),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5378 u90 90) u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3205 126),Z6179,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z587,(R Z4316 u93 93),(R Z7446 u28 28),Z587⟩,⟨(R Z1470 u30 30),(R (R Z5081 u84 84) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2279,(R Z5513 u93 93),Z2279,Z2279⟩,⟨Z3472,Z6502,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R Z6796 u28 28),(R u65 Z62 65)⟩,⟨Z809,Z4528,Z7719,Z809⟩,⟨Z1758,Z5209,Z1758,Z1758⟩,⟨(R u104 Z2498 104),(R Z5668 u117 117),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3988 u90 90),Z6965,(R u71 Z318 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4753 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z1954 104),(R Z5314 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z5841,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R Z490 u90 90),Z4208,Z7227,(R Z490 u90 90)⟩,⟨(R u57 Z1239 57),Z4843,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,(R Z5418 u93 93),Z2164,Z2164⟩,⟨Z3323,(R Z6254 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z629 78),(R Z4371 u93 93),Z7505,(R u78 Z629 78)⟩,⟨(R u127 Z1586 127),(R (R Z5103 u84 84) u93 93),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2316,(R Z5537 u93 93),Z2316,Z2316⟩,⟨Z3528,Z6586,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3784,Z6823,(R u71 (R u65 Z125 65) 71)⟩,⟨Z869,Z4568,(R (R (R Z7764 u28 28) u52 52) u116 116),Z869⟩,⟨(R u107 Z1796 107),(R Z5229 u93 93),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2581 u52 52),(R Z5703 u117 117),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4019,(R (R Z7014 u52 52) u116 116),(R u7 Z336 7)⟩,⟨Z1110,Z4773,Z1110,Z1110⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5334 u90 90) u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2951 121),(R Z5990 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4256 u90 90),Z7277,(R u107 Z532 107)⟩,⟨Z1341,Z4877,Z1341,Z1341⟩,⟨(R u107 Z2224 107),Z5446,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3373,Z6367,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z695 78),(R Z4403 u93 93),(R (R Z7544 u52 52) u116 116),(R u78 Z695 78)⟩,⟨Z1638,(R Z5125 u84 84),Z1638,Z1638⟩,⟨(R u62 Z2360 62),(R Z5570 u93 93),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3589,(R (R Z6710 u52 52) u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z6748,(R u1 Z18 1)⟩,⟨(R u71 Z736 71),(R Z4456 u117 117),(R (R Z7628 u52 52) u116 116),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5155 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,Z5612,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R (R Z6861 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z922,Z4643,Z922,Z922⟩,⟨(R u104 Z1862 104),Z5256,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2652,(R Z5748 u117 117),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4136 u84 84) u93 93),Z7103,(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z4801,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5361 u90 90),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6114,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z575,(R Z4290 u90 90),(R (R Z7375 u52 52) u116 116),Z575⟩,⟨Z1426,(R Z5066 u84 84),Z1426,Z1426⟩,⟨Z2262,(R Z5484 u117 117),Z2262,Z2262⟩,⟨Z3430,(R Z6454 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z6781,(R u65 Z34 65)⟩,⟨(R u78 Z785 78),Z4494,(R (R Z7683 u52 52) u116 116),(R u78 Z785 78)⟩,⟨Z1740,(R (R Z5194 u90 90) u93 93),Z1740,Z1740⟩,⟨Z2458,(R Z5648 u117 117),Z2458,Z2458⟩⟩,⟨⟨(R u78 Z291 78),Z3895,Z6918,(R u78 Z291 78)⟩,⟨Z976,Z4686,Z976,Z976⟩,⟨(R Z1923 u117 117),Z5287,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2745,Z5817,Z2745,Z2745⟩⟩,⟨⟨Z456,(R Z4182 u84 84),Z7177,Z456⟩,⟨(R Z1205 u56 56),(R Z4824 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2136,(R Z5392 u90 90),Z2136,Z2136⟩,⟨(R u127 Z3257 127),Z6191,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z591,Z4326,Z7465,Z591⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5088 u84 84) u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2283,(R Z5521 u93 93),Z2283,Z2283⟩,⟨Z3500,(R (R Z6526 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R (R Z6804 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R Z4539 u117 117),(R Z7735 u28 28),(R u1 Z823 1)⟩,⟨Z1762,Z5214,Z1762,Z1762⟩,⟨(R u57 Z2512 57),Z5682,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3995 u93 93),Z6978,(R u71 Z322 71)⟩,⟨Z1077,(R Z4757 u84 84),Z1077,Z1077⟩,⟨(R u104 Z1963 104),(R Z5319 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z5855,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z514,Z4226,Z7242,Z514⟩,⟨(R u57 Z1248 57),Z4849,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2175,(R Z5424 u93 93),Z2175,Z2175⟩,⟨Z3327,Z6298,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z680 78),(R Z4378 u93 93),(R Z7512 u28 28),(R u78 Z680 78)⟩,⟨(R u127 Z1598 127),(R (R Z5109 u84 84) u93 93),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2334,(R Z5544 u93 93),Z2334,Z2334⟩,⟨Z3547,Z6614,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z155,Z3792,Z6831,Z155⟩,⟨Z879,(R Z4575 u117 117),(R (R Z7774 u52 52) u116 116),Z879⟩,⟨Z1814,Z5235,Z1814,Z1814⟩,⟨(R Z2586 u52 52),Z5712,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4024,Z7039,(R u7 Z342 7)⟩,⟨Z1119,Z4779,Z1119,Z1119⟩,⟨(R u71 Z2019 71),(R Z5340 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6006,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z546,(R Z4263 u90 90),Z7303,Z546⟩,⟨(R Z1364 u28 28),(R Z4885 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),Z5454,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3380,Z6386,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z701 78),(R Z4414 u93 93),Z7567,(R u78 Z701 78)⟩,⟨Z1646,(R Z5131 u84 84),Z1646,Z1646⟩,⟨(R u126 Z2377 126),(R (R Z5582 u93 93) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3595,Z6718,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R Z6754 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z745 71),Z4469,Z7639,(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z5170 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5626,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R (R Z6872 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z932,Z4654,Z932,Z932⟩,⟨Z1874,Z5262,Z1874,Z1874⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z5764 u117 117),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4146 u84 84),(R (R Z7126 u52 52) u116 116),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z4806,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z5367 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z6130 u28 28),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z579,(R Z4295 u90 90),(R (R Z7393 u52 52) u116 116),Z579⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5071 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2271 107),(R Z5490 u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3443,Z6478,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,Z6785,(R u1 Z38 1)⟩,⟨Z794,Z4508,(R Z7696 u28 28),Z794⟩,⟨Z1746,(R Z5198 u90 90),Z1746,Z1746⟩,⟨(R (R Z2478 u40 40) u64 64),Z5657,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3947,Z6935,(R u7 Z304 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4696 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1931,Z5293,Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z5823,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4192 u90 90),(R (R Z7200 u52 52) u116 116),(R Z466 u14 14)⟩,⟨(R u120 Z1212 120),Z4832,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2147,(R Z5398 u90 90),Z2147,Z2147⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z6226 u52 52) u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z595,Z4338,Z7489,Z595⟩,⟨Z1555,(R Z5092 u84 84),Z1555,Z1555⟩,⟨Z2287,(R Z5526 u93 93),Z2287,Z2287⟩,⟨Z3509,(R Z6542 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,Z6809,(R u65 Z70 65)⟩,⟨(R u65 Z847 65),Z4548,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z847 65)⟩,⟨Z1768,(R Z5218 u117 117),Z1768,Z1768⟩,⟨(R u121 Z2535 121),Z5688,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4000,Z6988,(R u71 Z327 71)⟩,⟨Z1086,(R Z4762 u84 84),Z1086,Z1086⟩,⟨(R u7 Z1990 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z5958,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4235,(R Z7249 u28 28),(R Z519 u43 43)⟩,⟨(R u121 Z1276 121),Z4857,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,Z5433,Z2186,Z2186⟩,⟨Z3339,Z6314,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z684 78),(R Z4383 u93 93),Z7516,(R u78 Z684 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5115 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2344 u125 125),(R Z5559 u93 93),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3566,Z6638,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z161,Z3806,(R (R Z6837 u52 52) u116 116),Z161⟩,⟨Z888,Z4584,(R (R Z7806 u52 52) u116 116),Z888⟩,⟨Z1827,Z5240,Z1827,Z1827⟩,⟨(R Z2611 u118 118),Z5726,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4035 u117 117),(R (R Z7051 u52 52) u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1127 u118 118),(R (R Z4785 u90 90) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u104 Z2058 104),(R Z5345 u90 90),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6026,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z551,(R Z4268 u90 90),Z7314,Z551⟩,⟨Z1370,Z4892,Z1370,Z1370⟩,⟨(R (R u107 Z2240 107) u123 123),Z5459,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3386,Z6399,Z3386,Z3386⟩⟩,⟨⟨Z705,Z4424,Z7581,Z705⟩,⟨(R Z1656 u128 128),(R Z5136 u84 84),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u126 Z2386 126),Z5592,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,Z6724,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35033 ok35033)
