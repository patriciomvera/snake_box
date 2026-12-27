import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s38876 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 130851279847436) (lf 90117)) (node (lf 10805829789) (lf 128649974513671) (lf 10805829789) (lf 10805829789)) (node (lf 98530627489893313900199942) (lf 8265105209906579554348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132901) (lf 8855464099248444571744) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 352267) (lf 3260743) (lf 93468823470106) (lf 352267)) (node (lf 57727649128457) (lf 1035913683047612444) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970471896088716) (lf 1053942375477100598) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132506789388489) (lf 1130491477466808342) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161207443) (lf 3416479) (lf 1044936279760633894) (lf 14161207443)) (node (lf 26941055115281) (lf 8412724189696705167388) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804653068487) (lf 954873077803057216) (lf 135804653068487) (lf 135804653068487)) (node (lf 131407411994831) (lf 1130525563669954602) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269787) (lf 100059450884107) (lf 1044957171689521246) (lf 1269787)) (node (lf 4362575917) (lf 117653784674344) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 9150593976835685220424) (lf 1826911) (lf 1826911)) (node (lf 1693419988264583272) (lf 8560036922513145774088) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1138823) (lf 3211553) (lf 108861583835156) (lf 1138823)) (node (lf 12013838499) (lf 1008916277022687304) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 8634112148975479734316) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118569510) (lf 138000118751274) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11610988677) (lf 3424599) (lf 118757591285786) (lf 11610988677)) (node (lf 1053936882281627786) (lf 7379517370382741323804) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728595) (lf 125351036977210) (lf 1728595) (lf 1728595)) (node (lf 13355938164705535475786) (lf 1130500273828397082) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 14295474325) (lf 819740903416971292) (lf 999900283755282474) (lf 14295474325)) (node (lf 131953275011216) (lf 1026915279751708712) (lf 131953275011216) (lf 131953275011216)) (node (lf 53332287332425) (lf 1117009263874179136) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507057856689) (lf 138004682702958) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18143888236565) (lf 1116992771199516683) (lf 8191327255104513048646) (lf 18143888236565)) (node (lf 1597507) (lf 1117019159478976552) (lf 1597507) (lf 1597507)) (node (lf 123160269275294) (lf 1026937269984641108) (lf 123160269275294) (lf 123160269275294)) (node (lf 761917) (lf 8781541966586139164680) (lf 761917) (lf 761917)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 828753600967917590) (lf 1409392645)) (node (lf 11611185285) (lf 1008923973335646294) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125705) (lf 900819985864589366) (lf 119310502125705) (lf 119310502125705)) (node (lf 8781695141208057757862) (lf 1130514566271811592) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433739) (lf 3424613) (lf 1044936279357980704) (lf 1433739)) (node (lf 95119232770189) (lf 900805692213428252) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995510293) (lf 1008922871206674490) (lf 51132995510293) (lf 51132995510293)) (node (lf 7315742765) (lf 16845635616) (lf 7315742765) (lf 7315742765))) (node (node (lf 12282224791) (lf 9328607272) (lf 107763951239216) (lf 12282224791)) (node (lf 12349374612) (lf 109955995090984) (lf 12349374612) (lf 12349374612)) (node (lf 136904298930389) (lf 1053965465221333056) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023651) (lf 16846094424) (lf 2023651) (lf 2023651))) (node (node (lf 720662262378037388) (lf 126452897726522) (lf 8781695132953935151192) (lf 720662262378037388)) (node (lf 46734143692867) (lf 900814488306401324) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709890961569) (lf 8855491114249139077204) (lf 123709890961569) (lf 123709890961569)) (node (lf 141303889133792) (lf 8191048000041778364428) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 581639) (lf 3244351) (lf 8781541974282720559126) (lf 581639)) (node (lf 100617059360931) (lf 1080989264223535204) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291233317385788735498) (lf 8855337975369133785142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454227529) (lf 16845471756) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731940489) (lf 3457393) (lf 891813892295540772) (lf 9731940489)) (node (lf 7449468971) (lf 7896161312436369653788) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 136347495645242) (lf 1761367) (lf 1761367)) (node (lf 7584211051) (lf 1130496976098770982) (lf 7584211051) (lf 7584211051))) (node (node (lf 10805747849) (lf 136348502523944) (lf 972885284000301124) (lf 10805747849)) (node (lf 9076626847213796245654) (lf 128649974513704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955625000986) (lf 8412670170690432434248) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 8121147479) (lf 6125012661583527231496) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805829787) (lf 116557561364544) (lf 10805829787) (lf 10805829787)) (node (lf 125908377215173) (lf 1053936877918748716) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 8855491115348650704982) (lf 15369789635) (lf 15369789635)) (node (lf 3178765) (lf 8781415867995595816972) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3293463) (lf 7453178241490100633620) (lf 155659)) (node (lf 15100813469) (lf 131950455947328) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 9150548925446248644652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1044961022799544484) (lf 9150666047623862812768) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1400971) (lf 3162443) (lf 882806692369694746) (lf 1400971)) (node (lf 10920940892388331913224) (lf 774704901707366428) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6375989323) (lf 8486511180285328752694) (lf 6375989323) (lf 6375989323)) (node (lf 1080992019110461640) (lf 1130500273559961622) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1220629) (lf 3539325) (lf 108862791794726) (lf 1220629)) (node (lf 62125695639569) (lf 8486529180390187106332) (lf 62125695639569) (lf 62125695639569)) (node (lf 8191327264458147414166) (lf 1026930672914726976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1080995317913600174) (lf 138001058758704) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 50031738724379) (lf 100064886784054) (lf 118760409858116) (lf 50031738724379)) (node (lf 532539) (lf 123151745499176) (lf 532539) (lf 532539)) (node (lf 6510338135) (lf 8634112164368642523208) (lf 6510338135) (lf 6510338135)) (node (lf 141303956185305) (lf 96766150443016) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1204363) (lf 3178789) (lf 127553281785876) (lf 1204363)) (node (lf 15235080355) (lf 1080973871060746312) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 9150666019036560490540) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777063) (lf 138004682154094) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253969) (lf 3391835) (lf 8560262112390119358490) (lf 253969)) (node (lf 26941055131661) (lf 8264961085922410414108) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933395) (lf 136347495432250) (lf 5704933395) (lf 5704933395)) (node (lf 13355938164155175485482) (lf 1130514567479771162) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10537312389) (lf 85766202163211) (lf 8781541985277836836906) (lf 10537312389)) (node (lf 1499315) (lf 1116987273641295912) (lf 1499315) (lf 1499315)) (node (lf 12691900407449987498056) (lf 1035945568885194816) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1085498367919587504) (lf 1130525565414785092) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18143888187405) (lf 109960491499578) (lf 8781695123058330501190) (lf 18143888187405)) (node (lf 5033746499) (lf 819749694476828716) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051161) (lf 1117009263874228308) (lf 53332690051161) (lf 53332690051161)) (node (lf 2056413) (lf 127552476479496) (lf 2056413) (lf 2056413)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 8560054944608236683286) (lf 11074084997)) (node (lf 1026915284114751620) (lf 1035945568885194763) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 1008906378532094006) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 1130534357481406472) (lf 1908841) (lf 1908841))) (node (node (lf 1695879) (lf 3359079) (lf 8560181050895361425440) (lf 1695879)) (node (lf 792728653582860428) (lf 1008892084880932892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726246480931749908) (lf 1117009263874179130) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175177963) (lf 1130534359092019232) (lf 16175177963) (lf 16175177963))) (node (node (lf 118209782210711) (lf 9328656424) (lf 111062486171696) (lf 118209782210711)) (node (lf 30239992635415) (lf 125351036928040) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 1053967664244621376) (lf 16711885013) (lf 16711885013)) (node (lf 2056403) (lf 1130525566756962392) (lf 2056403) (lf 2056403))) (node (node (lf 990879889489035404) (lf 128649974464523) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042021381) (lf 1026915279751823404) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214564941984) (lf 1026938369496268886) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227907) (lf 90169349013516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1630343) (lf 3408193) (lf 127553416003606) (lf 1630343)) (node (lf 1035923583015338118) (lf 1117019160485757030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053955576127045770) (lf 8265096208204882935862) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 57731139051561) (lf 1130488178797658132) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11879456905) (lf 3252619) (lf 108862657576996) (lf 11879456905)) (node (lf 11879702699) (lf 8486457122796149047324) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 1080987063388209210) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584211023) (lf 1130512369261789222) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563844233) (lf 94562295316487) (lf 972886383511928902) (lf 14563844233)) (node (lf 16711622839) (lf 963880277192015912) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 9150539933640156676168) (lf 6510321755) (lf 6510321755)) (node (lf 7986798679) (lf 84671522357256) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966579355) (lf 6040322055) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 7896107278036934131756) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 1035951066443415642) (lf 15504007331) (lf 15504007331)) (node (lf 3293453) (lf 12349177868) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548883) (lf 3244315) (lf 90169885884436) (lf 548883)) (node (lf 1335331) (lf 136348502523968) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1053936877918961708) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616135) (lf 9150666049822886068324) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 3293515) (lf 1044936278955327514) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 7895981168451274506268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 8855464076158700388406) (lf 7449862223) (lf 7449862223)) (node (lf 1925227) (lf 16845553686) (lf 1925227) (lf 1925227))) (node (node (lf 1243039678521843716) (lf 3441023) (lf 122056931524646) (lf 1243039678521843716)) (node (lf 91882494649641645491159056) (lf 819749693805658152) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798001593970114710) (lf 1117002666804314176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856946281) (lf 1130522265537675312) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85232590957989897477251082) (lf 1008906378532012043) (lf 8191327254005001420868) (lf 85232590957989897477251082)) (node (lf 483383) (lf 1035951066443415592) (lf 483383) (lf 483383)) (node (lf 6376087639) (lf 9150666034429723279432) (lf 6376087639) (lf 6376087639)) (node (lf 1153058410315186392) (lf 12349145096) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1597587) (lf 3227943) (lf 84672461881366) (lf 1597587)) (node (lf 1351717) (lf 963886877818667092) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 963870381587251254) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526599) (lf 1130488177992351752) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 3539291) (lf 91270202834976) (lf 647215)) (node (lf 90671650296583557193433100) (lf 85766202408988) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14295916691) (lf 1008916274136809530) (lf 14295916691) (lf 14295916691)) (node (lf 9224444023324234498250) (lf 1130534358689366042) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 47832446984211) (lf 1053928084040663068) (lf 130853293113386) (lf 47832446984211)) (node (lf 12282388627) (lf 963870381587218472) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 123151745499200) (lf 14564384981) (lf 14564384981)) (node (lf 958515) (lf 1130525565549002822) (lf 958515) (lf 958515))) (node (node (lf 85837127663781805736280076) (lf 6040272907) (lf 8560262138778398425162) (lf 85837127663781805736280076)) (node (lf 15235326147) (lf 819749696221659180) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457348640) (lf 8855446078252865290324) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 140754267504860) (lf 828743704692031500) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 13221601413) (lf 3522861) (lf 891813891356016662) (lf 13221601413)) (node (lf 56628540153895) (lf 125353654517850) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560262138234951729288) (lf 1080963973643763766) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 57731273498665) (lf 1130491476795719692) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600842271574581133446) (lf 3391851) (lf 130852622024736) (lf 7600842271574581133446)) (node (lf 1062946280693858444) (lf 1080949679992602652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237829) (lf 1035945568885194810) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175177957) (lf 138001058660388) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416376981) (lf 9328869416) (lf 130853695766576) (lf 12416376981)) (node (lf 11437512780695877238806) (lf 136347495383080) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 1080990361923141696) (lf 16711885001) (lf 16711885001)) (node (lf 1728691) (lf 1071978764957499486) (lf 1728691) (lf 1728691))) (node (node (lf 270367) (lf 136347495383051) (lf 270367) (lf 270367)) (node (lf 117111478853827) (lf 1116987273641410604) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 8412724221582542372950) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 8191102043237306908684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 3522881) (lf 8781623039076013375510) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 1117024658312331376) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832722061) (lf 9150539923744552026166) (lf 14832722061) (lf 14832722061)) (node (lf 66527500509225) (lf 1130500273425743892) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1812111379) (lf 3449251) (lf 8781415882289246978086) (lf 1812111379)) (node (lf 16040452267) (lf 963856088204754972) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 1080989262411497530) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7449927759) (lf 1130525563401519142) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139169) (lf 900814492802809900) (lf 1044946176573243466) (lf 14564139169)) (node (lf 4094124059) (lf 1080973869248479272) (lf 4094124059) (lf 4094124059)) (node (lf 6510321693) (lf 8634040106774604464200) (lf 6510321693) (lf 6510321693)) (node (lf 16712130775) (lf 87970057289736) (lf 16712130775) (lf 16712130775))) (node (node (lf 35736342749213) (lf 123154362794048) (lf 35736342749213) (lf 35736342749213)) (node (lf 1630279) (lf 954857685043019820) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 1080989262411497562) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260687) (lf 7453376395475658784780) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 93468420816916) (lf 1138821)) (node (lf 3422904355) (lf 963880280480464968) (lf 3422904355) (lf 3422904355)) (node (lf 8486466154191170060422) (lf 8855446056262632734764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 65427854647335) (lf 9150666053121420951658) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10537279629) (lf 3424597) (lf 108861986488346) (lf 10537279629)) (node (lf 129204227498147) (lf 8486276978811053899804) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 116553870213178) (lf 14966972615) (lf 14966972615)) (node (lf 61030076801099) (lf 1130491477735243802) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10537312403) (lf 9060024331) (lf 8781623047872106397734) (lf 10537312403)) (node (lf 131953275027628) (lf 954857684640038952) (lf 131953275027628) (lf 131953275027628)) (node (lf 66526426882133) (lf 1026937269984591936) (lf 66526426882133) (lf 66526426882133)) (node (lf 1657386792527921200) (lf 138002266783818) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 86871888846986) (lf 1035927979182309430) (lf 118760544075846) (lf 86871888846986)) (node (lf 450591) (lf 1053967664244621352) (lf 450591) (lf 450591)) (node (lf 123710025162911) (lf 8634040113371674230868) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058409375531192) (lf 107761266884616) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 872488965) (lf 3424553) (lf 8191075027137100775446) (lf 872488965)) (node (lf 10773348921001831055364) (lf 1053958870366240852) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119310502125765) (lf 1035927976698921014) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143297191) (lf 1130496974085505032) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 3490145) (lf 891813892027105312) (lf 1302673)) (node (lf 90673421238057828838834188) (lf 1008892084880883740) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1744981) (lf 1080973869248479290) (lf 1744981) (lf 1744981)) (node (lf 9224444022773874507946) (lf 1130500274231050272) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10256777044239291965446) (lf 94567328481320) (lf 999900284157935664) (lf 10256777044239291965446)) (node (lf 12349489316) (lf 1035927976698888232) (lf 12349489316) (lf 12349489316)) (node (lf 136903762043081) (lf 131948912263232) (lf 136903762043081) (lf 136903762043081)) (node (lf 811059) (lf 1130522267282505802) (lf 811059) (lf 811059))) (node (node (lf 86322065875085) (lf 123151745237003) (lf 127558247841886) (lf 86322065875085)) (node (lf 14161633475) (lf 8633895976193365557292) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 8855464092651374805076) (lf 123710025212065) (lf 123710025212065)) (node (lf 210014640652382) (lf 6272586616372495335436) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1105927) (lf 3309873) (lf 7305793441184017317910) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 1080987063388209163) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 900819987072614454) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755017) (lf 1130500272888872972) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473613) (lf 3285391) (lf 6494019616045590200356) (lf 3288473613)) (node (lf 401455) (lf 900805693421453340) (lf 401455) (lf 401455)) (node (lf 990910679573217428) (lf 125351037190202) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 15906676909) (lf 16845668388) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563942551) (lf 125353654517800) (lf 8781650074967428808752) (lf 14563942551)) (node (lf 135801968320663) (lf 6040322088) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905995) (lf 1117024657037197376) (lf 52232909905995) (lf 52232909905995)) (node (lf 958549) (lf 76974940848136) (lf 958549) (lf 958549))) (node (node (lf 6375596059) (lf 109960491499584) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 94564040310828) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 9150593984532266614870) (lf 6913024067) (lf 6913024067)) (node (lf 3211529) (lf 7453250294686092181516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900799099506311300) (lf 3342661) (lf 8191075029336124031002) (lf 900799099506311300)) (node (lf 57727649128487) (lf 85766202261532) (lf 57727649128487) (lf 57727649128487)) (node (lf 129757137682628) (lf 8855401025763917086774) (lf 129757137682628) (lf 129757137682628)) (node (lf 136905372803303) (lf 16845537300) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013707411) (lf 3187075) (lf 909828290939273254) (lf 12013707411)) (node (lf 26941189365801) (lf 1026906483659063324) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441649815) (lf 1117019159478976570) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192090831) (lf 138001058709546) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972878685320429716) (lf 1080958477897957420) (lf 15973417070) (lf 972878685320429716)) (node (lf 11584825526706189451290) (lf 1026937269984591912) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101304989) (lf 1053952271081750600) (lf 15101304989) (lf 15101304989)) (node (lf 16577650871) (lf 828753600028393480) (lf 16577650871) (lf 16577650871))) (node (node (lf 10625612834976808796176) (lf 125353654517824) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630151028807) (lf 8634031084182186917932) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 1080992560946430042) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 8781559983183671934988) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 8781650055176219508748) (lf 155653)) (node (lf 123705863954589) (lf 128651921014848) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 8412679162496524402732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 8634112177562782056544) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 614411) (lf 3293511) (lf 8191120065332397817882) (lf 614411)) (node (lf 10920940892388331929636) (lf 1053928081825529884) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 129757137633420) (lf 1080963973643976758) (lf 129757137633420) (lf 129757137633420)) (node (lf 136904835899593) (lf 1130493676490096662) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013756563) (lf 3441021) (lf 1071957877524906022) (lf 12013756563)) (node (lf 62125695672361) (lf 8486511165991677591580) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 963880277192015936) (lf 122609976533143) (lf 122609976533143)) (node (lf 131407411994799) (lf 1130531061228175402) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 32437673631771) (lf 100064886734902) (lf 1071978769453793374) (lf 32437673631771)) (node (lf 4362575901) (lf 1026938369496236072) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 8486529204579442917448) (lf 53332690034775) (lf 53332690034775)) (node (lf 1693419988264583256) (lf 6494019600652427411464) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1204359) (lf 3244321) (lf 111060607123476) (lf 1204359)) (node (lf 15235063971) (lf 1035937874786959432) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 8855473077860397006892) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643271) (lf 138000521404464) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11611119757) (lf 3490135) (lf 122056126218266) (lf 11611119757)) (node (lf 1053937981793255562) (lf 7822239228152575868956) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839167571) (lf 126450682822714) (lf 5839167571) (lf 5839167571)) (node (lf 13355938164705535475754) (lf 138001058578458) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1220741) (lf 85765799510027) (lf 1044936280029069354) (lf 1220741)) (node (lf 1466419) (lf 1035922479140667432) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 117653784674368) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303419314353) (lf 1130514570298343492) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 18143888236557) (lf 1116992772475125814) (lf 8560262136579375169606) (lf 18143888236557)) (node (lf 4765294659) (lf 1080992560946429992) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 1035944469373599828) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 1711431637323710524) (lf 111059801817096) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 91269531746326) (lf 4630683653)) (node (lf 15369347237) (lf 1008923973604081750) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147913) (lf 954863182198341686) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076843046387410583718) (lf 16845438984) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695883) (lf 3457381) (lf 1071957877122252832) (lf 1695883)) (node (lf 97318390243469) (lf 954848888547180572) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 1026937269984591930) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194661) (lf 1130522264463933472) (lf 7584194661) (lf 7584194661))) (node (node (lf 14429708439) (lf 4295294983) (lf 7969876242132420296752) (lf 14429708439)) (node (lf 1499191) (lf 116553870164008) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 1080987063388209216) (lf 15101272277) (lf 15101272277)) (node (lf 2023635) (lf 16846143582) (lf 2023635) (lf 2023635))) (node (node (lf 990879889489084564) (lf 126450682773515) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021443) (lf 954857684640153644) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214564942040) (lf 9150639019429028773972) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 8781343810401557757964) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122439) (lf 3277119) (lf 111060741341206) (lf 1122439)) (node (lf 127005875298467) (lf 1117018061242564708) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 9150485880549023481910) (lf 13893198019) (lf 13893198019)) (node (lf 62129454227497) (lf 1130525561656688652) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10805715085) (lf 3482023) (lf 12349374500) (lf 10805715085)) (node (lf 385063) (lf 954848888949997596) (lf 385063) (lf 385063)) (node (lf 52232775721031) (lf 1026943867054456890) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856929871) (lf 1130500274633703462) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12416458901) (lf 136348770959400) (lf 999906881764573252) (lf 12416458901)) (node (lf 1107986675685179542) (lf 131948912050216) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765570287955624935450) (lf 8486457146985404858440) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 8121147447) (lf 828747002958528520) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829783) (lf 117656804573248) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853765) (lf 1080958476085624876) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 9150639020528540401750) (lf 15369789603) (lf 15369789603)) (node (lf 3195149) (lf 96766418878476) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3326231) (lf 84672327663636) (lf 286731)) (node (lf 123705863938193) (lf 131948912050187) (lf 123705863938193) (lf 123705863938193)) (node (lf 118210990497987) (lf 1008900880974168108) (lf 118210990497987) (lf 118210990497987)) (node (lf 1062975421309026468) (lf 8855473108646722584676) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1663115) (lf 3195211) (lf 909828290133966874) (lf 1663115)) (node (lf 1400875) (lf 774704902110019612) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 8855446061760190873654) (lf 7449731147) (lf 7449731147)) (node (lf 1117020816129425608) (lf 138001058545686) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1243008891726479364) (lf 3359103) (lf 7969885243834116915238) (lf 1243008891726479364)) (node (lf 91880723694654925561987088) (lf 8634103132980131954716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571222) (lf 1035937872303685696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1080995317645164718) (lf 1130512369932877872) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 50031738707987) (lf 900819990092513334) (lf 122058944790596) (lf 50031738707987)) (node (lf 532535) (lf 126450683035688) (lf 532535) (lf 532535)) (node (lf 53332690001951) (lf 8855473093253559795784) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956185273) (lf 882806691161735176) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1335435) (lf 3195173) (lf 130851816718356) (lf 1335435)) (node (lf 12013887651) (lf 1117002667811340360) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 100059853570102) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805324288199) (lf 1130480481410842632) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647185) (lf 3440987) (lf 8781650062872800903194) (lf 647185)) (node (lf 59926672416811) (lf 8412535038512355262492) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107619411) (lf 954873077803057210) (lf 6107619411) (lf 6107619411)) (node (lf 130307900137643) (lf 16845586458) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14295474325) (lf 954848891969896476) (lf 8560199070791429079082) (lf 14295474325)) (node (lf 1466531) (lf 100059450884136) (lf 1466531) (lf 1466531)) (node (lf 123709622509781) (lf 1053959967663112256) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153054011731837104) (lf 1130534361507938372) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 33537319477269) (lf 116553870163979) (lf 118760812511306) (lf 33537319477269)) (node (lf 13356277955) (lf 7379517379178834346028) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 8412724220483030745172) (lf 53332690018337) (lf 53332690018337)) (node (lf 2105581) (lf 130851011411976) (lf 2105581) (lf 2105581)))) (node (node (node (lf 13221568645) (lf 3440941) (lf 828759098526138390) (lf 13221568645)) (node (lf 1368103) (lf 1053959969877868630) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258756) (lf 1026920777310011446) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129454243941) (lf 1130484879725854732) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433759) (lf 3424615) (lf 111061412429856) (lf 1433759)) (node (lf 1062946280693907620) (lf 1026906483658850332) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102762974726248130400518164) (lf 117653784674362) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 15906726117) (lf 1130494776941264932) (lf 15906726117) (lf 15906726117))) (node (node (lf 7896026205551422750854) (lf 109960491499560) (lf 118759067680816) (lf 7896026205551422750854)) (node (lf 3691307031) (lf 126450682773544) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930377) (lf 1080989262411497536) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056371) (lf 1130534362850115672) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 128652189450298) (lf 1302559) (lf 1302559)) (node (lf 11953868501719538221060) (lf 1035922479140782124) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1153045214564909216) (lf 1035945568885227606) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3252619) (lf 8560027917512914272268) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3440961) (lf 130851950936086) (lf 1122313)) (node (lf 1035927981061849222) (lf 1117019160754192486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832722117) (lf 8412670160794827784246) (lf 14832722117) (lf 14832722117)) (node (lf 66528037642313) (lf 1130491477332590612) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879587985) (lf 3375481) (lf 118758262374436) (lf 11879587985)) (node (lf 11879702695) (lf 8634031075386093895708) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1117015860944044090) (lf 52232641372183) (lf 52232641372183)) (node (lf 7449960551) (lf 1130514568285077542) (lf 7449960551) (lf 7449960551))) (node (node (lf 14564139157) (lf 94562295316491) (lf 1044943977549987910) (lf 14564139157)) (node (lf 16711622839) (lf 1008916274136809512) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 963880277460566088) (lf 6241869909) (lf 6241869909)) (node (lf 7986798647) (lf 6125039683181291503624) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966579351) (lf 9060433984) (lf 14966579351) (lf 14966579351)) (node (lf 15369543813) (lf 8486403088396713525292) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 1053965465221333082) (lf 15772442819) (lf 15772442819)) (node (lf 3162383) (lf 1044936278015803404) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3277083) (lf 91269397528596) (lf 548899)) (node (lf 2617548835) (lf 136347495432203) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1080958476085837868) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616103) (lf 8855491124144743727206) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9887580933094851559428) (lf 3342667) (lf 1071957876719599642) (lf 9887580933094851559428)) (node (lf 90068884532267570048622602) (lf 774704903854850076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 8634112154473037873206) (lf 13893198023) (lf 13893198023)) (node (lf 61030211084363) (lf 1130522263792844822) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10537312403) (lf 3473791) (lf 127554489745446) (lf 10537312403)) (node (lf 132503030849709) (lf 94561892663336) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 963886874261880896) (lf 1777753) (lf 1777753)) (node (lf 62129856913457) (lf 1130525564072607792) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85232590957989897410068490) (lf 1008906381418037302) (lf 111063962566726) (lf 85232590957989897410068490)) (node (lf 483375) (lf 1053965465221333032) (lf 483375) (lf 483375)) (node (lf 6376054863) (lf 963886874530332756) (lf 6376054863) (lf 6376054863)) (node (lf 1153058410315186360) (lf 972878683709308936) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597603) (lf 3260711) (lf 8559982887014198624278) (lf 1597603)) (node (lf 55528357437477) (lf 1008922873824018516) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745161) (lf 100061598400566) (lf 57730333745161) (lf 57730333745161)) (node (lf 127008828350631) (lf 1130491476527284232) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 8560036935707285307424) (lf 81605370723245044590002182)) (node (lf 90673421238059478307651620) (lf 954848888547131420) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 1026930672914726970) (lf 14430134467) (lf 14430134467)) (node (lf 9224444023324234498218) (lf 1130493677161185312) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10256632915856606773254) (lf 1080949679992307723) (lf 8191327239711350259754) (lf 10256632915856606773254)) (node (lf 12416606357) (lf 100061598367784) (lf 12416606357) (lf 12416606357)) (node (lf 123709622509769) (lf 125351037190208) (lf 123709622509769) (lf 123709622509769)) (node (lf 974947) (lf 1130531063107223622) (lf 974947) (lf 974947))) (node (node (lf 85837127663780156267462668) (lf 9328869434) (lf 122060286967896) (lf 85837127663780156267462668)) (node (lf 13624729795) (lf 8264961094718503436332) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315872) (lf 9150593983432754987092) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 974959) (lf 81373255860236) (lf 974959) (lf 974959)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 12349259798) (lf 11074183301)) (node (lf 30239724199971) (lf 126452897726554) (lf 30239724199971) (lf 30239724199971)) (node (lf 1044953874296258696) (lf 1116992771199598646) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528037642343) (lf 1130493675819008012) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187857) (lf 3441003) (lf 8191327234213792120864) (lf 1187857)) (node (lf 1433647) (lf 1116978477548437532) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 1080981565829988410) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974509) (lf 1130511269615927332) (lf 1974509) (lf 1974509))) (node (node (lf 14563860629) (lf 123154362794024) (lf 8191327243009885143088) (lf 14563860629)) (node (lf 101717107957927) (lf 109955995140136) (lf 101717107957927) (lf 101717107957927)) (node (lf 9150593986187843240136) (lf 1117019159478976576) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1126035161941164210) (lf 1130534363252768862) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 6375612447) (lf 136348770959418) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 900814488306450476) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 8486511197877514797142) (lf 7181475939) (lf 7181475939)) (node (lf 3482023) (lf 6494019602851450667020) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 8781695096670051434518) (lf 9740205138888510980100)) (node (lf 22542605918217) (lf 774704900767809564) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906463885) (lf 963870381855916086) (lf 15906463885) (lf 15906463885)) (node (lf 132506789404901) (lf 1130511268542185492) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812127763) (lf 3473785) (lf 828759099599880230) (lf 1812127763)) (node (lf 16040452263) (lf 8265105201110486532124) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 1117018059967332410) (lf 119311441748167) (lf 119311441748167)) (node (lf 7449927727) (lf 1130531060959739942) (lf 7449927727) (lf 7449927727))) (node (node (lf 14564139145) (lf 94564040146955) (lf 14497022040) (lf 14564139145)) (node (lf 3959840811) (lf 1117002666804314152) (lf 3959840811) (lf 3959840811)) (node (lf 6241820701) (lf 8855401035659521736776) (lf 6241820701) (lf 6241820701)) (node (lf 16712130743) (lf 8560009900915381501960) (lf 16712130743) (lf 16712130743))) (node (node (lf 53328528793629) (lf 123151745286155) (lf 53328528793629) (lf 53328528793629)) (node (lf 47833655337027) (lf 8265096202707324796972) (lf 47833655337027) (lf 47833655337027)) (node (lf 107598678076773038304280644) (lf 1117018059967332442) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293455) (lf 108861046964236) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 96766955749396) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 109960223211592) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486466157489772093574) (lf 9150593961442522431532) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 137997837049864) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11611021453) (lf 3473749) (lf 111061009776666) (lf 11611021453)) (node (lf 783720904639398026) (lf 8855211860285916020764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 117653516058682) (lf 16040714439) (lf 16040714439)) (node (lf 61030076801067) (lf 1130493676758532122) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 117108525670547) (lf 9328607239) (lf 828759099868315690) (lf 117108525670547)) (node (lf 1080961229026328720) (lf 963864884028997672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348809) (lf 1035944469373550656) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419363561) (lf 2056376) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85772310036618) (lf 1080963973643681803) (lf 122059079008326) (lf 85772310036618)) (node (lf 11732417493144888000542) (lf 1080989262411497512) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 123160269340878) (lf 8855401042256591503444) (lf 123160269340878) (lf 123160269340878)) (node (lf 2056427) (lf 108860778528776) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3457321) (lf 8560009908611962896406) (lf 1409359877)) (node (lf 11611185315) (lf 1117009264881107028) (lf 11611185315) (lf 11611185315)) (node (lf 128106595147973) (lf 1053942375476838454) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805189808295) (lf 1130500272620437512) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 3514795) (lf 12349341728) (lf 1433745)) (node (lf 90673421238059478307602444) (lf 1026906483658801180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132995625029) (lf 1117002666804314170) (lf 51132995625029) (lf 51132995625029)) (node (lf 1941613) (lf 1130511269347491872) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546408279781031942) (lf 100059182333963) (lf 1044936280431722544) (lf 84023517546408279781031942)) (node (lf 12349489300) (lf 1080963973643681832) (lf 12349489300) (lf 12349489300)) (node (lf 14564384969) (lf 136347495645248) (lf 14564384969) (lf 14564384969)) (node (lf 679987) (lf 1130525565817438282) (lf 679987) (lf 679987))) (node (node (lf 121506572230797) (lf 123154631229498) (lf 130856782774366) (lf 121506572230797)) (node (lf 15235375299) (lf 8855256905078282829868) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490649) (lf 9150611997831264501844) (lf 141302345490649) (lf 141302345490649)) (node (lf 17249018097) (lf 828747003226963980) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 73735) (lf 3359031) (lf 107762206408726) (lf 73735)) (node (lf 88859811120682653817520134) (lf 1117015861950873696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979607107) (lf 8265042165009354391606) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500754985) (lf 1130511268005314572) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731785) (lf 3375473) (lf 8560054952304818077732) (lf 2214731785)) (node (lf 7449485359) (lf 8265042150715703230492) (lf 7449485359) (lf 7449485359)) (node (lf 972894631594852500) (lf 126450683035706) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1941677) (lf 1130525563267301412) (lf 1941677) (lf 1941677))) (node (node (lf 12416376969) (lf 126452897726504) (lf 891820490707484740) (lf 12416376969)) (node (lf 828762948696850582) (lf 123151745286184) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52232909840411) (lf 7896161336625625464904) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023543) (lf 81372987424776) (lf 2023543) (lf 2023543))) (node (node (lf 253975) (lf 116553870213127) (lf 253975) (lf 253975)) (node (lf 14295834821) (lf 1008900880973955116) (lf 14295834821) (lf 14295834821)) (node (lf 6913024035) (lf 8634103164865969160278) (lf 6913024035) (lf 6913024035)) (node (lf 3227913) (lf 7969759128750899150860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138699) (lf 3162439) (lf 828753601236353050) (lf 1138699)) (node (lf 57727112241161) (lf 954848888546983964) (lf 57727112241161) (lf 57727112241161)) (node (lf 120959836651660) (lf 1008906378532306998) (lf 120959836651660) (lf 120959836651660)) (node (lf 132506789404873) (lf 1130525562193559572) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161191059) (lf 3219847) (lf 12349390886) (lf 14161191059)) (node (lf 35737416622121) (lf 1053928081825939484) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631495) (lf 1080992560946430010) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192090799) (lf 1130512369530224682) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 972878684649324680) (lf 1116987274916986924) (lf 999917876880851032) (lf 972878684649324680)) (node (lf 4362575931) (lf 1035944469373550632) (lf 4362575931) (lf 4362575931)) (node (lf 1810645) (lf 1117002666804461640) (lf 1810645) (lf 1810645)) (node (lf 1117028512710705334) (lf 7305658325498614562824) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10625756950164884652048) (lf 126452897726528) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687899719) (lf 8855392013067104190508) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304034852) (lf 1117021358502264922) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227925) (lf 118756651761676) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3227927) (lf 82473304375316) (lf 286725)) (node (lf 15100813471) (lf 128649974513675) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821732469624815622) (lf 8486466138791496826924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062977070778040516) (lf 8855473106447699329120) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1155211) (lf 3342663) (lf 828759098794573850) (lf 1155211)) (node (lf 10920940888539839889416) (lf 1080949679992406044) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1695823) (lf 1116992771199811638) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 1130494776001740822) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161240211) (lf 3473789) (lf 7305793449980110340134) (lf 14161240211)) (node (lf 62126769446957) (lf 8634085118581622439964) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116066455) (lf 109957203165248) (lf 135804116066455) (lf 135804116066455)) (node (lf 1080995317913796814) (lf 1130534359763107882) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 32437539397651) (lf 100064618348598) (lf 1071984267011932264) (lf 32437539397651)) (node (lf 4094009373) (lf 1035945568885194792) (lf 4094009373) (lf 4094009373)) (node (lf 6510338139) (lf 8855464086054305038408) (lf 6510338139) (lf 6510338139)) (node (lf 1693419988130267224) (lf 7305676339897124077576) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1335431) (lf 3277089) (lf 118757188632596) (lf 1335431)) (node (lf 11476983971) (lf 1053952273028038728) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 9150620983040286703660) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643239) (lf 138002266234954) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6346382602072256233604) (lf 3227993) (lf 127553684439066) (lf 6346382602072256233604)) (node (lf 1417261) (lf 7896026204447548293148) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 128649974513722) (lf 6107603027) (lf 6107603027)) (node (lf 13355938164705535279146) (lf 1130511268944838682) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14295408773) (lf 85766202163207) (lf 1071957877793341482) (lf 14295408773)) (node (lf 3959873587) (lf 1053936877918584872) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 1008923970718318656) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153054011731837160) (lf 16845930564) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 33537319477275) (lf 4295442443) (lf 8781623065464292442182) (lf 33537319477275)) (node (lf 5033730115) (lf 1117024657037197352) (lf 5033730115) (lf 5033730115)) (node (lf 122609909481630) (lf 1053958868151517268) (lf 122609909481630) (lf 122609909481630)) (node (lf 2105595) (lf 118756383326216) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 8560036930209727168534) (lf 9463472261)) (node (lf 125905692565637) (lf 1026938372113596502) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502109321) (lf 963870381587300406) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 1130522262853320712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302663) (lf 3506533) (lf 107762877497376) (lf 1302663)) (node (lf 130304007577765) (lf 963856087936139292) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632852) (lf 1053958868151468090) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194605) (lf 1130525562998865952) (lf 7584194605) (lf 7584194605))) (node (node (lf 14429905047) (lf 9060220968) (lf 108863462883376) (lf 14429905047)) (node (lf 3691405351) (lf 6040272936) (lf 3691405351) (lf 3691405351)) (node (lf 136903762026697) (lf 1117015860944044096) (lf 136903762026697) (lf 136903762026697)) (node (lf 2023603) (lf 16846225512) (lf 2023603) (lf 2023603))) (node (node (lf 990879889489084556) (lf 126453166161978) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 94564040261676) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764448) (lf 9150666041026793046100) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3187075) (lf 828750301761896460) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 3309887) (lf 118757322850326) (lf 1237127)) (node (lf 127005875364007) (lf 1053968765970890854) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772278987) (lf 7896161326730020814902) (lf 15772278987) (lf 15772278987)) (node (lf 66527500738633) (lf 1130534357749841932) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456909) (lf 3359091) (lf 1071957877390688292) (lf 11879456909)) (node (lf 7449468967) (lf 8265096193911231774748) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 1035951066443415610) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856929839) (lf 138001058676774) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14563942549) (lf 94561892663307) (lf 1044942878038360132) (lf 14563942549)) (node (lf 1107986125593821334) (lf 136347495432232) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765561280206010400794) (lf 8634031099575349706824) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 974951) (lf 7305604282303086018568) (lf 974951) (lf 974951))) (node (node (lf 14966595743) (lf 117653516058635) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 1116987273641459756) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772475619) (lf 9150666042126304673878) (lf 15772475619) (lf 15772475619)) (node (lf 3244301) (lf 8560081960708442816524) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3162395) (lf 828750302298767380) (lf 548875)) (node (lf 15100813457) (lf 131950724382784) (lf 15100813457) (lf 15100813457)) (node (lf 127007083520195) (lf 1026915279752085548) (lf 127007083520195) (lf 127007083520195)) (node (lf 1062977070777794724) (lf 9150621013826612281444) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1155085) (lf 3244363) (lf 12349292570) (lf 1155085)) (node (lf 58827831877675) (lf 7379472334386467536924) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 9150593966940080570422) (lf 6375989319) (lf 6375989319)) (node (lf 1117024664621465800) (lf 1130512368188047382) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10182981046450943836164) (lf 3383707) (lf 8560181054193896308774) (lf 10182981046450943836164)) (node (lf 91882494582086001678942224) (lf 8855464061865049227292) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076770979996205891734) (lf 1053952271081603136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1076488969238724782) (lf 1130514568956166192) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85231410240267290920763402) (lf 963870384875814966) (lf 127556503011396) (lf 85231410240267290920763402)) (node (lf 532527) (lf 136347495645224) (lf 532527) (lf 532527)) (node (lf 6510338127) (lf 9150620998433449492552) (lf 6510338127) (lf 6510338127)) (node (lf 141303956054201) (lf 891813890416492552) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1597579) (lf 3162407) (lf 8560262109091584475156) (lf 1597579)) (node (lf 15235113123) (lf 1117002668079775816) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 900819985864540214) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805324288167) (lf 1130484879457419272) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 385055) (lf 3473755) (lf 90170691190816) (lf 385055)) (node (lf 24741897609229) (lf 8486322014807327686684) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 963880277192015930) (lf 14430150867) (lf 14430150867)) (node (lf 131407411765419) (lf 1130525562596212762) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14295408773) (lf 963856091224653852) (lf 118758665027626) (lf 14295408773)) (node (lf 1466515) (lf 100059853537320) (lf 1466515) (lf 1466515)) (node (lf 119311441764553) (lf 1080981565829988416) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153054011731804336) (lf 1130514570432561222) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 51129505521677) (lf 117653516009483) (lf 127556905664586) (lf 51129505521677)) (node (lf 13624713411) (lf 7822239236948668891180) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348696) (lf 8486511196778003169364) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2105565) (lf 8191327221019652587528) (lf 2105565) (lf 2105565)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 96767089967126) (lf 10000375941)) (node (lf 30239321546787) (lf 1080981567373705302) (lf 30239321546787) (lf 30239321546787)) (node (lf 972888033719779464) (lf 1035927976698970166) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500755045) (lf 1130485979237498892) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695903) (lf 3457383) (lf 118757993938976) (lf 1695903)) (node (lf 1062946280693907596) (lf 1035913683047809052) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 1008923970718318650) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941739) (lf 1130496975964553252) (lf 1941739) (lf 1941739))) (node (node (lf 10805764245) (lf 116557292929064) (lf 122057602613296) (lf 10805764245)) (node (lf 7986405415) (lf 128649974464552) (lf 7986405415) (lf 7986405415)) (node (lf 15101272265) (lf 1117018059967332416) (lf 15101272265) (lf 15101272265)) (node (lf 1859795) (lf 1044957167193227358) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 131948912001035) (lf 2214846491) (lf 2214846491)) (node (lf 11953940559313576148996) (lf 1053936877918699564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214430691488) (lf 1053959967663145046) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3260675) (lf 7453232280287582666764) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40134925950981) (lf 3473729) (lf 8191327228716233981974) (lf 40134925950981)) (node (lf 1035927981531652230) (lf 1080992562758418538) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906463941) (lf 8486457137089800208438) (lf 15906463941) (lf 15906463941)) (node (lf 66528037642281) (lf 1130494775867523092) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1204243) (lf 3408249) (lf 127554355527716) (lf 1204243)) (node (lf 16040468655) (lf 8855392004271011168284) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 1035953265466703930) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 61030076833871) (lf 16845684774) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12416458889) (lf 94567328645164) (lf 13557497930) (lf 12416458889)) (node (lf 2039993) (lf 1026930672914726952) (lf 2039993) (lf 2039993)) (node (lf 6241869853) (lf 8265105225299742343240) (lf 6241869853) (lf 6241869853)) (node (lf 7986667575) (lf 6493974564656153624584) (lf 7986667575) (lf 7986667575))) (node (node (lf 999887088878043286) (lf 6040322059) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377182341) (lf 9150485875051465343020) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 1080987063388209242) (lf 15772442787) (lf 15772442787)) (node (lf 3211535) (lf 1071957875780075532) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293467) (lf 8560036929110215540756) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 136348770959424) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 1116987273641672748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 9150639029324633423974) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887652990688889487364) (lf 3375445) (lf 7453367395972985421850) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 8264916049926136627228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 8855473083357955145782) (lf 14966972619) (lf 14966972619)) (node (lf 61030211084331) (lf 1130525562327777302) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1220755) (lf 3506559) (lf 8191327237512327004198) (lf 1220755)) (node (lf 132503030833297) (lf 94562295316520) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 116554273030208) (lf 53332287348821) (lf 53332287348821)) (node (lf 1657386792662171752) (lf 1130531061630828592) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 87421711769747) (lf 1026920777309929483) (lf 8191264204709729747014) (lf 87421711769747)) (node (lf 483359) (lf 1080987063388209192) (lf 483359) (lf 483359)) (node (lf 6376054815) (lf 8265105231896812109908) (lf 6376054815) (lf 6376054815)) (node (lf 1153058410315055288) (lf 999900281473581064) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 828750302432985110) (lf 7158066364012550996100)) (node (lf 10773096719422698307588) (lf 1008922874092453972) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99135754527523827993837576) (lf 1008906378532044854) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 135805726941383) (lf 1130493675550572552) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 3408225) (lf 96767761055776) (lf 1187979)) (node (lf 90673421184014633310388236) (lf 963856087936090140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430134419) (lf 1035937872303685690) (lf 14430134419) (lf 14430134419)) (node (lf 9224444023324234301610) (lf 1130494776672829472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777031044682629126) (lf 1116978478555529244) (lf 12349472816) (lf 10256777031044682629126)) (node (lf 12013838485) (lf 1008906378532012072) (lf 12013838485) (lf 12013838485)) (node (lf 136904298930391) (lf 126450683035712) (lf 136904298930391) (lf 136904298930391)) (node (lf 974931) (lf 1130534361642156102) (lf 974931) (lf 974931))) (node (node (lf 85837127663781805736230924) (lf 123151745236999) (lf 127557845188696) (lf 85837127663781805736230924)) (node (lf 14161600707) (lf 8412535047308448284716) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401323098144) (lf 8486529211176512684116) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 974943) (lf 82472767504396) (lf 974943) (lf 974943)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 1044936278686892054) (lf 13221666949)) (node (lf 56628540203047) (lf 128652189450330) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874296242312) (lf 7822320307239519846454) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129454243913) (lf 1130494775330652172) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1140957193) (lf 3457387) (lf 8781623044573571514400) (lf 1140957193)) (node (lf 3288719403) (lf 7822320292945868685340) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 1117010363385823290) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177901) (lf 1130512369127571492) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805764233) (lf 125353386082344) (lf 8560262124484747264048) (lf 10805764233)) (node (lf 101717107859607) (lf 116553870213160) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189259) (lf 1080992560946430016) (lf 52233044189259) (lf 52233044189259)) (node (lf 991349) (lf 1130534363923857512) (lf 991349) (lf 991349))) (node (node (lf 2080595991) (lf 109960223064128) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 954857684640202796) (lf 14295802051) (lf 14295802051)) (node (lf 6778806307) (lf 8634085150467459645526) (lf 6778806307) (lf 6778806307)) (node (lf 3514795) (lf 828755799320117260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 828750302701420570) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 819740897712603164) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832672909) (lf 8265105215404137693238) (lf 14832672909) (lf 14832672909)) (node (lf 136904835916005) (lf 1130512368053829652) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10134659219) (lf 3506553) (lf 96768163708966) (lf 10134659219)) (node (lf 1071953480082866342) (lf 8412679153700431380508) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122610110881991) (lf 1053968763756265530) (lf 122610110881991) (lf 122610110881991)) (node (lf 110620845065368920025317422) (lf 1130534359494672422) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 828750302433935496) (lf 1035922481624170540) (lf 14899675230) (lf 828750302433935496)) (node (lf 3959840795) (lf 963886874261880872) (lf 3959840795) (lf 3959840795)) (node (lf 15101305045) (lf 9150548940839411433544) (lf 15101305045) (lf 15101305045)) (node (lf 16577781975) (lf 90169080578056) (lf 16577781975) (lf 16577781975))) (node (node (lf 53328528777233) (lf 125353386082368) (lf 53328528777233) (lf 53328528777233)) (node (lf 56629748359235) (lf 8412670155297269645356) (lf 56629748359235) (lf 56629748359235)) (node (lf 107598678076773038304280612) (lf 1053968763756265562) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326223) (lf 8191246158425383026700) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 12349243412) (lf 1335429)) (node (lf 11208532131) (lf 109960491647048) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 8634103141776224976940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 137999045009434) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293049477) (lf 3490133) (lf 7969903251635556663322) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 819740897981153308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 6040322106) (lf 16040845519) (lf 16040845519)) (node (lf 61030076604459) (lf 1130494776270176282) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295408787) (lf 9060220939) (lf 8560081977201117233194) (lf 14295408787)) (node (lf 1080961229026328720) (lf 94564040146984) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769431) (lf 1053958868151468096) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507192074417) (lf 138003608961118) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86871821664394) (lf 1080963975456096310) (lf 127556637229126) (lf 86871821664394)) (node (lf 4362477601) (lf 1117018059967332392) (lf 4362477601) (lf 4362477601)) (node (lf 1008928926440472734) (lf 9150548947436481200212) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 893021) (lf 7969885227341442498568) (lf 893021) (lf 893021)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 7305649325995941199894) (lf 2483101701)) (node (lf 125905692565667) (lf 1117009265149542484) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1080963973643714614) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266394310) (lf 138001058430984) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695889) (lf 3375461) (lf 972878685319921696) (lf 1695889)) (node (lf 97318390292645) (lf 1080949679992553500) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076869) (lf 963886874261880890) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584194667) (lf 1130512368859136032) (lf 7584194667) (lf 7584194667))) (node (node (lf 12282159251) (lf 100064886702120) (lf 1071957878195994672) (lf 12282159251)) (node (lf 101167016476820) (lf 1116992771199516712) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711885015) (lf 1026943867054456896) (lf 16711885015) (lf 16711885015)) (node (lf 13651122103079349665842) (lf 1130531063375659082) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 88521223348365) (lf 125351036928011) (lf 130857453863016) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 9150404810258172526636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 8634112170965712289876) (lf 123710025179297) (lf 123710025179297)) (node (lf 17249018081) (lf 7453178237092054122508) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 188423) (lf 3391803) (lf 108861718052886) (lf 188423)) (node (lf 88859811120685952419553286) (lf 1117015862219309152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175256455500754599946) (lf 8486403093894271664182) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 57731273269289) (lf 1130512367516958732) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 3288473609) (lf 3408241) (lf 96768029491236) (lf 3288473609)) (node (lf 3154468903) (lf 8633977032190565351452) (lf 3154468903) (lf 3154468903)) (node (lf 990909030104334484) (lf 128649974726714) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1957999) (lf 1130531060825522212) (lf 1957999) (lf 1957999))) (node (node (lf 14563860617) (lf 126453166161960) (lf 909834889216999492) (lf 14563860617)) (node (lf 1107986675685277862) (lf 125351036977192) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 50033349713947) (lf 954873078205808712) (lf 50033349713947) (lf 50033349713947)) (node (lf 991351) (lf 7305586267904576503816) (lf 991351) (lf 991351))) (node (node (lf 6375596055) (lf 116557292929088) (lf 6375596055) (lf 6375596055)) (node (lf 15369576645) (lf 1026915279751872556) (lf 15369576645) (lf 15369576645)) (node (lf 15504023779) (lf 8855464093750886432854) (lf 15504023779) (lf 15504023779)) (node (lf 3260681) (lf 8191120057635816423436) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106507) (lf 3211591) (lf 6494019610548032061466) (lf 106507)) (node (lf 26940786647049) (lf 85767947091996) (lf 26940786647049) (lf 26940786647049)) (node (lf 129755929673868) (lf 1026920777310224438) (lf 129755929673868) (lf 129755929673868)) (node (lf 136904835915977) (lf 1130534358286712852) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403111059) (lf 3375485) (lf 972878685722574886) (lf 10403111059)) (node (lf 62125695688745) (lf 1080949679992815644) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631447) (lf 1117021358502264890) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192058063) (lf 1130514568553513002) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 972878685320429704) (lf 100059450884103) (lf 1044953873154637912) (lf 972878685320429704)) (node (lf 4094124077) (lf 1053958868151468072) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 8412724213885960978504) (lf 14832803997) (lf 14832803997)) (node (lf 2039929) (lf 91268592222216) (lf 2039929) (lf 2039929))) (node (node (lf 87046201075363972919820304) (lf 126450682822667) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687883331) (lf 9150539918246993887276) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108474425509) (lf 1117024657037197402) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277077) (lf 122055186694156) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 828747003763834900) (lf 548869)) (node (lf 10805813393) (lf 128652189450304) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768226848774) (lf 8634040091381441675308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062977070778040484) (lf 8855491120846208843872) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1269899) (lf 3457353) (lf 96767358402586) (lf 1269899)) (node (lf 10920940892388331929608) (lf 6715389547731715719196) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5302214727) (lf 8412724203990356328502) (lf 5302214727) (lf 5302214727)) (node (lf 1117024664621465828) (lf 1130496975025029142) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 107763280150566) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 8855446047466539712540) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571270) (lf 1008916274136809536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1080995317913796782) (lf 101166881873968) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 50029725442067) (lf 100059853537291) (lf 108864805060676) (lf 50029725442067)) (node (lf 4362559543) (lf 1080981565829988392) (lf 4362559543) (lf 4362559543)) (node (lf 53332690001999) (lf 9150611991234194735176) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905775325369) (lf 828759097586614280) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597575) (lf 3391779) (lf 122055723565076) (lf 1597575)) (node (lf 12013854883) (lf 1053952273296474184) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 8855491092258906521644) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777095) (lf 2056309) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 139275) (lf 3359067) (lf 130852219371546) (lf 139275)) (node (lf 26941055131685) (lf 819740900128636956) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933443) (lf 131948912050234) (lf 5704933443) (lf 5704933443)) (node (lf 13355929156955920744490) (lf 1130512368456482842) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1745045) (lf 85770967187484) (lf 108863060230186) (lf 1745045)) (node (lf 3691405331) (lf 1080958476085461032) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769417) (lf 1026938369496236096) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445818464107210014896) (lf 1130522266879852612) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 15944730714125) (lf 9328656442) (lf 8781650087062056714310) (lf 15944730714125)) (node (lf 6644342851) (lf 819749694074175532) (lf 6644342851) (lf 6644342851)) (node (lf 1843297) (lf 1080980466318393428) (lf 1843297) (lf 1843297)) (node (lf 2056429) (lf 122054918258696) (lf 2056429) (lf 2056429)))) (node (node (node (lf 10000343173) (lf 3375405) (lf 93468555034646) (lf 10000343173)) (node (lf 15369281669) (lf 1035945571099918422) (lf 15369281669) (lf 15369281669)) (node (lf 128106595131529) (lf 100061598449718) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870067985174806694) (lf 1130525561388253192) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 3539301) (lf 108862389141536) (lf 1433735)) (node (lf 130303739076749) (lf 85767947288604) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974708232082422267924) (lf 1080980466318344250) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7315693613) (lf 1130531060557086752) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782145171) (lf 4295294987) (lf 7969885249331675054128) (lf 118209782145171)) (node (lf 3691405335) (lf 123151745237032) (lf 3691405335) (lf 3691405335)) (node (lf 14564368585) (lf 1035953265466703936) (lf 14564368585) (lf 14564368585)) (node (lf 2056419) (lf 16846274670) (lf 2056419) (lf 2056419))) (node (node (lf 990878240020267148) (lf 128649974464519) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734143692805) (lf 1008900880973905964) (lf 46734143692805) (lf 46734143692805)) (node (lf 9445746397716005191840) (lf 1008923970718351446) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195139) (lf 87970325725196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3350935) (lf 122055857782806) (lf 1368199)) (node (lf 819750800901554310) (lf 1080990363735162982) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772246211) (lf 954863182601158710) (lf 15772246211) (lf 15772246211)) (node (lf 66527500738601) (lf 1130485979774369812) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715081) (lf 3391859) (lf 107763145932836) (lf 10805715081)) (node (lf 909359) (lf 8412670146501176623132) (lf 909359) (lf 909359)) (node (lf 48934106488855) (lf 1053965465221333050) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211047) (lf 1130511269750145062) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416360585) (lf 94567328596012) (lf 13289062470) (lf 12416360585)) (node (lf 1515703) (lf 954873077803057192) (lf 1515703) (lf 1515703)) (node (lf 1810525) (lf 8855392028460266979400) (lf 1810525) (lf 1810525)) (node (lf 974935) (lf 7453178234893030866952) (lf 974935) (lf 974935))) (node (node (lf 10671579287) (lf 117657073008704) (lf 10671579287) (lf 10671579287)) (node (lf 15369674949) (lf 7822320301741961707564) (lf 15369674949) (lf 15369674949)) (node (lf 15504007363) (lf 1026943867054456922) (lf 15504007363) (lf 15504007363)) (node (lf 3260685) (lf 909828289194442764) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286739) (lf 3195163) (lf 87970862596116) (lf 286739)) (node (lf 1008894837821505680) (lf 136347495432199) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127008023060679) (lf 1035922479141044268) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 8855491123045232099428) (lf 1892455) (lf 1892455))) (node (node (lf 24740152582149) (lf 3260747) (lf 972878684917268506) (lf 24740152582149)) (node (lf 90067113590792198824411146) (lf 7822194192156302082076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 8634103147273783115830) (lf 7449731143) (lf 7449731143)) (node (lf 1117024664621449416) (lf 1130514567211335702) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1243039678052057092) (lf 3408255) (lf 118758396592166) (lf 1243039678052057092)) (node (lf 91882494649641645491191824) (lf 8855473069064303984668) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061472918) (lf 1080973869248479296) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1974385) (lf 16845766704) (lf 1974385) (lf 1974385))) (node (node (lf 85232590831888008332066826) (lf 100061598367755) (lf 130855037943876) (lf 85232590831888008332066826)) (node (lf 3959873583) (lf 1026943867054456872) (lf 3959873583) (lf 3959873583)) (node (lf 6510338079) (lf 9150639012831959007304) (lf 6510338079) (lf 6510338079)) (node (lf 136904835801273) (lf 909828288926007304) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335443) (lf 3211559) (lf 5903651740395191353366) (lf 1335443)) (node (lf 8338730055520019054755) (lf 963886877550231636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 954863182198292534) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608413863) (lf 1130485978969063432) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647199) (lf 3490139) (lf 6494001599448057430048) (lf 647199)) (node (lf 26941055082509) (lf 8855256896282189807644) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 109957203165242) (lf 14295916739) (lf 14295916739)) (node (lf 129207851638955) (lf 1130531060154433562) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1237015) (lf 1026906486276390940) (lf 127554758180906) (lf 1237015)) (node (lf 12282388643) (lf 954863182198259752) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 1117010363385823296) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153054011597586608) (lf 16845946950) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 85837127663781805736280084) (lf 9060433978) (lf 130855440597066) (lf 85837127663781805736280084)) (node (lf 14161584323) (lf 7896026213243641315372) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517664) (lf 8634085149367948017748) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1941725) (lf 8781623031379431981064) (lf 1941725) (lf 1941725)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 8560081966206000955414) (lf 11074117765)) (node (lf 30239724216359) (lf 1117010364392734806) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044945627757707400) (lf 1053942375476887606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 57731273498697) (lf 1130488178260787212) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695919) (lf 3359083) (lf 127554087092256) (lf 1695919)) (node (lf 1062944631225090188) (lf 1053928081825726492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 1026938369496236090) (lf 117112149942421) (lf 117112149942421)) (node (lf 15906726061) (lf 1130500274499485732) (lf 15906726061) (lf 15906726061))) (node (node (lf 10134659209) (lf 117656804573224) (lf 127555160834096) (lf 10134659209)) (node (lf 7986405399) (lf 131948912001064) (lf 7986405399) (lf 7986405399)) (node (lf 16711950553) (lf 1053968763756265536) (lf 16711950553) (lf 16711950553)) (node (lf 1859763) (lf 1130531064717836382) (lf 1859763) (lf 1859763))) (node (node (lf 2214846487) (lf 131950724382778) (lf 2214846487) (lf 2214846487)) (node (lf 13490495683) (lf 1080958476085575724) (lf 13490495683) (lf 13490495683)) (node (lf 1859683) (lf 1080981565830021206) (lf 1859683) (lf 1859683)) (node (lf 3285391) (lf 91268860657676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 8560262110191096102934) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 1117021359777448042) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713357) (lf 8855392018564662329398) (lf 13624713357) (lf 13624713357)) (node (lf 62129453998121) (lf 1130496974890811412) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1543675923) (lf 3424633) (lf 7305676356389798494246) (lf 1543675923)) (node (lf 11745452199) (lf 9150539909450900865052) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1053967664244621370) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449960527) (lf 1130522264866586662) (lf 7449960527) (lf 7449960527))) (node (node (lf 14563942537) (lf 900814492534374444) (lf 999910180299456586) (lf 14563942537)) (node (lf 4094124075) (lf 1035937872303685672) (lf 4094124075) (lf 4094124075)) (node (lf 6510321749) (lf 8412679177889687191624) (lf 6510321749) (lf 6510321749)) (node (lf 16712130791) (lf 7305631303900850290696) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 9328869440) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 7896161321232462676012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1053967664244621402) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 107761535320076) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 6494019607249497178132) (lf 1106053)) (node (lf 2886000675) (lf 954873081225707592) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 8412724198492798189612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 9150666050922397696102) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940485) (lf 3391829) (lf 107762474844186) (lf 9731940485)) (node (lf 129204361732267) (lf 8412490002516081475612) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 109955995140154) (lf 16040714443) (lf 16040714443)) (node (lf 59930564976683) (lf 1130534358420930582) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14295408787) (lf 85770966892555) (lf 8560262118987189125158) (lf 14295408787)) (node (lf 97318457409680) (lf 900814488306286632) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106603593) (lf 1008922871206674496) (lf 48934106603593) (lf 48934106603593)) (node (lf 13577312605488510992432) (lf 1130534360165761072) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 711654513434574986) (lf 1035927978913873974) (lf 8781560015069509140550) (lf 711654513434574986)) (node (lf 450607) (lf 1035953265466703912) (lf 450607) (lf 450607)) (node (lf 123710025162959) (lf 8412679184486756958292) (lf 123710025162959) (lf 123710025162959)) (node (lf 1121531562716496056) (lf 1044936277747367944) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1089541) (lf 3408169) (lf 87970996813846) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1026937272601968724) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532535098123534344) (lf 1026920777309962294) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 135805726941351) (lf 1130494775062216712) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 3440993) (lf 8560081971703559094304) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 85767947239452) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 963886882651390098) (lf 1053952271081603130) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 9224435015574619766954) (lf 1130496975696117792) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10256777044238822162438) (lf 1116978478823964700) (lf 972878686393663536) (lf 10256777044238822162438)) (node (lf 12416491669) (lf 1026920777309929512) (lf 12416491669) (lf 12416491669)) (node (lf 15101272279) (lf 128649974726720) (lf 15101272279) (lf 15101272279)) (node (lf 811091) (lf 16845979722) (lf 811091) (lf 811091))) (node (node (lf 88521223397517) (lf 123154362794042) (lf 130856380121176) (lf 88521223397517)) (node (lf 15235342531) (lf 8486322023603420708908) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212121) (lf 8634103163766457532500) (lf 123710025212121) (lf 123710025212121)) (node (lf 909407) (lf 8781325796003048243212) (lf 909407) (lf 909407)))) (node (node (node (lf 13221798021) (lf 3260721) (lf 1071957876451164182) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 136348770959450) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 7896107283534492270646) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 1130496974353940492) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2214731789) (lf 3211631) (lf 91270471270436) (lf 2214731789)) (node (lf 3288719399) (lf 7896107269240841109532) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217476) (lf 123151745499194) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1941733) (lf 1130514568150859812) (lf 1941733) (lf 1941733))) (node (node (lf 12416458903) (lf 125351036780555) (lf 8781623053369664536624) (lf 12416458903)) (node (lf 135802102669479) (lf 117653516058664) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 1117021358502264896) (lf 51133398212635) (lf 51133398212635)) (node (lf 958565) (lf 6272523563778688778248) (lf 958565) (lf 958565))) (node (node (lf 253979) (lf 109955995140107) (lf 253979) (lf 253979)) (node (lf 15369543875) (lf 963864884029161516) (lf 15369543875) (lf 15369543875)) (node (lf 7181492323) (lf 8855446079352376918102) (lf 7181492323) (lf 7181492323)) (node (lf 3178761) (lf 7231889365801174908940) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13490069641) (lf 3195205) (lf 87971265249306) (lf 13490069641)) (node (lf 26940786663433) (lf 85765799608348) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906414733) (lf 8412679167994082541622) (lf 15906414733) (lf 15906414733)) (node (lf 128108608659657) (lf 1130514567077117972) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403094675) (lf 3539321) (lf 891813892429758502) (lf 10403094675)) (node (lf 1450033) (lf 8634040082585348653084) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1080990361923141690) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192090855) (lf 1130500274902138922) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 972865490509791368) (lf 1053936880133685292) (lf 15570763880) (lf 972865490509791368)) (node (lf 3959775259) (lf 116554273030184) (lf 3959775259) (lf 3959775259)) (node (lf 1843421) (lf 1008916274136957000) (lf 1843421) (lf 1843421)) (node (lf 16577781943) (lf 6272640657369000624136) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293661) (lf 125351036977163) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 8486457131592242069548) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678058756990325784612) (lf 1080990361923141722) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178773) (lf 8781541968785162420236) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 107762072190996) (lf 1597573)) (node (lf 11476967587) (lf 1008916276754251848) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8855464070661142249516) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 137999447662624) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10537246853) (lf 3359063) (lf 8191264180520473935898) (lf 10537246853)) (node (lf 1053937981860438154) (lf 819740898383806492) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1071978770998051014) (lf 123151745286202) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 58830516477995) (lf 1130496975293464602) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1286293) (lf 126452897726475) (lf 12349423658) (lf 1286293)) (node (lf 131953275027600) (lf 1008900880973791272) (lf 131953275027600) (lf 131953275027600)) (node (lf 66526426882121) (lf 1080980466318344256) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303419363505) (lf 138004280049768) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1286173) (lf 1116992772206690358) (lf 130855172161606) (lf 1286173)) (node (lf 1441187618913386528) (lf 1080990361923141672) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123160269340830) (lf 1008922871206723668) (lf 123160269340830) (lf 123160269340830)) (node (lf 892989) (lf 8560181037701221892104) (lf 892989) (lf 892989)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 90170020102166) (lf 4630585349)) (node (lf 15369281699) (lf 117656804606038) (lf 15369281699) (lf 15369281699)) (node (lf 128107668906183) (lf 1116992771199549494) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266394278) (lf 1130512367248523272) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302667) (lf 3391845) (lf 999900283084193824) (lf 1302667)) (node (lf 97318390292621) (lf 1116978477548388380) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 116554273030202) (lf 48933972254741) (lf 48933972254741)) (node (lf 7315742821) (lf 1130514567882424352) (lf 7315742821) (lf 7315742821))) (node (node (lf 14429642899) (lf 3892641803) (lf 7305793455477668479024) (lf 14429642899)) (node (lf 11946721428) (lf 4295442472) (lf 11946721428) (lf 11946721428)) (node (lf 123709622493385) (lf 1035951066443415616) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056439) (lf 1130534361910591562) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 125353654517818) (lf 8781650096957661364312) (lf 121506840682637)) (node (lf 1613893) (lf 94562295431212) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 8855473099850629562452) (lf 141302345490593) (lf 141302345490593)) (node (lf 17248952545) (lf 84671790792716) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 319495) (lf 3522875) (lf 7969885235038023893014) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1035953267949748324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 8633977046484216512566) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642341) (lf 1130514566540247052) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288604689) (lf 3441009) (lf 8560081973902582349860) (lf 3288604689)) (node (lf 385067) (lf 9150485866255372320796) (lf 385067) (lf 385067)) (node (lf 990910679573102740) (lf 131948912263226) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 62129856929895) (lf 1130534359360454692) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14564139159) (lf 131950724382760) (lf 13154844740) (lf 14564139159)) (node (lf 1107986675685277846) (lf 126450682822696) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12765570287955625001034) (lf 8265096218100487585864) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 8121147495) (lf 82472499068936) (lf 8121147495) (lf 8121147495))) (node (node (lf 778271) (lf 116553870213131) (lf 778271) (lf 778271)) (node (lf 13490495621) (lf 1035922479140831276) (lf 13490495621) (lf 13490495621)) (node (lf 15772459235) (lf 8855473100950141190230) (lf 15772459235) (lf 15772459235)) (node (lf 3293449) (lf 8560054939110678544396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 221195) (lf 3227975) (lf 828755800259641370) (lf 221195)) (node (lf 57727112224777) (lf 1008892084880736284) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137682572) (lf 1035927976699183158) (lf 129757137682572) (lf 129757137682572)) (node (lf 136905372803301) (lf 1130488178931875862) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013723795) (lf 3391869) (lf 999900283486847014) (lf 12013723795)) (node (lf 35737416605737) (lf 1116978477548650524) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211661586583) (lf 1117024657037197370) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192058031) (lf 16845717546) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972878685320413320) (lf 100064618299446) (lf 1071975470918910040) (lf 972878685320413320)) (node (lf 4094124061) (lf 1080980466318344232) (lf 4094124061) (lf 4094124061)) (node (lf 1810589) (lf 8634085142770878251080) (lf 1810589) (lf 1810589)) (node (lf 13872496543863466164312) (lf 7969741112153366380552) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10625756967207516225552) (lf 126453166161984) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687948871) (lf 963864884297777196) (lf 56630687948871) (lf 56630687948871)) (node (lf 125909316706469) (lf 8486529217773582450784) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326229) (lf 127552744914956) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p38876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcea9b6c5370b8d4dae3cd936d26d54dbe3cd936ea6e31e6c5e6838917c14dbe652936d87221e6c1c48c4ea6d70e2c61d53698f4a1e9c395536786221c3c38253658e1e1c1a9b1c0870f360a8414f802f019649ea9b0c1e1258d4d7e32691f2a527079c949535d810e03dc0dc819aa5af038c96b47f98ff223ec3ec535b9d3e1a74754459f8b3e38c29acc7a50f4e1e6c24e872f0e114d5e16a82d71dc14d5624e85a0a66b12342449334a6a709f4765528781c24c3a727c0b9017e4a1a725d35326aa392c0d08e4ea6ab06a40d18e68a6a739ac74c81a71ca14d4619b8e2ca69f3afc0e78e8ea69b04cc07980ef1cd14d2e02f87f1106602cc378825ea67f0a4405992b910794c9699f93251cad4d26247848b26523cda9a3c79b1dfa48f477d5345842e185c12f534391d220c29a0c1331d0d38d613882771c694cfe15782a91d994cf6411933b91d21f6a991c05f04ee4c8a997c0df265e3ad299cc69d1dd54cde3cd848b091e4cd6775923d1dd14cce10485a0a663017405992e502754cbe06e816d1c6d4cb627084eb0b4a3bc2995c3ad09054ca63cd923d1e5d4c9e06f80dd1c654c961538e52a64700ec03853219dd6185c796531f91f61f8a98ed28f06194c6e3cd8e9d1d52185c91e8ea6a3f31cf43d191f911c94c6679792f51e854c5e72e92f51cc54a862fa873d254222f298ac04f01494b7e96f930ea62723ec41e52e3a5c620c297ac49925e94c463f588f90fc14c3e042804501494c363cd86e119e94b7e3d48155029e070a416c6e118451f46245848f1e591f1641688350f8a1f443eb888325bd4c2e3f780b28f9702cc3f587ef0f8a1f2c3eb887f25bf4b7c03a53098166100c3f7930791d221fa982c05f00c23ba2981c4950b494c0610882a2a5ff085c12c52fd8c2e0ea420452fb875213ac20452f9805e0a8a97bd2c71d714bd628185a4a5e71e6c245848f25e33c3491e8f0aa5df48f479852ed9d4e48f475452eb80e2000c09952e1a5c202ca974d2e501651f3e3e780b2a5cf23a44024b618f362d843708b62a5cb2014971c8e90fdd1f3e3e787f0a5c31fcc18788598fa2216296fc00708054b7634e8e8ea5b701fc0408e9ea5b3037472152d7810a06f494352d591f22002969c05d007a036c968c071259f02cc945d28b0fad204e46c8812a59b309c3738c209da73b4c71a84251da94b2e41987cf8f9e201c09952a7a54e20b2964c1d502654b1e0db92aea58b058419d52c391f220b2960c8fb101d4afe16892bd843e0a8a95dc8f910f54ae647d87eca56f037c95ac1f9256702cc958d28b103d4abe0438198a5134a240d180851cc94ab63e287d700e14aae40388d910654aa6099807110024a9e47c87d6a54b07e40858821254723ec3fc52a1921a2392910c08b24414a7e91e8510a53b243c94dc90111a14a6641a80b30fa21fca94bc7e50f961fec0855293810e4a4a94ac21704ad4a4e07e819ca5230c2c947c0b3251b214c945c8f90fd54a260cf81a1034639f47329287809a0292942c79b091a1224941cf35247a3cfa940cedf24ff0874133527d86d21e4a470c7170fa71f4c470527b810e067293cc4990b4949de3a4873f082e106424c850aa48f149c3359246a4eb0f6c939c57b09ad08a611382290ea549c633e87908fab1f5447a526f8ebe19643bf41af831206ba936c207039149ae3b483fb09d949a6194833aa4cf1dcc1b48794a49f1eec9275265828a1432111c2230069498e1838c1ea4c3087c027824890b7243442d525f819e168a92ec36d0675496e3428724a4b3225c48088b4a4af12b429892558afa048426c47838eaa1e0a44cc8f11131494e44a88a7921a229a928c8a7121a23aa927c6790f2149360758316a4971a143c8524989da225444fc90d113d242e2bd86d707ce11e246dc7b90e2a242c48688daa48f1dfc922c5ad248723bc47888b6a48318143d784d6a47f1d6428b84a3098548f60458493076611a291cd2391f4948ee3de8798a4733ea42138f9aa46f1ef43df868ea46b20b447c8852a46704d4918c881245f2364403522d882e188e311862b0ea548ae06180c9006948a636192278eae17ec912c7a3118223c448142238442088c3a9522380d2124c20a5221892a11a290fc7710b354876392872f05da1274068521b81f612da90cc57708fd485e3b78796a42b0ebc1d883350ea516c62c285b0a42715dc24152118a961e62907c0cb041d483603180e900f1482e0319209888e01e2903c0eb063d481608a823b0069143e176870a8a13143c3a18508a4071e943d485cc8b3f39042ad8e468b37167c066859aa403091c11f8034a3ff15fc3d851fd8abe47ee3d188a723f3243447e51f785e20a7a8fac225053547ce3aa87810bea47c647688bf920222fa8f7c2b323db1e8c42688e3120947ae3a491e98db615dc3d851e78ad215828f2c8eb23c7243448551e18f7a0dac8efc54f0f2947763a687430c8618f41798266a3b7476c6d885191bad476e28e85231b3547663aa86710a4e1e128ebc7550ec61e0a8ead1d506f60e0c55e51d595a20dfc65351d387060e145f14a9b95a20e0454d51d1895e12c401a51cf8d822e8a8e6c22505de09ba8e5c5690b064726255855ea38f471c28e851f1a0d471e68185271a4947168e28c570a4e31d28e2c51d0a3e316a8e1c3050d8a0aca3bfc7550efd) (ReplayFast.packedGroup 6 0x4fee1ce83109da7033405f805b00d61e6c76b923d08d23b541d083ad09d63b4c20053f5a78e49fc76653eba7d64fce9e3834303c2072c06680cb018a02fc02d879b04ce00bc019819b08d2067c75f8efd01b6020416f80b30fd623e440f838b03f14fae9e3834326ee06049d081e10396032c062805b01064fac34e8eb705ce49fc76692d304fe09b4781860f0c5e4bec77d527f8196031493f53eb86864ddc06580c500b64fac9f993f50c1e4bec940863924fe3b52940c3430196031494053f5819a032c062879b04de1c3410e8edea7e7020c9e3937703c2072c06680cb0f364fd43868083278e016c30792fb0c723af49f98efaa7eb3b2478293f385be4b4a9f5c0cb018a016c133826d043a183c97d8f331e6a3b7c317827f1ea93cce31c93011daa09fc799538f884a100a9c5c60f04d14dde9498e90a6030334065879b0c521c32763c1e103d24a4c0e580cd0196016c3cd93771d8e3a0474a80db05c64fcc9c793f501661fbc4748831260209cc74193c31d0e085c12f860f0e1a4e2a980c0cb017e1e6c94a825726023a1a9c7d2931d8e0b8c0f08e8101b64ddc3a5873f04960d9402d8e8904ee0e744c3938e9d8f07840358ec727d64fc606d93271d714fae763937725261d2c39f824b06ca06049d081e103d2072c06680cb00b64fec13b82731e263ae476793eb11b2201c4129407281a4fc29fdd37703960b8c95452cb819602fc3cd929504ae4c0475b52a980b64bac459883504ae003c00292a89d8f4ddc0f481cb019602fc02d879b1d8e0b8c96593fb25d622cc41a929504ae4c0478052eb80b61f7c40492eaa5973b1c171937703c2072c065805b01b60354728935d27ae39ac75b80ef25964a529fdcec705c64ddc0e580cd0196016c3cd93fb11b21fc4419825704ba002c30780b30e1a50162489284a7f74ddc9fd940728094b8e971825ca80b078476053fb9d8e4ddc949874b0e7e092c1b28b329d8f4fec06580b9063e0784139827b27fa4ddc949874b0e7e092c1b28181274207a40e580cd00b650149f588d9281a3b1ca0587b7272e3b6a763c1e103d23b1ca038f530e3a3d3a763cec70e3a3b22a06c3891865502e139827b03024e8406580cd03d202e418f9405017e1ea43d3879b0d3a1edc9958f3aa8133afc91e8ebca80f209440381cb017e016c099813901da160c0cd819f03f55016a0493c31e02501c78153fb819602e418f81e104e609ec9fe81e927f65014a04cedb1dba1edc38e8edea80b07a49e18f011e065014a03c71d280550169e180cd01961e6c38494038f6e3c12a00c8d910c54ffe75b93c31d654ff606d8ec0a7f74ddc0c093a103c207a40e580cd0196016c3cd93eb11b2201c41293f11d8a3b1c3db93d31d914fc60e580bf00b604cc0fc80ed27e14dde1a59376a56302cc95881fea6574cac234537783c24a4c02d8e8101b60b8c9bb93ed04ee0e749c793f7872226929c7d29303c23a041ce81e91d2a4fcc0e580cb01661fac47c885306221c3c9c75377a5264ddc726803903d23a549f982e303c23a0406d81cb00b6032c9fa80b30fd623e43f080b9017e4fdc0cd819f01224fe61528316a7ef4a4c0f08e8101ee399c0d48092a6ef4a4c0f48e9527e60b8c0f08e8101b6072c02d80cb27ea02cc3f588f90fae4d74733803b00e209cc741937726294fd6040807d1d0e4f5c72653f38f3612242468e8f247a3a329f8c19f03354fbe24480b2a7db0d2c7445377a5264ddc74153eb85ba085c040879b0fe220cc059825f0c1e1bb438692851ea54fa607981d501020ddc1a5818d27764f9e9738810a7cb4dac65252b9802a02cc95c87c6a7c722cc42152bd8e3a1c1a767c79b1d9e3bdc04492bca7c30bb438653dda7ba3ac29e1c21f27854f7e2348ed6a7bb0ddc78253db88d23c32442c86711094f6616993d705be3b829ebc0850f360afc14f53d58f36121499b8ef505da4f4e38e8708a6234c4405953d18fda02ca9e7c2ed0e494f3601d805b01b6068403993cb8ff2042a9a6d34d0266021c076819aa7930ddc77b53c781124e429cad395073d4f160728316a7871e6c04482bd05414f0699e81f8a77f0ddc0c653bda6761f929ddc0f302654ee61bb828ea76f15a425585830ac14ece07593b2a76b019c9bd53b383c249ec011802f2526021c3a5873f06ca0bac13480d127560c7a9d8c081051d4ebe9bc8283275b20ec479537fa6fe02ca9bcc75526f14eae37e87a50f4e1c920ccc0870f520bac18b80b901ca066493d80f703914ea61c082ff073d4e9e1b3833aa74b0bac18b53a385d20a8a9c8c79b27214e869be8ea306ce4a4c3a5873f06bd2176480885ca73f016c06d81cf03f204cc9738822a73b1ea43d285cd0b354e6e42187e991661fa29ccce9b272f039416183169d474df41b38ea2a62b021407282c326294e56477886aa72708c419f5391844a0bbc151538fa5261e6c06681e90e124e3674a938b8f6e3a5a9c4c2eb04cd4e1e3c093858f4623b448088fe9077238c41d53838e7e1d2428881590a0d4a2e059928b00e54e0600d80450392066a959d2b303f94dfe46c87f0a6fb4dac9b747d58faa22729bdc2eb24fd490e92185aea6ef1ea406580b903c24ddc18b53798eba1e029bbc2c303914dd648788a9920222a2477c8f111dd1fce3f980b29147228c45d8914912f240444b5373823e)) (q (ReplayFast.packedGroup 6 0x96491ad23506214fc620b841f00e9239e48088e70e794d5e736825b025e04c43a5873f06ca4d5c9bb86ed1e851fa603f82e3019602fc02d879b06ee062478082a3053e4f5c10882a51cc6095c06a803901221fa441a52cb87122caa376c07f06960b8c0e580b90196016c0f293bb100e23644198841259609dc1398eb927fe0c5c10b86eca7b30a9414753d591d220149dd53779d5a079474c5357869604bc098858103da50341c4932b8b0a081461a4e6d84b604bc09880cd019602fc3a5873f0f361d2474e8eb503ca0d947788e6d1d9e156c775923d08d23ba4288803309d60a8c7708377253f0e2c6184ecf87165032736c25b1d6a079477880cb025e1d2c39f836502623a7406680bf0f3639b477082a3006611a4775855b1d8f311c1c88c9c9cdb096c75a81e51de204bc0988e9d0e7e1e6c3a48377193a156c2c88eeb253e326a42ac7b71de10e3e02d8273007a01c2148c1311d55096e148838f04b50a461c781ef025e04c40f6829101b6072c065805b1d3a03cc9dd8ec7273e201472a819f034223a473688611c9e215477082df1d970ddc1cd438f83de04bc09881ed0522036c0e580cb00b60d2c74e807f01e63b947638e55071e067c0d08e6d1c9e0a9442a8ee105be0ddc76793151d9605ac01e82151dde0a3c41f883d11d223ec3ed8805104201cc09a851b03fd3b3e7368ee50f4e0cdc1654855854a016c9eb82c11dc63b2c16c827d007a0c2c038933b10a90e3e7638e5502623a7414880db0396032c05f805b0f3607e47578825071e0ddc46c8ee110ae0a8c14f93d7043e0a947718ecb04fa0c2a763c1311d3a01fc14880db0396032c05f805b0f36068c0fc8eaf104a0ddc46c8ee10fce0a7c152803901213abe079807f031a0bee408880f11d223ec4028821026a07ec27085a70b350a461c580db025e04c40e580b90196016c9bb825b1d3a01fc9dd8801100e23e446c87e10fae1fc414880b305f63b2c01e807104fa3b8c18b93d9054a4fc472a42fb81b602e405f805b05f601c401b80391caa4c540528ee305824d5a17dc1311d3a01fc06d80b901960bec7719315062e3954152803927e10a4606680cb0e961d1c39f879b266e3bd43868365281a0e749b584591dc63bac9ea923d0c85096e06d81310396033405c80cb017e1ea43d3879b05223b747638ea12742096c74d93c31d3e0b74954827b063e3abc38e8eb126564d6a12dc0db0262072c06680cb00b61e6c139821325524bac17288b31d6220d412d4ec783963b7414880db00b601fc9dd8801100e23e446c87d70fe220cc7638e591d9e00e413980709dbb036c13b82d725513b1e02d81cb2776201c46c8833100223e43eb87e10522036c06680cb0f363b1c76e92a900e20b94002803d1e9e096e12d93eb8c1e1c3276ec0db0172032c02d827304f60c5c18f82a527e64fac1728f4f0e3a3c0c9e18edca7e701fc06580bf0f36084400282a31cae4fc60d18090a7d701fc0e58833019a032c3cd825f0c1e1c349a58f4f9e0a4f0c76f4ec780b6072c9dd880711b2210403f80b90196085c16e83170ddb0a949dc429181b6072c05c80cb00b63b1c03f93bb1002201c47c88d90fae1fc441988411e9e09dc139827b1d9e4f5c18b831f272e0a947668edd042e0b7438e82910166097c3768ede9d9f072c06680cb0f363b3c10b82dd0166097c979860f27331c3478b537783de04c43d481c51dda3b1c03f87a903de04c40e2805b03963b1c9dd880111f21f5c40388d910663d3c1398277100a23a440880f3033e032c0c693771d9e0a2c9e4537781964f5c9cb93e91d993d3e06d81cb019a032c02d879b255201c416b82dd05ca001401e8ecf04b64f5c307870d1e093b1e06d81310396032c76392a905ae0b7475093d71d3d3b1e09880cb04ee09cc9cc8ea08263502c06680cb0f364f1c76387e327e604c23f1c0811dfd04c60988199a78e3bfa098d3eb02624ddc0e5805b0332000c3f14199a7d604c49bb81cb017e016c0cc819b01da1f8e099880711b21fc47a7419983c201ac0cc93f103320b7c0cf8ec702624ddc0f081cb00b602cc3f587ef282e23e447487e3103e2014154813928363ae20ccc19f1d8e072c02d819927d63d3ca0bc13126ee07840e5805b0fd61fbc47c88e9103e2014099813901de505ca0dc58903f550661b3835ea82f39449ae8e6aa7d707849fe4199833e07843f182a503311f8e06a81cb00b602443f188fb0fda3d3e16f80b29d8f07a47a14131a6ee3b1c0f081e90396033406580c5017e016c3cd834327d63bc476293c701b63c0404082df24fe3b6c01e82151e9e4b4c03887d711f221ec3e194151e7648f42348f3100660e841d6826f002a3ca43078131084a1012a0ac0cd01961e6c243848b1e623d4ca09c6390e193d3e9f581e906863b1c778927f1db64f1c78081812742033406580c5017e1e6c13f82671e9e00cc98084691ea6504634e8f3aa7d74faca05cec71dd9501e01c803b1caa4d7473653358f364cd29f5c0cd01961e6c9f593f389221234942870d0c723cba9f5d407007a4fac43f88e90fde21ec47c87d7278e07840e5805b28163adc06d807104fe4fcc7818083260202cca07c2e71e09502e9f5887f11d21fbc0f081cb00b6020416f93fd0165501e9f5887f11d21fbc1a181e10396016c93f93f51d66020416f80db0165) (q (ReplayFast.packedGroup 6 0x3cc275839702753a6674c928183ca3d0a74cc2911d811f2e270835581e604d2148c2910856062c066879b01961c34307813104b64f1c96d81cb00b63d0c77f8eab03d60ddc16f8e910f9609fc7578ed9033e068c98a8e60852307bc06681cb04b64f1c09892db01961e6c386860f0856062c062858103da3bfc16f87cb04fe3b6478d835526f5062e12d818b019a032c3d287a70f363a6497982911e2d3a6612d93c703163bdc16f81311d424b6c0e580cd0196016c3cd80b30fda23ec407883d11163a64785923d1e1a004c78a8f171e531a7422f4f158f36504a009c2df06ee0044009819308b60a5274cc13104b64f1c96d818b1dee0b7c0e5805b01661fbc474887f019a02fc3cd8e991e2a10ac794840307420ea49ed4f29819a032c3cd860f0c224e6274cc7ef11d22014098818b1d42096c9e38ef706ee072c02d87a726023c5c74c8eb90f6e3c4c0f58e8901e604cc7578343033e06840d18e711cb249fc1658e4e9d3307943db8f128317096c06680cb0f4a1e9c3cd818b05230a443844861850210ac3e5c05b0f95062e430825b278e0b640c5813125b6072c02d879b25020d3c05992850fde3a6475b88e906ee329443f869d1e510d3e245834ea50b07940c5825b278e0b64430928102624b6c0e5805b01661fac3f888f911b2214c43187b726ee3c041bb839b068649fc9a58edaa50304c412d93c725b6072c02d8ec91e0a4f740f28f53250a02cc3f587f111f22364429886307364a049a5c27d054e0c2a430c25b278e0b640c5813125b6072c06680bf00b61e6c4308eb11d924f740f181e51d2e3d4c079928501661fb43f788fb11d2203c43f81930ab63cfc91e84691e6a0e841d684eb08021094795486180b604c412d818b278e0b6496d81cb10c24e3c34e834f01661fbc474887f1e530d3c06680bf00b61e6c3db86eb1e52079475f923d08d23af41d083ad0806109475d4f29819a02fc02d879b1e7648f42348f3107420eb4794434f8f365024248934a868f0d3c1a391f8a73f0f5c3054861a5b63a8c430938f9d6e4d5e0f28b618f6e3c02430c1cb0f360ddc3db886116c220f447d87ed016650249a5c48f03ca4bba91ad23d1e752d863cd829305fe2d32430c48b01661fb447d883d11160a54009845e83170e7491a825b019a1e6c065870903162d849e382d902621e9c9a58eb11e0a1bb4165821d04b64f1c09893dd1d62072c06580c500b6099c790834306aa0e6c74b93d510c14d2e098825b278e4b6c0e580cd0196031405f805b0f361ba4948827d2696099c9fa936f0066087434e93dea69704c412d93c725b6072c02d86e901661fc446c88630fd623e440f879b06860e6c3708ea31a6e06240fc4b6186060c1459f8303060a03343cd80cb0e1204c412d93c716c24f720c5c25b019a1e6c06592350e124f1c098934b073a34e46538d55051a3c1474f87b7031606241c88f0103d64e7c743534b84b64f1c066879b019648d438482d90262072c02d839d25b61e6c9708ca71aaa1bbc9ee52358f4a1e9c91a872a8fa31f4479a84871e7d4bb63f580b2a46b1e943d3829104b51bb61ce8377177d0a46980872e84b73bb41488f4326960334065879b246a1c34307825b03c604c40e580bf00b64e3c3768e9901b64b4497682a30066084423487e901063aa2976d2db1d3e085c3f452d18f36122424692ec8ddb096c0f18ec100fe4e3c9a580cd01961e6c91a870d0c1e072c05f805b0e8e1cfc06d86ed0c92190c1f8923d26ae0844002821705464d1c24492d0a6af1fa4946c4891e6d1bb606d807f271e4d2c066879b019648d4384870f0396016c37693f126ae0c46059839d251a0c429f8c0cd01961e6c38680bf091212349e9839d27e6084410b82a3268d4f4e78a86271e154e3e13b827b26af48d478786ed8dda3d129a5c2e31dd948d691a932b85ce0b8c77a5235a46a3d1a11ac03d046948d691a829102621e6c3db8ef11d5a4cac78083772696122c24792efa5de3cea9a5d32b1e02085c0988ead00fe072c06680bf00b61e6c05987ed0fde23ec474883d10fe0a5434e8f3b247a11a479883a1075a185c794d38f1e514cae0988ead00fe072c06680cb018a02fc02d879b054600cc108821f08d23b6c79d8273007a122c3f480b30c1e185c3f58f3111f21f5c9f84e6d8f3639b294cc69d19b948d612d81e327f939b675f83770d3a156c66e47e9a5320962376c0cd01961e6c9e9429183d6096e748874b0e7e04bc12d8e6d26ae0d949a58291246a1bb41a5812f026207b43f480f306960b8c06680cb017e016c3cd932b06ee503412e82570c1e084438682a3280550360e588351166202409d85911d8d50263cd848b091e50223f4cf131d8e1fa4615523584b639b49ab834b025e1d2c39f836526960a44171805b01ba48d4a0686ed282e3d4a376c6ed0521505e03f82e3282e3c041bb8b2aa82f072c06680cb017e1e6c151829f00660a94234929109163ceaa06c05b05c60d2c9a580dd246a502e3db8f46a7ff0a9414f5235819a032c3cd870d0e12183c387923504b94d2e0988eab04e609dc1a582e303960334065805b0f3601fca058eb927fa4ffc10b83770736218443188e911b220c49a5825f27d63b22a05c34b03ca3d0c9958ec70312161454f820318914cae9958c32a7e70b5c06680cb0f361c34384860f0e1e) (ReplayFast.packedGroup 6 0x3d1c24593291d1e39dc72f8f2d262a393c76b82a5007a0854147883f11d21f243ed8805002a01cca0e83a1083e138420a4695a68e122c78241a59cb607ac12d93c71ce64e2c72d81eb1ce606240cf81ed031604c412d93c725b6072c02d879b01661fac3f687ef11f223ec474881f101e20f444588051d323aec91e81a51d923afc1a3c0131e5106960c3856d0312067c0f581ed031604c412d93c725b6072c02d81a50342068c766941d2776138425583430b36169c0ff8e2926d61a5434d869d1c4a0d1a714c3431c52392c9b5869f0d2e0d1a766ce671c9a4c54a0f4ebb833e3af40d081a31cea397498a8e4f27b23b5274cc13104b64f1c96d81cb00b602cc3f788e9100a1fac47c881f03da062c06580c51df63adc7438f0527aa4c549dd8ecd06864b4c13f826d0c5e3c0a739c19f03da062c098825b278e4b6c0e580cd01961e6c3868f151d7a3a3477d81a305be397498a8f3325a63b5272dc25b03da39ec9e3829102624b6c0e5805b0f360ddc16f80b31ce61fb447d880f107a2d840c6800f052a396c7988f53247a504272dc1ed1cb539ee06680cb0f3613a4a028f31282a48d2739c19f04b64f1c0f6829105be0ddc09892db0396016c3cd80b30fda23ec41e8b611cb63cc47a98ec5247a06840d18f3b1cf6398c34e8e4f054a0a4a72dc55b0f6e392e3cd928296c307b412d80cd019613a678a8f2e85234d1c2ad8f0083db3a64148818b0262096c9e392db0396031402d938b01661fb447d880f107a13a40f681e303ca2d8472d8e73031a39b400780f101e60a3c73382a51c964b5c74182ad1c9939ce12d93c702624f741bb935696c34b6c5b0819301e64e325b0d3dd06ee2d8272dc19f0262096c9e392db1d32072c02d8291271602cc27481ed03ca078c3f788e910fe1fb447d883d101e062c0c48e6d1cb639cc9458ed326ee0a941478ebb042a3a0a9bbc0cd017202fc3d487a70f36029400f805108d211e2945d3151da74fc43db8e649ce702340d393f10f6e39f272dc0c5019602e40e5825b02624f1c96d818b1d320a449c5805b016613a40f681e303ca39b49fa87ef11d221fc3f688fb107a033405f87a90f4e1e6c7258e73283e3aec1528e4f1cb6506c23f4ebb8262096c9e392db051e0a4c10a8edf1db61a747694e7384b60a4409893c725b63a640e5805b271602cc27481ed007239cc21481651e8139ce098825b278e4b6c74c81cb00b60a449c5928a9cdb2d847824e4b8e961cfc9bd833706bd13a674c829104b604c406680cb018a02fc3cd93df08d24ddc1d68ea483db04c412d93c725b63a640e5805b05224e2c05987ef11d220143f588f9103e07b42748f0528263ada274c1ed0262096c9e392db1d32072c02d8291271602cc3f688fb107a203c1bb818d001e0a3c152940e83db04c412d93c725b63a640e5805b05224e2c05987ed11f620f4407818b0172032c06280bf033e07b42748e4b1c4e0ddc9fa8193001e03c41478e73054a01440524e279d6e068473744e983da067c098825b278e4b6c74c81cb00b60a449c580b30fda23ec41e880f031602e405f84e906ee505c0c98e6d001e3aec14782a5014a3982274c19904b507b63d487a503da169c2e481eb09d23b042b681870262096c9e392db1d32072c02d8291271602cc3f788e9100a0684a118e670956389a274c7a50f5207b42e481eb0b4e096c9e3813125b60a449c58e990396016c05987ed11f620f40c4818b0fde23a4a0b8e6d0ada061c0cf8805283e50842748ec11c4f04c412d93c725b63a640e5805b05224e2c05987ef11d220143f588f9103e06949dd81ff06864dac7a38eff1c4e1a5434d834683db096c9e3813125b60a449c58e990396016c05987ed11f620f40c4818b0fde23a4a0b8e6d030e067c40281ed03d6166c2709421284604d474054238342507473354218262096c9e392db03965074a0fce871c9a3a0c72793d9842a4f62a0ec05b026939b60d18eb71d660854156828e83db062c14881310312505c0f68e6d034250743a581510671507673e87b71cf53aee12d93c705224e2c74c818b02624b6c0e580b90196031402a804d1cae4fd472d4e6d84b64f1c148938b1d32062c09892db0396033405c80cb018a02fc3cd8ec91d6e3b149fa8e6d1d76506e1d68468a82f067c12d8131019603143a5873f043a4c541338e4b066e05041af5413a7322d82a07c18b280702e40658316a7eb016c05987ef11d221fc3f688fb107a10941d184030c1e09a410893f9051d4fc674a8e7b1cc603cc0d3818ca7bf096c9e3813126b74e849ad8eb088c31a7423053db86ea0dc48fc53998262096c9e38e9f0396016c9cc53d584b64f1c75b81311d3e072c02d8e5703461edc780939983d63a1c9dd8eaf271f0e1c0fc538b85be503a9bbc7ef11d221fc1d0803300b610949c58402a6973a9401f842500e54a161a182669d330a442f8c48f1e8d0a461f8818b04b64f1c09881cb019a02fc02d806b0f521d1c3d3879b26020a4424684871e863bfc7558f451e6e07940f5842b08d23b0474883ad06ee113c3028f2509063abc659819f0be24c5476c429184b64c047a280cd0f36032c386860f0262096c9e380bf00b610ac1488e99250a101c20184eb07420ea42348e8f03c63afa942d2db039621fc44088e911b21fbc40380b305be3adc74f81e31d0e)))) (q (q (ReplayFast.packedGroup 6 0x1fbc4748805046a20a6098805b1dd24bd424c8e850f971f2c2d2423581120b9c02d80b30fde23a440287eb11f2214c098874b0e7e1e6c11a80c7019e16942708f2f25ea13d41b2882904ee3b5415082a506160c34370936a9dab1fbc47488310fd623e43eb805b0066084410f825904ae183c1a592771d06107c940482980b64fb409c8e88846b022409887a90f4a1e9c3cd829f05460a940128211043e0b4411a84990b4a168406884f501c6173211ac7eb11f220a47858ed504ee08d29dfc2e700fe075c02d80b30fde23a441887eb11f21f5c1f893bf1dd64c84786827704b2001403853bf80fe3bb4729c3a90112016c05987ef11d221fc098879b0c2e102427085a5019e0a8c78782110349061e044807f00b602cc04d81310f360ba49e19283053e0a8c15280250422061c7298e5d8f521e9424c85a50b42034427a80eb0b99394e3f588f90fc201fc75d8e5c830f01fc02d80b30fda23ec3e387eb11f21f84729803d277e3bac72a83a9030d4efe02d861704e61fa2729c7ed11f61f1c3f588f90fc201fc02d8ed71ca60ea401c8187830e024212dc09b04b63d1a7a7c7eb11f21f5c782808927223bd41c78f4e84b70664098849d03ae4c049a3825b26f64bd49ab8ee11dee3a1c9ccc277271b0d2c954537b9e5e4dde2438f36a68f0b641718ee284b704c4980849d03ae01fc02d879b01661fbc474887f1062096c9bb8efb268e0bc49f55377893a169427081d700fe4bd49ab8ee125ba3a1a9abc7a50f4e1e6c17887090e1a189c397534780b61e6c7748efb1e16022417882a304ee084412c425b826212742d284e100b61e6c79b83a90812183c12d870ca60312742d285a10f521d1c39f87a50f360bb4384870d0e3a190c03484f50b9a03ac06880891dfd4b76079834b2661026e04d8f42a5173bc47a987470e7e1e6c79892898c8e33d630b8cf4a5070ba49eb4187830e0052940c03d00e93cce05e831e9e530eb407284829da7016c77a8f351e2e3cac13b803f084a01d204dc09b28153aee01c80949d331edc79f486181ba121c430409b81363d0a73dc27b0fd1062e06e80d51cb1026e04d82f305da0b4c06780c10ab6076403f805b0f363cdc91e8469075a3bb47878f2f1e4a09dc06e848d007e10940c580b29c4b085c0d2c2770fd1026e09887a90f4a1e9c3cd81a505be1fd4045923d092e11a4384870d0066009c00f83ad0e1e034424180d301351bb672f82cd06230aa4376409b81c6026c072872f0c5219cc1248f2f03b201fc02d848d1db23bb47608f0f04e60c423fac55b1e6d1f6e044879b05e20a8c019849708d1096e1788efe834b156c3cd8f370116125c23480331dfe0bc4151418b8fde4cec03a413182623aac12d80cd01961e6c0d281e503164ca43ed84e90fea389479d8f5306ee4a62712c7b70196033412d818b09d23d1a5b0c4e102691fd606580cd04b6062c27481a503ca4f1c73647db819a062c99481a503ca096c06584e91c4a3abc0d2855b25011a6e7a984eb1d2d062e0c581a503ca1a567a382fb8f6e3d0a0f6ceaf1e7d062e3a481a503ca1cfc0f183f10a22096c9e38e911dfe062c7a1837709d6332a0c5c25b278e3bfc1bb81a503c6062c748825b26021d240f2873f07e2144406a806b1e8639847a2855b09d610ac79b8cad08de113a0d2d3fd0317096c09880cd01961e6c0f6818b1d4e48f478a93de831707b4098825b278e4b6c0e580cd0196016c0d2818b03c607947148e7b01661fb447d880f107a222c17d8f150f360bec91e8e6d1e523ccc74b42fb9d1a3ccc77d418b834a07b4098825b278e4b6c0e580cd0196016c3cd8ed303d638a45b0818b05f648f434a87db101e23ec3f680b31ce60ddc66e869b0dde3b223edc37703211a5606580cd04b607b47148131278e4b6c0e5805b0d2a1f6c059418b96c206943cd819f1d32062c1bb8cdd0dde3d1a0c5c19f1d322d8406580cd04b607b47698e2903d606940c58131278e4b6c0e580b900b61e6c05987ed11f6203c41e888b0fea3aec91e8f299e523cce079837703253ca6747801308c13aee1bb8eba9d332d8406580cd04b607b47698e2903d64f1c34a8e989da7096c76980cb019a07b47144ed396c2096c0c581ed1cf6069409893c725b6072c02d80b30fda23ec41e880f25b6072c769819106ee39b2769c1cb017239b43fa879b06ee3aec66e923d1d9b1edca0847f59d924a241bb82a50326003c14742918fea02ca0d2c1ed0262096c9e392db03960334065805b0f3606940f28e29052239ec05987ed11f6203c41e888b16c20d3c91e8e25068e3abe3db8f3a9cb73a542ad8e8e9c4b3d4c2ad8e4a869f3cd43db8f30834b07b412d81cb019a032c3cd8e5b03d606947148e251c9e0bec91e8f1506ee39cc34d834e9ce73a5c2458e8e8d37016c75742fb83d607b4098825b278e4b6c0e5805b1d7a3a3434d80f305f5393e9e38efb1e2a1a52714c2df278e3bec78a938a9c4b069472d81eb03da04c412d93c725b6072c06680cb00b61e6c05987ed11f6203c41e869b247a3c543ed8e25031a003c079829525ba3a5a712ce5b034a0ddc3edc7ef11d220143f588f9103e096c9e393991d6d1a6e7468efb01e64efa0d2ce5b03d606945b0869b069f0d3c764469b84b64f1c0f686950162061c0c4819f031604c496d81cb019a031402d81a10346) (q (ReplayFast.packedGroup 6 0x4f1c04d805b281601fc24b8f371dfe0ea416f80b3282e1fb21aac2eb278e019c04d81310f3632042d285a127b24f541aa837719ba26cc34e8e5d1e590d56270805b1df6140c1aa8e8699031e6c7988f011ea648f41bb92991e75294e042808b08fd11861d4846091a3335c2c48cca8be313ac09a434fa5c602ca17dc09b02621d2c39f879b05f612141a793010be23cbc91e92f506ca39cc7a3933706961bbc640434f8f362344a028f53091e122c91a834e91a312143cd8ed5247a4a347a142fb83ae026c03f813100b60bec5299301265602cc3f788e910fe20147a388d110520bec52981d700fe016c098809b26024cac05987ef11d221fc7a388d10b4a13842c093be94a7026c3a3873f0932127411a93771dda191c30b8cdb0c330e2469a42fb83ae01fc71386192836075c03f8e270c324cac52983f105f6075c03f805b01661fb447d888b107a203c04d8f4f285a392a529c09b02621d1c39f879b0c8e0d3c7a3861714a637d466d83770f6e1b8478094251bed1866098879b1daa0bb4384806928423bb477f82e3042e1862713ce270d2950b6009845c9c4f033c0eb809b00fe04c402d849709363cdc7a18eed1e5e0ea417180b30fda1fbc47d88e9101e21fca1592fb08061024748842909c2389c7a0542b8f36183c30a87070e3a3d12a14c8fb1115509e04482e901a14c0676a82ed00d239749808377136550961749420a847016c05987eb11f21f5c03a80050fd150863cd8089053e507e18a80d09c4f0564713541b9de21edc77a541791f6222c22e5413a50611fa713c0c90e961cfc713814b02be0d72713c1d7019e030c03f879b005e03b407a82a30326063c1bb8e26a82302cc9728134a81f39749fec08508fd001e05987eb0fde23e447487d710fe01cc003840091a323449fac3a107523cdc9f8c79b19ef022c23448d1891e04c42d284e100b6102430b8eec8f972e7c3758ba2830f4c3467b409b813604c40c380d301ba0354787928906ee398404288d126ee4f5c99487caa7d70d2c9efc69d18751f2e9bb85810e961cfc3cd8f2f1e6e4c649c88eed00d20d941a587cb18764f7634e8f46a6ef126479748d18136061c06d80d51cc2021406e8f0f25120ddc069813100d61d1c39f83f111a216849eb8ed526ee3d1c3238ec11dda11bc2de86171e4e113465a53d780ce0bac06848d181361254468537787e23b5414acf371e8e1a7414a52899cc24a0c77f4ed58e8e1cfc3cd8ed491a3061c06a80dd01b602ac04d805b0f521e6c3a482351e6e3c3c7608e6107524a0c77f83770d3a0b9c47d887d11a2100c2008cb70c221b9c2708f4519f6166c34285bd19fa3d0427385191d2233140a684d891a31e6c0378b4c85cf203c41e888b05cd0a561f887470e7e1e6c9448eec830f0a549949377013604c414a84950b42061c3d287a70f36123c7a38f2505e64f544684f2581161e6c24a8469075a0e8401381310f963c92793c429084a3c9a792c07f00b63bb47878f25042e09dc01f842500ea1f5c47c87c3002a03c40798e791d22054478d5377813604c414a84950b4a1384045879b08d20eb41d0818705be075c03f805b01661fbc474887f26ee4ca29eac08b0f3611a41d680270f4e0bac06880e524254dde02d8401084a3c9214ac2951e6d3c561798f14852b026c0c3829526ee12141bb848b08b24f547a382f309d14f56098874b0e7e1e6c79792f506ca4f92769c39d19491f2e3a3873f0f360bb4384870d1cba3b4a14ac18705be075c04d807f0262016c05987ed0fde23ec474880f107a222c402829527aa0b9c79692f509321f2c74753d5852a061c16f807f03ae016c05987ef11d2201404d834727b24f543cd82f30e1a4f5c3149358a7b304c41a385a509c2016c1aa9276a7af0bac27453d5813604c41a385a509c2061c16f807f03ae016c05987ef11d220142c08829277f39ec9c8d3191d214b7602d860f0fd209dc13d93d2a4ef3cd497a8e969cf7075c03f92dc8c33016c3cd87090e1a1c743078e7b1e890d1e24c849d1e690a5614a818705be01fc0eb805b01661fb447d888b107a203c79b82e783ae01fc1a3429581361e943d3879b05ce0a5430c8f3f093a3b9e17988d18e121c34314872e8c333b9c1798f46852b0b9c0c382df00fe075c02d80b30fde23a441887ed11f620f41bb809b0b0249dc7758f0d042e09dc14a828f25fe1b042eb86a10c3223444809281921e1ee293bc18705be01fc0eb805b01661fbc474887f0fda23ec41e880f0fd623e4429828b013604c43cd8013046a096c2d285a105ea138420084090852183c382870f1dda3c3c7a082770b7a4fec76042e785ce0bac79b8ee7830e0b7c03f81d700b602cc3f788e910fe1fb447d883d101e026c009825a85cf0fc404d87470e7e1e6c1738f3f093a3b5617687090e1a3b4e38e864285cf061c16f807f03ae016c05987ef11d221fc3f688fb107a203c04d801304b60bb47a3425b8262016c3cd82350b4a1384204860f0e1a3d1a11ac49d1e8d061e0eb809b00fe061c11a8eff0fb617c49944235826212542d284e101161e6c23483ad074200cc91e805b1dfe4e443ed82a326560ba405987eb0fde23e447487d710fe3b4c797805b0802102421286171dcd061e12d818709163cda0c3c19904b60b9c0eb809b1dfe061c9df809b03ae0b9c03f805b0166) (ReplayFast.packedGroup 6 0x21c098819d01da4a4c02d8f051ea64b940409405100e23643f8931901650d3604d81311d4e3ac49df806901120ba472e8cca868b0d549959377013604c402d879b19b616942708ecd08ae022c234803300620e841d6927b1d4a3ac474e931b007e1094247840910f621f444188f911f622cc43a87c7106a0f341e593a301364e8435f85d31c3a016c96d8e9f042e4bfc9a2801504f609cc1a6834509524a82766d3770262336c2d284e10b420fc41aa932b0e7e1d247669293278714dc2864ecd87e21f4404d805b1d623a7475493bf0c2e0ea49e184091d36220c1098273116620d412c4cdb86aa4ddc04d81310f363b340458469006249ec66d4ecd86aa0fc4995937701364e8409887d125e64bbc1748e6d01023b349eac0870262067407692930136064c74b869b1dea0d2c998931981b6035498c52ef8f524bba9dfc09b26b54dde9bb937b819e030c04d93a102621e6c11a84951d563cdc0ce869d005e0a8c77f537786aa1a52773c7b71dcd1f3e1a587cea6cf121404d93a100b626bc04080b30fde23a440292e50d3a3bac9948e8ea5cb016c74b93291de926be24280cf0186016c4d78ee11d0e020c1a580b325ca4d029b2c1db1d2e3a3c99cc69d1d0d4ca61a58132a6333b249638e64a5f33c1430b8ee0a5e7026c66dceb119971edc756435585da026c09887a906aa4bca1c9c7a90f4e294a1aaccdb1c52026c098873f0e92030c2428497093a126c0c983551d563d3c79b9293033a020c748851101da13ac665839326310d5604d849d0326126c24280c9018638a4176813100b60d54753808105be4a4c0ce80b31d1a03b43f788e9100a04cc97c834b1dd14c661c89330a6030b7c1718ee099b738a4176809b02621ea466d92f39d564bbe04392af033a008c07b92ef01a138a604d813101b603547608e61258e3aaa66dc09b093a064c24d84850192030c66d82df010204c402d80b30fde23a44028e2925f23aac7a79293033a4bcc74852f9813604c402d8ea725260674746802f01da04cc1a19388a5e703b42f84e2999b6020416f809b093a064c242805b01661fb447d87c70936125c06192f31dda38a479b52f38102026c9d0813100b63a9c7748f2d033a085c22d80ed01ee005401d8e7499b7066466d52ef81ca03ac0e4528988023c9695d87d699b70bb4098879b19b63b54384806928423bfa66dcf2505da026c0618497093a126c66d8355135e064c1718e289e4b03549444e2981061214176809b00b602cc3f788e910fe3aac7a7942b25264bec7484355813604c43cd8ea706aa3bea66dc09b02621e6c74e83551dc126be04d81310f363aa477e8355a5f206720c9c1db03be3a549498eac813704c404d819301ba03544d787470e7e1e6c7878f4725120ddc3db8cdd1e861a743758f3719b648f424a83550c8d26be0c980d501ba034c04d81311e1e398494482ed06ee02144d780d1093a126c7a78b450326036c760809b0f521e940378caf270623442a685c290ab3c342448f128327064c714425b873a32720c9c8550326121412d809b02621d2c39f879b1c9e0ddc7768f251e5e48f479b848927224c641a5836518653c9612d8193090a393c243848d1e6e3c947a152e39d9e3b1a42ac8551c513b9e3cd92ee9c53064c3cd8f47091e122c797923d1e6d32069798f1690ab064c12d8eff105312143ed935726f50bee91e864683270bec0c9825b01360ddc3cd8cdd0f4a1e9c3958e291e8d0bee0cc82fa8327075c03f805b25c60bec16c80b30fda23ec41e880f0332096c04d807f06ee26cc0c98191001e03c40cf828f054a0aa41538e791cc23b647278053017a029217dc1d725c601fc02d82fb265602cc3f587ed11f223ec3eb880f1dce20a404d879b06ee3374994885526723bd242ac1d700fe026c1bb81930006016c13b807090533b9c0eb807f00b60bec99580b30fde23a44028c811dea20a442a4c8183ae01fc02d82fb26564b8c12d809b04ee1e943d38eff0e563d1c185860f0dce3202185c08901661fac47c88530f360d3c3f4834304223b3c15082a506153b9e17d825b01363b9a978c2a1054a4c72773c73f0e8e0fc432387a50f4e1e6c776872b1e8e185c7738df6a46b016c05987ef11d220c43f588f910a61e6c13b929525ba0e2c9b342fba46a4b8c04d82fb1dd948d6971879b1dda3bfc171808905e20a8c14f81d704220a9491a52e384b63c3a94cc377069630ca17dc27705f54a363cd92f0a46b01fc02d80b30fde23a4418809b04ee4a4412b83431d9d3b9e3708df49c9f1e943d3879b1dcd38a63708cde9c4f3c4c2758e8899031e6c6fc86eb1bed222e307936485f70ddc5a2425b82620bec03393c705d6096c242888b1c9e13a4a02809b026232041bb8f2f13663972445c485090e12341aacf431e6e4f542d0425b83ae096c17d82eb278e026c03f805b08c213a471480b30fde23a4402940b06a911869bb846111161edc640488b9e8e118624d8f2e84b70bec17593c7013601fc098805b1c4e48d49c580b30fda1fbc47d88e9111621fc9468f430b424f540cc8f370752118412d528d80fe0bec9e382eb1c4e502c91ac05b0f361c24386871d1dfe183c9fa8f4505be10ac9844e2785f64f1c03f805b1c4e3d3c9c580b30fda23ec44582fb013601fc0cc8f43092a08d42308f369e9f12747a14e2785f6))) (q (ReplayFast.packedGroup 6 0x16c05987eb0fde23e447487e10fae201497285550c4e501c0488e5500e20b049a946278106016c05987ef11d220c43f588f910a61f84152809b274209dc18686df0fd2097400282130696025474182c11c99155602d8e8926523b8a1aac0870262067407b80ed0062008c957819f252621ec66d8874869f026c0988eb1277e3a847548ea71d3a020c245834f03b6064c97a8e7e869f09dc06e808901364e8402d879b01661fac3f788f911d21f5c41883551cfe0d2c1a782570dbe0844978435584ee037404d835501ea4c8c734435580d2022404d805b071e01c474d8037007e087c01a83ab1d49061e1a2813701364e840c393c7277e4a4c0c59365277e4e2c1f887d106aa3cdc0438131033a03b4949938b01364e8402d8083072a02cc3f788e9100a4dec5b085a4887f0e740fc4355a77e021c098819d01da4a4c1f887d101364e8402d8355010602cc3f788e9100a0e5421f869d0d3604d221fc05b0be23c021cad3391d2d0d5602d8efd1d1e3cec04084eb282106967868ef70d3a3c5a0c3c3f1068a04dc04d932b030e4a4c0d2819326f638920d2c137068a4cac0c3808702620674076802f0e7e4a4c0c583f10e920d344308345265604dc0c380872526062c098819d005e03b41a683f10fa2016c21f80b30fde23a44028b31068a04dc9958187252610fc0438131033a03b40c583f10fa206941aa9363054a0e5221fc7490e7e0fc428887470c8e020c79f8e8f1e764c842758a48872b09dc1f8873f0e8e191c02d93d525224c7430b930d070e0d3a1aacf0d27da3a247138083266106960c380872526062c098819d005e03b41a683f10fa2016c4418e6d10ea3c340408217264206921a6c79b019e0a8c9b3418787e21cfc3a386470fa2026c3d287a71d624efc7548e9d0c2e0d343958395030d0d36041809b1d4203747298cca868b04dc1aa8e4f068a04c41a681db03be4e421a6c13706aa0d142aa8087252604c40ce80f701da016c21f85a509c2189c7428135100223e43eb834c8c4f0d54098843f0b4a168409b83450aaa021c949818b033a008c79182f10062006c01793470f521e943d3879b0c4e1c1478782771e5213d420b872f0b9a1a0496382cd04924c9458a83891625189e1aa8131026e0d142aa80872526062c0ce80f71e460bc49a3805b0c1e189c13b8e7525fe20d445987df069921561a5813a869b04dc1a64627826e4fb474493d304f64aa221fc13706aa0d142aa8087252604c40c5819d00463c8c1788031268e016c42a8ee31dc23ba4a038ef1010210fc99a862701663bcc3f582812559215609b8355068a155404392930262062c0ce80231e460bc40768031268e215413b8e751e5210fc738938d1d1d10fe3cd843f0e093ca69c68e8c887f1cfc3d287a70e92105c20e850b087e1cba738c2170102016c30792dd25fe122441a8e9511660d2c9754855826e3c3478593ed1d12215404193311ce2138420e4f23a68e1e943d3879b0e1a1c2439786490c4e4f4c7748e251d9b4e647464e75a71a3a1a738cef710aa085c96e4555a68e026c0988ea11d523a9c74e80dd04ee15542d285031cfe399e0ed938c8aab026c75393571d3e085c0418ea101ba064c75692d1246910ee2ac855523f10d161aa81371c9e0d541f883452526389409b818b0e961cfc9a3836508760bc44418f0d1c533bac9cc8e8e9c4b026c098873f0e92076c0e881931d0216942d089af8b7a14320c5c13101b6037497b818a91070ea42438083268e021c098819d01da4a4c02d80b30fd61fb43f788f911f623a43eb87c7100a20c444189af16633a149968134935f021c098819d01ee03b4949805b042e005401d8e711cce09dc1a592949107021c098819d01ee3bdc73793231dc110ee0438131033a008c017929307e21cfc3cd87490e1a0344151860f01a610ec430c5a52786168221dd34707e2026c39f87490326144421d8f0d1dd63a3c79d827709d60d2c598443b80b6020c2438eff1dda38947874355826e026c098805b0f36030c06480cf090a127424d8e2903260d14949819d005e03b407b82a310660d547858f2d1d1a39d404180b30fd61fbc47c88e90fae20149918133250a3ba21aac137019e1e6c0618131068a067401782a31066026c24e819301920d54134860f0c5210ea419c2df05b23bda21dcf451dfe3cdc787808110c10d56067879b018604c409b8345033a00bc15180f701da4a4c04d849d032638a4242805b268e26bc04080b30fd623e43eb834d9c523bb473c93231e1d0d1604d8eaa826f0d5409887a90f4e1e6c9bb8137278e0bac97793bf011611a479493d6826f4ddc04d81310f360d1409b808b247a11a47538031033904de1a2835526564ddc04d93a10262016c1a6808725264abc0ce92ef033e008c01880ed01ee0ba444185a509c2336c766869d1dd63cb47478e77042e13d41a5803b1e7204dc400880711f223643fb8833021a097c25f860f0c263c8c20b843b1e793b369498efd1d0e076c43d4cdb8262169402d8e971cfa3c1477a8f3503b60d2c01d821709ea4b947a58801100e23e446c87f71066043412f9295097e183c13d8f2b082e10ec7aa488385d2026c0c988751dce21ee0438131033a03b4949809b2742016c041848b0d3a3b84743834b0266201c46c87f10166036c06a8eb7258e395a43ac09b0326) (q (ReplayFast.packedGroup 6 0x38402f81d700fe3bfc1bb8217093e1fb447d880f107a0a3c152930f08c2067c0c8818d01e6396a24fcf0f1d823d0c06f93ee88c3038496f4037806e3aaa22dc69d27c910ee02f93e884bf4b2c596413b869603cc171805f06ee085c619825f0b2204ec41a4037806e062c3d487a708f201440c3843d24190dbe2a685cc869b30e463f8189155900de39f8037019a3b543a386470e960d347758f3f26420dbc1b28e8f06960fc661c838918990dbe0f58eae869b00dc0668ed50e7e1d1c323874b06de0d940c592831e8e0d34776834b08c20ddc743434d8f360d341bac37727bd0dc6223847886df00dc0668ed50e961cfc0f581ed02b60d74971855b1e850d560748025003a0d1e2218078868b0dd41b887b323f107b603a8e4903271edc7234037806e4a0c0c5c7a70f5211fa04dd311012900de01b809b03ae4d6a04dc1d703b6064c73f92f5013500de96d818b068a4d6c77f83550e961cfc1b293010f360ddc01b8eeb1d1e3cfc02f821701e60d2c61d87b70dd63cec12f84990b4a20d4270813b9166202409d403786ee0fc43a5873f06ca4c043cd836f01d200dc0f6834719ba0e5434e834b1de90d1e1f8837706de03a401b808f0b4a13841a38ef51d0a4cdc173805d01e623ec4018134868f0ddc3cd834b072a4f920f6c49903d9023e2ad8e5b06963bc201bc3770f3625f44c18c33187611642ad83950d3a116c0798ef51ea60d1c10b85a509c239ec09d8807100a236447487cd1082204400a828f031a00dc04782a5033e029473243558e7e0d143a386471dfe4d6c3a5818b06ca0ddc1aa8eeb1d1e3cfc990834b18710d5677f834526b61d2c39f818b06ca0d5421d873f0e922182234ca9d07162ac2230c79b06963a3474b839519e910ee1bb836f08763bb41a58e90887702f4064873f0e8e191c3d487a70f3630ec61c869d1dea3cd430a847f08f23d54022920886df01d43cd8e371c5e4fac724434d9e0a38843a3873f0f363bec32392f9187231fc649837506e215742ab87b30d321a4c8fc43458e961cfc0c5836500ea0bb41a68ea91c623a7c03180e906de126c1a2436f9d3a39fc1a58ea30d3e1a5c70e873f0e92026c75385111d5a13ac6188c73069f1ed41b7837308750d36176818b0f521e9c1a6846100d2126ca0782ed0f521e9c1c980e9069d11863a5873f06ca026c1c987490e7e026c2888ed506ee11849718e5b08d23bac7968f3b069613ac61844698e921cfc2888e5b0ab63bc4798834b1862139c0b78f4888c31d2439f85110f521e942e4846908c23cda234cc3311a23bc41a58e9488c3156c7a743938e961cfc1b280751c6e38bc2cf9298869b0bb43a5873f06ca01d43d487a71c723bf47708e8700c603a41a5834d09360d3e9fe80d0869b3a1c39f874901363bec2888f0109d6156c639418b9dfe062c9ad834f069a4bd41f8935b1e8e3b9c1bb83f1025e1e6c34e8cdd0ab64e421a6c34d02aa1cfc3a3864706ee0e4c7758f2d1e7e185c3db8f3b0b4a328c1c5814518710e4e3d487a506aa16842d284f70b990d561bb8f470d3a1edc945434f83163bfc0f68581025e0ddc14a939083db127c1f881ed1e86156c230434d80ea1d1c39f879b1c6e390472483770d3a33742cf92f50c8e33d471f418b831605540c3418b83163aaa1a2c39301a1062e77f818b1daa4bd41a280751c8e056c78e43458fea0ddc176806500ea26cc06880e91c85062e77f849d09363cdc7a78377030e1e943d485c90e7e1d242ad88d102ba141a0c3c0751c8504de78c81318ab63c72057c49d1c9d02a646c87fc8137127476a4075826e026c3cd8187247a01d49e38833015202bc0c984951c4a4a4c75540af8f3648f40458457013604c40578e4b1d4e06740188469092a3b9a057c79b011604c402d80af068a06740c5803101da11a42428495069a1f8c059434d80b61fbc47488051d2217c47a14345813604c402d8ea11cfe4b6c75880dd091e02cc3f788e910fe0d349f883a1075a3a94212840109c213ac2d28eac815f026c02d92931d424b6c75880dd091e02cc3f588f90fae0d349f883ad269502a624b8e4e80eb1e6c0c3923d026e026c098805b068a02a40578193092a16949f88e2509c20e841d6929309ee3a947508ea71d3a3c9c01f8277251201d21a2c137268e1e6c0c3923d08ae026c1a2928d1d4e3ba406e92931d990d1609b8187068a1e6c0458131069e06740188469092a1a521a7d347068a115c04d805b1d623a8474e931b091e037413b834d27e20eb4752842528461f140058258869b12549794345813604c424b93f1006249ec755418781364e841a2834d278e4efc94993651e6e0d141a693c7277e021c098819d01ee03b4018802f026e062c949809b274206949c5818700b6020c1a7862701650d3e04d93a1278e0e54033805b0fd61fbc47c88e90fae20141a7869d1df639bc9a0803b068601cc09a841f09c2099c0678414869f1fbc47488050fd623e43eb806700b639f479a803b00e201cc09a8281083e13847aa862f08310d360c38345026e026c098932b069e4a4c957834d03b607440c98e8d1d021264999434d826e0d140c3932b069e062c949834d1c524a321a6c345265604dc0c3834f010e4a4c0c58131033a00bc076834d06aa1554313c48b1e8d15569b182a50106021c098819d01da4abc0cf818b2526) (ReplayFast.packedGroup 6 0x39821a6c4871e5d0d1679b8695006e061c12e8f1b0f4a1ea42e493c70e7e1d247a18eff06ee156c46881730a0d0a560308f2e84bb126c78a4235811247da01bc0371d5507f6031804900f100de01b8f1a834b329c1c88c50806f04ec01b4193871230f20c8c79b06ee116a09dc16d030d023e03a8192806f023c01b934703ae01fc3a5873f0f3604ec05f80cb03223bac7868f3f1d7e017c1ce80df1d323cec0f583651d1e4dbc1a58c2b06ee1bbc3708efd27fe4b820c8c13b0172032c05f8037011e1d2c39f879b032207ac1b281a5053e0a8c14a82c1046a3ad470f8eb91d923a04759834b04e24b2c0fe4235854a1d2c39f836525c64d1c0eb807f046a0e7406f936f08b209741a68e8500ba0d121a6d36f00be0d1637092e084bb3bd476f805f04e24a4211ac74b0e7e0d947718e231e2e4fb40fe936b0712028c37086eb187a09741a641fda5c6155c2ae834526dd06963a5873f06ca4d1c3cd81a503fa3ad475b8ec91d020d2c1ba41fda5c6155c2ae81d700fe0e7406f936f08b20e5402e80b30fe2236443181fd0d3a1a643498e211dc20d2c73d8c2b0ece4f6a0fec1d71dea3c141a58eca834b1e6c0d293c927c907b63cd8c9d194a156c34e8f52827700dc047934703ae01fc09d8eeb1e1a3cfc75f805f073a037c0f68e991e7608d423085a103fa209446c87f1269202ca230c48508c108d67868ebf01be01fc3d4879b1cbe071414a81a3019e2b3c2d086ef0b4e4aca0f6cf0d1d7e0e7479f87a50f4e1e6c77e8377194a1b843958ca6827700dc047813b1e1e06440f682351d810d1634c8693068a30aa11ad3471dda037c1ce81d700fe017c11a848b01661fac47c881f08c207f42d0446180be02243cd80cf053e0a94160929104e23b6211ac05f01be0e740eb807f046a16842d284e103fa208c41288e911b220143f880b3090e49dc079885483fb169c0ff41ed8b024d1c0eb807f0f52071414a80cf0b4216942d384e103da3ad476494091ca2017c06c80b31cf61fbc74088e925ea21fc97e8ebc83db075c03f839d01be07f472a81a3124a07b20fec1d700fe017c0f681a31cca122c73d80b31c9a1fbc98b88e90752185c43f840883db1e6c0fe4191811e07b40c88f42852b02243d3879b257e0a7a0c8c74b0e7e1f1209dc037011e0bd409d81910616018c0c5808501c2034424c8eff06ee0a54797430b80ea1e6c7248e391c661a741bb8ed2832300dc047831104b64d1c0c8941a82774d1c3a5873f0f3606947718ef72792320478b89c7194a1edc1c582e726d63c4c47d8365105e4bd49a28f0a811f01d4047813b06160e4e4008e4082771e9c01b879b02760224178829f0546087c168808f01c6084401293470e961cfc3d280cd03c61c3438483650c1e097440881e503c601d471b859f1c8e38d4717805f1d9e0964079834b28190c2e3d380370f3604ec04482f1053e0a8c10f82d1011e038c012934703ae01fc41480d1093a126c982869b0f660bc43cd80890546087c14f82a500ea38dc2cf92d91c6a0c2c445931c811f04ec178879b01120a8c10f829f054a00dc9a381d700fe023c7758f0d1dae3afc02f8271073a037c4149290811f1e9401b87a70f3604ec04482f10546087c1088025003a023c05c80cd0e1a1c2412e880900ea38dc71993271c6a017c1ce93f284bb009400e80750f4a1e9c4048e3a811f1e9c3cd808905e20a7c151821f05a2084401282a5268e075c03f80751052023c24e80d101c2097471d408fa68e075c03f8f0f04ba0384068849b260a3bb403f81d7268e127c3f788e910621d2c39f839306ca4b8c2ad808f1db609c412b439380fe075c9a3849f0fde23a441887eb11f2214c3cd83930c1e1c1c38784610ab6056c2f844619d8a3b6c06f827127f50e4e12c827102b63b4212ec0751c6e38cc9938e3500be0e74948413b83ae00dc3a5873f0f36118406580cd0e1a183c12e8eeb1dfa0e4c0f181e506ca3a3c09d8f3a87273bf410b805f1e1a01d4720879b019a032c384870d0172031475f839d01be1bb49f9886104f23cf212ec79b08c2033406587090e1a02e406280370e961cfc3d287a7106a078c0f2836503160974408839284bb07940f1860f017203149a380751c723bdc7708f011d0e218402f855b01e60d2c7818ecf281a09e412e48358f36118406680cb0e121c3405c80c5006e1d2c39f87a50f4e20d40f5836503163bfc1bb881100ea38dc71d8e331c5e0e741a58c2a90c301142aa48358f4a00dc3d3825b0622204602288098e5e155633d807888c300dc03a85551c821184400c16d1e31118677e83771e1a1ea43d28ebf073a11843fa47fd8caa236a3facc9d0f521e9479d85910b0a326c9b68c9e8ddb3bf478687a70dd91a6e03a8e3b0d363c4a0fec1fd159e2b1c412845926fd1f8e3f880b28f8b156c2f892e30f6b056c1b243118f521e9c16681c50f6a0ddc3e287e30ab63b141888e628fc732745e2839d055239423e2ceb91cb23c4c0d1855b156d1ed677b8e571d6e3c040d1839d0ab62b1a12dc0751c7238ec719859f06ee096a2aac1870aaa1ed40b68ee48f6b15547708377006e3b8c3d487a51d6a0e7464e855b08c23bc22aac1870aaa05b478d47b39e861a6e2ad816d0be31d2c39f835d25c5155601b8187268e1ea43d2818b0322118624e828f8b42169429b85cc8323))))) (q (q (q (ReplayFast.packedGroup 6 0x1e40c5935d026205e2047c01303da018c01b9293010e1ea43d392af033a03dc0e4817901c204da01bc13b0f4a00dc009929300ea1ea439f8749011e39047868ebf1d1e059c06f839d02e63ce405981e91e76171c28584e50b563492059cf3925263a3c73b80ef00ba3afc9a792af033e07e441188e9100a04d427084e5273a3cea047c037011e4f1c41980130166059c0b981ff00ba076c12d80cb03d209740768e6b1d863b1407784e5052903b639f92930e92142c3d287a90b8e076c10880df073a03b212ec489282903b602e8083010e03b40cd819f256908467888f1309ca16ac6928389199903b602e8067005e03b41338343042204ca12dc013006e4f1c41980b303fe076c02e80870f524abc0ce81c901da038412e825b051e0a561088134851f3b0c27084e5273a3b1212ec067090a0344179862684b7004c957819f006e4f1c41981ff03b60174041825b01be0e7495a425b806e3c3a108c80711b21fc414a41ff810600dc9e3883300264a4c7408e89073a07fc12d84871ce6097474641ffa78e1e6c0308a011d1a09741ca40b381064a4c03a8e3b264e38bc719805d03b60e741088e2d01de0a3c0f48e47091202cc3f587ef11f223a440f880503fe04cc09a83430b064b8a147c075252638bc02e8083255e067c0fc8823104a23a446c88050fe204d405984e1090a12242d28e46842301d471c8e3b1c361e9c9ae80f71c560b3493d82a926e22f640f48bbf0d2e1a7c1a78e46811f3cdc009803725261d2c39f836525c64df422c821102ce05cc949808f268e020c12d81db052a1fbc474880505ce07a4185819f051e03bc73c430b83b64a4c047808703364d34076834b026a3bbc2728ef085cf4a4c0478087255e06740cf80ed051d0a5604180b31e1e037c760428f83b61fac3f788f911d2207c402813306963b8c75a932f087d096e9498e811d12074406f839d01661fac47c881f03fe07e474985ab033e3a540f492ae84234b8c9be845901064d1c949808f00ea38dc71d93271c5e38cc1a581db073a02cc59687ef1c6a23a44029351015f03bc0994037806e0bac0338013010e01d405781e101d60674017801b271209a49d9831f0aaa390a057cf1b002600dc0338367271200bc93d81e90e7e4a4c3a4937d030e05cc2858167039603343d487a50b9202bc75f8e8f1e723cec2d584e518ea0e4466640afa78e02bc94982eb1d223d0c02e84e91cf2084427580ef2465084602e879b0e1a183c12e834d09d24bec7a14037802600dc0c8c1e1258e062a055c0751c7900de00992930e961cfc1b2818701564cac9be80870f521e6c0c8936325060ba415182a5005e066c0e48167006e3c620c8c01325261d2c39f8365015606449be41ed808e021c3d4938083233cdc057d3dd1dfd02ae3d487a7282602aa01bc083006d02ae17680132526061c07480630f521e9c05580af062e0b3c9ae804502f204de03c8131888a11e2057c1870e96059c19f403788b64b8c04784591d16076c01b800301363982055c2ed0f521e9c9cb847e811f017402f8e84806f02cc3f788e9100a04cc1a58eec80273aac055808f002600dc3a5873f030e05b40aa835f02620bcc033874b0e7e0d7c971826d0c524d6409b408f802600dc9e3874b0e7e02bc9c580ab011e05540b6835f02633c840c88f18811f0ddc17593c725b6019c03a879b1c823924047869d03ca272c72e8e3f075201d4724869d091603ac1758317054a0a4c42188b31122117a057c01300ea0e4c01b80af002603ac17580670e961cfc0c3818b010a05540b6835f04da0c7c97193ab01a2079409840af85d61e6c31492bc815700dc0098075278e38e40b68ef880271e940558037278e019c03a87a70f36004c7208f0d1d7e3bf4376839d06ee01140708ca50fea02bc79f86e10dd6329c65185550e4d066610e8248802700dc0558211278e004c0cc81ed00ce1ea43d3828f00f2096c21e8478851f1ea43d280b9017a0a3a12dd3c70f4a3bfc0f680670f521cfc3a4807904b617342cd850d02b605140c88f2084b7153429d859a83db3bfca0583771e263b141ce81ec83331ea43d38346802700dc12e82f301561e9410881d7278e20cc96d80670f521e9c3cd8e4f017a12741888eff052a011424f87ed0fde23ec474880f107a21fc009825b0e0e0664397425b84ba0a54033860f04b6107c03c425b869a100c7974211a78e01d471d825b015e0c2a0ccc37100f102ae79b8375068a00dc0c38211033202ac07493c727160bac03387a90e7e1e943d387490aae1c3c3928f470d3a0b9c47d88d70dea06443078269003a01e422485cd0b3605141aa850c868f01140258480842300dc9e392db068a0dd40c380e903ae4e2c03387a50f4e06641bb85570e4a08442ae8499068e110c317801f082d15763cd87d1016601844e3869d1e6908461bb80e905d6019c3f688fb107a0c5c15282932772084410a82690aaa012434e8ede8aaf03a4175831e88c3103c28643759e6e00dc1758345093a09749e392db030e03a418b819906ee11842ae8ec105be0a9412e834d01d20bac3cd870d0c1e019c06b837509d2155c02283a9042a01e49dc841f108a2214201455d85be0a941a681d701661fb447d883d2772001410a809b0aaf3b641618e6088c3097424e805d00c2246c74681eb27ad116e760837581ae) (ReplayFast.packedGroup 6 0x16b445a88b7112e23bc26584c508461cd43bf4319864202ec18c4e898afe028c0e44e878dce195c38b4e85a3c61ee2741c54f24753a065598383193139fe2e885f49cfb128c28a84c4917b18743d188bc9cf71fb448a4e798aea1ec273bc57509ad39d63b9867f1ce71eec3c94e7181ee065a737c74524b939b62c485ac9cd71cfc3d84e6989ae1d343024e6587b6137a731c7bb1175398636487b09cbb0ecc20b4e5b9022234a72cc7bb0f613956368872e9ca71ac43e987189ca31d3c3054e4f8fa21ada726c7bd0f61392e1b687949c931614723c5690b5d2d8635f8b609c531af47144e4584860cfa721c6810c09390605184829c7f051471ec7790a2138ee3bc835e9c730f8426f4e378f7e173271ac6b10f921a9a719c4ad09b138c61f384de9c5f0ca419e4e2d87ce182a715c779028a0d7a714c6e10d4927f63df87b0938727f44e14e278bbe127a4fec38913f9389645a85ac9c470f849204e218bc600d22b1c5850ac5387e44c84c49c3b1d743c14e1b8bc6178401a4acf8ae22b3a67ac7b30d65336e29184c3077e120a665c08301021af43524a018626507a105c56b1401080e105820301a1324e095833e990305ac0e14c7f8fde1ae263ad3850efd30c62a285c696c3020c0408a48966323bc4694acf80fe01f41c181f703612a6e47787829493174c3534a01894a1592005d30b001609624e3c3ab087210524beccf7075a484a3f9c1a901210e6e2f2849e82770b641ce87f302760e6a492c5790391246e01f8425080624367928072921324248a3842f227d242621284292285241e7fc86171fe124160f380fd032d240e36d84809203179438448ff8a9a172e2e587ad0b892246048889103f523f6081819691f703a4025920a868b0e740e8834491f3076c1a5813291e3052c27b817e91d30924195833a91131b2c44446358092112403c43118bda0c42318c6310c6a1d4a472c085038d238e1db83b50ea5236e2bb847884af0d2c0f692ab04ad2366252855e91af084c1c792a704ad2356194833891a31b4c467c7230f612336176831d0e3f1b4c38f87b091971c8c3c4868e91931b342ab48c38bbe1812460c2ed062d22ee36987b0917315ec3d848b386ee075c0c648af8e161c24452c5e50aad228629684ad24e922761d1840091271be40684891a63e2082445c3b107dd22262ef8556910f4a8c08648838d92155a43fd33d03f521ee3f2809290e721cc08548798fb24c7c04948778e1e1a2243ac2c70f6121ce96a87f6831f04d49f3818e90e302a400a486787560672432c49b0756105a431c6c30d6921862bf81c290bf48942fc48558c060fba429c7f70215214694b8090909b0eac1f748498aee083a1d8c3b1075e1d4a422c2a501490d8e3dd879886b70d6c3a2836290832104a00839a813701f404d47e980be1fa2421c069245920f60e792d29073048c902483581024ee2419c48925f520c607893cc905f192491c40af839e02ba415c1cf283920a60e78edc904f01f475d407180b601c2039c05b00e517de3ab85f68bf31d5c2fc418d80fe063212bc05f04ad025603e8094831f01fc0c7440580c21012201c0610805024603e809088bf020c22f440180c21002204c0610811101e030840684b3017c12c413580ba04d209cc05d027104ce02e813288bb020c22e409380fa024a263c759098d132e3ac84ca89931d6426444c58eb213123c0c7550f011e163aa878489871d64261429381020a4a412d1d31535207e1c091c28bf71d5c2fd45f38eae17ca2fac7570be9207647888ca903723c4450481991e220e2408c8f111811ad648086b48437240410d480f92022122406c90110311a664748698901323a445247fb91d21fea403c8f925d91a4e47c8692900b23e4444480190e621c23fac87310bd1fc643988508fdf21cc40e47ed917622e23f5c8bb115d1f4645d889c8f9b22ec40d47c991c623523e3c8e311991f1647188868f87238c461469b921a1a6a3d9c90d119d1e8e48688c88e7b219c43c46f591b2209234ac8fb0d291bbe47d88768ddb23ec41546b992121e8a35bc9070f451ad647f87a28d6723f43d146b1920a1e8a34fc9030f451a6e472873c8437209c10d40158f9a005234cc7c900291a563e380148d271f0c00a434581b6016c1a2462781e6017496445f180ce4e222e3c7bb2495099e03382668b3f1e6c359426f80ce09ba135c06704d509a6033826884db019c13642a381120a8a14dc08905350a76044829c853f022414f455d811247d2150c0890541155e3cd86b6882f01a420b414b80ca052a052c085014915563cd86b489d31e6c35c449f8f361ac203cc06300f1065e04381968337021c0cd441980d2106220dc069083510560348414890b115c009445b8ede493a22cc3b324451076024920c872b019c8e6439380ea391a1bac0751c890dc603a8e4086ab01d471f434f80ea38ba1a6c0751c590d1e36b87b0868b4f0403843118bd600d2185c0dd27964c8a173c8e310990a5606e9322851f1b6c165425d8a72096e3b88790842320fc474880503d907fe36d847883db075c02f834b27750676034841c832307942d2418b8d9e0b3209dc8b310c904de6198389188d04c660580ed8b122ffa059c14f0675023e4338892806f23e440640138026064401b80ab002607b4031803725261ea43d3808f0172)) (q (ReplayFast.packedGroup 6 0x4d24cfc5a7133d4bfe2118f98a5f7174c35f85f4933f0c844cf52f58bba181a954c74d0e8214324cfca4700ce01940318f7d1ebe4bd47d285270a42146c51d8a4f25521de41a5899ea5eb018c979c16b1f214bae347868d0bba182a18dc0c7016e1c8434786d906350c86975832102d64bcc324832125d64bd421492fb0f0a23d43f685b3066e019c97c80db00ce0194832910f039e4bf6171938ca5f74bd4214832125d6291c033833712c24be68758273221d4bd61908a4725ee149c290812714754bce19092eb25e64bd40b5843325ef01a48cc52f580d24672979c42925d60c840b5928f885646d2190c3210c8a10ac814464580d24082320c6450e821902190c069064240821c9c57b1c650c86975841f0726291c033806500b2005c012842508524014809901f204a0c8426883e725e64044124868f054a1b6c38787b10e461c6c0b8901b2056403c06e827705ae0c3424781cf12324a3a979c067202601948028649148e09cc979901b1232258434787850e3a23d481587ed091e0b9441e85b2a5e74094033901305ae03741398065200a05c480781cf27190c86214841f084a407c0339013148e2154808827306414bae80e92eb02ca45cc034842922cd4bae032806302fa4bac20f8a470aa6134c978c06925df459c976c42522bd4bae20f8067004e005c29892e9084a10ac87d90bb22be45dc06d83ef10aa17bc87192e3807a4b8a42ac027002e2152190c96106422532974c06922cd4b962708552a5c7084c139838f0fb21bb411c52e18fae4b5447c52df8eba1ee245bc34b05c622da96ec4e10b45390636d8e40a5b714c42d152d9818a008c8ff81968727032406280630b420e4a969c897116a15bc2d752d18da21812965c03f00e60f3437787d8a00f1b1c80352c9894649aa963c0c9018a168a526c1cf100d2636526867913194afe36c87b084ab0e3c3eb8255100d4af625184c2a5670c1c1cf491b8746246a86bc06700c63df486b827d21e94ab695685150a422862956ca1f0a2e2902955c06506964192954c06900ca12b428652a78c2e09c44ad49018c8624043224a4786da4a848ba498d948e2634128894ea543032406285a0a533018c7c852958b4645d27b6c06700ca0d6a7b5cf6b04f23db2857c27b050242ba13ac06700c64a5413a90d704f63dd213ac06700c609d413f8f7ca52b019c0318fa9222609cc87652918db2090c7288338a51b1774321528b8d5a1abc31e47e985ae1fa2117c74d0ea208ba944d22b082d42de24d8416a16717942744eb9a16e09dc8594815817a02ec38648138452099a002c377055200140c68003001e3ae2002c81510264f8c3f38835000a024275cc2d51d714a1607181b701494a0e1dd87528e5b02dc05a83ad00aa00d2394c7290f561cb293bc19f03124abc7b4418f83aa03cc0d0818ea49f038403c524b8ef21d4a920c3c52477174c2f952358af21722919c36724d140362ee900ca45b1de42835223865a047419f520d8ad216142af520b8dbe175c35052098db6028c166520587a60f9401a51f98d8e0e0411982ff057522960458089114947de2a88688a3eb1bac30e51d39022237a8e6c2512201470e535865712c5451e336865312b9450e3aa85270ae22a6a89fd1231fd60aa489d50178dae0fba7a1c0c30182022c04487410ede3d0a806c6770c09401e11985fa9ff31dbc3c94ff18056099a7e9c75106753ec629a8ef09e7315dc79c4f5581160214366847e9ea71cdc1a0810909913d3e3a7824906713d2e3e884c29e8b15fc23f4f438aae13a4364870a9e7f1ad447687849e7b14ec2854f3ba01a401c0d18fb09e731b4c5294f0f810a022436c8f0e9e6f14fc26b4f35810a021c2be812b038d3cc604580890d821b1c4e58889137d3cb62ba852b1c652a6e54d869e9e5702140448fd3034e405a793c7551e4d3ca62e985f49e4f4e14792c66d0f013c8e25284c49e4319fc3c84f1d9df63bb278cc7d30e29238647086b09e2f1ac43e185f29e2b1f243514f13859a3c4606080b5063d3c3e12182ce9e1b175c360828d19eb33d43514f0b915e1552782c74f067d25e64bc8a6d0d8a25da4bcc6bd0d8225e2781c6670cbe257a77dc3911df53c061d48eac9dff085c3494efb8712262277cc5850ac13bde04280870af208240e24ef5823e0702779c7d509893bc63b887949ddf1f4c3584e1f9c3e1a7a727ce4f098531d63aa8c74936716144d94eed934e3bae1c589829dd30bbc11282689dcf0bac7714ee5a39614742c188a9116a16ba771c21d04d13b8602f82130d253b7e2d58fa69dbb048c1a04edb8d220a72236c57708da1ec276cc0eb03ca034276bc49b08353b5617482bd1da7087c14d4ed18cca197c6c54ecd8d8639fa765c6530cb219346c24ec98cbe17ec762d1f10f013af60328ebc8bf3174c2fc4ec38e2e3b063e988f2921b24342004ebfa6ea158275ec0690a113aee2ad845c9d730aa4048939b27613ade34e845e9d6b1fb435b4eb38d9a167a3fcc42f097e01cc3fc810c9d5f040c93d4ead8d2a1f62752c05d28213a8e07781a703aa06349f381349d43015c01a4e9b8bce3a663bb87529d2f02f405d87089d2b1b5c3054e93891e18442014e91819e02f4134801d00f13a3e27c80fd83ce03f40a54e8d89ea3a2e24c841a9cbb124c72e48b7839e4ba409c43218ade) (q (ReplayFast.packedGroup 6 0xb8e084817a84730b8c947806906aa4514733841f10fe000c947803b00d2009c00b80dd12c203bc190843b25b609dc16b82950fae1f643ef92c325461bb442c903d21d2084c12c860f061a0fbc2f78238861b02dc00b84b907ce04340cf80a5054a21dc186443b80d2409a190c96101de01a40338321122e10cc21d910c8643258407780dd0076107c03492db052a1f5c3ec92d5263e4a8c81e8ff30642254a81ec8550972043a733c17105c5254e0348065207a242607788f890ff0b8c947835500d2019c03281711212037448b842f20b221fc882491781ba01a4033806520be442c43fc27705ae399a1aac95306a921268c38431233920f636986db06390d56034806306aa161c4cb806902e2409a2c3c0c5016e15fc42442e385c601a4863443ba5c20a52171d2ad05c60744947800301b600ec20f806900ce0194884905d228a03bc14a827705ae1f5c01e92d50b4e20ac43f91991232161a171c2e30006042406380b71d120c5a171d2ad251e000c084841f00d20194031891702ee20f484c806500d24174033910908760b8c2c3443b80ca01a482e80672212036c1c790e91daa10ec89352f18f1e026a2c3c1cf01de036c01d80590fae1f643ee92d5100e4a8c37a882b021a07ec27084b90b4e161c5238552a55b000c06280690046067c0d08197213120f601180c5032d0b7616e883ca5334b9c07780af049a1a6294bd3bd052948e60d492972025456e06380b7062d404e0d49012a0470b04052501f8082404e06b8092a0231de41b24a3b836e05da519ca330a4e28ea45dc7bf0aee22ea4e0c605133f1d3426e487f89ca146c28f8a4714b51f560318f708e4301a40318f9b25fe3ea2269c721240d000e001806309a63e42322c06900ce1dd432145bd80ca018c7af44d3800616f40b5899e869b15fc26e403d90fe01c2001c03d0006134c322400380064bc2190c2af01290c6e2ee8604807b000c03492ef0b7a000c212816b203d000e01e85bd02d6000a04dc31b132d000e3ea832100ca000c27590048007018c1a683210faa12340338065133e10ac81490052026077404d8fb308ea11bc23b9023132e406c04180590005265e46792e2813700e406a89972036019c80980c7016e016497183170e3a0a9481582e50135265e06a803900ce404c02c8017004a09dc16b92f901364044152860304911f560349021007a134e0b585bc84ab27ec4e08387132d05963ea8784807b16f401e84d3203900f603185bd0642107c033806500b24ba4246901d1f22414c87d842b03ba13ac8bb885502ca438c85d803d04e6036c03887d725764b5409c882b0012004412a84089f3f1d142884f8b9f163e34217915a9f1710a42108f8a9f3b1d843c14edf8faa130a2e2c1f70b6916f62e283210b023af40348f6f1f3e3b7c0b18f9d0b7a466420f806900ca4ab4217918720ba13542728a2e9f3b160476f8ebd083e018c7ce92ad0852138c2108a2f09aa3e627cec5811d7a019c0328829221e419419b84eb21d609cc4a74edf82c6172a2e2c32100c63b7c7b78f9f24723e9494785811d7a018c27185c51482058c7ce528f80d2018c7cd52398b023af40348065251e4b6c97b905d228a139491c45c582c61712947c5811d7a019c0328429221e4194947914a8007037413b82d7100e3a943eb800300e14a3e275923984ee253a7cfc069133e408421490249f3b16ac7b84f6f80d24a648b3842922e53b7e03480631dbe4b8c3918f5d204e20bc7cf4f5d80d2018c45b92389dbf12143d889538da64b8a45bc429251d20a60318fa48b7b160475e806900ca018c7b78f9d1dbe3d742728a4086430c842bb88b725e616f41908953105210a49839172a5e716f41908953116e20a4034930d22cd20a63df882925e601a49719144a5e71efc21492e3229520a603392f30852443c8d980650b7e4334832834b10514bce96d82d704ee258406e8e6692c301a4032905c916f254c19085bd00d2018c7cd80631f4a4a640348063105e4bcc03380651efa3d7c27383371eea4c343df87bd0b7e4b8c7b88f8904e2258406f80590eba4de447591e30f72123c1ce891d116d4c362bb930782c61732982c6d50f614be616b8213055e026c04a83f90fca4d0c12c47e984e21fa2979c0631f4d4b8e06380b7063d12160648063004e4fc41b8c48506e1254e4a9806325e616f280bc56b1e45254e2de8953077e4be24a9c075064216f420f89530b6e16ec0b58543068e457a7adc027002e405a1a3c027002e0d1c1f7495382d645d2190c3210b7a3d6c971895300c63e442de816b25c5254e215895302d645da4a9c41f00ce4be40b584d310aa254c87d827321c54be6034816b25dd4b8e97192f89d0b1dfc74288eaa5f30c845238a5b00c628cc2928fa50642291c52d8a330a4a3d6c20f842b260a46d4033885525f14c162129188936f0e244db4f5b86423d6c2de52f9a5f2254a971c1270b793d6e034806700c6459c8848f9b066e3d6c87452db80d2019c8845027a33210cc8ce45bd8c8a267c2159029133e0c842de9027083e1094214901f204a032406292e320224b6c42a52e380ce404c7adc27312a516f620f899f084a10a40338027002e409c809901f204a16f480780db0a8621541f790110bde4b8a4cfc0631eb50c8603185a70642267c7ad530191024c1c917930b0012) (ReplayFast.packedGroup 6 0x2c001835504ae00f4390878f00c64bfc17b80590c2e247c4ad8a691f32005607783a300864de4479883b0512084c00a922f11f100f603380631ef9002e11c842b084a000c01d807504ae0d540b880ef083e03240628067007a063c0fd80db015a002c88991070f1e0434038809b21ea435c269903d0a621fdc96a830d0b464442086c06701de032406287d725aa0c3441592dd2221002e06d841f084a01d402c800b021a09343c78259049e026c8a0425980ea0e3c16e424f849a0164005803b00ea03bc3eb92d510560fcc23b846f132e452486e80831dc1093606d842b084a00ec0778059231a09d4876807104261f5c3ec92d508de20ac8d683f301061a52086c059001610ac086914f0586456a005c1cf01b603bc14a827705ae1f5c99d92d5258620ac1fd83f7001504360e780db083e109403a80ef00b21e3c086809b22820a5413b82d70fae4cec48c930b25aa0fdc415410d81b6107c01d807501de016481e84770fee02a44cb92d50fba11bc03882952292020c08640ad883e1094215803b00ea03bc03380ad049a3fbc7e78fff207a1e3c05487dd01360a547f1424d88561094077841f00ce09348898259220d09360d4807d01b600ec0778059057e01c4439810d839e036c01d80ef015e20ac127824d07e60fdc95c40ad81b610ac01d80ef00ce0164185810d222602b4876430b81b6032406280671f9e3f241c787d725aa0c3441592dd1ff904363c780db083e00ec03a80ef03520c2c1fa80710fae1f6496a92a31056043427084b90aa50fd604d90d686171e3c06d841f007601d40778059015a0afc14a82dd8136437215fc1a9007603bc9e540ad80fa02b20fdc41f084a10ac01d80ef00ce016486290b1219e07ec7e3807d01aa096485680ad842602b41c783f31d59096606a803b002e0094301903d04921fec15287e5104d07ee03390b1007601d40fd90ad207a11dc05489970fba0a5485a41fb80ce42c401d807500b2084c23b846f132e432c85a808307523ab414a40ad842609cc03e80d5071e1f5c96a92c31dc204d41fa80ad04b1063e001823906aa095c01e842b084a00ec0b880ef083e019c02c818f218a42c486784d108ea21547e390ad08d601f406a838f04263c04865418f847210ac12b800301de107c0c784d108ea07ec186882b148e4b920fdc0db0076019c401922f263e1f7480980711f9e3ffc13988551f91063e2b382390856109412b851306aa000c20f80c5004646343c7857f0af6065c2a9909709c2063c0d0893512561e142528ede807b15dc2a785430b4e107c212842b00ea05c41858587007a16ec8c6403d885601d406380b700ce005c2dd9113219e00f40cf81a91ffe11bc0529397235a0afc13a90ed0106121c16e912e807b073c06d803b018e00f40fd827510424e5c98f90131ffd16ee20f809a8b0f00ec05b8067004e005c85a914f228243d406d81cf07de21542f790dd04e60e3c109803d0fb2067c0d486ed1fc6211411b430b8a8610ac212841f0616134e17b806704ee444c86b8855220d0c2e06e85430856109401d807501de107c03887d725aa0c34185918d23720d1e7ad83468617037401d80710fb24a8c3eb85370a8610940b880ef083e019c02c830b207a24644a79107218a0fdc16b8a4c8617037401d80710fae4b0c96a80ef00ce134c2129107218a439c16b830a89a703bc06e803b00e21f5c96a830d00ea107c0338f5b11f244441a3c5bb0f610c2e415821307f6096212bc00301de08e4084841f00ce01940318257085200ec212830b1eba443c8c4857702ee0d1c8a580dd052a09dc16b87d9254640f487592ab11ad0d1e03a80c709a50c2e11c8355068e0c2c2c084eb1d7a2162185c239083e095c2148003007601d40778109018a02dc033806500c6291c0bb8f5d221e083c2c3819f01360c2c8a54347868e16ce0328069254214221a3c23904ae10a406480c5068e13ac2ce91b2868f000c12b8239085600ec21480ef021201940318a410f0a05dc47a81ef0fda16cc2da830d0ade15c4443880284af08e400181091052139c12b87df1482149c42c835484af08e4414842100c63e640338f7d1eba000c27383550212107c063857704ae0d1c3de85cd10fe0dac4f1898d129e1c3c18392071f1121fe03380631efa03240638027002e3cb442a83ef1eea19fc33a92070e163e249538faa868f15dc0318187021201a40328a4f02ee142479685bf068d095e20f8239105210840318f990aee019c7be8f5d0006109c2738109018a0194011852510fe3cb442a817704123dd49bc81ef13ba24ac0cb8213071a23dc1c18f6904ae2004138839e90ff042406280b700ca018c0118017145e28fc0bb820909b224b40cb92771ed23a8c7ac846f014a3e8c2ad91eb0b7e3e9a43bc8ef26f121661b68a4e8fbf01a40328509072616045238a330a42149452d44d389a6265a21dc7430ea20d921aac06306aa3e42129c04100fa03bc0e7901301ae1f943f092e70d32201c129813286ab08e4215917706aa037489a835501aa018c055806925de3fa423a88d125c50d5611c842b0006018c055841f00d2019c00b802506aa3dbc97790fb22ee0e3c14a90e3226a215430184d104920b1446587b086ab1f5c96a800300ce0194829890921f50c868c1916f0d3a4482186c1dd09d604d211cc23925d1)))) (q (q (ReplayFast.packedGroup 6 0x33da7b8c5891b913dbe293851f1ba928ae0018a2a93ab000c4ea4a25800628927b4c02f00620a8c0678cf69da3032c0668ed09ebb148c66d87849eb70f744174f37804e3cda7acd3950f05292635f8a489eab08040684f37819233da1ddc3bb19ed336e2bf88ed112e336a780c7750a0d3a9e2eb875f11ce3a9a770c49705e23b4276fd1fb04153b6e116821f0c0d3b461518ecd806633da765c6531d3a21de43b89109d7312d401a4eb58cb62dfa758c3dd20193ab628c8a9a9d53197c38b4ea791da1e02376c75d0dda234a751c6750bba3a0218dc67506353a7e46e87149d3b1d9437387b884e3209c38b82710c3939f673e8dc09d0b1dc429c85069d031dbc31e4e7f9aaa1b9c6a74e7d8dce36f2733c6e10dd63812720c6e10dd636fa71ac5850b12364a6adc51d0a4e356a713c4a52419293e252920d0eba293a185c4b50ea50b96172830a9ba712941059253098535d62c88dd299a712d40a38e3c94d31afc69e4a5b8f7e1722527d2510f0129362eb86eb0d5129061c48cd2947f0e246794a33878a48fa517c6470c7e19f420a4a1780ae120a4e3c5210a2a35c24cbc3df090526361f58961848a182a4adc1e101a125561f5848292a71ad44a7c8ed26f104360fb810c929b14842918d86926b0c1c729492d8eba47ca495c2e9063d247e5988e289233000c50b48d78eae235a48bc51b1b31243611282ef0545242629085230a2a35d2478c6bd0d7e2c3246bc6bf0ba638d2468c75d1535001616c80049123035c44848cb83d623c2003c043000d10ce2199112804b192c01248bda15e3ae245bc65b23990fde3b083f6835f0dfc0d7488788564bfa43fc6bf248121663268ed08fe701043f945638ad2158a42ac7bf0e5d20d6369872e85bf0b7c41a483380c220ca2d8c5690b610d4e2ba8f36844f089c1a9484583d208e2417c57f1c8120ae2bb8f548bf31afc2fc48298d7a482a413c64b1d991fa62b78e7c815f017405747db8f7a4842383c07f0f36020c754923d1d4e020474f93c71d3a1f6c75887470e7e1c1a3efc19b00621e6c95780cd19ee004a3eac6cb1c4d1f3e0f4824c8e431ef47d8471d823e48ca022c045249d1576177855c8e0f185c32389c289eb126427a89c68e0b14fc2e146ed91de1e0234ac21d04cd16f68f682b68b77194411986c71cfd161e175826c89f7194411986c7050a39fc45f8836800f12fc0874001800e0004006890c86a70d4c13544f1843a09aa269c5df0d96181a23ac7191d821e12202c3a3080911ae740837b06fe2b0a22fc37b06fe2b12204d171230a1a7489143f78a32128c27843f58aea13621f9c0eb0b950b5e33082d686ab1de43bb8418869f198432a866b1c190d1e3bb85dd0c790c3618686530cda2dba186cb730cae3632172c2e5105d0c2e7d482e5916e409a16ec2d71b0e19b45b642d78cde19ac5ce42bf8c96198432f8d8c852b361c7658d8284eb13ec93c4259a3a61c5a12bc21f049106be2b681ae84a717a401a424f8eba3a12126c10524f508e624a85a0846f1eec0fdc36d0f2502c636685eb08ce127a04dc03b01ba01c202cc705019e1c1a012c5d11d9a1b9c45e401785d609a2005c0510149000e03282390016000c2de842920c9000e0058355000601940b890368007005c032806300160d3c1aa82390006107c0338025007610ac02c80b1208641a47da878f0136404c94b904c81630194031834f0f5e1eb496c857b083e019c03281fb208641a47da903108d6215403e901301e2418c058903e80b3016423a81fa80b3036c215806500c60d3c06480c500ce01640fd904320d211dc237899720c64134041848705ae0a543eb880703a6168483342138afe0722012c063001601947af4017801616f420f8239001607ec2bb806500c60d3c1aa8003018e019c0138017004a00ec215906920861e3c0b8903701b6150c1f788550bde40fc1398213071e1f5c3ec8805263e1bb480982371f6a0a9404d846f209a418c15384870752117c76d904683f701942de842520b5063e2bd84dc815b15ac25284c2807b1ee48f28782802b084c3f4400b84ae000c1aa823900160054056803c81631f841d48ee0807b05c4033806300b202c47be803d1ee1043675a85b4807b010403e80ef039e035c01e90128163004c20f817101de019c0318fa31efa3dc47ac84870752073c23a80b11f12043409a880b110a102430a92f11f510436031801309c213ac7d392c708ea150c1a340b1839e018c7d184870106019c7be80ef00b2037c16b87ce815b095c00a800b06aa05c400180ef0472019c031805908de02b40868f7d1ee2073c0d480d7203e00f63f2931f25ce00f409a80b107e6094a086c00b00c63d62056c06300fa3d6203ac1cf01be3a9201ec80300ea4f4200ac00b00c600547c4825706aa000c056803d02e21f5406f81cf01de0314031802311f24b9c41181f9033e06840cb8f68815b018c00580151f12095c1aa8171073a1f5203ac3f702690056971806300163e6411c80630016000c1aa82570e421c747d5848f007a185c3c792ff02e21f5424282f701de107c1d1809b00ea19cc056801509d60c349188408802b002c12b80631f4e16dc00a8955078a15ec4a640ad80c601f40418f5908e23e8a00ac003008608e41d1848f05ca073c0058059002a4a6452d930b03ea15fc49a40758472) (q (ReplayFast.packedGroup 6 0x4cda9ffc7750c7d4ff608f81c300f203f40bb53fb81fa070a9fac57907b649d426f84af27ea1eac2418479037a48842e553f58af217342e181bd244211ea4b7c00312dd4fbe14593eea7e7058422653ef88ae1a9a9f6c3ab08311a862e986a0a7d7193c70b53e98cca199c32f8b70a73b19ec299939ca7cf1ddc31f53e58cce2d8a9f1c4a50946348a9f0c6e11d861e129efc54d1c6d4f76252856b0af206042b0820b0b02115c2e581b708f54e463709390a7b705ac2e650ad8ee642b299bd3370d6513be3b384ef0f714db69b682baa7b315e49ec44c78212131a938c76f24e14f6610493d6a4e31ef42a592709d7f1d9c2c884ab1d7e1ee29ebc7bd0a9617329eac0bd0b4937469ea92571ba14f5628f935d1af94f4e2eb86a2a79f0e2c69953cd87162ed29e5c51d1b2d4f263ba875304a7179c12953c78da60f6c23c529da53a00d29e1cb5b27830e2c59a53bf8b2230029dec76323f54eee1ea84dc914700cc12444ef914613ba9dcc65f276721dc97751fb8ba61afc8fd503da07a17d29d5c51d0a462fba8f8c6bf23e147ee33391faa747115c2af48538d26214a9d0c6dd0c814e76207844aa7371b4c241539989663a6a779cef30f093ca63338b2e8e7b08cc794878487971cf41e553958c9a199c5c8434584ee0d128f8c77f1e5347c47945381917e225c794938109894e4e1c08baca7231afc331830704b23ca29c6c129013e084a9c5c811104d4e260c081c284bb19f412e4e638afe398a86ec7bb0ee60da486e538182124e4a2e3c7710a72171a9bfc05303314df61df8480983f0c1c60f537b8a721e5a60fc6630e2d307660e86bd0d821afc60f53778b0a16246e740ed8b0a03b2970c58525c14566370830522b14dd63758bdea6e3174c351482d8dd620b29b7c2b926db1fc446345bd860a16f29b5c56f0ad2357227dc25109f53c5635885d31e294d9e2eb876b0dbe4d96128861ca6bf05440ab81c2a6bb0f6c971535b892e418c67b5359806612da999d33323cd4d5e5ec823316b14d4e471819c9f8f1d5c7e3535185e6204a9a7c0bd0b454d3608f833ea69712cc9005349860a0c0c5aa5347860e2f4a6e9c6c50ca61b9c6e943bd8966102c1de5345860a0c0c5ac534386061c5a9a0c4b30ea511d6336830308e94cf637092d2a677115c1df8478a6730da49345337914e158299ac129048e0cfa999c8ab113202b2998c5891d394cbe1838b1ca65b0c1c591532ba40a1812994c36b0f2d4c9e1838716a64b0c1438b532387ca1822640c17119014c86182830316b54a0635a9280a63f177498d4e438da2390a41fc2f304cd085610a8699107e4ec214ec21f05394c762ee8608a637103c7f94ead8ec23ab298cc6d120614c5e368860ca62349143c151e7894a479a987c14520214c3637087149d33177474c4ef9894a3be26b1cd630cb2196c5b34d639ac619c45bd53078ec61d7c63649558afe1b5c04f89549ba70c0c9694db386060aca646cc8d0a42318a6cec165098d357e68b85271a01356e634852518b524266af89091ab636726c0c56b1ba5357e6af93071b01357e6ca8db30a3e357a983c5190a4a35b26ecc4150c8136066c085171bb136766ce851b1ad14bfe2eb86df0d452a6e3aa8a9aa5f31b8412748e5810e239297bc207039203840bb52f398a2313c4148c4ca5e31d8c3b08c44853b0ba414e52ef8dc24b7a609d2ef1bf21b0460952ef8d7a1b1460852e98d821af45dd52e58b1214747c492dea5c715f4090854709bd4b862c48d22a5bb1b4472c52db8b224b7a96cc55f0b223492969cec326f14b1e37386530e29126e321863f09361052758c6d71d614b0e2c887b8a55b154490b52ab8d6a21a41cf50138a2a404a613d287089d307661386c50d863072613ce0f0d8e309a026c04d01494a9e2b8856915f54a8628e85271ae13dc62c28f70990b32141c58d3aa53b1ddc2f48752a53315a453e5297958e15a4564442d885a109c8c3528f8b223742941d2430f0549e61df8ec4a4ef47c43bf46ed8cb21bb482152538da217743398604a4a31dd43a951d38d7e474a927c4970e51417e368905e9e971b047a5483d8e4a20f43945241a48a1e12762c6bf1d8a48ea7a5d043253a482a462c6c70d6921fe1e2887f1e9623127d8cfb10efd4896133864690d72044435521183de172a905c6eb0eca1ee28fdc23323e547b63dd86850f3147962918c86a3a71b045ee4fefa20a3fba8e6c4970e4945be2bb85c2a2b715443cc45f1803a17c28a4c5890f71448618b8728a22315bc554510f8f4623aa885c5d10ebe4d7a710c60d0c0e0fac710510783ee0e7a882d3cf0e5d43d69f0872ea1d71fb473650e98eee0d8212dc53d04b53c863b887bb1e41393e3ac8e4ea1cf1de40a2850aa1c702340da50dd8cf21e4a86bc3bf011a120a865c775081e141a858c66510fd42be33d8724a15b152c2e3506387724a0a82fc7bb0cfe1c9282dc6732062190439483472769416628c85231ba1407e06780bd203d410e2eb86eb0d41407e18b901ea07f47b415c503da3e21e12818c5dd0ce6181a813c1f71eb1407e24b872aa027162496987e89fe71dd431e4fef892e1c327f1c4a5094637227e7c51915e53f2628c8dd49f8f174c35f8fb5a44a17d27d8c8ed1152472a7d5c0bd19ed3e9e3388659172d3e8e3ba86469f1339ec2d64f758062) (ReplayFast.packedGroup 6 0x12d63ae8f0d26f10bae175874f04864d321b8d0b70e510bae3688051282108ae86a839d22ad055e62a8c5b0a46318a028c6d1045640c433980510f7e090c3ad405187ce11bc17582a504561774368903100a20efc04283d7047e513444484b51212055c48c8a25000628643609375143e128c9b58e4e82af0dc4022808500a208ac17582a508de0f5c2bf84b512120dd42ee86d1206208fc04c867324023e7c08c81570e86126c46693a50e5123362bf86ff0dfa512a0abc11906763a649fe81b702ae041a25ac5dd0ce61b4481886450eea48047cf84b500261d4a2ffd2011f3e17fa175c46f17d608ac2ee86d1206219cc1eb809920b615fc0099397119a033c1758e34a0b72fac4b786d1045640c40428673047e0f5c900811900a20264394872f0dfe1bf43d6944a9c6b416c9ff841486e30f9c1b84beb97d608aa6b1c777065e1d4a5f5c6d1048640c251dd4211c690dc611585dd0ce61b4481885530eea0dc416180e5062e1bfc175863e86e308ac2a987750bba19cc322846f0da240c40288085047e1c7439480130dfe099c32183ab09e63e7c3a9422b8da22fac152822b06e21efc3adc72f220a4f122ffc11906750dc65f582a5010a01441158d630bfe08fc1f3846f289a22243ad8231008a02341b882f701ca0c5c06380cf07ae3e7c01a841702320b94a2d8909096a04fc51d8106a8b7516c70e8d06a8b74dd4476880f05761b046868cb7871232da1b8cbeb054a0214028822b1ac617fc11f83e708de5134444875b04620efc022872907ae42dc17283711abe1c74a29c38b185b0e24616437186e24dd61be8381192d1d6e289808500a22fac152822b1ac608fc2ff8231077e02342378553289a1c74444801326ea0bdc0728317018e0f5c7cf8035096a1d4c3ad945328420e043c188ed101e0aec1c586c118770e2461d537584561ca41df937528a738d43ae878311da225c879941f015a34143388b58a6eb1b74a10875d0f063c3647591e32869358e368860728c2177c05b80c701921c34890437186e2341e688838919750dc604687550eba1e0c476880f112e46d46b180ad06e21ad43608d7886e31e742b782bb1a0e0bfc5b5422b808a1b44115872308de0dc48ff422b8da211bc11585790f7e4dd4395422b87ce2fac237822b1112516ca298d451a4232a46a98d570eb215bc1be86eb1e19514e6af9452a8b708aca2e8a2b0c060144042945aa8bb11bc44486030c920144a2985131212047c38e833f28861d443a2832b065a160428383ab2511514e32483bf0e3a43caa15c3ab1f3d08ae237822a84bf514c12f424fa886093a879d0f32855513636882a128c61f52a12c2ff0561306e2938caa97db34841c48cc897d701441df8045010a1b44051944d05ee039418b846f07ce0f5c06380cb019e105c1b8946b13fa5184118871d18360b945d58beb162e2fb4612c2510cb64eba60dc5130b42306ca348c250ce2517260dd425183646e2a36d30f0aa551ae022944d08de0dc4368872323fd519e3bc830aa89b11bca26545d8cb22c8aa26d45d0da2028c39787bf0f4a1ca436e8051077e0114042896f28c208fc2ff946307ce0f5c90090b71f3e513438e94670aa60b94a34cbab07222f02a33c4b5027e1d4c284875b0a26519ca348bed184b309432e8b28a8d31e0c6b188ed11d6225c8f180ad286a2f62a33d42528cb50845f254638aae1bec14d54618c0e1d3c2f085e3067e517e08c8034a8bb180c0518051010a25bca2dc3d728ab4d347cfc32b065a00d2468cf9f00790cc63aa88d0865f0cbc19853758e36004c3d84f9fa6ea0e245e586eb1799044e089813f096a3e7c0835375a6ea2f82a12d0f3284a2f52115d45501460a8411594598c064d32a2bc7551d4d5156368879b0faa1c6c8ff4c1b9836161460a4331866200d2a29c38b07222cfaa28c2f304d1513e9708d06a89b12742d080cb0e1900f63ae803c919f233c3034e3599520e446294d959c6a3652a25c03501a208040ca81c29287017c02d8287128551266a086eb1a7d511e1ec8121288b488c19f832b0069093e127944707225112a23cc4f0dd63132a22cca50dd6328aa21d37911d60e241c591e31876482c61c544199fa1bac67c543f8f6e45e2a1ec12b068150ee7cb9439a27609dc8805435a86a1ee208dc57d23a200d408d84d893fb15e44fe54378392071c100927aa02316842cd81eb202150d61c58389186a1614619533399d633842c29332a867028c7a25431823e0d0294fc75106b938fe71f8552991b0e2494f4c71991a31c2a17c523185d357e6af8d111a4214846a24d5f9abe14942918d06a85b08242e550f3a1e61e12a15d41f284b1e144768897015a3b1aa11c5251959367e89b839d217936566ca85911b3d000603080008ef71dec3a941bf837e1ec2a10c38b071230faa0fcc43283b0e4464c541b9a7616146a250f3871623b41c48897185e02b461940fb8af2393207cc0f901f61d4a7aac2071ea93de67bc90f304f63e1a481c57f1205505e1868b711b16196c6c8541586d60d72a09cc9f193a293c64c4f7984f20a047bc54118486182a43bc87725bd12f63ae87571d8a12f44a9540f841223faa06c1ef0b99502e24c845292fb25f490c540988fe25f64be84632441501ea0385250a3235c2a03cd650a3e3662a02cd010a3e344aa00c4a50ad6))) (q (ReplayFast.packedGroup 6 0x12026ecc32f28cd36060a290e70ea238ea669c4130dfa3fca231c5e107b21812103c0b9040e118a638c0d9000928ae68586eb1a19233e3a7874106bd1c8e25284c882af1ddc321402782ae31c2011c6d1004e008c12182d1062a28ac1f5807904861b44168857f119e0c4c1678cd30e46061c8ff4d5b8bc608f43034cd39db60a8a62dc1e124f5233e368879b0bbe233a515c6d1059e0b4430583130bc6177c1514a258ef24d0250fc8150e55286616782d106260a8a08dc3291d35008e01185130afe1b44512812b1c6613643a489fd023628ac0018a1f0a3a2862512c0230a2615fc01386d119a6289462d4cd38f7e27f43cd94090b8528960118a251abd316e6af871d071631c2512c389077517fe37d82e90e550ace14682b28617501428c85251a050bae03c817680471b4401187bf004e484c90c83d7203e4fc48ff402380460bac08dc6d10afe04ac472830b04aa009c08d81c8861713743a6830a82370fb4a23823f0bfe05c408d430b84aa137430584b1240109561ec84af09b9080637b859e816f1dd418540238afe009c3688483016e008c515857f004e1b44100847f0da209543768c5a84030fac1eb857f004e1b44301847f0116515209fcbd107122f9205bc023145615fc01386d1090615fc0138201144a0fac1df86d10bbe009c22b808b1f3e516430392010232071c0c080b717da0e2499940b79a42360469d4023804e15fc05b8023027e0954512c6d108fd25be64b83911881246640a872884ab1b449278c5a827f009c2bf86d1027e0954301848084ab1924368934d0e9e0ca430583bf21e504fe2bf80270da204fc3018482827f115c324878511da4a6c33980230da24d343a7832b065a0ca4305895503ce28944b7813f04a9118e93d81c483cf022c23140238bbe02dc2bf80270da23874476889719a6181c0f3808b1232119401181190e52071c37d819501a2047c93649198bbe18141df860701160eb448c920099a7387447688970afe1b443cd87b10bbe009c38d859f0112120c4aa80b1077e180c48c945499030e2c1c48ba6983715bc2da49199232000c0568a1a816f15fc01386d1016e1bb460d847e98c702d4060831698371b4460d8c5b99ee17841eb860498371b4439187b127e20f5c2414beb8c824ffc22c4b2ba7fe3762376c0cf0dd9293e71f922c816f15fc01386d10bbe0ba49268317016a02dc23f8467149e1c8c0e281c91656181a174c2e905da167a595c0f72401293e3cd86d123fd262e174829a91a3094469a48cd80ae1812460c81511811bb605e8316843f087c1504463875a00d21ddc3bb1962149466043bb8a46306a1bac0ef026901469f88012804f02143688051004e15f409584dd0e9a12bc258860b24020bae38e800313aa0e2c4c541579ab6149c0ab414385d6050a17ac38128490baea33934a849f3e4c89b827721f9009e02286d1004e061c4fe422b81724f5209fc6c12085044e24c8416804f0bac02886d1049e15fc04c80270c0a1d3c1dd402785d6093c376823f004e014492986d10c9202642bf804f04620214046847908ae397467b8f372442033c24b922b1f3e09a409f822b06ea044c2319379282623b414688a91a6e35047138d1c845704fc0678317045504fe484813f0a1108ae32482f5008a08aca10946d119908ae115903087771d043a3847907764d6c0679120919b0e2446687b7236d23364669441237d1426289850912111bb602886d10c161d3c9a644b58eaa3cfa127c02705d601449298085011a1b443cd85df0c161814118804f0c92079c22b8e5d0afe119411f91ff0e363acc145829b018e032c7cf92010b42093c6af81132836344469d8d451952354c69084a51c4e0e444558c531036334c9358d2e8227046419d9379282623b447a880f10ba22a4231837d05721e7425a818126be1c74089810709421bb4456c391188d1bb690692d8896b0df41c883790e7615946238d3119a643ac691446397aa2f6c5278bd8849f192412782f583de1c74a10937911ee20041c482f507164ea4595424f823202340e18181049e0e246708bd119922d441c0820b05fe22b417382b0849f0e2438e937911da22a412784b485eb2f1c5e28a4f1785093e1c587b7186630bc8f38c34845751b478687b70455079e2ef86d10faa155c10f946282870ca4925402780660bac36880510bc2182c302802724a6079c2898909096615fc04c8201054211e472e846318c6141c284922d0e7e13c48ff871b0e46242404282f502860342100c5e10066119ca2688c883cf1b4402282eb006201442f086050066182c9298beb0afe026464082a10c92009c23c84571cba118c1dc81e718c60dd4a098201049e2344a2792e117b6350469f86c10dd923469bc88ed115200f47d691a1232244cca24842506ee158c682437597ca506c6ab8f4b1aa50806a09824f245a0802127ce3f0403093c1c8875a83cf15fc23c8e5d01321924022808518c6079c71a855306ea47fc38d820101a20bd438e84f0919b3eb48d0919122a623441c4842505fe2d020f3c04518b606e493d81e7119a38f4a109031a8861edc25a4c818e460c5c3d880cb01560dd493d8c809e1b434c1ce91529c6b0804068871d270613c48ff871b05e9318e2d0884503ca316e08f81c297d71b44028857f08ce11e2466c55302ed1d6e62385851891) (q (ReplayFast.packedGroup 6 0x12ac2b0464b818202d40448087062e25ec14690d9223641f419b8f2a8c27258c0c28a6f059a0a0453187570cc61afc5388f3914ba28542b8837f03ee4aaa0c2c089254e298c328866314d6080453841838306061495c42cd81860304044802b0c964a9c166895d04d21e645068a6f14d6274c787897b051a1c34309479992ba0b3432587990c921dcc4d987ad24f926ce36b8a528c2726cc309861121dd26ce894861521e126663b9936a92bb192c1668649068e257452f89991e1e4a9c044946f14de258c4e9897b051a3e0c17f8a1493334a9c06180c10e110b36166895d98c63c3c3254799a38629c2166d4890c960b34060802b0c9226643cc826f13fe269c4e7861512b904362b8810c9333192c16686490f322664060864b254e030c386802b04de26cc7bd4999871626623ccd2a70186030475187990da21c224e7c089010e3e141bb8f649367185477647998bba1dbc321869525e90b36a448e8107123a0495380c3018202fc042808913961e643d587bd0f760b342d089bb0e12273c4b389b322b11e6632487989d03269c1c889888f3302d400c87989347268c1c389d28f3301e42a8836d0f31297e3bb923306ce0ca40a7835e92bb02240438f7706ee3d82325cf1d1d02192c52f8a6b141a299c331895c941b1dcc324936a8c973c7432489bf0ca2192c4b1877326d628341c489ce937f26fc1c489f89ddb0304015826f0112021c7bb8f6106ee3bb2480c0c301822402740d4871d023c72419c1d501e613ac94188329d031dbc06180c1016a022c0428019011200ac32483690f261eac3dd88af063e3a041668f4ea913268c1c58a14a90f274c1c48a149f431eac1664005834600127bdcfa10c263deaa42c0c301821c2422d870c9c431b5c7104e658a8a399287ac6e121e9520e36b8604933f15ec1f3899f1c595206332876124ed2acea408ab90ade2acaa40c5710ae633024f8cd170ae22b0a493c9f10ae2249a93bd277206151fe3329442a8fb15c42b78ae6a8f751ec2b6856b156551ee55b8573197d51e6a3c8cd70ae22adaa3cc56d0ad22ae294bd2970ae215b4698547787b6120a953c089011622224b0c6d907da25826f5c5e3047a38b2582d2a7160a15b46f554758d7a2a6aa39c3850ae21ad2764c5c30f5e1c92754c6c31d5135f63618ec886eb076c1ba494d9afa25346b04f0d9e1a1c92a38c04502ed4d963bb83648ed71b3c2f2859e8e4f1dac9b24587a762161c393546f86d239d2a36c2f7226551ae1dc8cf6a8d303e401a42b386fa0acaa33c32b0671517618c945b8db2090c97a54598db2181a81cc57b07ce135a6eccdd900693c3624e8f0c83b307540e681d920712fee58c830717f5515602d80dd05aa1f8aa27c4ad24cb1de4932544d8b0a4b7aa25c051075a004aa21d0b10a4a49daa10cf2d0aea14ac02a84d6a4934af42519248840317941004fc5a88650847e254498dae1832a23c6f70735510e0d48fc4a53f1d0c94f544199460e446264ff389ce3fcaa1cc57b09bd50963ac85730d6929065208d2c9f8b3f140d08fbaa843069c83a5413a836504c5ce8ba50c962e82760cec10e31506ea0d94211736194c5cb54218c9a197c5cf541b8cb6199c3368e0aa827504c70886571c19504e32886631c2d3fc63348e1086af3fc4068426d84da09a41ab8228a82303cc09a54098ff60442958c2d92561501601c8072a7ff04040a54fb9810201fc7dc53fd8d9e03ea177c5dd0cea181a112c22505de099a9ebcdff1b6a148c7064f3389260ecc0ce450f85da3ccc28752d98d964b629eac05d00be0d429e3c6e90b1a1ee29d8c2f304d94e0e09383409c8f160c72345358f7a14d29bdc77126f54dc67cf937100694dd62ba87bf0e094dc608a833aa2b70db43dd915aa6d70da4739535f8bce10443214ef3894614647794ea786524d02665c1270a8e136a420c32906b91566125835c88bb15b41b9c37f0d690866370875d0eaa175c9bc887725a643d447688f303be0c1c17e830925361f1c66588290d46186c30e848900c20ea412882910432023c753855908b908661b9821910824ec2899c5d30f861f2489985f4a697015c0f3534186ce38aa78ac7571e29448628c91211c394cce0358f7928714c060f08196a5c3121c1d48400845b0a7c14d822d093d1fe601d87f8a5b3177c2cf52cb84a21882941c881245e04d2936c58913c525fe1c4897ea497115c24f511580ce019488a834b20d948ee0c493b6a45b128c27651e18dba00f28dfc425231946861f08e42a323149c921926ea2af15bc29192829d833b043c0515386461a6a830c6e720c144ce82d823105160b2a4dbc9b713e144864768f19912e4af2489cf1911e509c62e886c3121e244448988bf103a1f4c13850f58cda0c0c36292d2a1e70e8c96550e78da20f8480650d58c725142012c76500493b962b48ee48a6b1dc429a42018d920802481c0a31205434e2bb93d68d431afc350505b8d7e4dc2821c57b278d263636d898c9dc31ab477050318d7e48ea716c6d71c591fce06b87f29ab71b646ad501f8ee6478209dc1d1027511f602e930088f711f43d7847a9fe7073c1ba4fad8092088a462c75711893d2e3ab86b48a6b14d43c84f37824e3cda79fc2310bf53cde2a183f49e1b0bb476c4edb83ee15c42d74e3fa1ea1c9271ec0cb019a1c2271ac0850116) (ReplayFast.packedGroup 6 0x14464d78510930746242128fa492e3148c5d649599f8a3cea4a8ca3f1a99252e68c83891985250645e8c4b12730e4465048bd87160e2461b40bfa8820e2c05f484999021f9e5d487e187222efa3c3ca3b0df31be41c4826d071650ba37cd41f0a4616de62485018722327a268c57f08f113361d18e92884f073c273813887e3007c20b438f96ce148c5b5410d87060432008cea508fa004420042cd840a172a13fcf79287509ee45e8f6b1ee509b61c48227871630d200cc7bb0f361b243d885670e4a09ec3c887710ee6006436e822701f6514c6818c97158234140c48ebe844f1eec13d921f0f21072e0d691f8833b0e245a0403987020e0c54640198f761b2439784cd10921b243dd87250e5e1bdc1668227084e13343cd801909a2396200cc7bb0d921c9437b82cd044e0064215872f084e00e43c38f9080731eec36487250dee0b341138039003210ac3979105099a06747be861506964dac1f840bf871230e201cc0390f761b2439286f7059a089c00c842b1ebd00e63dd86c90e5e1c9437b82cd044e109c37c879b03d613dc2804019817e1b243dd87250df2441439786f7059a089c21384cd00323b647d490cf01b645dc13f921d039607ac0f49069214a16dc313922f0fba00e47ff939721da0e3c13691128073036c01c81a3031a4fe404845b786860d2c2c39112831b03cc3f287e10fce4b9c01b86f50c4e4e3c0c6427f8f761b2439787250dee0b341138427017209fa280c5a30b6e3962266c7bb0d921c9437b82cd044e1334443918d084a3ea2266c7bb0d921cbc39286f7059a089c213817322ee108c8af442785ca03a403c804b099a109c2119188899b463421091b4859b3a3474585010f21089e113919c84ff1e6c3d885b726a9006600c802d254e09fc1f7426d8f360674266826c844f1b243dd872f044e0b34424c0e90c27012c03c42cd859a05cc8b342cd885a466213dc54f0a7a166a113c2e51f3602fc36487bb0e4a1be4882872f00423b6437b879b1092431c06d87b109a216dc0ce910904f616840e581eb25fa41720cec79b1dce134c0ce826f003a00cc1f7419d8ee61e4c1348227003a222a05fc6c9017e1e6c2bb8e4c817f291c4db80030b0a286a010c94b12e2271449c819d0c260a944b889a7070202d406083170c920084368895124a63cc44a0867112b226a4198885507c202fc1664971816a030449c82a5062e1924010819d0c26252c36892a712a20df41c48a0713fe252436092530ce20efc4ac89d913063a0442a83e1094a393c05fc367017d24e63098939004219c44a5861313463c3c4b849a38056288a4c1c9ff13b2439c4f0494b8042196c30986590056252a4bcc4ad24a125d61c489a8817f144c06180bf0b42360450646138c2600844df86671291257e2bc820927bd2566045856b0ad2260c82189a28c2726fc01086670c250676010819d254e00844ac8a6d145a19ac7588a2692b325d44ac8eb112bd25664ac802092eb008433589b31e1e25d4329866d254e25e43aa8649146a0c141c086b112820b9c15982310dae512497a83dd144526ce2b389b292eb0084329866b12e225d251ac9ff1d6227624b8ceb112e128b60108a6d0ca629924afc021228e257c32d8a669453047c4724a21846228761b38e2e92a325440104a15811602244414a0d941a14642918a42941b28c428e8a3492a32834528802b143a19c44a84a0d8042199c4a849d38946146426249399e1e24e24b1c6d712c5273e3df8e7893473ce451a49838ad23ce451049638af60f9c71a4959945219c44af49378aea14fc71c49018a7e0fd20cec19d12b219b4530419d9e0600860ce8020915f14c40938392833b15ec480808b010a11ec485847f07b6298c3698a2d0cc229c2015c08b010a0f7423d40298da642ba010c8af0042030c05f89370b42030c0168029003200ac4b1897b0e821794944819d1e7a051478e497b811602244644963811602243a688c8926f24044578a6f14ba030c06080bf14ae16844b18709147a16143ac808b010e1b4c4c1893712f6274c0c4837f213e1a5ca00497b926e022404390830312274a4b1ca3d14ae29742c280c3017e16842b789d312c6062449b89830d761b4c36d86d714e225ec53186e1051a0df478a4983811602147a2496381160224043908321561a7484f49018042030c0168029003200ac32489012512067449ec36d26f5240601080c3005a19243b7893d082a14f4480493d8aa224f24aecefb130524f63b7864912030db43cb48af8042030c0168649290e14d420a9271033920ce3ac92808e1b1b3c452464b8db647fa308c08b011242ca297c7450e9e18f21abc6c30d7a298c9538a6e859b0e2477541858c9210ac4244021859a19240c2802106ae1dcc06080b5010a02249b58369063e3e843c943578c9600843b980c3018202d40458019011200ac324831706524dac1b483390f26257412487ab04d222bc1a3402186da008213fc0c3017e1504297859c8043008405f80c3016a03041ab808b0052021c324827f12021e4c3b88f4302961694386893d04f643fc82090f920f643dc8818611106524f64a4893d070e25024aec6492665240632480c1016a1eec18f93330c972524309c389128109fe3b78e731201061650a89a30e3a274c49b8963030a29bc166827f0502184c787864a8f33)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c64f885730ade2b226a0cd1b0dd63472534ca691a814a766a586bf1aa94a263578752a4fb040c0cd526189561644276525b822e049401a52558d8a4c92602c765180943ae28b90ea88c31dd423051498ece4522159c6c1056549460409454a48714fc9fa4c7183ae31c2795c36b1e553a863ba8ea08be30b0493040e981d217c290ec049033126ce04589b2a3eb15ec9dd4e658af6399246dc6d311b5470e3cd93fca2df0354a0251598a62513a8a6c77526bd35ae3698d6a91871b2c46151478d92511a7dcc07d1f7144a62569420a23b1e9401444bd8d7e12f27d6c0631f593ab63ac8eaca0231b24a314a198daa28627d3c49d202128be3b78a2e8277037c09d44758d8a11d22ffc6c90bfd0dbe2bb836e9df315ac77c4d6b8f76496a595c6651f4d025e04b8996908735ac2c48d768927124c72e845909e6288c4218b2a8447014c1114f9983aa5042532c57714ca1732266c4230999260e88e8983085210847cc511da332461c2178f9aa23715dc889c6d722130f7423c51038f7e45ba87fc1271a1138e62a38e38a1b7197486d476d8cd21db41fd85d104a2187a87cc75f0c9a1b1c63a4f9da4863e7287bc76f1d464a3497a90f185e61a52877c7610a4615bc988486788aa219c22950eb8ade43aa876c6dd10ed437e3dd825a90d716ec43593a88e131774946863d05e61c2286dc76d07f64b2a86cc32311cd42ce3b282718dce09c474e4e1f8eb2387a857c54324a942ae2b68189266d3b0e76187809e471294791856102124e2284fc6c512a71d544a950838ba21c9a83ec3830d3d41ee3df85770b9141761f39252a0831974128910c9f9719f49564db38d8a36ca786c6bd27c138668928fed055244f270bc82d0dc21b9c1828d4e905b20b49664e159c2a385c3758e189c2b1b843738e149b031dd42864c818d7e1b1c5f04c0986ce4dc40919268980b175c8fa425986060962151c5e50bd20a8a5fec5df00462fee1ee8e4297ef155c24f82f10e152fd6786872e97d3020499f4be78cae4d9a5e0c67f177b1b443034b1b86d2235258bc3891781209e19c87450f29050e1948142903b3f2c58b8bbd17ce145440e882717d21a0c6014827903a2fd475388df0d064f3240ec81d104e2fd246fc38b1755209e7538c80903b1b0c28a864917d22c6c1b6867d180a1744373871711ba237c45f881d104e1c9c11888d5175d2fd65e9867d1b022f7a5f3cbbd1f9619245f386830cfa2fd458c8bf70eca1b9c1388e9d0b0a2fc25decbbd0a462fec5d6839117852fee5de8ea7275528b63658a2c977b2ff428a8c091d4e519258bcfcb17f6148c28a8b17181241047538bbca0832fec2918fcb162e0e445e84e9f864a239a58bce9f0cfa2f4c1838b169d3f145474f8b1b060e2f5a74fce9f265a2f7a74fcd81060e192458b868316420db436186e707162c4474f88bf104e3ffe11888d49b03144c3248bd30d062f7458a86c30ba20db43b286e704e23a742c08d810e2a2ea446f881d0e4d2fee3878bfb17a93f2e2908fcb17a93f969348fdfa6fe23527e5c38917853f1637593d29f4b0dac7d0c53d1de13e1628e8f9c91070c444414f838c524ec27bec3dd28913dee7bd8a8b06f62a227bdc38106fa2ac27bcc38507062f6a1d6c49507593dde034942a874b122c1d24f7391c610527b5c02f006638841f7405580aa222a7b2ccf708f53aee25f811085bf122475d4211842e084416f4f61851a32ca7afc5970b953d3e194811b253931fe70d8243168106be1bf8c7f035d394612184d58f5e1354728833e9c231efc7304e0b9f3e01443a944618a7611821a7cc8d18890a5614a834f1c22199432c8e0a9c230d3c70885ef069e4faa7a1c03305360a8417880b09e7f148c63a4f3d805e006c12442598cc61b1437382590b753cee9b685f49e630dfc54d4f158d7e3c52730c79b1cc13cae2a887730f2d224e3368f25275a0a1237dc6fb11253c167cf833e9e073c143044efb87d2063a776c5dd0cee4c8a775c6cd0dee00a476cc7ad09050cf6194836702460cf275bc1450a6e3a341318e931d2212cc208850c9d270d9c46a4e9186ce3a4c7484ea18bce104431e4e9380a601240bd4e91806a04549194e8d86524c3a745d12306ee4242740c40f25190eb61d68cf69cf3083447f4e7387060dec55b4e598ae62b62156c2ad1fca3f2c1538fde9c9b1c4c8a64dcb9b9616246f44e33a6ee37b2717c7430ea20d7a6a6d4510b3d290e0338a429a1314c471944d587b20fb426a944499870cb408c8e4499671af497f4c3987b650e25b5c3e109b61d347214b418db2182a546c6dd25b129c63478bea94db0efc79f482f877e20ba535c3811189299e120812d067d29963d58478946b1d64a0048598db650ca157c0df14690ab6157911d055a437a157c2af0552436a1d2c3a51d6d0afe91e847a852b0a5442c82bf1b21298602c870b092e155a52fc46514bb1b341cd4a578176099a521c21d135d28fe28e85231a2528f611293b5059d0fc603c8e9107e128d616d930a9367125c17689b2945b177c3054a2782060414511c6330c761d4a23ec0db00e5100623e840094371ebc3974a078c5e09a24ffc80b110a101a4e2cd09071232ca1d4c3a9080526fe221862f1d22105a4d9c06301d203424d7c3b11d411c2624e8708935302f403c45f18be201e24d1c49528d5) (ReplayFast.packedGroup 6 0xb047f4407383ae0b64078807f00b600ec06e883100e642ec3eb87d9100e4a8c0858159034e45cc7f4800722be3ddc2379167090e45b2049c00f203a414c02e80ef0126034c89a926906820cec054874f04420cb415282c1058e49f404d911f211a45cc04082d503aa043c7c8803b01ba08441bb90fb00ce13c4133860f05e645e42cf80e10fb2200c9e88073026a123c245841f09c2459c22c916c81c34c4c149869d22da48f49a5916722be123c48d40d38126003c98a834081270d0480e8fe90082024c82980ef001e034c152833b065a4c0484681a701c244d406c885081c3024c00780d306760cb4980908d24d20a9482982c5057a28f488f821121f5034e80e8fe90082024c82980ef001e034c89a80eb274a43ec47c88032546038408540d3a03a3fa4020905301a6157476990fb01960d2c071908d034e03bc439862681c7003c47e833a81a73fa480e8093001e447c06980e1834e423498081030675034e15480d9203a010482980ef10a102a6007804f01a60292049d01d20a642ec007834101263fa404d9173021e05d2049c0ef008248e2038c10b0ff621ea007d01d033e49a40388341217602a482980931fd2010406b800e812702a48298093068201c480e810f02f102a6038929310c1024e1a08071217649a40cf901d1f2200ec06d800f20a64a4c054400f83a203bc08592a50fee0e7496a800e80e301c404940d3a03a3c6c05d80e501c6038489a90bb1f2200ec069819f24d20cec3a8874510260d1487d40d381c642ec80e80e11f2200ec072913501a606a48298905211a03c40d081cd022106a607190bb203a03847c8803b01ca44d406980b9039e4074077833b11fa42340d08111873a4a92087c10924d20114070816f2176043c31a917701de1114220915f22ce010c08587f725764b54266917911f243c487d410f8212067c0d0908d24fa0cea04dc0ef009e021404d8063250e011411d841f26e20e841e7915f0086001c25f83cb0ffd026e289812f05c501c680e819f24d20d0419d815520a603bc04d8fe900e20104152810b0fee1fec96a87e501220364007d135276a003a04dc16f22e6055482980ef00ba039c0fe841f065a0884024819f00c602140db8035211a0e8403f809b0582447c01b915f26963ddc8b6916709ce4b849188f98806f01fc02180070fee00dc3498111042e43ea04dc0630092021401a83a1049248147588f4322be09ac88f8043000e43ec10b887081273e44049901d00760cec1968341044249a40cf80651e3a02a407e81b702b213847f49173013645bc3eb87d925764a8c75d915f2696015c7bb810f22d9024e80e8f91007649a40cf905301de024c085908d0fee4b5401b811103da43ea088c2251166447a049d01d0076067c077810b0ff61f940db8fe901aa024a054d2691e3a019480e908d01e201fc01d805b06760cb41a08221033e042c3fb80a901a6035406e8fe9226a013c16193a51daa00d487d911f07423bfa054d01d0076067c84680f1021602a43ee92691e3a0cec1a08073013645cc0ac8860813710bc04d805722bd043e970916680e30cec1968341021e06a4088901d1fd208843a780870092018c0cf8249240a390c0388319226906a60878fe906760d04110901d0382071c0aa87af0f5a414c024819f049201c489a924d06321a04882410f9fd20d040cf901d0352043c0e0815520a506a67f4901d033e0d040878111a526414a087c41d226a01c607780d90082042c3fb87fb25aa1f9404882a9223e1574007c8f921f5000e934834106760cb420f823b0482003c00182a5203a043c7c88045265a05747f490bb22e601040d484bf0a42457c44881e7039a2164038410f80060cec1a0824124d23c747cf83a1065a08ec80e806b0076026c8b9810f22ce10948af81e722da2164482908d0222056485d4111a03a03c40f781a11196042c8ba87f7100a0b7a087c09b22e600ec0018f9f07420cb427c8e8f0766052c0ac908d22da07ac85d80f122ea068416f810b0152223a04dc429085e459c7bb915e801f4074152841f05023e4401d800f0222043c0cf80ef01e2414c038c9052119003e152841f05023e4401d87fb01521f943ee80712176003c7f480d50122067c0d393012119003e152841f05023e4416082c3223e44d4007809a80e302a43ee87fb0fca0a9420f82811f2200ec06d87f300e23fa416082c3223e003c89a4281808a4cb47f490bb0fe606a402094090fc9003e001806d050209dc8bb90fb1f0609ac8bc862f22ce10a4212848f22e6457c0f3916d0d3a003c0eb81df03b642348ba905309ee03f2007c0dd00b60b549288be90152003c0874b3d966a2cf42918b2ea6ff1efc2bb872f08fe039400542458db21a041228d5b24093cee1c086c705fe08cc79d536d83d2125493d803127e14dae3a2874f0c7d002e23f800b08f14d9e7b98646a6bf151c61c533f8eae1b0c1b952ad8d8641f26bbd2ad11d92b6e56d856d1aed4cde1ee88c2a667148c80b532d81ce07f2995c75f0cb61e02992c67725e94c8e5648523158509161228604a61f1afc4a94e2f8ef238ba985cab10ada327297fc7030735091670d82450c194bf66ad932aa59b01a422989d49c5f38bc286446988d20e241c88a9ea59712b473b52ad912e405a955c85d06f12ace4f88389156542d685a871321a1)) (q (ReplayFast.packedGroup 6 0x5b402f812f020e08c4125806b00c64ed4133927f0182033c10b85a503b606a40ad800783f2200c951821101de001c8a081cd2189084680d81cd201d07e61ba8f992015076e0ed927a8353000c10e826700be04bc0b680bb089201020adc4e709ca466a02fc21d0092018c0d4805f029e056c16f833b01fe0ca41338f1d26e2032c1798ea10295017e0d4821d03f2017c00b84f11dd209a4a288f2b01960e840b081670e3a39c482b8211209240cc1a2837719461b9c6534211842206348254211842240d21d0c05f073b48cc2784345a0760e7482742e39b7e3ad46e2418d8e2635440c68d5880bf06a410e804900c60d1415482670182017c0b68161067614bc2068f9e80bf041c0d482e300be112a187c061091e4c2202fc21d020e0aa4031804904ce030410b82a7019e032c1a282e30c7618cc206805100be16940bc88ff06da1e1c187434b810a022c23d434585e61a5431b82c285c708740d4844102d205cc17141f9835208740fc844102d205cc16282e3867648cc41f852e858b087400b94510e510aa63bb82c283f306a4083821d089643543948ee7276a18ec16141a980ee087431a81f909e209a406580cf058a169c17183450e8a1de42d181a90552419a1a2c2e303f20b0c278430fa0e21edc83642e383f20b7e27882d5829e48ca163c4ab1a290b160fc84f1246608740fc94511dd2005c0398161029e059c828903500c20844835904d208e123c06f808103a24ac2108c39d209507e631681f904220b0e1b3832906bd0aa683285ab206d0a06045811b181108460fc8049043a18a403182670182032c06782170502058415480f104210a060fc862905020aa63db906a854f4744665428180c6012410e81f904ce030410b80cf019619dc03b8635020e0a04153816d01e10a9e0cc817906761d2c0ec857710ea16fc833428180c6012410e81f904ce030410b80cf0196084210bc46109663ae2108c59d20cd07e60a7815b000507b62918b7e82370ee408d41eb881a01442068a270069076e01881051c15076636d9212834f04bc0e781d903ba41e2083c447034e0874083801709e251443948f2b07ba504a020d0cd008240920c6c65b16c5041e0318447034e0084083818d088a08741e78e90820f10f4223821d04ce0bcc297806323ba07ac0c68447022a076c08341eb843a012422381a70042018c10841a982da4b120c6c447087a08740a781ea81e3169447f4091a42e3cac278404183de034c83290a101de06840208ffb0352452c1ce80df03f2208c41092e7258202bc4598343044a44b2020c1a101ae0104078818d01220e7415293a52295076e20f81ed042e401421e9021088a4094273821d246608949da82672032406c16982f3010240ac0ed848f0022037c807816d203907b60f68281042e069c222843d043a018c1219233276a099c27891dd05e61184394852f067649740b69037219a431c85a84e71bba2e1c3338de485272e94594830516c907b60f6828187ba48720f6d233042e069c222843d083e087411293b504ce13c406582d305e6183c3b581ed050241ac89891b7233e03bc04084e700ea123424391bb075a46ba140c39d03a2037c1528713061e215c37a81f9033e4aba0f6d04d229645148a88ff309ce07b2110cd4b27ca356210bc43d043a07ae0ad8216834f069c0f59068842f49a419d826709e20bcc29741eb82b645da0d4c2c3274903c60d080f101ae010495241a7834e111421e841f043a07ac0d4826709e20bcc10b90c902da45aa10bc60f205246d48de84e706ea07b624789fe83d7073c0d38445087a087481491b5233a03bc27381a9044a4ed4133912f229e0b4c179808101be3a9424791bc835348cc0d3c115043a018c9a5801300c608749a581ed03d60d0c0d48445087a107c10b81a7010e0304771860f233a46b42438221110248bc21386272151088620383a909ce46c210bc1eb0092018c10e877704d20304108c3cf006907b60a7833720a907ae0d48445087a0874118824b00d6018c9da826709e2053c8ee82f302ce3f2c230906922d61ca48a781cd09ce45f20e6c39d16ae34bc69692f1112506a60b081672181069e19a89ae82b31a0c99b41118b9a07942e1410f8bbe4bfc5fb410b899e486a081d3f31c6d038e3c088ed25363b0c15386a281c3476c7048de50a2a371206cc6cf0bda0a642cf40d383b6075c0e8902e81531a0c9bd409b9cce381a049c755270d01ce22189bf0c5e00cc1f880bb04d100de01b90ce80e3295c03c405f80c6011ca3440378b5646d2007c51f0a4a2fba001d01d001e024c482908d01e201fc032926906820cec78e8221065a000c89a93151daa4ed47f4911f21f601040d3821700be01cc03880371f22026c1d0803500ae457c1d191672806052c27c87f922e5026e078807f10a500de80e8093001e2414846807f01e249a41a0833b1e3a000c89a93151fd2069c9da90fb1daa447c10b805f00e60cb411087450ea2019478d8049083a3eb40ae88e9074245cc902803722bd01c606b807080e7010403282a504823e7c1d086990fca02443f9807181aa3e440aa90ba80070d0480e800f0126241484680f1000602a47f48041034e0364038400386760d04934800f012640740018241120a42340eb8f1d01e201cc7c881552176068406f839d15624a941bb8041223e) (q (ReplayFast.packedGroup 6 0x27ec00a86dd0345018e0318649259900560348065002a41bc27591a2802b27ec3c188f30fa6275448e806900ce018c33b89f5128a3aa4184844d077e35f400a827d1efd068e4ea806900ce018c32089450c9219dc4fa86c30f6e4b4c7d782772231066e270818d026604e4508875d0f0623ac8f180c9018a01a40338e9d0f724bbc4fd86dd140617943238777130a169488a41398e1e275406480c700d2019c03292710a9627ec38581350eca1b9c4f191a520e244642758615027247020c6c1330e1e275406480c700d20194289813513c6066c5089271031a27ec38584e309ca41820cdc1330a2604d44f189d500d2018c28c89dd0336192432f845107c227d20cdc1330a2604d44f1851913ba1d9c3c088eb23c6066c2c889ea833704cc034806710ee3a7497786dd13f6280c2f286470e863cda0c6c1330a2604d44f1870f13aa0324063927113f61c2c0c6865712890636373876700d2019409c91a909ce41ca09cc68313ea09c44a2413593aa01a40328ebd2552160409a8a110a6a1ef412e86490d0625144fd90b313e904d609a8ecb13f504d603480670c8a3e8c32490ec8267282409a8133141227540c68a1102ba04e44f1415d936e162487789dd02ba15a44f5418d936e171c9368a4682bb1d744ea815d262216042c489e30a5a3af20aec51d24ae278a099ca090266278c4ea81398a7604d42d94133941204cc09ac485117504ce4db89270b12291c5088f850a3a4912089c113026638343348d8c826719743288d8682272dcc5ce864f1741041e7d491bf233903fe3a787450e961d4432193510a5d03ce36b83e70af62702078c4590fa903a61ee948281a71a0c1f085450f221eac3d68e68819b1b8c38a40b58afa137a04dc7410e86151471140918a8e2daa03cc5e3043a181a039d3ab180214645f94047808e01e2038c5370599017e00188d480bb021c4ad404b834631c2024c33d00f100de3f882b2802f005c9f482dd1b0a19c45cd4017802e36447f88ba4802f0b5c16e866316e50046013838b1abd00160398003009610f41d5800500f202f40b38173082e005c20a4005875610f40258063000a0124008826300f202d409e80348023000c039804b087a0eac0028049002200dc20a814f02ba03340a580ff27fe13643d48a22806f10f407480050092012c039800300c6104c01b4049887a012c1d580730006018c9f684170a0a13fc06180cf029e05141378f6b04521ea46844005887a012c1d580730006018c00280e900924fb4089841710ca0dc406180cf04de3dac25685310a161dc41f3829523021edc8c24049887a0014074804b00e6000c03189a9006f0eac008863b0c7210542568531002e045ca258229006a079c04480850042184416482ad081225da00bc39300230fbc36b92f4800b012c21e8079075610f41aa804b00c602d4197835e80070874024800300e201e405d8ee3000a0aa2006c423233100160248003043a0b54038400380be04bc00182d31dc60aa434a4003800a000c02e8167001a18a4a1f400d800a01cc02f805d0006059c1a28161020e107c10e801709e251441a19179226a459c24881dd09d6003409c80a701be202c97390cd110a00da006c011001a1002047c07d01063ef202ec00500e6000c0b3834502c2017c083821d00c601740478091013651448bc409b883e08743148f47236e467c8689151231e0a0427381cf01be0e8c8d7848708010246002800302ce017c0978049043a018c7c1826709e2030406580cf042e16948c1408f80be04bc77382a9276901760018049000a024433b8335023e04540cc86250c5a01cc1a2816100be04bc083841f03b6183c36e876b0336026c04781d500b9023e85090812132425c75584e7091e1d4c20389a310fa03c484d405d80ba01fc07980d3224e461c8638f2f0ea6268c8c9848b074a223404792e7052204cc06f8343276a4512069c48f01a6139c7a09189225a1d4c1d189a3080646ac43e80f1a8520e92069c9ff0269026e8cd91b32316428c0d384e7080a03cc9414091868a000c0b384f100be04bc0028073043a09a471780cf0196058494a85a50b9500de02e848f09ce227415790c4800b000c0b3834502c2017c0978107043a02441bb84f11dd209a4a2880cb019e233c08f833526820b142258f3309d203c42d18005250e090ca0991bd013600dc8dc409b8136399c3738e02800b000c0b3837709e2017c097821d04d2041c46781150196047c0cb833526820d142258f3302c2514477484e9058a034c093801701220b8c1878005031a44d2187c00302ce45da171c243282645da002d13d2186037c7f69125000a424a0c6ce15061e1c4c0c682e30a32367a162c2c506ef017c09782a90092000c10e8107022a0d140318267018200d4206844a86eb08ac2e5434582d2000a187ce17105a1f2c17f8d2c85bf14646ef400380060e72153c8030dde0f32108c2ff060e30a20fcc7570eb236ea0f5c38308d1076e154822482b7020403e80831fb1038629f80778aea137a020d1d109b9001e1d1830e8007018c024821d020e056c001836704ce0304153805f025e085c17980cf24fe4ed41b6817300ee05b4118824b00d6112c39481eb0082169400388ff09ca03840e6d1b91c9a46ea0add23302b506a65128dd882b7000c10e80490c4a19ec33e862d00e6) (ReplayFast.packedGroup 6 0xcc00f82488f6b196c5bc45ed8bda2e3a332d28f1bcd17b632d8dfe85932cac1648b2b0bda2db2116c22d0aa919069508d7e8c7302e49a744538d921bdc39243f387062ad202fc05f06ce0ca43bb82c306ba0fcc2298003029e2872229c3670156114a1f9c263081a0fca229c13d06520084324844f08a6290c0a98a1c8c633c64487461382ce114a2f3c3bf2579141e3da835c891f1eb423c4411a79636aa1c9cd9525bd055e1c08bc682933f7c19d405f8652017c09393a680bf052402f81570dba123c283803c82af052402f83930b36055a1c9c3290eee19241c9826307e6179c471863c87e70084272439386521ddc01086490c8218fc47185e909c9055e3be8553091e141c7a4405f80be055c2c086dd0fae00f4289882c82fb1b4c9bf41578fae1efc19481490eee19241c9826502ae05f431e845900263dca02fc3290eee017c1b3833b06c3054c1af417d84c600842f384e480bf1f5c1948777004219241f984110dfa1bfc0688367028208141b0805f02f9104620887d68b8715ec257839d09d20fa426f45318bd214c20bbc61302ed14c63a685e709d213620abc7bf02ad141e34c86710cca3dc45c7448f9072123c33385039ade14646b0448f96d214645b344118f7e192476443938c824dac31f87471ee6033c0abc0bd107905260a4815722b218e4746438f87063dea0abc1490a620e4a0a4c14902ae16048f086491d42055c010838f06521ddc32485030c81055e247877d004210440ab82630c72293c25984e482af1f5c37e83290efa19248a6936500a2055c41044118c923a840108e8d071f098c27241498fae144c247838f0b861bf42568329082205247d34411895a1ddc283841100a218c22e1c48f071e144c1c9c6491d4200842e18393023a094c11480348b8704b41c9448f8eee008424741498c7236040a49354871f1df441c894d0cce0e3a1f9c7bf07e6286c2e148398ce219942928b78905b1efc0108649105920c692685cc905b1b4c88184d50dc5208e3df86d30e49140e281836482af1d3427f8156904318c45274223844613723ebc77d0fae201e32f88070441202e093935e900f199c32f880587122d3a3f8c3cf08f11f5e3f887d69007042491947ff8eee0d723fdc5730ad62be23fbc5890eaa389435a871125c91fce1c48aca8fe319b43eecb5d0fb30e245a447d799e20e246a547d5a8fa15cc58047cb865248cc1b383a306711e1e6dc866d16f11c2e6208aa118aa1c161c194248df712cc22846ef877e08c40ea452b8a564b2a371c7bf0aee1732351c6bf22651a761be88c48d33210c2c285911ad91a4e0518ef48c9f1f048ff4645844a2faa285c0a30a150b7637082dc8c871b741458eb2861f0c3c3218ad48083010456a46438ae615b46ae463ba8a625ba31bc5790412249431ac1c3008a4a4c0bb4335866a0e6a319c7571e2d18b6119910a8c4f15c4049461186ce16522f6c65b1b0516fe146905a8b670e7426c45a3824e28822cec1271439165609392688b272a842b68c588a8b13740cd84b1095e090411d80348a6b4e0c19d824104761d448fa84068a5f02ec907420f8a86083a285c57d09b212c4a1b450581ca0c7a27bc74d0ea24d9a020cadf0a322b5a00ac015008106a600a81a8850300541404223802a088a274c01524b5091600a824489cf005497e44e5802a302226ac01517e9133e00a8882899b0054728448f802a3ada243c0151e09121600a8c7e84a700541294451802a4f22224c01509a9111600a8e0a888300547a74427802a1bea211c015135d104e00a8d628813005470d4407802a4dc2202c0151ea9100e00a9460828700540a14401802a3e7a1f8c01528890cbe00a832e879b005471043cb802a48121d4c015284d0e9600a8a008407005410143a3802a20e21d0c0152401034600a80d0806b005401a439d802a47421bbc01523b90dc64179030868b07dc959403980722b041c28bd285670bfc159433588b2191a18ec28d1b650c5672787351535081e08f8e88813315fc04c82068623002c052801f24410c3e2b58e58806f00dc97d42e38db6028c16742dd8fa61b0ca36871685af0a3440f4037806e231a166c23116350b26333864d16dd0b160179358855f0ba4072831c855b1d4c154c01506210a561458a8c85231b4c909427d87aa49ca137c0150252517a02ec015014604d418983150afe3a240e3805d10b2119450c802f18b503ae075892a84bb1efc392422984c64f9a10bc4a31c3d079e8b490fd0c2e45fa0edc4a31d3d066e0cd833e83ab04ac64987510699073e0958c930ea213620d3c37f2849068e3d6872a8193194c064419b8ea213720c6c6cf0f6103263af818c802b03241b38014831b1af436f8ec282bb14747ce41398ec6024a09ac0a30db60b42031c57300c504ce2b58f2281933db400ac015071625fa063c12b1fa60d32062c573224101a6870861721c9019e2ba870480cb1afc9c040638a324af200ac9d50266005403180650a76278a032c0630a2626dc3b38589148e28440ae89272621018e4db80c9018a019c03285b313c6168c2c48a471422147401e91150dce261403189fa802b04cc4ea801513c614cc09a401593aa153400a406386524d9200ac18d026604e4508870f0192031c03480650336018c00a860f0dce1c2c8d284eb20e100562c985950eba)))) (q (q (ReplayFast.packedGroup 6 0x136c2968a210a261c2454d40f38ace1b5c07944db87c2136c71185e109d11c2626e897f0c923ac438482431ef91e1e5c386671bb912ae2558591215513d63c18f5911da0bdc40690e305a110364bf8eb10441099e3c3840d0c921dd498f8a0905e6099c10e8339067e058c27a422180a20884336865f14af2cdc1c58b5c91e336e43338b7e844313743be822107162a5a2e4c97f1d621722206c0210c9210323c3c2471dd917262e484dd00a20ddc336865f171e2e643c38b370a462b521bbc5c909ba2a5c3b181ed1536295c26e837711e107b650881ed0a46199c6dc4a119422380252bc4dd1c1e199c5d1437789ba2a5c4bf80510c92307454287871c02295c29191d7081e14ec47a83770fda3c042c08edb2539295e26e8a97150a17248ed91d711ea1fb452b929c881b03fc2068400950b137433386bf17452a0654286530cda2a022e4c4dd12fe2b5c2e48eb10cbe1f52572caa30a322a9256bc5c90ca62b5c2b7857316052b5e6d6857115d12b563b19474956b321c2b88aaa950b2a1432d8b0e943b014450e8b3a952f0144648866716752a3626e941a94af38042e28b0c8b93172457685711b6117262b78573160d0b7e2e4865b05be36fa527cdb90a323772510c7610ec631e250ec65b192928463338b9494070f8498b48138ea21d14409936a8ccb3dc433241db8bae076a495c5230a3a366226ec4dd12fe00845088613848a090c4748115067d0dde07f837704760cfc309833890a321441c0837b1795214e4958852936f34f42b78d188823416420849559b9616146ba48e98e9e0cac19688618796390a26eca1109ba1b44510897f0c9215fc1ee8bfb12aa44243a388578e9e112e3a09373089614ec0b988e889bb1924510885709b9210e43089b7159517b67998c2689bb17b44bf8649149e1372410c8210c9a199c5af44dd8bda25fc42191a107c21d3466540f381e61372421ca211086208443080510716280c50e4a3d92b629e41c08a7293f7220c54c83811599220e1c1838517bd20f6644852318d917b6510897f0c9220f444085ec907b28844bf8649107a220644187b51ef920f63eb80510eba27ec51e47b5809e22022f6c83d0efa1ed49ca85ec949f144c4ff4a4786fa327a521ca4307020dec5d34a4398560df45d44a3d9536287450c4a27953e15cc621494d929a31a42b88aa293f727c41c58051129a27ea510c97f1d62284250ec38b0662286e50d8bb50d7e2ee250dc6c10d8e323a50ccc8123a63522508c05104be199c4a04a098eea3a023ead47d0faa36aa501c05114032aac2b68c7c93ff0f6c225904293f701447948c6a93eb07dc9d449eb98be1b045d540f3823a03ca4f1c56f153527766a786c117bd27562ba90fe8afb08fc1ce41cf8afa04ac12a81cf09b2270625883a0910f1b6c45c4185830a221c7cd442b9f2210ac8b349bf89d234224dbc38517b926be4d7837b07022f3a4d7cbe306fa329a4d4c581285926166a18c8b070e33a24bfc05112ef097c338863a92b70e141c18b14929b15cc88849458a3e14946cb48358f7e20d2495c37b07022f22493c6d90486183248ec3d72905232e465865b1b7d1c26384865b0ca6224a48dc26306b9233e02780530391101620281c88e13233c38446fd8dfa19b432d8d5091072fec1ee85e1110524661f394828fef15c43fb48f9873a135a474c44f1e664d4c268847b017a0292467c6bd0d8a3082225d23d0895232e5bd865316fd17262e4865316f614645c245c996fe14645c344f5a5ea1ebc3d5931d09a6173427a85c89167196c6114839916607b43298839172107b60f68b94916719b432d8e050a4636fa448c23f048e0e7466546fd8dfa2d8a304c0210c92182478188738bc221ca37ec65316bd017e459866d0cb636fc2b78e0480a3014437e830d00be0f7437e8051061a017c32488911ef922ce4598653172215bc5bd48b3972a15bc5bf4893a39e2c9a448c64900be520c2f088908e13384c3608c22861b1c243be830d16e2196c6c547098ce219ac32c8b9e89eb13d438446fd80be177401086490dae520c97a83d710f9088e27484dc81e7192423180210c0a1d343a3874104450146079805f0c921efc36888230aee014437e84971c2238fa37ec0131175014641192530dfa0f5c02888ba81e7017c44980f2913b3ba46a648938da200843248367113a091c11f889325a20f4c203489d86ce1924303833d112511561f092e282cf05ac0b3845491270084467813d08112246010887c911f1ddc37f82650c7d10f621e80032519223651f8d250a32345a442cfcf15c9220e23d8f650dda493a440c0a5262a246243acf65239a11ea079c3670042017c43a83d707d60cbc753877d0da203cc2a98883110204f41d048818da200841978883110204541d048838042192430383cd0e8204f41af488182f64cb40bc487d847e139243ac05f0c921b4430287410e9e008443a8409027a506243dc5891db521d602f8649048e5122079c0210c92118c1f380f30c0a21ce2f184e890e30d9c0bd486187020e0c54b48578f7e208c3698fef26fd214e5ee837d194121465ef837d19451f7669f851d1a51017e02f88430fba196c6a3838919d9210e326866716960e245af47b58a461ed49eb483d8c9a199c9ca88398a462dea410cd470cb62d723ebcf7b071e0dfc1c28bbe8493) (q (ReplayFast.packedGroup 6 0x1e843b1878111da22fc45481d51a321d8c3c088ed117e4bec11885d31a261d5408f833f06460b1c47341d58af2082485781210a8612840e180b503020efc8188d3313521582066c50103b616d402f876303aa22343be80cd0b1615bc4c994750dca008c69646e58d761df42518a8500462c3a2c5c88d00be1d8c3bf88f30fa61df40118d1f0d7a1c6417b934917aa090c09a40cd83b616d402f876303aa22343bf88f50fda23ac42d88f30fa6067c3be879f0b161b5c01181d30146278c39d84a327aa279469680cd0dde1c520e9c79f00be1dfc47a87ed11e61f4c0cf8985019a1c5438c8a9b18361b9406f830312d225ac0e946ef8e321b9460d80df03a5162e3d0879f033e1df468989df13b63404011858b1a3d076e2da805f0ec60754446877f11da1d540ed8d171a4a128c7588d3f0bae1bba428ca4717b5076e2da805f0ec60754446877f11da1d547588851283a264c7ad86c113ba2f5c0ed8bbe90a316d4758805f0ec60754446877f11e61f1c3cf8f5b10a22cec54d4a97993a0df45ec44e79e1e090c6618e450e9e0f2e19583cb1681091636c89e1081209142738d1f16aa19dc5f38d1a8b6b07542da805f0ec622343bf88ed0eaa345c6928d3d0946174c377ce9f193d16d602f876303aa22342da86ef1a32349c4c984a30d76474c542c0a313c51bbe02f877f11da4a6c35f8a9713262f5439e8a9a8b6b017c446877f11d623b43aa87a10b6a214c480878719360df45eb45b58f3e1dfc476929b150a028c36d8d191a4e128c4f141d583aa4d748e341d583aa017c4a087630ddd07561f381d48b17033492387150e3216d42c586e5256d1bbe8f886ef1d892dfe551838309ae254a5b9c76317aa34648fd8b5495e72bcc2b68dc696e31a047be4b6f84860f845014b6d97ce34a2063c0c728791cf6360873c96d72d9c5574b69965e1c1453a4b27966a2c9c53a4b67860e3c325a7c24310e52d2e200833894b343d4545493394b22b3c49941d38ade306c98881d325692a6e5ad8b55162a2cfc1be8992930b347c4d7898481d704d407582e2910b1dfc47688bf20620efc97d82310ba61afc94d888517c526de4db8a9a967709446024a118eaa29e45ad8a1116292cae2eb825107f6187a594ca8b046629e2593c57109692c3e36086bd17c5261602f8be3130a1b044c94ad797aa347c68d8f6119312b5604994750d822f8a564cc99051a2f5254dc05f10a6024a54bc6bf15090d26251876306912a362508d9c88073c3c36c86070e9e100a542d1f10ba649dc540c231077e2212465c8cb06ed0d262eb945707f6187c1a483f688074cd42014a6d87060dec54e4a2187060e045434a1d97ae2b146928a118d8251ca439ce2d12c621cc4cf4a03a44612145a0874f14cd0f463a883d085931efc39541138592044a2f4c76724c109c63b2827084331af410c43cd923a0f320eacf3503a90ebe3408a02845317a411440718b3201c204dc6830135042e1d7810a923b178448e408f80fe023a0fcc75503f1282625791f493c715bc7ae418380fe060a249c3b30925264e2b78f3e92ff15eca3b49218cea43da138c66304e1240e28f94808433196c10c44cd9e1e1332242cf0f0909221617193ef1205117e44285230a3a2b821f9c45f07e620e243fc7a128861cd443f490192022f541be8c9892030e041bd8bc291e32a7c1c28ba8919f3de456448cb97ae0e1456247878ba61e1a459cc2b06fe2a7a42bcac906fe327a41cc45f19351e1e251915300c91c263848be106fa3292384c38106f62f3234dcbd5070a2b0a101c2030385183663a81392389182616f8352895b12b47969129023a1142063ca6d018d12ee3aa85d31d8a12ec34d45c9846247c22becc8b0ade31ba296cae10ada364a26ec56d0125136e2b4857115f1135e26b85730ad62a9a26bcc670ada2a8a230cacb0ada34ca206cc6b0ade321a1f1ca870ae22eca1e8c32b09d23bec20043779a265094562434d858e344a16fc3e307a213a41ce890084f324842b889928443135c26f84af09d103ce13c913680bf088402f84dd12fe0b7c36c80210c92516c12186fd0c1a0e0c1f280f315010b7e110805f09ba25fc75886fd070214b4329866d1645099e5808385182d073e0e78abb070632820f6cd2713a634620e7c37b06fe2b2a02fc05100be194c33682df167225fc75882df00be19b432f8051166d04a6370914881e7356c66183cb0909017e26e805f152e137402f897f1d62287202fc05f01e61d8c09484dd12fe19243be8a112826073c35d879d183a2a149ae80a31b7207b48eb88eb19b6216c250873b09461e1c29d840f08c2432c097858106a200f412593a0839f1d8c9ae8a1103da278c478405f81e61d8c4bf80210e12073c758812909ba017a0e7c547039d017e02f8839153503ce094897f01e6099c405837684cf2a34079c12901e617243aa870909ba2a0409484db0ae21ad4476876310721e0a094c2df09ba2a5c16f84dd12fe014450e826702510b7e20684dd07161bf2094c75d12fe192416f811f041215e40948eb1041225fc2a6864907ba520c88d86d71d12480c42b42df89ba1d5438480f3081a0b7c54088cb0f0615cc9c241d5825607541a682470af904a61f288cf02523c0a296c8b3164d136e5ca865b1c0903ce26e897f07c2182411f824700420e7407980510c92) (ReplayFast.packedGroup 6 0x2c3c0ea9425104a256c5f38882848b090c36c932503aa15cc12283af9a5a2db45ab434984863c3c948833907a60f942004117958a2b0c5688a79022e146433b945b15160c64181915485d7150c2ba81271c61075668f8d1b17ce2d520c0c9631bd6170c81c40398ec60bac003815d06de0c2c02f877f11da033401c9253077e5074280889700c6059e1c88ab080731d8c185805f0efe23cc3e388ed03aa059c01c8bd70d82232a01cc76300be1dfc475889f11e61f1c0c08573075e31d401c834913f50ebe02f86c113ba0d245e941678ec60c2c3bf88ed112e059c0fa8d131a5215cc262945702120c8c72241f5848623cc3e388ed112e1d8c0c0857300c6274c1df810903ea2d021b7c6d10f7e1a040f68855220a0c5c1158e7885d7057436880070a86049c1fa8749139d075653c8b3b159905760ae8940835715dc3df854d06de11e48818191892a06420aec5d30d7e0574066876300be1e0476291f311da06ac17588cb075e13040ea43af912e274c2b98b28869b3ccc22641ab8ec6017c3c088f31d8a057400381ab0db60d3431d947f06ef0b7468f434d877e0a4445d8045030d06ae3b185d300be1afc8f982310f0223b40ae875503560cfc191816711cd06ae3b1805f0d7e1e04476815d019a06ac41c837683571d8c003815d00be1e0447685d30d7e47cc118834d0eaa06ac74f88e706460ce40b188ff0b024ee465341ab80be1e0447984a30356347a1a6c54d0ba61d540b388e706460ce40b186e282cf4f8c1a6415d800e03342a181270aea136426f8763077e12bc093805f1d8a27e423083e90b86057450c88430125057611d8486800f001c8e380cd0ec6017c3aa877f11da23cc47588f50f8e227c0ae816713e20ebc50e84b901261b045878a8b17aa2f4c0628349077e494c4ee44b98d36233c8758038875f03343b1800700be471c3bf815d02ce27c447987c7075e0fcc25c94751a5912e612193191a522cec5ab43cb877e12121d7c15d048603343b1800700be471c0b389f10efa0ebc1e5947515a2347c06283bf0b690f2e12189f1238e1dfc4768897079639143a7846b0bce2d021e5c9f1238e1dfc47688970212274c23543af82ba1b6412180cd0ec6001c02f91c70efe23b40b389f111d6227c47987c7112e4c640998181018a274c1df81090c1607d63a78e448303340468d8b2b16a9059e093929702ce017c0c0860c82cf059c360896d039f0f9c4398a091382063a0c0c7d702cf133478782431406391412a83ed0801057602f8763000e471c0e7877f11da22fc0ae8d031a4e42c4689415d819a073c4f8805f0ec6001c8e3815d0c1a29a42c4931082bb1d8c8e389f102ce1dfc476889702ba27c40c041cf8ec6001c066809180be4a5c8e3809100be183435f89408123049c0e7879f0ba63b1481e83bf046215ec0cd4007800e03343b1805f0eaa1e0447688f30f8e024444681f5075e34b450e82430db22d5c9928b6c875f27c43b1878111e61f1c4768897048a2b5444b89f1048a20945088be71d6227ea122cf0f04860914722874f065a0f2a122c109024604544e9824483eb07b43408eb1110107b678786128123001c066876300be2dbc0489297161e07563eb809283571b6c16e4007883e03343b1805f0eaa1e0447688eb112e478c44f880b111a27c40b381ab0d6a1afc5348d2713ee07b468c8109018a128c0ea858922ae48b48a48399072e07d400341d58ec61e0447987c71076175ca2b8323067e08c45ae8251050a0a0c30f80dd21e506ae1f98763101622344f881670f0223b444b81d502bb34f40f681ab0b1205720eac9f1111a1d8c0c0c78111da23ac3aa878708d5059e3c088eb11da1d545628acb0f0e2b0a099cac1158a2b0c1a48acc822f29e45688be715990246340854707c2024487383af234204940b3811709e245f420491010fba09444a440cd819a08243b1805f0efa04cc0c081d5023e076c0118e89161e024c2b586e4879b0f5c20042c7923a0e841e641db823e15e410481c3223623fc0f4930283ab076c2bc82090ec61df408f81c9011a0b1c18580230efe075468f88ed161e2f54407934915920ada163cb550412047c2bc93df09ce347c87a8bd483031d8c02f856109720604185877f11da22fc31d90b11281060606681330ac2047c2bc8209038606043b1805f27be1e0447688bf1d1223fc50c8581146a162c6938519058d162e9ab92fa8ac304cc066857904121d8c02f811f0386060407e856103aa05dc185877f19322b244768325255505de2bc82090a8602d497b81768ac30824744924316e50bae5ea93bd16a907561048e88826703342bc82090ec6017c3be87a10f0223b444b88a9253607540ed82eb0ac20c2c011811f0392162c0998d2d17ae43d45ab41338af223b44548897152e164409946e597b22d6487a8d388b6b1b5c97594488b17330c04e8485077e4f8c26145618af208249ef854d023e070c27383dd22363ac422b89af27ba20a469a42eba83a076e2bc82090242150c71c81c3016a03f41f692f705d507563b1805f0f0223b445488bf019a1e8410481d503b6047c2b0830b0c763a2443f88528ac303342bc820900be1d8c3c081db11d6478c9ef88ff0b02158428c92ef1a5915862c0876300be1e0447688eb0f421d5416387870a030e4464d42c7a5f2352a0edc05f019a))) (q (ReplayFast.packedGroup 6 0x1c4500935f0b26240c639856d154901c64ea924302ed00de00380370796017c9874037804e001c19382071485009e01b80270ace001c02f877d039e253408f820511ca0bac03882310afa09e442588ef0f0a0ddc3c0427984f215bc6248bb305ae30d213ccbad18860b5c61741f5955215b463d4037804e1e84003805f03ea0acc13c840d097a001c13c83ed00be1df45d68c2f167a08cc17f80368567017c003802703ea0acc20683110ade2ecc39e8b3486232eb439e8b2e8567017c003878511da009c0fa879d0f420acc55a83e30e7a2c9a159c1271412203c45f8f3507a2324c11892fb18962cdc5da82b3186d07d60fa8279129a10343ae83f484f322bc093935f238907d62b38785062223b409381f5117e2ad413c9031077e1512188c78511da4a6c45f879d129a10342e9903d150240c2048c2051e1e090c948833902460f32013c00700be1df404881cf0622290c1f580271d6220f43af80930d820c921f5c00700be02441888a43039e1df43c284b511ea1b0497487ed175a2ea45d98071150e0f0e0fb8c1a8623073c36b877d040a090c084811f022a048c2428327077e0f740138785096a23b435e88970996310c6348aa318de07dc27a9319260d02461e18091000e017c1f5930f06210fb6624852318850fae048800700be12d435f83cb917a312a1e1c091000e017c457812726be47143c284b511ea1afc50d87ed1896321c63b81f510f62aaa048c00700be290c04883c318920dec61a43c387860c9c36d8a850e6a0fd4625837b186d0f0e621837b185d024645781f501210dde013875f1d6220f21b8d2e901250c9e53688b2864b25c45d9431d944223c2048c00714da4bc440580908623479463541cf92c6049c0e742d18ae611a210ac089010a3c4a0edc05f12a5074e2c09210800f0e2c003416b8a46306a003c007072232920b3c11f040901c62bf811f042a239417540658112021416740078716001c457806500e205ac58787d70ec6017c049941d0ae6059a0b5c05f0ec6001c457806500e208344f887d705a101c60b580070afe047c0e985370412070c31b8f5f223633dc038803124f5074e032877d02d615fc08f88e505d608545878007046222bc3b1805f15361e04476880f0622074c4c98bdb193e0c746a141d3800e22bc032877d0afe047c472816b05d608c410a805f0ec62c3c54d878111da203c18881db03a6055a188cbd51a3e24045648db2842b091c2bf811f11ca1b5c0118eb107ba1a044748bfb22261d1c225416b80ca001c457816b0fae28643b1805f0f02024c4758939283a15cc25d8325156108362bb85370da60c420b5c065000e15fc08f816b0412070c0388eaf24f63cf49a6416b80ca286400388af0ec6017c0b58a9b277a21220b5ca19136d019600388af0ec6017c3be837100ca3c3c12182050212048c08a82c7081212141df83d708020ce41ee816302d608347af86e30d1a1e043ba88ed088a225c25083f11b3a1324292830e841b1d8c3be89f11abe1dfc4768897041a5072102c2430db60cfc102874f273d08360848123022a0f2c265420584863c3c19f84870e9e2632099c5730265019600380650efa017c10289410ec61e04479883b11da4a6c45f88af0db60ddc2bb82a50eaa174c76292fb077e0f241e1823108f2115c524828b051e0bdc10688e71d3e0c9c4a18214841b1b6c25283ea840b14dc36d86e30f7e3ce488188bb040a08348f5859709aa1cfc009944b074a034491e93690a221bfc0aa844d0d150fae16e8d3886ef1d8c3c0837711e5019602f800706e222bc4f8876300be1d543c088ed07d624e43b1878111da22bc4f887550d7e1ad4032852310ad019645789f10d7e019425283ec80cb174c86c806487db2b1c1b98c9c87d722bc68c86bf08d61ad21b8c57f023e23941b8824305d50dc61039257023e0dc43b1820724ae0a9420184610d7a0fac3c088ed253622fc1f644619a86352c2918884880734641fac82f1d890dc63b1805d04860dc21f8c7630f0223cc3e98d1f0d7a4c321bbc3771a310fb62e98ec515024bea1f5c6db1a7a0fac69943118dc6440c106831112f90dc6369878111da0dc469e8d331a320fae2528a8486e322fc1b843e992be008a1f2c537023e139c31b41db9202148c0abc85106f6055a07ec209023e24940e180fd03b651c21e9c1ef11fd081e1048206813b008c1218cc31c8a0274201848708121d1419584851d5e1a341d580cb1c7a48921d7c2c108f50bae36b934d05c31d3c196832b0c160f5c1f5803485a3024c3608848842b2d843508a4905c208520bbc575024e08249fd8176833709540cd83ed07e1001e1c58006848b379c2b68b0083eb3cd40938a0907a24dcc74481710a150756655851f197901063be8ae10a3e01020aecd9b0a3e359a08bc6d70a9a3ac41ee911b24263ccc943844c819b011447d82d08073251428140078ec60334003815d00720bac02f878111da045c58781d503ea1f5ca1241f59a3e2f5487a8b5483ab2b4452c8a78826715ac5634117822e0c2c3b1878104861b6409981d50bba182c1df941f0ae6031469683f328e9075647987c703ea0eba099c6d904863c3c18587630f0223ac44f88f30f8e23b444b8ac5158604cc25185dd0c1626341eb83bf098e121a08bc7630f0223cc3e388ed112e153408b82451d62) (q (ReplayFast.packedGroup 6 0x155219ac5e5066908461088d5904221cd23a7c115024600d23a2cceb1992145466a473586062f92385c2ff204d1bfe5a88cff0cc633ca33bc67728b51bee11984c684d709ac27894668ddf3f246d7444b8d9609ac225807884f309e42b6857316ed1026018840910c119861828b128c6b0fec82044319e7a10c226dc6491186017a122c4db04890c8e33083228ac31584569837f195115f62be8634865b0cfc2bf832d0802027ca1b41af8ada06ba34fd38b0d3d1b96a0588668d371d5c42f456187060dec55f442781f200d2164c0a501ca0b22096c4270b3d047608e812d006a0ec42b046478ab200920aec15d0a3214946b946458e66131a188c3110ae615ac57e461b8c3615cc2b68bf0869b0d3423c46378c6e1b0c3638bce8c6f2f243628cf08c6b38043628c168c372a3c2b58a928c27327c2b78c988c1b183436286c71a9518365f186c317b909b613685b68c131bdc2f2931a8bcf02fc424850b21f10b2640a82c88b87363c3758d8c8347068c23c45b58da625fa2cbc38928f503161df846909ea0d3c0628a3a8b273974432849e8a1711a42b6813707160e4498545038a16140a154c4b70551162e76b8724884339741168033084115f636386c31831158609688f88a8f15ac2b98af08a8b001c51d451191c648ac9a9450b86fa0e04654450397a20dec5f244c19c8239f2216c5eb1e8612aa210c5eb09810d3e1a78391191a326a1bbc5d10bed0036006842d06ee4632006d1b5001a46221bbc421233908361bb8da90ada2bba099c133041913d6a0f8389071630ba178c6cd11920bc424f44d98a9213643d6879489cf1b3490944cd873a1822154c2a90dee1dea265c0bb014912ee33584b4880310047a184ba898f1d5c7da422d882e42dc72e80cf045913063649011093d12f6314859e89771d3c255840089730a6c21544ab88ce2322243c7a90f4e512c24144858c061a2a230c77504a6191a224ce4504861d3ca2c40b78f36179405b86fb00690fbe01883ee833711240cd44518dee451c3228200889708947c192d8881b166c20643339f160cca218c257080510ae530859e881b1a648bd42f185e20a6a201c59f0aaa022c15443f58d8a3cc21f8c021058e044a023c04706810fb6a038de31b86145c6c743eb91460fba15ec37f09550a7615e829c830b238c9158f72820f061408343e5885645da1f1d16725da3e421b8d37706e10cce1999160879b1e8c44a43778ae615ac57f43719bae1644719436f86de35c46b285151afd0dbe1b789c70a2e37521b7c9171b5d0cce7c9842522d10c968bb8f910862457a191c7590d621f0c1e285f30e6e393a188cda70ada2bb212ad10f0f0100564cf896307ce15ec36b82550906013c00a8deb014a02f467b890a85d715dc3df910311b6044498142d78f7e440c36986e30cf61352168c5d70dd6482c271861a85670acc68c42758aea137c73b87bf26ea040c088827485671464693427994fa15ac53d420d958615b468a4163917e4a6c818933b0d4102763fd8da10ada2b9a038c92f0ada2942031cb0d031237c201bcb030ada37a2013ca7f0ada2e22007ce9b04a6104a003c00f000e30ec627400f800e01c404e84d7006e02742b38027001e14dc104811f0c6a084a01bc09d000e01c402f8037144e1e741688b7e806f00dc0138eb100c61d74003805f281e16043c088eb23c6482c9778c94813b001c0318027001e01c401b805f013a0acc0b1831d04f1058e29b877d1e1e08140488109022a048c1998163064e0b1c2428f5f12a61a341df944b0d7a1144637820d15190ace01380370dae0274003806300be0f743ae921305660c741b842b3840a028408a8484841b31bc2928c60813b009c0078537023e18dc0078027006e0f94104811f0af2070c003806325d214dc038805f1d620f7488d875d08ae024c3c082eb11da22a494d93dd06224bca031c77d004e00dc00783e9041a003c01380370a6e1b8c10281630121003e04e8037004e01c4003800f00be0c8c1928117144e0b5c6378bad00c60aca192ca270f3a081408a81230eba12143c083dd11da1c2c5b483250ae614945b5432598de018c5b3409d8646003c2b38037004e001c02f877d0412047c07e81c903863bdc289854d013a0c942b58bb119064d14786432580be003c2b38037004e03f428982090a9a047c0e481c30efa3bdc04e832300e2001c6218c6f05662eb2191c00f00e200dc01380070efa0dbc01184d680c7319428f8c54801f0c8c0388037004e001c02f8063063a003c13cd2e912a5003e02f8007004e00dc038832300c60dbc19282790d8227ac5438baf001e03143b084a30efe0efc47592530522236c44f8bb7250e11641fd926b1306459c2c0817120f509e618e837704f2315a1bbc31d1d590c966328bad154630bc62a87610d82147c7984063864a08143ae811502460c9c3c08485012623b41df86bd112e2abc637806318f10c963df8577040a02440b193da864700dc013800700be1df41048579023e03f40e181c91dee144c2a68023013a4ba452184b486230e045d842eba726310a16bc57315ca2dac53a42b3860a3c3213cc525096901c60e78037800e009c01b807109ae250401b8027000e01c402f85d3023e1e743ae878123e623ac118833f064612ec0bbcc43071230ba038c5670a86275409384df077e) (ReplayFast.packedGroup 6 0x70c10382e28387007400382e3062e082441585cb271a15fc2f7811f0802070c9a681e91e7a49ea18bc2e30a9a4fa42f7877d0d1e18ec0038543105614dc00e82090d9a0c5c9c6840107d64d3218bc4d108b22052171c0070d9a1e6c00e877d0c9d0716233803481d7028c366857f01d60b8c09a8e89038a0a5c14c80f7063e3d14396848285cb24ac377422b88ce0f3c2f583bc83d71b3423284d082f73dd493d41398d8e1bea076c1891df100763be85ef003a201c003822b0bca00743be86cd0f364de447688eb1152478c0bd87c101da1ec4443856705ca04e40f5846b10ae11a41bf8c9d094a214209cd37911da22a444b813882f705ec193838b02f60c9c00e91d50f421e7c076822b26f223ac8f180070d9a22943cd877d0bde0e4464e831709ea0e3c36e888d095a14ac1ea83d0871f179436688a5016229743b580d907a2089453384cd14e10c5e9bc88ed1152129443986dd0f6e4e8c52e417b8eba00740bd83910716329c64e8b3f15621b0c2b68f26827304e436188610722219a172c01d000e0c9c421422b82f60e2c00e875d0f0223cc3e3825f017e0e442578ca682f700743ae878111da05ec193801d08d20e2426e417b8eae311c6288c2b153e1b0c22e40ed81da0e2c3eb801d0a1620f2076c01d0eba17bc30687d70a16024a00ec01d0cce097a062c82107162ce200ec0070d9a1e6c00e88bb018a229437b9147040202c406c8457052e05ec076863a82f719ec39488131daa1e8a076c0ed07161d749bc88eb23c650d447a87ed04da149c4518389153903b69bc88ed1152225c0bd8391193e32743bd91cb01d905ee6238a9f189230ac0c48562818b1d743c088eb23c623cc3e388ed1152225c00e80c502f60e2c3ae80070f3622ec3c088f50fda11a4136838903ee16c4619417b8eba001c3cd88bb02f605f41368469000e0e4412f89a7193a12ac2c286dd016203643a7935f10ca32620bdc007188e2a7c62489890eb6513436e80b101b21d3c615935f0312479c62140c58eba1e04003879b117618ec062838b0eba1e0447591e3286a07d405f846904da1edc0fb9190818b23ac44f88ed112e03140bd817d8722328a0bdc63b11e61f1c47688970722097c64e876d0ef603b61a788af09e903166238c410ef617a44578c42803b1df400386cd003a03b437b85e5088e19ec39482e9278a3bac2da80c481db1f5c076817b07160074076817b0eba1e0447a87ed11da22a444b88bd10722ecc5438bb1208622840fb84571dca2eba0bdc75d0f0223b494b88c5109103b64418006803b001c0768201044a00740bd838f26f223b447a87ed071607d446285cc82f71f5c94b937912a623d436387ed0fc2173200ec201228e179437b86cd114a1e6c2bb87bf0bfe1cac14d924d062e05ec00e802f0656296c2498461045503b63ae878111da23cc47a88bf112e1f1c3f6817d01da0b941c5831c85cb05f4172875d0f0223b445f889711e61f1c47a87ed071603b2172c75d0f0223b445f889711e61f1c47a87ed01da22f42e640ed8eba22cc07688cb110103b65ec8bd317b62f7c58a877b0a4e1db45ea88af01d905f62f7877d0d16001c3668823106a05f43eb863b0842500c4d982e50a26179a465ca3d0b7627ea440c6c7110216ec6858acd228634fa440cb5b110229e245ec75d0f0223dc40088ed117e1b1c45e85bb27522ab40fb8c88917b2cd44408a74916731345d485bb1659137661e8c330d861d7426e48a38f6e3b6a446d2db069d17a66268c4507f6147c2f445cd97662a1c5d58ba91762149c2c28eda81c315dc1ed80670a7e0d4c07085cd13464b5c23d48858dba058a441c5771c2122062b8895290ff4de447987d32619038e3ae86e101c509d61ed827490f71b74014487392264de2428d44d0ff648320fac1f50ae22142433c75d19be2af4663858510c9210e4a986c326f223b445488970eba20f46418aaf1916210c2c28c6f10cb455c8f381a1266521861c88ce8804f009c2b8929890bf217c2b4856d160d217e6f6857115f9215642a85690ada2a5242acc0b0ae22a4a428c569154d210e2bd937911d6478c47688a9190626745578c8b289a1b7405880d9137e31e491d8c3c907b4de447688c512a61b0c5dd4839950e2ecc5d68bb10a4620c69998ef9034239223bdc3c50ef509d629f8274905301444a948259d26001a304cd770f09104e2f28412895f1b9c255c65121050b5e79c82d6821f1b2c08744478cf6182213ec5eb0955034e257827c8137026c06940e38d82038a101c579040510164728404887b111c21e4535824e14d2087c0cf021d19163228092902b041c0b9917683ab075428c942289ef02f474b84f68cc30c1c3304147828e0d7a3fdc6dd249519067b7864081db2f5c5488c0101da3b6a3eec26306c910ae0a2817884c3098421541e399ae02b4660417f869e18ec1fd80be82f71efc1748830829705fc0bd81e302951e8e3a7833e81930c1c064478796660e445a241779d2605da3b1d42514f105de0038a2d07ba0efc43987630f0e05dc3d18525185a31023d1d37902ee23b444b80ad026d1e1e4398007145a0efc1ee876309ea1e1c292863a8f0f13d49bc88ed112e02b41c8838b19391dee29280ac8eeb4a9c00347638c92134c02f42ad8d921bdc33d825c85271e6c156421184220a4a39ace5d216e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc994416586c21af4361870f0f3a1aec10a894100a248cc749871d0f9604240b28db71de6376a0b2c10900a20d84361879d062610440b2444186862502211c58909590d86362870f0d862f741c4863684ab1d7c12a861c86671eec778405591aa090411d926906521dcc1978115066601542a88fcb0f2a3a9c16185110f56053c10a8423089901569348333065e1dcc1a983610f2a1e5c3d58689042a0f5402a43338f4a02ac0b4926680ab235411d824124d2045419783290ee60d4c02a818508821fec1b08333084e0bcc3ff433384621ff419981fd000613da3fecd610d3e34049c88d6486c349a4194877306c11fee3b983610f2d1f5618386630d863d2c41b85598ab20a0a3d1c26b21f511f621c8920885f1af447040d581aa345a144c5df17f5036e14a91ee81ab0e24660403f8d8e23b447988f7117e203c41d8801200e0aec14493a9007e06b406a405b80b610bc06d92cf08f91ab633c87a2846b1ab411a443f81be10fa20ece55083a2ef223ec03f08f903568b780d510f10066368867f20be00643dd849d097a38fa03cc079107d184e3cd8e6317f915be2b783910c2615ba3d1c7bb1ff115be3ea856f07121f543d147e18ebe1e043eec8f30fa64b1a2b7cc2f0ade30d23eac71d15651e9e3b994148f47310c2b78c488be720bc2f946138716184a3c9c2f7051d1dee1d081768ea31dcc1b4879323ee499a39ac5172591075e0e881d720e903363a380cd030f090ca2c40cd8f521b6439a80cd0c060b0424140cd8e961d1c39f87490db205b41ee80cd030d1cd63a386d904860b3c74a846f00251cb6768927a8e37354c1c48cf88c53161471387fb25010d063b386e1258505b630587a70ea50586996816102da0d02179c62905e63b8a2ebc5891f124522243c0bd090d14ae29e852a89b3049c2eb84d88df71ef48ef46f98d8a4d0a1eac36d0a7a3bc43d2933916360ca41ea939907451bde3b786888b2b0db42ca442b8a7a10aa25ec76f09791a562ee86750ede126c34a80cf05e6105475146ef848605da34fcd0f071232e22e1c5ed138a170c36e83350ece044c2e885e71a0e21dc8f985910d7e35e22e1c68b0226170c1b391848bdb342c1c48cb48b870cd43b381130b861e0447688bf0bda360c2f48d888bdb28ac3758cb6866b17b468142378ede19e411b410b86521ddc2ee90dd0cea0da418c8f09097a3a643d5860502164ce2112c6cf0ed6089419a464380be24b2318c6bd00be4cf2078c0f11d4517b61c48cac884f0da42f2879b0eee49a406c82071636014c21345e9a5f6179e1188e928baf1d4492e44af895e175a2f1c7510e861f722ebcd4b16ba0c0c5ee44ef8f563b6221ec43d201913b63ae927885f74d6c17d43fd9f1e3e542ad8f62873714747d842a78d861a7a0f5c6c5070a07ac32191ee821f22240878ed283d70e1423040af87ba28b42ef8bfb1d621b5c5fb8889017a07ac23d804f2045010e25187650ade162428a9149073613bc4878911122a225c40d87ed0fd213b42d78043015e0ff415345cd8a7e30e22b4c6510ba2187a29bc8ed11d622a48f188508a571dc43cb42619dd2098444e419d833a2d4a285c7bb0d11138e27190be863f032c05c831e89cf094454c43ef8f7a47a200dc01b07dd137602d80611f191316093893680e300845228a3714c601c47794147a4d2014c11f8147028512f633a8792895f12bc17f9262895f2c841828b9a82cb12bc0b28fe3098912be3ea8d971b56365425643eb96ca0e245a8435384862352197c3eb24d108f611e84af06a5051e2f08779065e051c01a423d8db2178c11e860a895f1d344b0839c80c7018c67844ad8a3a49021dece4924b2405a070c28b1965019e2bb853f00ce038408883bd0b4912ae758911b0dae0f742f692128927175c67a44598d8a195c373845889031a0c79544618d8a1166777934288a316242d68e7b1d3910c637387fc88432c3c5f086c51aa9104e2f2855d0979101644986c50d7a2c92081c54d020510061e7847a869b4a1c1a643eb8ee61eec3ca815305850f567f28e8c821b1b0c08643d18f761a143c943bd8d9a02f4232800a875f1bac94043a98eae1b0c19643238d860c8a1cdc63122910cb63b486e706590e3e290876507f61624924432d8b124a02193c57b08f10c5e22b88c8834306849db41d38ae215a428e8af0836b15dc366847909ce115c04691fd03a606d2096c6c902590c4e36d827d08ce0b0490c42e38f36104a154c3cf04af09f423383ae84130b04267418d8f360632103c79b0d9e046c1cd42018f36046c8a340a181420f7c0ec41c39de6292a09ac90d06b9041e3708162813315ec13e83d508ce0b04240405d803a026405181c30afe001c3cd885901161194233813506261c7c06c810704de017209ac85908ce119404580a30afe04d49048297020f08ec1378404818b179422840998386041c333864d003a17bc0038649018a080437b91470e521194a0183a9131600bc04c41078386001c366879b003a27f4003842d03861b3400e857f0f3617bc103863b23fe28a408f832d1e7a082412b843104021cd4267871b286e01142378106840f007400381c3085a1df4366857f0f3617bc9ae820723fe28a408f8401065a3cf4218871b055214ec37c91b485531e6c15442098afe027c50b42078afe027c4cb41c3803a) (ReplayFast.packedGroup 6 0xaf2174c5710b121d9c35e86e125021d644a5422587123522021c04301e20ba41c482db044a19f42f2837f0ae2162427085a70b360fa40c4923b1d7e22c445386dd0fea3acc14583790e621acc38891b887d319f479588ac844b0b6c366837f0ae216243b384e107521794452832f0ede0fa43ab86c325021b740588eb3093e28bc20a928b0826109c11243e981e215c42c489c50a3616b41c488b5115248ec69943a9808603c4174c3891a8e1d5c36182bd1a690b6e1bf82db01e20e244a887570d860af469d404381e20dfc16d85710dce4cc41d482e9121e2714454923b008637cc6d081271cc903c607883e901360564758870f06fe15c42c48767088a11440c48ebf07121b8473f44519bea368c35e86e11065111627085a70b361c3c0788eb107d2056402c809b083e17bc1bf85710b121b9c9988f51121e478c35988a90d7a48ec0218da487d303c4758837f05b61c6c998890f115248ec1c48d3a81e30e241bf82db0ae21624270844505d2146c1f485d70b5a22d4454923b1a761b7469b80f11a6911161c4837f05b616243b384e1088a243c99887b902521b746838d0d01e2342a222c8a924760e2468242db8ae2162416d84ac80870e4402142e98a360ba221fce830dee1bea0e5c3810d8e203c0e58f4a887b1d5c43142df8ace50320d0c1a11c8d08862ba82df044110e6028878080d701ac27d443784862c6a217c6bd0d22017c43f442b860e0f1a02ac36900a90fee68f86c316aa198c367879b0b4e15bc3be89530f8247fc23543f78e86392a174c7670b120ba2037c6d124a611f403743d5828e0ce207ec71d01f90b8636b82e087a3074421f40799f0601e21e3c6910c610f0621e932487770dac215439b8ec20e6a11ec3e10479026636d8098825b285409643a38ad623621bac56b0e450cbe3808a5e85a31d9416841ab8da606aa16dc51d0fed03f62bc80fc8577199c39e41a38da6068a14ac80516c50a0e36284ba844f0db441342238e3a01720fdc51d0669078e028937883bb0da419741ad8ede0c6a085c7bd03f5036e33980c480df19e498c891d0d29019e3dd867908a5013e3c088ed11e6203c3e9881f052a4952026c3e70af60e74111403f87b6228429f806709de013496b83748033327c1138b470032013c675805126f223b447b880f100200fc67181770dde08c45e3815705fe4ea40378953057615bc0d68455157101be00c86c50d8233a41448ce6807f1c7455c8383168e013c675805126f223b445f8e9304624bec673879b06ce0ca400c841f137600fc5e392690746042409385eb144a03542b78ef3199900fe47682ff007e2312027c01906d2013c58d82311f96338c00c83690ee60f4467483290c8e3392027cb4700320da43b983d119d20c1c1a482c90d06042c18c8ce50cae44ea00cc01919d632c40278ce90cd610e42b783d502ee090c5e38157213d013e5a3801919d610e41dd8cb1009e339432c875f0efe23ac44f88f30f8e1f1441d88ed112e12242b780d5136a26e406d8ccd0aa6274c1fd8735247e0fdc1e083c701de07740378437186a04bc084806b10e101be1fd825121b60a14141861f05b6124403785db2571036e753826c809f10e400c8ceb07760f5492983bf1c3a23b444b81e280330f5406d867f009e3394a378018809f32c4222860f07aa036c33f87bb0da232c486f8ccd0b160fec02740db88a2339467484d9178e1b145a3830309aa122421c80d50eb215bc1ea8505193e055c217846101b6339a282cb4719d22f1c181831906da44ea228cce9168e13645e3830309aa0f5433a845106320dac89d44f38cea516a26cc3d506da024226accb10cde2d1a245c36d286112261188e9308a1111632e8b46885f10e406a87590ade0f5433f8b4719d20c1c36f842e8873073c1eac45119c60f54675871d06ce2d1c64f8cb10cd24de447689bb087214d45e3947914d510e65a38cb10cd24de4476889701aa0eec1e281e287ab09b43b9831b1962338c06a856f06d2327c4dd871d15720e0c1ea8ccd0a2e0cbc1918ce887ab0da47d283d50a1614aa1b1c36d06c50c6e1b684d88033116c3689253124210e41d580190d2a4bd200cc67f1e421dc436889bb0bba0c6c490801919a60f5c279844488a3089c64f44318dce194c96943e98dc2175a1d6c5d30d350ba6228879d08610b26341893c82db0ba428240cd819a12242489196819b465424591a6809f0db48b54019919a181a005c2c920f6002c869836d0031002e1f482c920f615dc44186d10f7e013c98c87b11cd61d243a3874b019a05b41d6800a809f0b2483d857711061b443df87b112fa033498a804f0e5d0b2644186d10f7e0b2428884d50d0215dc3d88023019a013a2a1c6c112a513563df86d109aa441439785c1249a033495f44d58da21efc88185b909aa1cbc392808b00261c7a288c6d10cfe150c30288830f7e417c3058511290a1354881460b8026125ca2545438cfe1efc3a387410f2214462e092dc85930b245e0867f0f7e13de3a081fa859305dc7498a3a81cb1784305404ba1224304891913b00963faa027c6d30c0619cc9cd804f059101a6139806880171b4c23f800b01ca287a1b0c757244e1adc31982310fa23d4a193c3bf09b506062528536824b017c7624015802a0f9c36b857b0a8604940698181090602947d583268627)) (q (ReplayFast.packedGroup 6 0x270c14d8685014e00cc11640b18f6e02c205ac1b703724a4c0bc40b18d5600bc11a808f26c6087c05881bb036e1ec486885ab236e1e348bc40b1805e08d403e9000811f00bc0478235005e023c058829f0542033c76640b180fe428c04786af0d561c1c017807f00fa3efc853821f0146056c15790870e2642940589077037a06fc237900b0f1202d484b90a1097e207418289de816301fc2d590a10f1e4232051c7bb0e5617fc9e2408f80fe0204840402f90b2023c24b802f01b211940e9408f8146023c0178fb9016201f40408e5700f6482407b8e63063d03de93d83a501ee481c74440b181960bb40c5817a805f028c01782d6811f00bc051807d1dc202c43b887730ede270c799839501b2029c949808e81633b8405880d91d5e09340e9879b2511036601780a300fe01f47e087b71f8502c677080a300f63b4406c857f0162065413781c6832b1e6c73180b101b2028c03d81e1032a084c01a805301d5023e159807d0f6e3fdc2758fb6805f00bc0f481e50d2500be0518239243e020c03e8e5f011e49ec75787cf005e1d4c2d0807d010602047ec80cf093a126415182d113850b9603e808106d63f5216bc07d01023f843db8fdc85a3241c1348fcc857727241c48a04856727941c489ac843f27cc0e4c3890031056e50583891399027e04f80fb93da0e244d8409f914e01fc0418562801300243de91c3013e192a053cfd12006185c7fa409f810601f404087070146395c0e98e5e80131ef4041807d0102002438393631cae3bf49b0936d246900263de819f01f6047c9ec86cd0a9e029c0048473008a11dc04f82b3250a2992004c579033e01f40e48fb302c20022053c21f05420cac19f400982b611b4053800900fa02047ab8fdb0ff23f5a159c0a7001201fc041909d1ece40243fc9094847b26940fdc38b1301074e7b4872c83971f7c38341c5858606ae0a9926882bb0d9c89d41578dae1e6c5fe864e820f017430881068273014402e41218cce197c14a410780ba1b1c028810702420e0409c837d167e08cc81e85cf05761e1415281570e12240464e86cd030104e638e9322824301442b786c712a5041e0cf801d0d8e041c1c28051046204844a94107833e041a090c59d0add041e1c286c7003a0144322937911da23dc4008027252e072c9d440fd8c2a45a2071c089011603040618f0a8193022c0e240738042021404480871d1644fc4b340418ba2194409c4039999e0e2469340378d7e1af46ee4015819201043b08519006e01cc289805f0f0223cc47587c723c6005401c82b31b6e2de4168842b03a636d200ac00706ce03f402085190ec2017c3be878111da001c38e8073002a0fb451c8d1d15d629ac1c18bf9087a1f2c0908dc0808301cc00a877d000e1c74071810707da292c6958af703c60e0c47688c5087a301c0208de082430f3c0d5410781c6048400340fd8ba61afc7ff864281c7001c38e803700e6005402f80390566376c5228b8315ea10ac1c18a4f12a61b04601804183560f3c3e5403781fa00dc039800b0a26017c08385190ec2147c0208d6515d63ac468e8b7d09820e0c792887711ee160440085cb03de4aca020c107006e01cc07180fd0d7a1d8428c803703f60102083c0fd006e041c0ae8d9883f7005402f830b0706024a0aecd1308562dd2083c0730a4a038c19a40fd806e01cc005815d01c71bbc08b4037806e01ce06480e300be0b94003871d1d26078c22f823111da0e1445f807325f61bbc20840e3802a017c07186ef01920b94987841081c7032400a805f05ca150c03940c9824e48cc0034015802a01de38e8006806f144c07e4015806e144c02f801500ee032428c876101a604941df80c90ec21e0447688bf25f6174c2b382eb0622038c08386db0c35034e6d2856d15d501de00a80370a26034c3b0851f03f608f409283bf024e01da11ec23d15b907ee28f856d03f635e411ec1270b9907ee00e805f0ec21e0447688bf0b464bea069c1fb002a174c00e879d0b3a08c432140158a260054064823d01a62bd211ec0c90ada034c6e440c98a8e14b200ac015006e144c28c851f047a15b416b830f013a3ac4005813304f2368c0648da685af15b406989c504ea10bc6f8423d847a2b6457c84c515c508f611e830f013a3ac4005813304f22ba40648aec847b017c06989c507b606ac58685912765034e0698963207212c43bd4015806e07ec28c851f047a15b4585801515d508f66bc8def14aa369411e811683f72bdc2b68dcc83a70b5c527412183c623b445f805f0bd100de01b812126ba15ba090c0370ade159c28986410242137c0e9852703f5074e3ae83bf024a15bc1f38dd0806f0d3428981d315e6147c56d805f10ee2c142b786eb0dc200dc42f867b13fd0d362b7851300be16a41a68b0515e61d7428f87810d3223cc475842f0f8e478c1b882d113fe19ec01b434d869a16a42b7856700be059c05186db0752374424184ed1ba90d362d4834d003215bc1d483891a490ea628f935d0d310d362d4856f0ace144c5828af30a3e1a6421783db06e21b4c4ff85b50cf60d32174c19d0d3e0c0c9a342db84860ce20d6c67528b905469908b1e81e341bc8be81512059010e1bf85710b121d9c07882db035a010c35e86e105d21d5c94041ad835a0ea2021c04301e20fa4361822487d30e246a48d370eae) (q (ReplayFast.packedGroup 6 0xd54161400f814e0edc00f8329005a00cc1d98013035200c41da800f083602f40248ed711c61dcc1b3832503621a2c16d86ed0345029e1b380a68187195432e811300160a52053c3550186011402480bd082e105424383291c76029c1ae40c3865202ac19281b9036e06ec194868b0832105c06183d483770d5419487bb21ba499c20c84f906bd06e619280ab037206ec3448419082e030c0a3c147163506ee19280ab065206de0db862283730c9405583290d1a1a3c74c81b78c5e4a7a0d8c7730c561a320cdc3e702bd065605c8eaf26e5063e0bd8b4b0476101a0c5c4b308163a120bdc2411db905e63b683cd1465057e3de854107ee39da0adc31b024e39ba095c4bd0f560bba08dc6570df103ee9a2932f17b103e6533839c81ef08ec1318299045d03ae342915a81b30944058c36d0f45029e27f8a2281471a1c346860308990266822815f222d023e68a8389197d020e4b1812707c222440cd404983fa0122040c58d0de221da03fc57103e6163c2d7407d8012130c25484a7257101ee3608fc4805f050c0bb4009801200bc47681e3014500be041880d001201ec01786ef01f202c449f866700fa08ec120839d024e08c407c88bf014e002403d809900ba063c17183bf06ee270a03ec00900fa0cfc194805c80fb023c03f807d021204ac491838301ee06ca017c02f101e023c004807d010205dc11880b112ca0bd449f40b18712023a041c08f01060e244d54083810601fc454820b01f500be07c880f011e01f401791f9011e0e2449f402f805e023a053c0b10012001c05382ba81630aec00480070162234c47781e28163002400380d902b6002400380eb138601fc041808102361ccc39b843911da22a407c905d001602c42b786dd0aca1a9436080090dde25ca08dc0eb1386020c04086a90dba02c407cc08f071226f2058c009000e1ddc2ee93190ce6223c31f8229068e02c414e872881d7020c0408a4c816b1af435a40b18012017c0418081247a281c895409f8eee03e408d8034811f002403e8081011e282c058809f12d61b144a3830303c623b440782b5046208cc05a409f801202c4028808f1416027c49489a506fe1bbc4fb875d0d86024c2b689ec81b300240418081123e078a04fc9a5001202c4028808f141601fc04180810dde27dc3ae81e30d8623b442e88a9013e0de43d080d9046247cc39b856513d903660478a0b0106020400480b103c623b494d8e2901d6281204fc08f141602c400486ef13ee078c47688bf0d86014439c85f2811f027c00589f70f7e023c4948579001239840038a05014f078c5988b60813f00244f980a701b227dc02e81e3013e23aa06cc23102ee002205ac17713ed029e4f9808f125200243be80830102029c502805f016a27dc06c88ed2536008c5268eb113850366004805f0f0a148c00a925713bd02d697d8e5b16c1029e00480a713ee0174047871d1251029e04786131251023e4a3800900fe020c05389f702ee1bbc005823112d627cc1c28571016a1b0450285df17f6275c8ec88ed1152023a05ac0090eaa01f4040903e814f067c004801d016a179c05340b58012067c00e81e311da203403f807d0f3e1e7440181b2814f00240cf801d03c623b442e88bf128e199c03f80810bea1ce44d2837f06f1002600480b101b202d4004896b070a029c03f807d203e0dac4f9857102f206c40d981ef02120eec4f28947134a010c50586ad1cea270c02089f682f3205c4538009014e407c4f9807f0106023e2b189ec801302d4004802f87122592004c02f00120e2c49d402f81b20e0c03f807d01020bfc017808f056e1e740d887cd10de4ea2017c02f0462002406c80a703ee05e40bd8387003105ee053802f046204620bcc99102331ef42a78226811f0b9c43693a8805f036417f838300fa0204158884f0f9a2b3c00480a7005e0db41c5807d1322266c0058e830d5a04644ca402f85fe029c1b680b50e1e0c6400480d91e0e00bc2b6808e801302d4053800900fe1dcc0bc870f060a0c641b48329210a24141af417982f208c458d80a682f303641c180a7001201f40408179052a0bfc158884f0f9a407c4994179814e1dcc06c838300fa02041b4832928de43744cc89c30c9205e436385d126de17d20bcc07d0102255c17f82b1109620642ac4119938619242e88f3a81ef248c2b689b0816b02d406c80f706fe0e0c4d240f78ae2029c03f808300fa03dc4f6856311621fbc0d98109267202c207bcacf013e205a06cc00912460e2449440b5816a029c00481cb07de27ca05ac0a70012072c1c483ef0031029e4e88389142500be1c0807d0102029a004c009005e1c744d0402f80120e2c5094009801200ba053c6c50b79023e1c5898e805f028c1b480a3005e01fc041807d1fce023c84540a3814602c2017c02f016200bc051c389047900be051802f108a1dcc383807b00fe01f499c811906d20ca458d8fbb20c60e842f840a3805e211403f8081014e028c058c9a50722261a053c02f108a0e240fd807f0102028e1b5907e811f06e499c402f811e00bc0dc80a72672028a017c02f014e0b9405140a787164fda051c98707122602017c08f03a6023c01782350d561abc05880a3014e0abc05a81cd02b502d69b186ab03761ec43c4878b0169029e058807d1ff9028e2ae807d0f76019c2ff87250146) (ReplayFast.packedGroup 6 0x18d419b93af202a445c04c82f702e205cc077827b005a1bcc00f403b8142021436880750bbe1c9436e841d002e161c12f802d8016005c0168c491882149c3ad803c805b1d7446184d30462177c368859302fa196c99588b704a221dc475833704aa4ebc8868f81202a077c1cb885b0e7217642ed8061091a00ec06e835101de00b2050c085002e097c1c580170eba01bc011800b063a028462e8aad176e3224293870a8143005c0058389003201bc99588f7100223d43f6802301422eac4fa8aa0814311a404fc5270ae21712042c01700de28ea03ac06f002e1512037c1dd010a01d43dd867f0da2096c037809f11821c9204fc67f11860efc3dd80a10a92096c03780eb0016027a050c67f06c5027e1a7856f0c7613d405f838f04d9021633f87bb1ca901be037845a80eb1eec03584f7030e01ae340867f0dde001451d40359a520e24668402589ea015469081e311d6478c47988ed00a2014c3aa8049004a346c3bb8d1f13c21b6c37780050652346416e86c31a3a1e6c2f283fb065e1d4c06a80f7014202dc6898d1525b61b74103876b193200d490d829708ba04141018ac280ab012427a805516a9012603580491a322f540128d1b09ea014c68f8b5506324d243318369000a19f489d406b80a6347c5ea86c509ea34840f1805111e61f4c9a48718809313d401280491a3500960298d1f0dce009468c84f500d6348421b80530c1e347c5ea80751a3a2b5c94d88dd02362d5203ac4f500d634843b98053004a346430786cb0bbe098403a406b89ea078c47987d300a6347c028806b17aa1be45aa406b80d600960298d1f09ea015c6908085059a0092042c4f50ee6092c03ac3691081015e36187dd03c5014e02b80d500a6161468a405389ea3a9c029406b8dde3462029c06b1a42014c68d805701aa1d942b78a3f262101ae0298d1b16aa07740354057801634640298d1b00ea348432680570daa1efca0e8c4303c623b42bb818d1a3a35040b1407580a6346c5aa901f00d70364621405796aa015c002941e80af002c02b8d2117aa34640298d1b0b8e1a14856854b1886440c03586e480af34645ea86c700a6346c3168b5480a7014c0058d19046e34845aa875d00ae2f548fd8d1d00b71e6c15686c9000a27f400e4057846e3484029800b1a321efc02b8005000e00742bc8e6080af014c68a86d5046e34840058d1916aa199c9bc88eb23c61d7433d82ad04ba347436e812525b60efc9ce8d1280a708dc0298d190092014c68c8d210ce6001c75880c480a7348402e805700a6235202bc05d000a078c47688bf16aa199c06a823125f634748a3844708ae344c1cd8d1480a734841b3805c801b074416c83d10dea0032025c6c119f50126758800480670ca407b80f88063149c06a40098012016a016c0092571007e0048074801f002409d400d80121f8a002c36706520ce4002805324d10016019821d002e0bcc002801f0c920674016868d0d163b9c1348ee90062008c12186010bfa02ec2cf8d07014a4de447b8801009200340078e18805b1ddc1948033000602ac0028017043a00b43128753073a0ca400b8ea7003e1924002833b0212015c1c4804a80af3444682830b0c123402025ccbb195e32ac0ea860880673a341948017003e00cc3ff8030806700cc9344049962e2f4a019c005003e049c2a989090819007e194877306ba007c46a80030156005c179823b06520cec02983530ee6001401987ab0f5a48dc3dd8789042a04743448625084e06a404f8135081a166c34c832106dd00ce3b9832906be1dcc0d58794803f007c3b9832902920d7200fc005003e00b64ba89d8803f0014a3782e906323c240a3946f063200141748005203e166c34c9138802f0ca41b38339005a007c189836706520cec08a803300420b1c00b403386ce45da016c02d06ce45dc1b383290676045400f831307e100b600f831306ce0ca43bb833b00a60454016802104a600cc163819904923a3424d4033800a1c740288adf0c2235a42b98d1107060d9c194833b0042042412187cb138a08046bd8d8f094a1afc70f882d1d4e2422016c61106ce007c1898f1f22fa3a9c45d8908803f007c1b381c4803f007c1b3832906760d9c0a9835a803f00143bc87770ee61d0438e83670652000c7738ee906b23b8c05d80cb003e154c19d8e71005a04b400585c2805b067434f941722763a2c1838c96803f049c1078174801f28ac37593a915ba07dc6bf400d8bda00161b3800f000a0f8c46a800f000a0ca4001802d003e49a40a7816921d20034018c68b00161a32016c3290f4d007e02488d500063a3431c8329000a0cec0a78169024e14248b9400f9d26003c1b3801f025e0014194805705aa02ac9198109024e054c44587730eee1a2c0898032801f007c1b383290166007c0a28367025e001419480ab006200b41ec83b10ee60d6487d833b1d2604240a9848500660144007871b121203f2019d16b1f2e10a4078402d805a007a018c3290eee0ec4016c36706a60ca419d8e9310fa05343018087011202140108c630095007e1b3835b05861ddc3b9800506520ce4242800307c9003e02880c30e35001600783ab06aa0b0c00f800f000a0eac1aa832906ce051409e80ab030a015c19e401f801e007c1d5835506520d9c0a2891b27d900161d5835506520014283401f8756)))) (q (q (ReplayFast.packedGroup 6 0x34ec008838919c100ae008802b00ea005c045815b06da00fc28980430a2e148402a804d1b921c846f3405597021c845c4404d86da001403a8669009a1ab4199803501620944639404d80ea0f141b6843f0ade37b4361836080870db40ad800500ea005c0458b771b420094334875700861dbc35686fb1b4e15bc3618934807f0db40ad8005002e00fc6d0802515c6010c3ab876f0d5a1bec6d3810d01a9010e5bb8c6701b2368a01fc0050f0e001401f80a7158d00fe03a803f06da022c2b98055071601347d08d2302f234d43b786ad193a1bec69c80431a6101560028136809b1eec1918d38807f001404f8017807e2d3c01f8f0f0db2004400b804d009637f2026c04d000a005c01f806f09e60a546fb80d91905013601f834906da005c01f801103da37f200bc03f04860044045870f002e19dc7be83dd0c921a0c516820d1b521c6c70a8dfb0eb202d435e849311ba0a2c3c98716802f00fc0088005002e13cc6424017807e090c78782e106721c3c1b68f0f0db21a3400b403f8022022c01f804d00aa30545c68dfd010608346d4875908b23ac438d4055809a00fc045868301360b240ac8eb10956304c2b7859b00aa015c3ac8b771b46365432b8f4c80af015c01a8b8108b22ffa02bc6b5121e015c6f481291be9015e1968b8908b2302a02ac56f1b4e373c6fc8df706e21d643b383ae809b004402a804d00ae04cc0ad8d3a80af004402a804d00ae073c106405780aa0134002805703360e2c26b4057871607d202ac0050f0d013601f80750022022c0268bd91a7234ec33780fb0d8a056c02a87591ca501360028ece807f004403780270057001464240278d021b445b88bfb1d620f7448e85df0f6a13bc43a4011804e0044002803f02ee1a04015891d10f900fe00881e311da015c04580b7007e01fc462403f978a0e245ec4011803a027c0138081004e1c3c008402780ae022c013803f1826076a01fc03f000a0074050403f807e337c1c48d38807f1b34071879b007e009c02b875d01163c9c36186c5178a30340bb8247047e177c75883dd0972303c05d83911d9602945d89213028604c201fc02700ae022c14a8b1d0d8a20a43c3402780ae013414a802704f200fc002806b00da2cca026c56700ae01fc03e8177048e08fc36b804d00d63ac41ee80651c6a217c2668310809b01f436b8177047e091c02b842d01424a9c2ef804d1d620f742b780b38972132c909407d80ae091404e8df1007e01f4035407f80ae0074002807f020e00fc075947a8143001403e80b28023004403540818512001a02bc057018a1b0c35f80a10aee030c06d83890101036e2bb8e11071234da061ccdd1c22337a02bc0c3011620a402b861128f5015e061808b1052159c06281e311da001402880a100ae1b5470887bf260a09d406d80e9110a447206dce110daa09d407481630dd6186202bc0c3011620a406280db00ae1844188405780ae186206dc0c3011620a42b380a101b603ae1c4813281d3022c57d94251b49036e00286db14a61ddc194853f044214c493a83db04c61d2401982fb03fd031637780b681871bbc06140a18dde0284061c01d013d028637780a1016f33641c48d328143184405081c9016e0e2455b40b783c623d43f6838903ee05ac65f40a1800a0144377808b0c2215bc4a986bf1a6e27bc3e58e9304fa119c1e785f108f502063618d3880ff215430d803f807e1732032c70f1826019418190f5086237d203ec75d00ea0014335806d18fa311c0bb86ef0462013c5d8406d80ea19ac3ae80a102ee1bbc118806d16b2013c58e406d81421bbc07d81770462177c03a866b0eaa0e2c5638bd903d6073c0994011800a01d4059800b0022036c32487870dde4de447b880100da2a9c6238bb113ea31ea036c38b011605dc11880b726f223d43f688f3107623b444b86ef158e2f644f492971a6234d417c830112a6149c040807f04a20aac142806d039e009406184c300fa1cdc39d821a8187149c9bc88f30f8e1d7421293110f6e188205bd3af07162342059cd390716320a053c38b154d022e7398c9d06fe2b1a043c69100be0df42a140659822303c10c8b1c80430d9c35d8065046208540ee80210182022c0448087000a49a408480a71dc619ec89191711d161a5c4e540a780421e743cf8e8d0c2201c47e38a39038629ba050c343003a250204fd3cf18f9026629d9264810b05a40b7804512b101d6002863a80d7001400340618cda013a008c6ef000a0314008404b80d6005a01ec55d087500c62928030807700ec362804a80772f3c35e8bcc805b15b435a401f8c9203a418640179ab6090c22486070bc21d3a008c03b0f5a002c0378023002e1b443ae801f005a00443c188f7100200f49d48469001607dc136403d802e1d7446f878311ea1fb41c58bb3013e2a1a008c177048e08fc00b87750a26004423184e90b6500b600b825e803f005c00388c3077e177c005801f033a2d6c5af852724de24644768025112e02b45ac401f802e25bc0bb8231002e001c46185df0da2164c225800b0ce24de4479883b005a34fc624904104a20fe41428433003d00b6338937911da225c00b8527005a05f400b867126f223b444b8527005a020400f402d800e230c1df85df123200940568c46803f19c40bb8017000e112c46185df0da2164c11888b704a2) (q (ReplayFast.packedGroup 6 0x15402485a70ade29dc53d8a3d14e6148c043806515061b142ef808880af00740cf8057147a0dfc3778b4880af067c02485a70ade007402b8b4916860154377852306622c4c362808280af007404c8057052a067c04dc0550dde009a02bc01d00ae02661c48b5c80af015c03fceb100a9019625a83270629015e02485a70ade007402b8b9716f601fc3ae852307e9015e024801d0ebe194c31386c500ae2de43778b1880af1d7c329878111da22a404d80488047001c2ef8bfb0045013e22a8022809300740328a5700ca0264377804900ae2c52024c75d00aa002c14a84c50a9a05dc11880070d961bbc362809f09b640349bc804f11da01245af8ecb0b0250b451e8762813f0f7402a409980ca4f0a044cbfb052901960288055003a01945ae8b5b0dde3ac40058b1516be0a5436287e080cb00743ec871d00aa1bbc753811702ee08c4377871d00a201540328083804e0a52032cb1f0eba00745c78b5b02a2013c1e38b9280bb091c0bb40218d9e0b2c0b682ce803b019402a880b003a01740f188ed117e01442f7871d1d2608c497d80830f9624c451c89cb0042069a041c05d00a2078c47688bf1d2608c497d923302121c7403280551016020c753801511da225c008901701a63314575933f1b81020e02a83cf2466042474983670e3a202c19481e311d6478c47688970022020c98a808911b6068c36e8e2b002a405c1c9408980220f3c084880b03c623b44548897247a0ee423880990206005480b8cc515d6366491d80d48107015400883cf246604241b3880b03c623b444b829108f60afc1dc8099002a166c80b91751b32160c06a4065803a0174032834b1d26095c3e5406580ba3a9c02a83cf003a1e6c03288bb101601740418a0d0f95020e02a8065003a01741e783bf03c623b444b8011015a020c22b879b1176202c47591e301121b741c9408980aa019400e914700ba0f7c1df832903c623b445f80510db6127c2aa874d0b9e1d040448ee9052617dc118833f01ea0d92041c79b1176015440580d50022078c47688a9239628c43e5406580aa007402e80538db6038c74982a90f9500c63e5802d8aee119c3f8401d803a041c02e871d00590076029838900ca169c00e812100aa020c2f7860d0062254a032c22300c9014e00e81210bde2f3c31b8bbf0cc21d74760401d8446007403281e30b4e23d408387ed00aa014c5448bbf10162f0c29183c280a7088c03285a7020e014c1c48a8a80a7088c0328055003a078c47688a90712202c029809b81da0042032c09b005b020400e8051010617bc008809f0ada01940168a1912a500b62b681e311da020c3aa8a6b005a1afc1c48bcc813f00740f188ed0106027c2cb88c507122a2204fc133118a2a2a032c79b0022007404185ef00ca22ec0454065802215b400e81e311da23bc53580650f360e2445d8bce8137041c00c838917b5023e753808e811718340458024811f00442c293be811715ac414408380ba1c743eb40819016015203fc6ef164501f6753803e80d71c7401f40678a2e01d2032c7572559016e8b1915d0ab64222026c4e7150d010e01581dd0a023112018c80b0add00ae697804300aa2d5c0188bd70056349c0bb8247047e279c695800721ea21f42048d2c808701545ab803117ae00ac69385df0056349c7588bfb006a374c696402b827200ac4a740318eba1bbc693813926f200c46958825002a1722018c0431a5a1b543778d2700aa279c3cd88bb00ba202c69287cb004a17ac01840438dde349c5ab86c300ba078c47685e7008500ae45f82330b7600ac01a40438056442c01a402b917e013497d8d2b00b634b436185fb077e0194015927100ea057c1e28024805722fc69686c31a4a019c0158bd7008615bc34e8c9a80cf1b0c3ab8ac50ae20dcc64d4065809a22fc97d8d2b00b634b436185f50e6e1794697937900ca34940838bd70d9e14dc0084065809a22fc97d8d2b00b634b402e85ef00ca202c45f92fb1a561e6c2f2877706521d4c36185fb077e15dc3668479058a0a02032c005007d016e0338d2f00b6019c69789e7020e01745eb82010f95013694d88bf0eae192433486670cc601d46978d2d009a1dbc61880670ade34ac35f85f90d6a0efc6b586d30dba1a8422b84d107e501560028022806306040084023807e25dc0e79379007e1bbc03586cb0bbe01d40088023009214942b581810062015400585b680ab00fc37781a508ea1f9a018c075162a2d6c005829505060df459f4023807e01ac9bc80110dde05dc3ae86cb0bbe1df403a805500ca0a54011800b00624f0447a87ed0302161476d8a7a80db2c640c08b1e80cb08c4027805787162c4202ac03f00d605dc3ae823100aa013c1c4838b007e1bbc5d34055a6f223dc400803f0dde01ac3be86cb0bbe0154011800b0022015c9d4838908d207dc00c4057a6f20e2c5d68181176501561c58192807f01744a04011807e0044763404d8ede042a021c36d018d00fe76780118e3a0042015c82f0bf5005e1e28074802300441b6801100563f2c00b8011007e311c5ac80d91a6900fe7678017807e004400b808b03ba0da4194877316364ce411881090086165404787510f7a15bc026805515fa37b40fb90131c56373a02ac3290faa191c5c5404d9a72191c69a404380220da47e5802a807f005c05b40118022) (ReplayFast.packedGroup 6 0x10e03e858501da0e441c48271115600f4024889910061fa4753804281070e24009406d8022013c00e857b0aee008c00c81f70106200c1de8ea700d9029638e805e814715ac76f40a180920e24016409f8d66229c3148e270eca115c8a3807c80a7107c0294075886a01d204ec66900e9026e28d80748133148403a40978d86307a049c06f0359023e2b681b481171d5c153408983ba1d42043c389003d019602f861100c90086002805e800f0084102800705321d3a041c04f071600aa01fc5332206236c2bb86e30da648f44d1844d02aa39ac286403380660e2401f400180022542040c001290d01fe000813e80fb000438d407780020faa038c0010dfd01b6000874480d700042b0406580020832031c0010a050186000821080bf000451d405d80020d5a02bc00117d901560008a0e80a70004294405180023352027c001195101360008d44809300046ac403f8002355a01ec00118a500ee0008be48067000467e402f80022f42016c00119fd00ae0008c3e80470004664401f80022b4a00ec001157d00560008b50802700045b240078dae0f5c0724001800e1bbc0358000800f001c00a801d0796001c00e8440800f001c00a80010056013c011801302ee043c22b85df003e4de400888ed115213d41d18581281e0152015c00700021df40ab40158e3a0002006c0df00190006003879b002a22ec02a801510160004003801d0efa0d9c01586ef246605ec7498109022a3a9c11d80710192133c3a782c1080100ae00a800100aa009c405856f00a200ac753801d084600e2015c01500aa009c015401580aa000400380530026005400089fb0eaa078c4768055101600b42b786b5000e1b3407180110066177c0174033803a36d42be8057161100be0088055101615bc0f188ed1152004c003879b02ee02bc0a18457006a25548e4402d8026015400386cd005a177c0bb805d047e0f740594015800e1b34071805500021e6c00a802d0bbe05dc0a18116805b0c640008051002600743be8687095e057200ac001009200546e9808f1d95005600880551016001c00e80150bbe38040178b0c802b004400386cd01c6015440580010f36007400a802d08ae02bc700802f80ae36e2016c01103c623b4454801d005a035470083a302ee050c1b8402d80a2007402b839b1b7200bc6cd401580924cac003801503022c1c6e98a94802b2bb46e98a8e800300fc3778013000200545db838b17bd005600a803f0dde004c00089fb02ee08c43ae8055005a0e2c56686fd1aa24de436288ed10165094012402d8026001c0248c4d00c23252000c03f009200cc1c8809b0002374c1c58ca6800300fc377802d00aa05dc024803304a2196c995823111e620ec142809b01ba23ac42d87c70eba107c1c58be3072e0e643738ecb0e4e188439c848d06a213ac0004033805a012401f86ef00aa009c0198dd3006f0bfc628403397760c1c5d4402d80924cac47b88010cb600fc0bb82310dde01549d78c25063a0054016803317762ea476592b30b020f4a019c03f02ee08c40248c25002a374c018c19318a100b618e8049265623dc4008013005a374c5578c51220e322a016c31d177601345d483451765005604d803e8027004c03f803e80270ca400980070bca1ddc3cd87530942078c47688a900fe007402a880b002a451c15684570ade00c200ac0551016001c3668015002617943bb879b0ea6078c47591e3006600b401d86dd006e4b7a01dc5e51d6612dc080803c806f015403f880b003a004c01b8ddd0b22004201bc1e311e61f4c02881650e2900ce02a880b0ade001c00a80130bca1ddc3cd87530942078c47688a900fe007400882c50cca157c22b82f0806300cc0084015800e005438686cf00620152019c6650abd0056003801300fe1c342f287770f361d4c25081e311d6478c47688a9003a00cc2b780110cca157c22b8a5d0dba4b7a009c0070bca1e6c512897b0f96001c3cd85e512f201fc3bb8753094200dc3ae805100aa111c009856f002a15f40494013800e01542078013088e1e6c2f2807f003a0cbc366897b095e214c2998577002225e43bb875303c623dc400808b073e07bc2e5859909fa03442f18097035100de00386cd0bca004429b81e2802b01fc00e871d04cd004e2f2870304ca3e8a003c0130dde015400381e311da00543aa80771016009c2b787d70d6a10841c4803a802b0054009800b00ee1df436b8577104a015475883dd2426444c943923d089e153405140158dde004e009801d044a33ba009c0770026015402f937911d6478c476880b000e22a400e8011013a00dc7538014806f00441a0859100c61e6200ac01d0eaa2bd4667803708b9004e00a8055117615dc9ef854d00fa440c0c88012802b0054015c019003a0e2469e4015800e0194753805f002a4de447a87ed003a1df40368ccf071200aa036c5711cd9019600e8077157600743f940578a46387447a87ed11da22a444b88308093020400e80491692007404c404980ae01242d3856f0dde020c0368b431626148c04380650d821b145a686130529021e03686ef16260e0459f406d80ae020c377806d06f60df458a406d8eba1bbc02a80490b4e15bc36b83dd09b6024c9bc8087052a101436285df00da0042043c6d70afe01541ee8e3502ee08fc3408613123a139400340838dde))) (q (ReplayFast.packedGroup 6 0xd240548683002e154418c834f04d6145487d80f322f9005e000876f097a1eac1e04015800e0244000800700de097c18c8849003e3e1a003c00102b6000412f8941000e027427a801700420d3c00e826d013615bc95e889b0f86401c4248897116a22544538013015600548b291610f121b6c8ff8018802b000412f8941000e027427a801700420d3c00e826d013615bc95e889b0f86401c424817b112e22d444a88a7002a02fc3b780130156006c426888b0db603fc011801988d2004404d801d03420062011c001023e47fc3c4814a80430004003801d04da22bc27a80990a7a45ca00ac001000e183c00a86890f763e8400080071282097c00e815b069e1da4136809b0c1e05fc2e8809d0ade13d400b84a30986226c3e187c50f8e17dc03a82730ad10056000825f1282001c04e815b0a5613d40bf801722d64fb48b240078002250412f801d04da005433e8685017e00841a787a304a2257400380230b0216ac0c5818f109221ac014402384e200c2003c0010cfa02fc12f87a304a2257413585390d0a001c18c850f03ce102c0c74007800219f405f825f0f4609444ae826b0a721a141279137088600940f38849000e0162010c001003a09b4270815b0aa213d428a85890b3645ea00ac00126f60d3c00e826d002a056c2a884f50a2a45f200ac001002a3f2c05f401d8002008c3ed8021003a49c427886830a9647b4118825f017e250487d8251004e21245218029032600042dd88c710021ef495982df011500a612c8c50804f000401187bd0a961e5439f91e8804b0c0c01b402380020084390834f02b6153c27a806722e5008680f8000803f0c0c17f81a4803b046400040198ade001427a834f04da026480b8583112e3892009c0130002011400c848b023e05840fe81950381006600c81fd008d0066000815b003214f400e80010e4200141364019817a02e42d280010032039c0ad80050b9609b400ec00509ea02648b94019817205a419d88fd000a021423440159282194412f401386da0006000880b0041002e065925e800f08ac0c740018016028402b80a50002007c1c4801c80030064027800104620092000c0a500d6013c003800b00ca0054011801300fa022c02f80ad0001004e009802705fa0c2400a86cf014a01943ac80070d6a243c35c87f50bca009412180010cc6131c91487330e720e9c2ea83bf079200a42ab845700220624051402980aa0a2c160837903b2060c9e3804c804f02940328759000e004c01282430002198c729402587223a4c01e40238eb2013c009803b00c2116403e85e5004608c411980010d964c9401040238eb21acc45391ef00220a2c2528189062e159200cc02d07061d6405280650016001c382907d106e21a446e889900be0ca40028077060e4acc0f883671d4e0e24028838d0946085c2648e8700fa1ddc758835d000201c41258097050e1ba400440158066005405280570eb2002c00380130dc20194035804f016a1ac41c888dd007a001400c87170cae198c03e8eb1000100663e482f700c21b6c00c80010cee090c03e80e1051d006633186a2802b015c01987590dc20294032806b016a2374005800707160e24015800500324c9c00a4019802a01c432b8eb100f9002e003800b004a00040fc80270046013c052806500d6007435a86b7116a1f343e88029077e005c0168011094a405c289802f00321efc46d85772206023c0888495007e1692017c1f70b6100a600386b70fa2008c1c5802b10060dd4008402780be1c74043800b004a07e4008805f00d6001c0328057057a062435b87d10f9a1acc4538005004a000415284a5100603b40d783750366387c06b83c9012a1f944048052804b1b54013400b80fe00a400581f90f7e15dc0128063000e3984008802f0ad6015a017c00b000215dc36986b105ce00bc1c48014805f08cc8fc90d7014d00a6012802f00ee018c012856f000e00a43ac8389004500a635a886907124ea405280b30031009603186d3000e00ec012875900520004005856f009a1adc35987eb0f660104929807d0eca010c01985df0c520042021c07b051a013a020c3dd000a010c01e40298026009401d80630da6001c119804f009200cc2e98029051a023402e8065010601040258f15002e01f43d6887a80bb018c02480330052023401d804f051a004c11980250da6001c2bf804b0ad60042025c03311ae029c22b937c809300943ac80130076018c36980070f3601244fe856f009a010403e85e5013e0042024c04f0076004c0318065003e0124020807c8093451c22b8011031201b2014c5d30076004c11980250da6001c027828d0572212c42388110f6616ec2fc86a70b7e01f41df801708ae1b74247802880870d0c02f40278102012a003c007004e0004363807e805b200c02f400780be001c01380010d7e00cc35d92331d260454091823b0192451c0218a53041211fa013c007005a009c010402f871200ba003c007014100b60038049071200b2024c1670092017401d402d82ce00b4017805d97fa1b04019402787ba009c3408926800f001c362807e800f1b0c00086bd0066177c02e870f0486001a059c1f7003902be2c88034815b090c74940a7875a00ca041c0650d3501b63ac80a2808715fc2bb806d01061ea43d687af117201b4043801100da015c02183890099) (q (ReplayFast.packedGroup 3 0x4f40cb856f01122c6c3d587a50462000c773821d1dc60bcc99c80c1019e0b4c297800b02461d3c90a935303ae100c83184dd00220ff402d8015002e006400d8009226e42f4847800d0312003a004c00909c5006e8b48009217100661ff80cc802f290401c83f30115005600e8035015e0c848bd8dbd0a2a380a009c00109020012003c00104be001c00980150ede12f4049812b09e619d42ee87ab047e091c039827f0c0a01e420383ab0c7900560008013002a001c037825f017e005c78883190a1e063c121929101620eac034401784be004c00a826b21f609dc89a40138002056c27a800700de097c00e826d0026) (ReplayFast.packedGroup 1 0x41b68001000e00147e58001000e0ca43b9835f002600740ee835d000a0d0c77481450e3a056c79581410aa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38876 : (runProg 6 (evenMask 217) (s38876,get4 s38876 0) p38876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h40 h63 h64 h76 h84 h90 h93 h94 h96 h102 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38876 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R (R Z7030 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u76 Z785 76),(R Z4453 u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1787,Z5278,Z1787,Z1787⟩,⟨Z2599,Z5840,Z2599,Z2599⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3647,(R (R Z7338 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,(R Z4916 u84 84),Z989,Z989⟩,⟨(R u102 Z1975 102),(R Z5484 u109 109),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2704,Z6176,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R Z7595 u28 28),(R u65 Z428 65)⟩,⟨Z1194,Z5036,Z1194,Z1194⟩,⟨Z2232,(R Z5588 u96 96),Z2232,Z2232⟩,⟨Z2863,Z6484,Z2863,Z2863⟩⟩,⟨⟨Z599,(R Z4315 u93 93),(R Z7766 u28 28),Z599⟩,⟨(R u62 Z1515 62),(R (R Z5157 u84 84) u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,Z5691,Z2401,Z2401⟩,⟨(R (R Z3093 u28 28) u64 64),Z6816,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3470,(R (R Z7153 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z4488,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z5303,Z1820,Z1820⟩,⟨Z2638,Z5906,Z2638,Z2638⟩⟩,⟨⟨(R u102 Z292 102),Z3719,(R (R Z7388 u40 40) u104 104),(R u102 Z292 102)⟩,⟨(R Z1074 u93 93),Z4954,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2083,(R (R Z5515 u93 93) u96 96),Z2083,Z2083⟩,⟨(R Z2740 u61 61),Z6252,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u76 Z479 76),Z4064,(R Z7649 u28 28),(R u76 Z479 76)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5067 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2253,(R Z5615 u96 96),Z2253,Z2253⟩,⟨Z2917,(R Z6568 u28 28),Z2917,Z2917⟩⟩,⟨⟨Z653,Z4363,Z7827,Z653⟩,⟨Z1659,(R Z5185 u84 84),Z1659,Z1659⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5762 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨(R u62 Z3193 62),Z6868,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R Z7217 u28 28),(R u1 Z40 1)⟩,⟨(R u90 Z907 90),Z4594,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1853,(R Z5431 u96 96),Z1853,Z1853⟩,⟨Z2662,Z6008,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z325 71),Z3778,(R Z7451 u28 28),(R u71 Z325 71)⟩,⟨Z1108,(R Z4979 u96 96),Z1108,Z1108⟩,⟨Z2154,(R Z5544 u93 93),Z2154,Z2154⟩,⟨(R u62 Z2781 62),(R (R Z6332 u40 40) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4136 u84 84) u93 93),(R (R Z7707 u40 40) u104 104),(R u76 Z525 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5103 u84 84) u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2280,(R Z5634 u96 96),Z2280,Z2280⟩,⟨(R u121 Z2955 121),(R (R Z6676 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4402 u93 93),Z7851,(R Z699 u94 94)⟩,⟨Z1714,(R Z5223 u93 93),Z1714,Z1714⟩,⟨Z2493,Z5783,Z2493,Z2493⟩,⟨(R (R Z3315 u96 96) u127 127),Z6929,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3609,Z7277,(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z4684,Z954,Z954⟩,⟨Z1897,Z5451,Z1897,Z1897⟩,⟨Z2678,(R (R Z6084 u40 40) u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z361 71),Z3829,(R Z7524 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z5012,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,(R (R Z5564 u93 93) u109 109),Z2189,Z2189⟩,⟨(R u63 Z2827 63),Z6404,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4182 u84 84),(R Z7744 u28 28),(R u76 Z583 76)⟩,⟨Z1391,(R (R Z5123 u84 84) u96 96),Z1391,Z1391⟩,⟨(R Z2318 u61 61),Z5666,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u57 Z3021 57),Z6766,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4432 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1752,(R Z5243 u96 96),Z1752,Z1752⟩,⟨(R u121 Z2541 121),Z5811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3372,Z6981,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,Z7062,(R u1 Z12 1)⟩,⟨(R u76 Z797 76),(R Z4458 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1791,Z5283,Z1791,Z1791⟩,⟨(R Z2610 u122 122),Z5850,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3661,(R Z7354 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z996 u28 28),(R Z4923 u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1992 7),Z5489,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2715 u84 84),Z6192,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z440,Z3879,(R (R Z7613 u40 40) u104 104),Z440⟩,⟨Z1201,Z5042,Z1201,Z1201⟩,⟨Z2237,(R Z5592 u96 96),Z2237,Z2237⟩,⟨(R Z2875 u127 127),(R Z6496 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z609,(R Z4320 u96 96),(R (R Z7808 u40 40) u104 104),Z609⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5165 u84 84) u109 109),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u63 Z2407 63),Z5698,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3114,(R (R Z6834 u40 40) u104 104),Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z7165 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4504,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z5310,Z1827,Z1827⟩,⟨Z2646,Z5950,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z304 7),Z3735,Z7393,(R u7 Z304 7)⟩,⟨Z1079,Z4959,Z1079,Z1079⟩,⟨(R u57 Z2093 57),(R (R Z5519 u93 93) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2745 u61 61),Z6272,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4071 u96 96),Z7672,(R u90 Z483 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5071 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2267 u12 12),(R Z5620 u96 96),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z2927 u104 104),Z6620,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z663,(R Z4376 u93 93),Z7832,Z663⟩,⟨(R u1 Z1672 1),(R Z5209 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2455,(R Z5766 u109 109),Z2455,Z2455⟩,⟨(R u126 Z3198 126),(R (R Z6876 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,Z7236,(R u65 Z64 65)⟩,⟨(R Z913 u84 84),Z4603,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1864,(R Z5436 u96 96),Z1864,Z1864⟩,⟨Z2666,Z6028,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z329 71),Z3784,Z7472,(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),(R Z4984 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2161,(R Z5549 u93 93),Z2161,Z2161⟩,⟨(R u126 Z2800 126),Z6348,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z538,(R (R Z4140 u84 84) u96 96),(R (R Z7718 u40 40) u104 104),Z538⟩,⟨Z1355,(R (R Z5109 u84 84) u93 93),Z1355,Z1355⟩,⟨(R u76 Z2284 76),(R Z5639 u96 96),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z2959 121),Z6692,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4407 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1732,(R Z5229 u93 93),Z1732,Z1732⟩,⟨(R Z2504 u104 104),(R Z5790 u109 109),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3321,(R (R Z6954 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3615,(R (R Z7285 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),Z4702,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u109 109),Z5466,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2682,Z6108,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z366 71),Z3854,(R (R Z7547 u40 40) u104 104),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z5016,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R Z5569 u93 93),Z2204,Z2204⟩,⟨(R u63 Z2833 63),Z6424,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4201 u96 96),(R Z7750 u28 28),(R u76 Z587 76)⟩,⟨(R u90 Z1424 90),(R Z5129 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2351 62),Z5670,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u57 Z3032 57),(R (R Z6774 u40 40) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4437 u96 96) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1756 102),Z5249,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2548 121),(R Z5818 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3378,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R (R Z7090 u40 40) u104 104),(R u1 Z16 1)⟩,⟨Z811,(R Z4462 u96 96),Z811,Z811⟩,⟨Z1805,(R Z5288 u109 109),Z1805,Z1805⟩,⟨Z2619,Z5860,Z2619,Z2619⟩⟩,⟨⟨Z268,Z3668,(R Z7360 u28 28),Z268⟩,⟨Z1046,Z4928,Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5496,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2719,(R (R Z6216 u40 40) u104 104),Z2719,Z2719⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z3883,(R (R Z7624 u40 40) u104 104),(R (R Z466 u12 12) u26 26)⟩,⟨Z1207,(R Z5058 u84 84),Z1207,Z1207⟩,⟨Z2241,(R Z5596 u96 96),Z2241,Z2241⟩,⟨Z2879,Z6520,Z2879,Z2879⟩⟩,⟨⟨Z623,Z4343,Z7812,Z623⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5173 u84 84),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u63 Z2413 63),Z5705,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R Z3118 u122 122),(R (R (R Z6843 u28 28) u40 40) u104 104),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R (R Z7183 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z864,Z4556,Z864,Z864⟩,⟨Z1834,(R Z5422 u93 93),Z1834,Z1834⟩,⟨Z2651,Z5968,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),Z3741,(R (R Z7418 u40 40) u104 104),(R u7 Z316 7)⟩,⟨Z1097,(R (R Z4966 u93 93) u96 96),Z1097,Z1097⟩,⟨(R u121 Z2119 121),(R Z5525 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2766,Z6292,Z2766,Z2766⟩⟩,⟨⟨Z509,Z4108,(R (R Z7681 u40 40) u104 104),Z509⟩,⟨(R u121 Z1277 121),(R Z5093 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2272 76),(R (R Z5625 u96 96) u109 109),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z2937 57),Z6644,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z676,(R (R Z4391 u93 93) u109 109),Z7838,Z676⟩,⟨(R u65 Z1695 65),(R Z5214 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2478 u40 40) u64 64),Z5771,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6891 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3534,(R Z7250 u28 28),(R u65 Z68 65)⟩,⟨Z926,(R Z4628 u109 109),Z926,Z926⟩,⟨Z1868,(R Z5440 u96 96),Z1868,Z1868⟩,⟨Z2670,Z6044,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z333 71),Z3803,(R (R Z7482 u40 40) u104 104),(R u71 Z333 71)⟩,⟨(R Z1128 u94 94),(R Z4988 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2173,(R Z5554 u93 93),Z2173,Z2173⟩,⟨(R u126 Z2809 126),(R Z6364 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4160 u84 84) u109 109),(R (R Z7726 u40 40) u104 104),(R u76 Z575 76)⟩,⟨(R Z1365 u28 28),(R (R Z5113 u84 84) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2288 76),(R Z5644 u96 96),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u121 Z2963 121),Z6705,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4415 u93 93),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1740,(R Z5233 u93 93),Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z5796,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3326,Z6968,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3619,Z7289,(R Z162 u12 12)⟩,⟨Z971,Z4724,Z971,Z971⟩,⟨(R u102 Z1959 102),Z5471,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2686,Z6128,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z392 1),Z3861,Z7577,(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5021 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,(R Z5574 u93 93),Z2213,Z2213⟩,⟨(R u63 Z2842 63),Z6440,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u76 Z591 76),Z4208,(R Z7757 u28 28),(R u76 Z591 76)⟩,⟨(R u31 Z1450 31),(R Z5135 u84 84),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u62 Z2364 62),Z5676,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u121 Z3047 121),(R (R Z6788 u40 40) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z761,(R Z4442 u96 96),Z761,Z761⟩,⟨Z1765,(R Z5269 u109 109),Z1765,Z1765⟩,⟨Z2576,(R Z5825 u109 109),Z2576,Z2576⟩,⟨Z3386,Z7016,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R (R Z7113 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u1 Z828 1),Z4478,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1815,Z5295,Z1815,Z1815⟩,⟨Z2633,Z5869,Z2633,Z2633⟩⟩,⟨⟨(R u102 Z288 102),Z3710,(R (R Z7378 u40 40) u104 104),(R u102 Z288 102)⟩,⟨Z1056,Z4932,Z1056,Z1056⟩,⟨(R u71 Z2021 71),(R (R Z5511 u93 93) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2731,Z6236,Z2731,Z2731⟩⟩,⟨⟨(R u90 Z472 90),(R Z3903 u84 84),Z7629,(R u90 Z472 90)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5063 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2245,(R Z5611 u96 96),Z2245,Z2245⟩,⟨(R (R Z2904 u40 40) u64 64),(R Z6548 u28 28),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4352,(R (R Z7823 u40 40) u104 104),(R (R Z649 u93 93) u109 109)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z5179 u84 84),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2434,Z5757,Z2434,Z2434⟩,⟨(R Z3123 u122 122),(R (R Z6858 u40 40) u104 104),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,Z7199,(R u1 Z36 1)⟩,⟨(R Z888 u26 26),Z4576,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1846,(R Z5426 u93 93),Z1846,Z1846⟩,⟨Z2658,Z5984,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z3762,(R Z7446 u28 28),(R u71 Z320 71)⟩,⟨Z1101,(R Z4972 u93 93),Z1101,Z1101⟩,⟨Z2136,(R Z5529 u93 93),Z2136,Z2136⟩,⟨Z2771,Z6308,Z2771,Z2771⟩⟩,⟨⟨(R Z518 u12 12),(R Z4124 u84 84),(R Z7694 u28 28),(R Z518 u12 12)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5097 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2276,(R (R Z5629 u96 96) u109 109),Z2276,Z2276⟩,⟨(R u57 Z2946 57),Z6660,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z683,(R Z4395 u93 93),(R (R Z7846 u40 40) u104 104),Z683⟩,⟨(R u65 Z1703 65),Z5218,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,Z5776,Z2484,Z2484⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6920,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3550,Z7265,Z88⟩,⟨Z940,Z4663,Z940,Z940⟩,⟨Z1885,(R Z5446 u109 109),Z1885,Z1885⟩,⟨Z2674,Z6060,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z337 7),Z3823,Z7501,(R u7 Z337 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z4994 u109 109),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2185 u122 122),(R (R Z5560 u93 93) u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z2816 126),(R (R Z6384 u40 40) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4168 u84 84),Z7731,(R u76 Z579 76)⟩,⟨Z1387,(R (R (R Z5119 u84 84) u96 96) u109 109),Z1387,Z1387⟩,⟨Z2306,(R Z5650 u96 96),Z2306,Z2306⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6726 u40 40) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4424 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R (R Z5239 u96 96) u109 109),Z1746,Z1746⟩,⟨(R u57 Z2521 57),Z5800,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3352,Z6976,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3641,Z7304,(R Z190 u84 84)⟩,⟨Z977,(R (R Z4908 u84 84) u96 96),Z977,Z977⟩,⟨(R (R u102 Z1971 102) u104 104),Z5478,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2697,(R (R Z6152 u40 40) u104 104),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z421 65),Z3866,(R Z7591 u28 28),(R u65 Z421 65)⟩,⟨Z1183,(R Z5030 u109 109),Z1183,Z1183⟩,⟨Z2224,(R Z5579 u93 93),Z2224,Z2224⟩,⟨Z2854,(R Z6456 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z595 76),Z4244,(R (R (R Z7762 u28 28) u40 40) u104 104),(R u76 Z595 76)⟩,⟨(R Z1472 u61 61),(R Z5151 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2390 126),(R Z5683 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u121 Z3060 121),(R Z6808 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4448 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1771,Z5273,Z1771,Z1771⟩,⟨Z2585,(R Z5832 u109 109),Z2585,Z2585⟩,⟨Z3413,Z7026,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,Z7035,(R u1 Z5 1)⟩,⟨Z788,(R Z4454 u96 96),Z788,Z788⟩,⟨Z1788,Z5279,Z1788,Z1788⟩,⟨Z2602,Z5843,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3649,Z7340,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z992 u28 28),(R Z4917 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5485 u109 109),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2706,Z6180,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z430 65),Z3876,(R Z7596 u28 28),(R u65 Z430 65)⟩,⟨Z1195,Z5037,Z1195,Z1195⟩,⟨Z2233,(R Z5589 u96 96),Z2233,Z2233⟩,⟨Z2864,Z6488,Z2864,Z2864⟩⟩,⟨⟨Z602,(R Z4316 u93 93),(R Z7767 u28 28),Z602⟩,⟨(R u62 Z1516 62),(R Z5159 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,Z5693,Z2402,Z2402⟩,⟨(R (R Z3094 u28 28) u64 64),Z6818,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3471,(R (R Z7158 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z4496,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z5304,Z1821,Z1821⟩,⟨Z2642,Z5910,Z2642,Z2642⟩⟩,⟨⟨(R u102 Z293 102),Z3722,(R (R Z7389 u40 40) u104 104),(R u102 Z293 102)⟩,⟨(R Z1075 u93 93),Z4956,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2086 57),(R (R Z5516 u93 93) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2741 u61 61),(R Z6256 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4067 u93 93),(R Z7650 u28 28),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1235,(R Z5068 u84 84),Z1235,Z1235⟩,⟨Z2254,(R (R Z5617 u96 96) u109 109),Z2254,Z2254⟩,⟨Z2922,Z6608,Z2922,Z2922⟩⟩,⟨⟨Z654,Z4364,Z7828,Z654⟩,⟨(R u1 Z1663 1),(R Z5187 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u127 127),(R Z5763 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6869 u40 40) u104 104),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R (R Z7222 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u90 Z908 90),Z4596,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1854,(R Z5433 u96 96),Z1854,Z1854⟩,⟨Z2663,(R (R Z6012 u40 40) u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z326 71),Z3780,(R Z7452 u28 28),(R u71 Z326 71)⟩,⟨Z1114,(R Z4981 u96 96),Z1114,Z1114⟩,⟨Z2157,(R Z5545 u93 93),Z2157,Z2157⟩,⟨(R u62 Z2783 62),Z6336,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4137 u84 84) u96 96),Z7708,(R u76 Z526 76)⟩,⟨Z1341,(R (R Z5105 u84 84) u93 93),Z1341,Z1341⟩,⟨(R u76 Z2281 76),(R Z5635 u96 96),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z2956 121),(R (R Z6680 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4403 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1720,(R Z5225 u93 93),Z1720,Z1720⟩,⟨(R Z2501 u104 104),Z5784,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3317,Z6931,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R (R Z7278 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z4688,Z958,Z958⟩,⟨(R u102 Z1898 102),Z5452,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2679,Z6092,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z362 71),Z3830,(R (R (R Z7526 u28 28) u40 40) u104 104),(R u71 Z362 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5013 u109 109),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2194,(R Z5566 u93 93),Z2194,Z2194⟩,⟨Z2828,Z6408,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z584 76),(R Z4184 u84 84),(R Z7745 u28 28),(R u76 Z584 76)⟩,⟨(R Z1392 u95 95),(R (R Z5124 u84 84) u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2319 u61 61),Z5667,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u57 Z3022 57),(R Z6769 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4434 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1753,(R Z5244 u96 96),Z1753,Z1753⟩,⟨(R u121 Z2542 121),Z5812,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3373,(R (R Z6987 u40 40) u104 104),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3430,(R (R Z7063 u40 40) u104 104),(R u1 Z13 1)⟩,⟨Z799,(R Z4459 u96 96),Z799,Z799⟩,⟨Z1793,(R Z5285 u109 109),Z1793,Z1793⟩,⟨(R Z2611 u122 122),Z5854,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3663,(R Z7356 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z4924 u96 96),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z5491,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2716 u84 84),(R Z6196 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3880,Z7614,(R (R Z461 u12 12) u26 26)⟩,⟨Z1203,Z5043,Z1203,Z1203⟩,⟨Z2238,(R Z5593 u96 96),Z2238,Z2238⟩,⟨(R Z2876 u127 127),Z6508,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z618,Z4322,(R (R Z7809 u40 40) u104 104),Z618⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5167 u84 84) u109 109),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2408,Z5699,Z2408,Z2408⟩,⟨Z3115,(R Z6840 u28 28),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R (R Z7166 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4506,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R (R Z5418 u93 93) u96 96),Z1828,Z1828⟩,⟨Z2647,Z5956,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z306 7),Z3737,Z7396,(R u7 Z306 7)⟩,⟨Z1080,Z4960,Z1080,Z1080⟩,⟨(R u57 Z2095 57),(R Z5522 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2755,(R (R Z6276 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u90 Z485 90),Z4082,Z7676,(R u90 Z485 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5088 u84 84) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2269,(R Z5621 u96 96),Z2269,Z2269⟩,⟨(R Z2928 u104 104),Z6628,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z664,(R Z4383 u93 93),(R (R Z7833 u40 40) u104 104),Z664⟩,⟨(R u65 Z1689 65),Z5210,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z5768,Z2461,Z2461⟩,⟨(R u126 Z3201 126),(R (R Z6877 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3530,(R Z7238 u28 28),(R u65 Z65 65)⟩,⟨Z917,Z4608,Z917,Z917⟩,⟨(R Z1865 u104 104),(R Z5437 u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2667,Z6032,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z330 71),Z3787,(R (R Z7474 u40 40) u104 104),(R u71 Z330 71)⟩,⟨(R Z1124 u94 94),(R Z4985 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2162,(R (R Z5551 u93 93) u109 109),Z2162,Z2162⟩,⟨(R u126 Z2803 126),Z6352,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z545,(R Z4144 u84 84),(R (R Z7723 u40 40) u104 104),Z545⟩,⟨(R u31 Z1358 31),(R (R Z5110 u84 84) u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2285,(R Z5640 u96 96),Z2285,Z2285⟩,⟨(R u121 Z2960 121),Z6700,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z705,(R Z4408 u93 93),Z705,Z705⟩,⟨(R Z1734 u38 38),(R Z5230 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2505 u104 104),(R Z5791 u109 109),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3322,Z6957,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7286 u40 40) u104 104),Z141⟩,⟨(R Z967 u84 84),Z4704,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1955 102),Z5467,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2683,Z6112,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z368 71),Z3858,(R (R Z7557 u40 40) u104 104),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5017,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z5570 u93 93),Z2207,Z2207⟩,⟨(R u63 Z2836 63),Z6428,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4203 u96 96),(R Z7752 u28 28),(R u76 Z588 76)⟩,⟨(R u76 Z1430 76),(R Z5131 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2354 62),(R Z5672 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u57 Z3033 57),Z6780,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4438 u96 96) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1757 102),Z5253,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2550 121),(R Z5819 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3382,(R Z6999 u28 28),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,(R (R Z7102 u40 40) u104 104),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4463 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z5289 u109 109),Z1808,Z1808⟩,⟨Z2620,Z5863,Z2620,Z2620⟩⟩,⟨⟨(R Z269 u38 38),Z3670,(R Z7361 u28 28),(R Z269 u38 38)⟩,⟨Z1047,(R Z4929 u109 109),Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z5499,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2722,Z6220,Z2722,Z2722⟩⟩,⟨⟨(R u76 Z467 76),Z3884,(R (R Z7625 u40 40) u104 104),(R u76 Z467 76)⟩,⟨Z1212,(R (R Z5059 u84 84) u93 93),Z1212,Z1212⟩,⟨Z2242,(R Z5608 u96 96),Z2242,Z2242⟩,⟨Z2885,Z6524,Z2885,Z2885⟩⟩,⟨⟨Z625,Z4344,(R (R Z7818 u40 40) u104 104),Z625⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5174 u84 84),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u63 Z2418 63),(R Z5753 u109 109),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨(R Z3119 u122 122),(R Z6844 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,Z7186,(R u65 Z33 65)⟩,⟨Z877,Z4562,Z877,Z877⟩,⟨Z1838,(R (R Z5423 u93 93) u109 109),Z1838,Z1838⟩,⟨Z2655,Z5972,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z3756,Z7421,(R u7 Z317 7)⟩,⟨Z1098,(R Z4969 u93 93),Z1098,Z1098⟩,⟨(R u121 Z2123 121),(R Z5526 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2767,Z6296,Z2767,Z2767⟩⟩,⟨⟨(R Z514 u12 12),Z4111,Z7682,(R Z514 u12 12)⟩,⟨(R u90 Z1317 90),(R (R Z5094 u84 84) u109 109),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2273,(R (R Z5626 u96 96) u109 109),Z2273,Z2273⟩,⟨(R u57 Z2939 57),Z6648,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z677,(R (R Z4392 u93 93) u109 109),(R (R Z7843 u40 40) u104 104),Z677⟩,⟨(R u65 Z1698 65),Z5215,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5772,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R (R Z6896 u40 40) u104 104),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R (R (R Z7252 u28 28) u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z928,(R Z4630 u109 109),Z928,Z928⟩,⟨(R Z1869 u104 104),(R Z5441 u96 96),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2671,Z6048,Z2671,Z2671⟩⟩,⟨⟨Z334,Z3805,Z7483,Z334⟩,⟨Z1129,(R Z4989 u96 96),Z1129,Z1129⟩,⟨Z2177,(R Z5556 u93 93),Z2177,Z2177⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6372,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4162 u84 84),Z7727,(R u76 Z576 76)⟩,⟨Z1369,(R (R Z5115 u84 84) u96 96),Z1369,Z1369⟩,⟨Z2289,(R Z5645 u96 96),Z2289,Z2289⟩,⟨(R (R u121 Z2964 121) u122 122),Z6708,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4416 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,(R Z5235 u96 96),Z1741,Z1741⟩,⟨(R u57 Z2512 57),Z5797,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3335,Z6971,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3620,Z7292,(R Z163 u12 12)⟩,⟨Z973,(R Z4904 u84 84),Z973,Z973⟩,⟨(R u102 Z1960 102),(R Z5473 u109 109),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2693,Z6140,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R Z7578 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5022,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2217,(R Z5575 u93 93),Z2217,Z2217⟩,⟨(R u63 Z2843 63),Z6444,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4223 u109 109),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u76 Z592 76)⟩,⟨(R u31 Z1458 31),(R Z5136 u84 84),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u62 Z2367 62),Z5677,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u121 Z3048 121),Z6791,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z762,(R Z4443 u96 96),Z762,Z762⟩,⟨Z1767,Z5270,Z1767,Z1767⟩,⟨Z2581,(R Z5826 u109 109),Z2581,Z2581⟩,⟨Z3388,(R (R Z7017 u40 40) u104 104),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R (R Z7123 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z833,(R Z4482 u109 109),Z833,Z833⟩,⟨Z1816,Z5296,Z1816,Z1816⟩,⟨Z2634,Z5874,Z2634,Z2634⟩⟩,⟨⟨(R u102 Z289 102),Z3712,(R (R Z7383 u40 40) u104 104),(R u102 Z289 102)⟩,⟨(R Z1070 u93 93),Z4934,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2022 71),(R (R Z5512 u93 93) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2732,Z6240,Z2732,Z2732⟩⟩,⟨⟨Z473,(R Z3918 u93 93),(R Z7633 u28 28),Z473⟩,⟨(R Z1231 u84 84),(R Z5064 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2247,(R Z5612 u96 96),Z2247,Z2247⟩,⟨Z2909,(R (R (R Z6552 u28 28) u40 40) u104 104),Z2909,Z2909⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4359,(R (R Z7824 u40 40) u104 104),(R (R Z650 u93 93) u109 109)⟩,⟨(R u31 Z1574 31),(R Z5180 u84 84),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5758,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6864 u40 40) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,Z7200,(R u1 Z37 1)⟩,⟨(R u90 Z895 90),Z4582,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1847,(R Z5427 u93 93),Z1847,Z1847⟩,⟨Z2659,Z5988,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),Z3763,(R (R (R Z7448 u28 28) u40 40) u104 104),(R u71 Z321 71)⟩,⟨Z1102,(R Z4973 u93 93),Z1102,Z1102⟩,⟨Z2141,(R Z5530 u93 93),Z2141,Z2141⟩,⟨Z2772,Z6320,Z2772,Z2772⟩⟩,⟨⟨Z519,(R Z4131 u84 84),(R Z7695 u28 28),Z519⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5099 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2277 76),(R (R Z5630 u96 96) u109 109),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u57 Z2947 57),Z6664,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z687,(R Z4396 u93 93),(R (R Z7847 u40 40) u104 104),Z687⟩,⟨(R u65 Z1704 65),Z5219,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2486,Z5777,Z2486,Z2486⟩,⟨(R u126 Z3301 126),(R Z6922 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3572,(R (R Z7267 u40 40) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z941,Z4666,Z941,Z941⟩,⟨Z1888,Z5447,Z1888,Z1888⟩,⟨Z2675,Z6072,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z339 7),Z3826,Z7510,(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z4995,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2186 u122 122),(R (R Z5561 u93 93) u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6392,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4170 u84 84),(R Z7741 u28 28),(R u76 Z580 76)⟩,⟨(R Z1388 u95 95),(R (R Z5120 u84 84) u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2310,Z5663,Z2310,Z2310⟩,⟨Z3018,(R (R Z6743 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4429 u96 96),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u102 Z1749 102),(R Z5240 u96 96),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u57 Z2522 57),Z5803,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3353,Z6978,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z194,Z3642,(R Z7322 u28 28),Z194⟩,⟨Z980,(R Z4911 u84 84),Z980,Z980⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5481 u109 109),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2698,Z6160,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z422 65),Z3868,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u65 Z422 65)⟩,⟨Z1187,(R Z5032 u109 109),Z1187,Z1187⟩,⟨Z2226,(R Z5581 u93 93),Z2226,Z2226⟩,⟨Z2855,Z6468,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z596 76),Z4248,(R Z7763 u28 28),(R u76 Z596 76)⟩,⟨(R u62 Z1504 62),(R Z5152 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5685 u109 109),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R Z3069 u127 127),Z6811,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4450 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1773,Z5274,Z1773,Z1773⟩,⟨Z2586,(R Z5833 u109 109),Z2586,Z2586⟩,⟨Z3415,(R (R Z7027 u40 40) u104 104),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,(R (R Z7048 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u76 Z791 76),(R Z4455 u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1789,Z5280,Z1789,Z1789⟩,⟨(R Z2607 u122 122),Z5844,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3651,(R Z7343 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z994 u28 28),(R Z4918 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1977,(R Z5486 u109 109),Z1977,Z1977⟩,⟨Z2709,Z6184,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z431 65),Z3877,Z7605,(R u65 Z431 65)⟩,⟨Z1197,Z5038,Z1197,Z1197⟩,⟨Z2235,(R (R Z5590 u96 96) u109 109),Z2235,Z2235⟩,⟨(R Z2872 u127 127),Z6492,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z605,(R Z4318 u96 96),(R Z7768 u28 28),Z605⟩,⟨(R u62 Z1520 62),(R Z5160 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2404 63),Z5695,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6822,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,(R (R Z7163 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4498,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5305,Z1822,Z1822⟩,⟨Z2643,Z5930,Z2643,Z2643⟩⟩,⟨⟨Z294,Z3727,(R (R Z7390 u40 40) u104 104),Z294⟩,⟨Z1076,Z4957,Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R (R Z5517 u93 93) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2743 u61 61),Z6264,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4069 u96 96),(R Z7651 u28 28),(R u76 Z481 76)⟩,⟨(R u57 Z1248 57),(R Z5069 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R Z5618 u96 96),Z2256,Z2256⟩,⟨(R Z2925 u104 104),(R (R Z6612 u40 40) u104 104),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z655,(R (R Z4371 u93 93) u96 96),Z7829,Z655⟩,⟨(R u1 Z1666 1),(R Z5190 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5764 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨(R u126 Z3195 126),(R (R Z6874 u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,Z7225,(R u65 Z62 65)⟩,⟨Z909,Z4600,Z909,Z909⟩,⟨Z1859,(R Z5434 u96 96),Z1859,Z1859⟩,⟨Z2664,Z6016,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z327 71),Z3782,(R (R Z7463 u40 40) u104 104),(R u71 Z327 71)⟩,⟨Z1115,(R Z4982 u96 96),Z1115,Z1115⟩,⟨Z2159,(R Z5547 u93 93),Z2159,Z2159⟩,⟨(R u62 Z2787 62),Z6340,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4138 u84 84) u96 96),(R (R Z7713 u40 40) u104 104),(R u76 Z529 76)⟩,⟨(R u31 Z1352 31),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2282,(R Z5636 u96 96),Z2282,Z2282⟩,⟨(R u121 Z2957 121),(R (R Z6684 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4404 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1726,(R (R Z5227 u93 93) u109 109),Z1726,Z1726⟩,⟨(R Z2502 u104 104),Z5786,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3318,(R Z6936 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3611,(R (R Z7283 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z4696,Z961,Z961⟩,⟨(R u102 Z1900 102),Z5464,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2680,Z6100,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z363 71),Z3833,(R Z7530 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),Z5014,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R Z5567 u93 93),Z2196,Z2196⟩,⟨Z2829,(R Z6412 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z585 76),(R Z4199 u93 93),(R Z7746 u28 28),(R u76 Z585 76)⟩,⟨(R Z1393 u95 95),(R (R Z5125 u84 84) u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2320 u61 61),Z5668,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6772,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4435 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,(R Z5245 u96 96),Z1754,Z1754⟩,⟨(R u121 Z2544 121),Z5814,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3375,Z6990,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3441,(R Z7072 u28 28),(R u1 Z14 1)⟩,⟨(R u76 Z802 76),(R Z4460 u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1794,(R Z5286 u109 109),Z1794,Z1794⟩,⟨(R Z2612 u122 122),Z5855,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z247,Z3665,(R (R (R Z7357 u28 28) u40 40) u104 104),Z247⟩,⟨Z1032,Z4925,Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z5492,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2717 u84 84),Z6208,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R Z462 u12 12),Z3881,Z7616,(R Z462 u12 12)⟩,⟨Z1205,Z5044,Z1205,Z1205⟩,⟨Z2239,(R Z5594 u96 96),Z2239,Z2239⟩,⟨(R Z2877 u127 127),Z6512,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z620,Z4334,(R (R Z7810 u40 40) u104 104),Z620⟩,⟨(R u63 (R u31 Z1562 31) 63),(R (R Z5170 u84 84) u109 109),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u63 Z2409 63),Z5700,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3116,(R Z6841 u28 28),Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z7168,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4508,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,(R Z5419 u93 93),Z1832,Z1832⟩,⟨Z2648,Z5960,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z314 7),Z3738,(R (R Z7406 u40 40) u104 104),(R u7 Z314 7)⟩,⟨Z1082,Z4961,Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R Z5523 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2761,Z6284,Z2761,Z2761⟩⟩,⟨⟨(R u90 Z486 90),Z4086,(R (R Z7678 u40 40) u104 104),(R u90 Z486 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5089 u84 84) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2270,(R Z5622 u96 96),Z2270,Z2270⟩,⟨(R Z2929 u104 104),Z6632,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z667,(R Z4387 u93 93),(R (R Z7835 u40 40) u104 104),Z667⟩,⟨(R u65 Z1692 65),Z5212,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5769,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨(R u126 Z3202 126),Z6878,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R (R Z7243 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z919,Z4610,Z919,Z919⟩,⟨(R Z1866 u104 104),(R Z5438 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2668,Z6036,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z331 71),Z3789,(R (R Z7479 u40 40) u104 104),(R u71 Z331 71)⟩,⟨(R Z1126 u94 94),(R Z4986 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,(R Z5552 u93 93),Z2164,Z2164⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6356,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4150 u84 84),(R (R Z7724 u40 40) u104 104),(R u76 Z573 76)⟩,⟨(R u31 Z1359 31),(R (R Z5111 u84 84) u93 93),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R u76 Z2286 76),(R Z5641 u96 96),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u121 Z2961 121),Z6701,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4411 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u38 38),(R Z5231 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2506 u104 104),(R Z5792 u109 109),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3323,Z6965,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z157,Z3617,Z7287,Z157⟩,⟨(R Z968 u84 84),Z4712,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1956 102),Z5468,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2684,Z6120,Z2684,Z2684⟩⟩,⟨⟨Z387,Z3859,(R (R Z7559 u40 40) u104 104),Z387⟩,⟨(R u71 Z1165 71),Z5018,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R Z5572 u93 93),Z2210,Z2210⟩,⟨Z2837,(R (R Z6432 u40 40) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z589 76),(R Z4204 u96 96),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u76 Z589 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5132 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2358 62),Z5673,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u57 Z3034 57),Z6782,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4439 u96 96) u109 109),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1758,Z5256,Z1758,Z1758⟩,⟨(R u121 Z2551 121),(R Z5820 u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3384,(R Z7000 u28 28),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3447,Z7105,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4464 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,(R Z5290 u109 109),Z1813,Z1813⟩,⟨Z2623,Z5864,Z2623,Z2623⟩⟩,⟨⟨(R Z270 u38 38),Z3707,Z7371,(R Z270 u38 38)⟩,⟨Z1049,Z4930,Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z5500,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2723,Z6224,Z2723,Z2723⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3885,Z7627,(R u90 (R u76 Z469 76) 90)⟩,⟨Z1224,(R (R Z5060 u84 84) u96 96),Z1224,Z1224⟩,⟨Z2243,(R (R Z5609 u96 96) u109 109),Z2243,Z2243⟩,⟨(R (R Z2899 u40 40) u64 64),Z6528,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z626,Z4347,Z7820,Z626⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5175 u84 84),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u63 Z2420 63),Z5754,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨(R Z3120 u122 122),(R Z6845 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R Z7192 u28 28),(R u65 Z34 65)⟩,⟨(R Z885 u26 26),Z4564,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1842,(R Z5424 u93 93),Z1842,Z1842⟩,⟨Z2656,Z5976,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),Z3759,(R (R Z7439 u40 40) u104 104),(R u71 Z318 71)⟩,⟨Z1099,(R Z4970 u93 93),Z1099,Z1099⟩,⟨(R u121 Z2125 121),(R Z5527 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2769,Z6300,Z2769,Z2769⟩⟩,⟨⟨(R Z515 u12 12),Z4114,(R (R (R Z7692 u28 28) u40 40) u104 104),(R Z515 u12 12)⟩,⟨(R u90 Z1322 90),(R Z5095 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2274,(R (R Z5627 u96 96) u109 109),Z2274,Z2274⟩,⟨(R u57 Z2940 57),Z6652,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z678,(R Z4393 u93 93),(R (R Z7844 u40 40) u104 104),Z678⟩,⟨(R u65 Z1700 65),Z5216,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5774,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R (R Z6912 u40 40) u104 104),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R Z7255 u28 28),(R u65 Z70 65)⟩,⟨Z935,(R Z4636 u109 109),Z935,Z935⟩,⟨(R Z1870 u104 104),Z5444,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2672,Z6052,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z335 7),Z3806,Z7485,(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z4992,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,(R Z5557 u93 93),Z2180,Z2180⟩,⟨(R u126 Z2813 126),Z6376,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4166 u84 84),Z7728,(R u76 Z577 76)⟩,⟨Z1375,(R (R Z5117 u84 84) u96 96),Z1375,Z1375⟩,⟨Z2297,(R Z5647 u96 96),Z2297,Z2297⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6712,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4422 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1743 102),(R Z5237 u96 96),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2516 57),Z5798,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3337,(R Z6972 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z164,Z3632,(R Z7297 u28 28),Z164⟩,⟨Z974,(R Z4906 u84 84),Z974,Z974⟩,⟨(R u102 Z1968 102),Z5474,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2694,Z6144,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z415 65),Z3863,(R (R Z7583 u40 40) u104 104),(R u65 Z415 65)⟩,⟨(R Z1177 u95 95),Z5023,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2220,(R Z5577 u93 93),Z2220,Z2220⟩,⟨Z2848,Z6448,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z593 76),Z4236,(R (R (R Z7760 u28 28) u40 40) u104 104),(R u76 Z593 76)⟩,⟨(R u31 Z1459 31),(R Z5148 u84 84),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u126 Z2386 126),Z5678,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u121 Z3058 121),(R (R Z6801 u40 40) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z773,(R Z4446 u96 96),Z773,Z773⟩,⟨Z1768,Z5271,Z1768,Z1768⟩,⟨Z2582,(R Z5828 u109 109),Z2582,Z2582⟩,⟨Z3390,Z7019,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R (R (R Z7132 u28 28) u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4484 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z5299,Z1817,Z1817⟩,⟨Z2635,Z5890,Z2635,Z2635⟩⟩,⟨⟨Z290,Z3713,Z7384,Z290⟩,⟨Z1072,(R Z4952 u93 93),Z1072,Z1072⟩,⟨(R u71 Z2023 71),(R (R (R Z5513 u93 93) u96 96) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2735,Z6244,Z2735,Z2735⟩⟩,⟨⟨(R u90 Z476 90),(R Z3923 u96 96),Z7641,(R u90 Z476 90)⟩,⟨(R Z1232 u96 96),(R (R Z5065 u84 84) u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2248,(R Z5613 u96 96),Z2248,Z2248⟩,⟨Z2911,(R Z6560 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4360,(R (R Z7825 u40 40) u104 104),(R (R Z651 u93 93) u109 109)⟩,⟨(R u31 Z1614 31),(R Z5181 u84 84),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2449 u109 109),Z5759,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨(R u62 Z3191 62),Z6865,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,Z7208,(R u1 Z38 1)⟩,⟨Z897,Z4584,Z897,Z897⟩,⟨Z1848,(R Z5428 u93 93),Z1848,Z1848⟩,⟨Z2660,(R Z5992 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z322 71),Z3775,(R Z7449 u28 28),(R u71 Z322 71)⟩,⟨Z1103,(R Z4976 u93 93),Z1103,Z1103⟩,⟨Z2147,(R Z5542 u93 93),Z2147,Z2147⟩,⟨(R u62 Z2774 62),Z6324,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4132 u84 84),(R Z7696 u28 28),(R u76 Z522 76)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5100 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u76 Z2278 76),(R Z5632 u96 96),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6668,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z689,(R Z4399 u93 93),(R (R Z7848 u40 40) u104 104),Z689⟩,⟨Z1706,Z5220,Z1706,Z1706⟩,⟨Z2487,Z5779,Z2487,Z2487⟩,⟨(R u126 Z3302 126),Z6926,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R (R Z7273 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z4668,Z942,Z942⟩,⟨(R Z1893 u38 38),Z5449,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2676,Z6076,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z340 7),Z3827,(R (R Z7517 u40 40) u104 104),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z4998,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u122 122),(R (R Z5562 u93 93) u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2825,Z6396,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z581 76),(R Z4172 u84 84),(R Z7742 u28 28),(R u76 Z581 76)⟩,⟨(R Z1389 u95 95),(R (R Z5121 u84 84) u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2313,(R Z5664 u109 109),Z2313,Z2313⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6757,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4430 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1750 102),(R Z5241 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2535 121),Z5804,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3355,Z6979,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3644,Z7332,(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,(R (R Z4913 u84 84) u109 109),Z982,Z982⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5482 u109 109),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2700,Z6168,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z424 65),Z3873,(R Z7593 u28 28),(R u65 Z424 65)⟩,⟨Z1189,(R Z5033 u109 109),Z1189,Z1189⟩,⟨Z2228,(R Z5582 u93 93),Z2228,Z2228⟩,⟨Z2857,Z6472,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z597 76),(R Z4313 u93 93),(R Z7764 u28 28),(R u76 Z597 76)⟩,⟨(R u62 Z1509 62),(R Z5153 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z5687,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3071,(R (R Z6813 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z782,(R Z4451 u96 96),Z782,Z782⟩,⟨Z1779,Z5275,Z1779,Z1779⟩,⟨Z2590,(R Z5835 u109 109),Z2590,Z2590⟩,⟨Z3417,(R (R Z7028 u40 40) u104 104),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,(R Z7058 u28 28),(R u1 Z7 1)⟩,⟨(R u76 Z795 76),(R Z4456 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1790,Z5281,Z1790,Z1790⟩,⟨(R Z2608 u122 122),Z5847,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3656,(R (R Z7348 u40 40) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z995 u28 28),Z4922,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1990 7),Z5488,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2714 u84 84),Z6188,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z436,Z3878,(R (R Z7607 u40 40) u104 104),Z436⟩,⟨Z1200,Z5039,Z1200,Z1200⟩,⟨Z2236,(R Z5591 u96 96),Z2236,Z2236⟩,⟨(R Z2873 u127 127),(R Z6493 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z606,(R Z4319 u96 96),(R (R Z7798 u40 40) u104 104),Z606⟩,⟨(R u31 Z1554 31),(R Z5162 u84 84),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2406,Z5696,Z2406,Z2406⟩,⟨Z3107,(R Z6829 u28 28),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3479,(R (R Z7164 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z4500,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,Z5307,Z1826,Z1826⟩,⟨Z2645,(R (R Z5934 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z302 7),Z3733,(R (R Z7391 u40 40) u104 104),(R u7 Z302 7)⟩,⟨Z1077,(R Z4958 u109 109),Z1077,Z1077⟩,⟨(R u57 Z2091 57),(R (R Z5518 u93 93) u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2744 u61 61),Z6268,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4070 u96 96),(R (R Z7668 u40 40) u104 104),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u57 Z1251 57),(R Z5070 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2259,(R Z5619 u96 96),Z2259,Z2259⟩,⟨Z2926,Z6616,Z2926,Z2926⟩⟩,⟨⟨Z657,(R (R Z4372 u93 93) u96 96),Z7831,Z657⟩,⟨(R u1 Z1669 1),(R Z5208 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2454,(R Z5765 u109 109),Z2454,Z2454⟩,⟨(R u126 Z3197 126),(R (R Z6875 u40 40) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,(R (R Z7233 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u90 Z910 90),Z4602,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1860,(R (R Z5435 u96 96) u109 109),Z1860,Z1860⟩,⟨Z2665,Z6020,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z3783,(R (R Z7469 u40 40) u104 104),(R u71 Z328 71)⟩,⟨Z1121,(R (R Z4983 u96 96) u109 109),Z1121,Z1121⟩,⟨Z2160,(R Z5548 u93 93),Z2160,Z2160⟩,⟨(R u62 Z2790 62),Z6344,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z535,(R (R Z4139 u84 84) u96 96),Z7714,Z535⟩,⟨(R u31 Z1353 31),(R (R Z5108 u84 84) u93 93),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u76 Z2283 76),(R Z5638 u96 96),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z2958 121),(R (R Z6688 u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4405 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1727,(R Z5228 u93 93),Z1727,Z1727⟩,⟨Z2503,(R Z5789 u109 109),Z2503,Z2503⟩,⟨Z3319,(R (R Z6941 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3613,(R (R Z7284 u40 40) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),Z4700,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1903 102),(R Z5465 u109 109),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2681,Z6104,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z365 71),Z3835,(R (R Z7541 u40 40) u104 104),(R u71 Z365 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5015,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2198,(R Z5568 u93 93),Z2198,Z2198⟩,⟨(R u63 Z2830 63),Z6420,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4200 u93 93),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u76 Z586 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5128 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2348,Z5669,Z2348,Z2348⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6773,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4436 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1755 102),Z5248,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2547 121),(R Z5817 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3376,(R Z6995 u28 28),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R (R Z7077 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R Z808 u96 96),(R Z4461 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1799,(R Z5287 u109 109),Z1799,Z1799⟩,⟨Z2613,Z5857,Z2613,Z2613⟩⟩,⟨⟨Z259,Z3666,(R Z7358 u28 28),Z259⟩,⟨Z1044,Z4927,Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5495,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2718 u84 84),Z6212,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3882,(R (R Z7623 u40 40) u104 104),(R (R Z464 u12 12) u26 26)⟩,⟨Z1206,Z5048,Z1206,Z1206⟩,⟨Z2240,(R Z5595 u96 96),Z2240,Z2240⟩,⟨Z2878,(R (R Z6516 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z621,(R Z4339 u109 109),(R (R Z7811 u40 40) u104 104),Z621⟩,⟨(R u31 Z1564 31),(R Z5172 u84 84),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u63 Z2411 63),Z5703,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3117,(R Z6842 u28 28),Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7173,(R u65 Z31 65)⟩,⟨Z859,Z4554,Z859,Z859⟩,⟨Z1833,(R Z5421 u93 93),Z1833,Z1833⟩,⟨Z2649,Z5964,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z315 7),Z3739,Z7412,(R u7 Z315 7)⟩,⟨Z1088,Z4963,Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R (R Z5524 u93 93) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2764,Z6288,Z2764,Z2764⟩⟩,⟨⟨Z493,Z4100,(R (R Z7680 u40 40) u104 104),Z493⟩,⟨(R u121 Z1276 121),(R Z5092 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,(R Z5623 u96 96),Z2271,Z2271⟩,⟨(R Z2930 u104 104),(R (R Z6636 u40 40) u104 104),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z675,(R (R Z4390 u93 93) u109 109),(R (R Z7836 u40 40) u104 104),Z675⟩,⟨(R u65 Z1694 65),Z5213,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2477 u64 64),Z5770,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R u126 Z3207 126),Z6880,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,Z7246,(R u65 Z67 65)⟩,⟨Z922,Z4614,Z922,Z922⟩,⟨(R Z1867 u104 104),(R Z5439 u96 96),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2669,Z6040,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z332 71),Z3801,(R (R Z7481 u40 40) u104 104),(R u71 Z332 71)⟩,⟨(R Z1127 u94 94),(R Z4987 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,(R Z5553 u93 93),Z2171,Z2171⟩,⟨(R u126 Z2807 126),Z6360,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4154 u84 84),(R (R Z7725 u40 40) u104 104),(R u76 Z574 76)⟩,⟨(R u31 Z1360 31),(R (R Z5112 u84 84) u93 93),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u76 Z2287 76),(R Z5643 u96 96),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u121 Z2962 121),Z6704,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4412 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1739 102),(R Z5232 u93 93),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2507,(R Z5793 u109 109),Z2507,Z2507⟩,⟨Z3324,(R (R Z6966 u40 40) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z160,Z3618,Z7288,Z160⟩,⟨Z969,Z4716,Z969,Z969⟩,⟨(R u102 Z1957 102),Z5470,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2685,Z6124,Z2685,Z2685⟩⟩,⟨⟨(R u1 Z389 1),Z3860,Z7571,(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5019,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R Z5573 u93 93),Z2212,Z2212⟩,⟨(R u63 Z2839 63),Z6436,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u76 Z590 76),Z4206,(R Z7756 u28 28),(R u76 Z590 76)⟩,⟨(R u31 Z1449 31),(R Z5133 u84 84),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u62 Z2360 62),Z5674,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u121 Z3046 121),Z6786,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z758,(R (R Z4440 u96 96) u109 109),Z758,Z758⟩,⟨Z1762,Z5268,Z1762,Z1762⟩,⟨Z2560,(R Z5824 u109 109),Z2560,Z2560⟩,⟨Z3385,(R (R Z7011 u40 40) u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z7107,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4474,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z5292,Z1814,Z1814⟩,⟨Z2632,Z5866,Z2632,Z2632⟩⟩,⟨⟨(R u102 Z286 102),Z3708,(R (R Z7372 u40 40) u104 104),(R u102 Z286 102)⟩,⟨Z1053,Z4931,Z1053,Z1053⟩,⟨(R u71 Z2019 71),(R (R Z5509 u93 93) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2729,Z6232,Z2729,Z2729⟩⟩,⟨⟨(R u76 Z470 76),Z3899,Z7628,(R u76 Z470 76)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5061 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2244,(R Z5610 u96 96),Z2244,Z2244⟩,⟨(R Z2900 u64 64),Z6532,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z646 u93 93),Z4350,Z7822,(R Z646 u93 93)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5178 u84 84),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2432,Z5755,Z2432,Z2432⟩,⟨(R Z3121 u122 122),(R Z6846 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z3509,(R (R Z7197 u40 40) u104 104),Z35⟩,⟨Z887,Z4568,Z887,Z887⟩,⟨(R Z1843 u40 40),(R Z5425 u93 93),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2657,Z5980,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z3760,Z7442,(R u71 Z319 71)⟩,⟨Z1100,(R (R Z4971 u93 93) u109 109),Z1100,Z1100⟩,⟨(R Z2131 u109 109),(R Z5528 u93 93),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2770,Z6304,Z2770,Z2770⟩⟩,⟨⟨(R Z517 u12 12),Z4116,(R Z7693 u28 28),(R Z517 u12 12)⟩,⟨(R u90 Z1328 90),(R Z5096 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u76 Z2275 76),(R (R Z5628 u96 96) u109 109),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z2945 57),(R (R Z6656 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z680,(R Z4394 u93 93),(R (R Z7845 u40 40) u104 104),Z680⟩,⟨(R u65 Z1701 65),Z5217,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2481,Z5775,Z2481,Z2481⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6916,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3548,(R Z7256 u28 28),(R u65 Z71 65)⟩,⟨Z938,(R Z4644 u109 109),Z938,Z938⟩,⟨Z1871,Z5445,Z1871,Z1871⟩,⟨Z2673,Z6056,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z336 7),Z3820,(R (R Z7496 u40 40) u104 104),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z4993,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u122 122),(R (R Z5559 u93 93) u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6380,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4167 u84 84),Z7729,(R u76 Z578 76)⟩,⟨Z1376,(R (R Z5118 u84 84) u96 96),Z1376,Z1376⟩,⟨Z2304,(R Z5648 u96 96),Z2304,Z2304⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6719,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4423 u96 96),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u102 Z1744 102),(R Z5238 u96 96),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2518 57),Z5799,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3351,Z6974,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3633,(R (R Z7302 u40 40) u104 104),(R u76 Z185 76)⟩,⟨Z976,(R (R Z4907 u84 84) u93 93),Z976,Z976⟩,⟨(R u102 Z1969 102),Z5475,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2695,Z6148,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z418 65),Z3864,(R Z7590 u28 28),(R u65 Z418 65)⟩,⟨Z1182,Z5025,Z1182,Z1182⟩,⟨Z2222,(R Z5578 u93 93),Z2222,Z2222⟩,⟨Z2852,Z6452,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z594 76),Z4240,(R (R (R Z7761 u28 28) u40 40) u104 104),(R u76 Z594 76)⟩,⟨(R u31 Z1461 31),(R (R Z5149 u84 84) u109 109),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z5680 u109 109),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u121 Z3059 121),Z6806,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z774,(R Z4447 u96 96),Z774,Z774⟩,⟨Z1770,Z5272,Z1770,Z1770⟩,⟨Z2584,(R Z5829 u109 109),Z2584,Z2584⟩,⟨Z3412,Z7021,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R (R Z7147 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4486,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5300,Z1818,Z1818⟩,⟨Z2637,Z5894,Z2637,Z2637⟩⟩,⟨⟨(R u102 Z291 102),Z3716,Z7385,(R u102 Z291 102)⟩,⟨(R Z1073 u93 93),(R Z4953 u96 96),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2024 u104 104),(R (R Z5514 u93 93) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2738,Z6248,Z2738,Z2738⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z3955,(R (R (R Z7647 u28 28) u40 40) u104 104),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5066 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2250,(R Z5614 u96 96),Z2250,Z2250⟩,⟨Z2913,(R Z6564 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z652,Z4362,(R (R Z7826 u40 40) u104 104),Z652⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5184 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5761 u109 109),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨(R u62 Z3192 62),Z6867,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R (R Z7210 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u90 Z899 90),(R Z4590 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1852,(R Z5429 u93 93),Z1852,Z1852⟩,⟨Z2661,Z6004,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z324 71),Z3776,(R Z7450 u28 28),(R u71 Z324 71)⟩,⟨Z1105,(R Z4977 u93 93),Z1105,Z1105⟩,⟨Z2151,(R (R Z5543 u93 93) u109 109),Z2151,Z2151⟩,⟨(R u62 Z2777 62),Z6328,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4135 u84 84) u93 93),Z7705,(R u76 Z523 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5102 u84 84) u93 93) u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2279,(R Z5633 u96 96),Z2279,Z2279⟩,⟨(R u121 Z2954 121),Z6672,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z693,(R Z4400 u93 93),Z7850,Z693⟩,⟨Z1712,(R (R Z5222 u93 93) u96 96),Z1712,Z1712⟩,⟨Z2490,Z5780,Z2490,Z2490⟩,⟨(R u126 Z3304 126),(R (R Z6927 u40 40) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3596,Z7274,(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z4676,Z943,Z943⟩,⟨(R Z1894 u38 38),Z5450,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2677,Z6080,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z342 7),Z3828,Z7520,(R u7 Z342 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5000,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2188 u122 122),(R (R Z5563 u93 93) u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2826,Z6400,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z582 76),(R Z4180 u84 84),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u76 Z582 76)⟩,⟨(R Z1390 u95 95),(R (R Z5122 u84 84) u96 96),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2316 u61 61),Z5665,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u57 Z3020 57),(R (R Z6759 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4431 u96 96),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u102 Z1751 102),(R Z5242 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2538 121),Z5808,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3357,Z6980,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3645,(R Z7333 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,(R Z4914 u84 84),Z986,Z986⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5483 u109 109),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2703,Z6172,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z427 65),Z3874,(R Z7594 u28 28),(R u65 Z427 65)⟩,⟨Z1193,(R Z5034 u109 109),Z1193,Z1193⟩,⟨Z2230,(R Z5584 u93 93),Z2230,Z2230⟩,⟨Z2858,(R (R Z6476 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z598 76),(R Z4314 u93 93),(R Z7765 u28 28),(R u76 Z598 76)⟩,⟨(R u62 Z1510 62),(R Z5154 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5689,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R Z3092 u64 64),Z6814,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4452 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1782,(R Z5277 u109 109),Z1782,Z1782⟩,⟨Z2596,Z5838,Z2596,Z2596⟩,⟨Z3420,(R (R Z7029 u40 40) u104 104),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38876 ok38876)
