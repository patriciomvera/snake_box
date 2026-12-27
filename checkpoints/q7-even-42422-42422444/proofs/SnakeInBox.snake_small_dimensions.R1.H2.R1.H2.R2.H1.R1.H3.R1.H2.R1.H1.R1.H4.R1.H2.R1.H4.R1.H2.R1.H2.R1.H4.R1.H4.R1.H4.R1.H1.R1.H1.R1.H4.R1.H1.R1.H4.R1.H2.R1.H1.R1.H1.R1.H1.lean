import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s32005 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375473) (lf 936856485370658848) (lf 155653)) (node (lf 6375858207) (lf 1080949679992504348) (lf 6375858207) (lf 6375858207)) (node (lf 7047094343) (lf 1117019159478976612) (lf 7047094343) (lf 7047094343)) (node (lf 16175177963) (lf 7674755336560062316552) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155211) (lf 819749699509993516) (lf 1044942877501489200) (lf 1155211)) (node (lf 8486322024707295297670) (lf 1080958476085723180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131955422773392) (lf 1103478676064174106) (lf 131955422773392) (lf 131955422773392)) (node (lf 1666396739890462770) (lf 107764488699916) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812127763) (lf 136348770959424) (lf 8781623070961850581072) (lf 1812127763)) (node (lf 7449485359) (lf 119853479051316) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066955) (lf 134706147917934) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 891820488291565588) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 981868287690702872) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 136347495596096) (lf 16711622809) (lf 16711622809)) (node (lf 15772442819) (lf 828750301493461000) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 7969885235038023893014) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 3449251) (lf 8560081973902582349860) (lf 1204359)) (node (lf 53328528744465) (lf 1008892084881031196) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291179273090748661770) (lf 1103464381204840456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090799) (lf 882786900220477452) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774704907278172292) (lf 100059182432267) (lf 936857586492899398) (lf 774704907278172292)) (node (lf 12416589961) (lf 9150593961442522431532) (lf 12416589961) (lf 12416589961)) (node (lf 186922882998292) (lf 134702523777060) (lf 186922882998292) (lf 186922882998292)) (node (lf 8121147447) (lf 6272568606372032331796) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 136348770959444) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 139646433263668) (lf 1450033) (lf 1450033)) (node (lf 12913288357932668928030) (lf 5682227753418909384712) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293453) (lf 8781623037976501747732) (lf 3293453) (lf 3293453))) (node (node (lf 7969822186296669536392) (lf 83569595121688) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 368669) (lf 128649974808640) (lf 368669) (lf 368669)) (node (lf 131407277777095) (lf 6494001586253917896712) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457353) (lf 6272631660065350516762) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 702645113813434392) (lf 909834888009039910) (lf 2483200005)) (node (lf 1008894837821472912) (lf 8855473069064303984668) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436465227) (lf 1103472078054785036) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762365821102) (lf 8559964867118130970636) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695883) (lf 128651921014836) (lf 8191291221909447508030) (lf 1695883)) (node (lf 11611234467) (lf 1035927976698888244) (lf 11611234467) (lf 11611234467)) (node (lf 1108004269683425430) (lf 1103503965637296166) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 206716307161192) (lf 7305604288900155785236) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 30238650343447) (lf 136348502524004) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499315) (lf 1053942375476887606) (lf 1499315) (lf 1499315)) (node (lf 9371954918371161129118) (lf 828743704423596040) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162395) (lf 6493992586751244533782) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 981868288362102808) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 1117015860944044108) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047274597) (lf 8191120055436793167880) (lf 7047274597) (lf 7047274597)) (node (lf 3440987) (lf 8560054946807259938842) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 1080947482513244184) (lf 828759099868315690) (lf 581639)) (node (lf 1351717) (lf 8043600165833586163756) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 134703328952340) (lf 16040714443) (lf 16040714443)) (node (lf 132507192074417) (lf 7305631306099873546252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288604689) (lf 5100797963) (lf 999917877686157400) (lf 3288604689)) (node (lf 3020201997) (lf 119852807847988) (lf 3020201997) (lf 3020201997)) (node (lf 16711884953) (lf 134703463465030) (lf 16711884953) (lf 16711884953)) (node (lf 1720444884563640382) (lf 7969741118750436147220) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143619768329) (lf 8264843990133075312664) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 9372062982216054931510) (lf 101717107957911) (lf 101717107957911)) (node (lf 1013431976714764496) (lf 7453160220494521352200) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309863) (lf 7674638250666331865110) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682637) (lf 774704901304713244) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 1080992560946430036) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 7305766411889671651336) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506533) (lf 7969903251635556663322) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 7969885240535582031904) (lf 286731)) (node (lf 14966595743) (lf 819740899725983772) (lf 14966595743) (lf 14966595743)) (node (lf 7047012361) (lf 1117024657037197412) (lf 7047012361) (lf 7047012361)) (node (lf 1957999) (lf 7969930263337716285448) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 94567060373548) (lf 7969903263730184568880) (lf 1155085)) (node (lf 12416589991) (lf 94564711563308) (lf 12416589991) (lf 12416589991)) (node (lf 1728595) (lf 1103472079396962336) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 972885281047511052) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 6711509003) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 1117012562409111604) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253867210) (lf 1103509465343000646) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3514795) (lf 999906879348654100) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349909) (lf 1053925882802372632) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819194011) (lf 1035947767908483136) (lf 12819194011) (lf 12819194011)) (node (lf 1603338648727339044) (lf 7674566185375712411656) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408193) (lf 7969903249436533407766) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3219847) (lf 7969885242734605287460) (lf 1335435)) (node (lf 87046201075363972919787536) (lf 1035913683047972892) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 981897982089117834) (lf 1103473177297993736) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203907735759) (lf 7969660049559096819724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 647179) (lf 5100699659) (lf 972891881070067792) (lf 647179)) (node (lf 828759099600830600) (lf 1144008871808630828) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14967054535) (lf 1103496268921569316) (lf 14967054535) (lf 14967054535)) (node (lf 17114800375) (lf 7305586274501646270484) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801187861) (lf 1053962166686400523) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491191824) (lf 1144040757645852724) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123710025195679) (lf 6493884492663606050824) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260687) (lf 6272586621870053474326) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 1116976278525181976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216672815) (lf 1053968763756265536) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143526599) (lf 7674593206973476683784) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391821) (lf 6494001596149522546714) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 83571943833624) (lf 1044942876830400550) (lf 13221568645)) (node (lf 2886000675) (lf 94562295382060) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 134702523580428) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913489) (lf 6272586616372495335436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433759) (lf 131950724382772) (lf 8781623061066245931070) (lf 1433759)) (node (lf 15771984035) (lf 1144014369366392884) (lf 15771984035) (lf 15771984035)) (node (lf 6510288981) (lf 1103509463463952426) (lf 6510288981) (lf 6510288981)) (node (lf 1121531563521933528) (lf 882793497827213332) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10256632915856606773254) (lf 1080992560946429963) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466515) (lf 100062269702198) (lf 1466515) (lf 1466515)) (node (lf 1585320401457315872) (lf 7674512142180183867400) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293467) (lf 6272640665065582018582) (lf 3293467) (lf 3293467))) (node (node (lf 1946378253) (lf 8855446045267516456984) (lf 1946378253) (lf 1946378253)) (node (lf 5033746499) (lf 1144050653250650188) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642341) (lf 7453277314084833198088) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 7674638252865355120666) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 85765396856843) (lf 8560081977201117233194) (lf 1630343)) (node (lf 10773348927599370608644) (lf 981879282807078956) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1712209) (lf 1103509461987557396) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 6272640659568023879692) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805715085) (lf 9328820288) (lf 1071984267817238632) (lf 10805715085)) (node (lf 130303739125901) (lf 131948912148532) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232909905995) (lf 134705074077790) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204310257855) (lf 8781415872393642328084) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 48930482233365) (lf 9150287705672744402968) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802102669463) (lf 6711509056) (lf 135802102669463) (lf 135802102669463)) (node (lf 1013430876934635680) (lf 6051225685288554807304) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260715) (lf 8781442895090918227990) (lf 3260715) (lf 3260715))) (node (node (lf 990878240020267148) (lf 8264916049926136627228) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13222035588) (lf 1144046255204073556) (lf 13222035588) (lf 13222035588)) (node (lf 1630363545428901930) (lf 909834885995773960) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457383) (lf 8781587012478017601562) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 8560226086891635212320) (lf 548899)) (node (lf 12819095703) (lf 981870486714056732) (lf 12819095703) (lf 12819095703)) (node (lf 7047159817) (lf 9371999958209550696550) (lf 7047159817) (lf 7047159817)) (node (lf 69826438324327) (lf 8560262102494514708488) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017453136398098442) (lf 1035922481624170540) (lf 107764891713598) (lf 81000834017453136398098442)) (node (lf 15637880999) (lf 1144008871808499756) (lf 15637880999) (lf 15637880999)) (node (lf 1728707) (lf 134703329050656) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 8781541968785162420236) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 131950724382796) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 1053965465221333044) (lf 12819243183) (lf 12819243183)) (node (lf 999919527894007962) (lf 1103503968455868496) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 7969903248337021779988) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007061) (lf 819738699360550936) (lf 119309428007061) (lf 119309428007061)) (node (lf 12752076954) (lf 1144034160575987776) (lf 12752076954) (lf 12752076954)) (node (lf 61029942616135) (lf 7010501413119470108680) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 8781587010278994346006) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3408255) (lf 7969759143044550311974) (lf 1597603)) (node (lf 88521223381137) (lf 9150566931048665137180) (lf 88521223381137) (lf 88521223381137)) (node (lf 8634058124478159274122) (lf 134703328854024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994799) (lf 6051207673089068548108) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81605370723245044590002182) (lf 9328820276) (lf 936856487383924798) (lf 81605370723245044590002182)) (node (lf 1044936280432230536) (lf 9150638997438796218412) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14564253847) (lf 1103512761596231716) (lf 14564253847) (lf 14564253847)) (node (lf 17114783975) (lf 8191029990041315360788) (lf 17114783975) (lf 17114783975))) (node (node (lf 86321931657349) (lf 1035951068658057312) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686383) (lf 1117024657037197364) (lf 16174686383) (lf 16174686383)) (node (lf 140202833862863) (lf 7969624018563054534664) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 7969687076654419230742) (lf 3162391) (lf 3162391))) (node (node (lf 120407194837147) (lf 1080947480969445400) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 1080992560946430016) (lf 12819292319) (lf 12819292319)) (node (lf 9076870068535266394278) (lf 8781397851398063046664) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 8560036932408750424090) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 83571944030232) (lf 7969885243834116915238) (lf 11074183301)) (node (lf 11476967587) (lf 1008900880973856812) (lf 11476967587) (lf 11476967587)) (node (lf 7449731143) (lf 1103509461450686476) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662138960) (lf 7305604284502109274124) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1187857) (lf 139646432870411) (lf 1044943978355294278) (lf 1187857)) (node (lf 3288703019) (lf 123151745286196) (lf 3288703019) (lf 3288703019)) (node (lf 5973385241) (lf 1103490772168654896) (lf 5973385241) (lf 5973385241)) (node (lf 1121530463204868280) (lf 8781370836397368541204) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12282175639) (lf 1117024658312331376) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 123710025212065) (lf 5903633718300100444168) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277089) (lf 7969741119849947774998) (lf 3277089) (lf 3277089))) (node (node (lf 1946329101) (lf 1080947480969642008) (lf 1946329101) (lf 1946329101)) (node (lf 11880144581317376917571) (lf 126450683117652) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 136905372803303) (lf 107764488667144) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440993) (lf 107764488814618) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10268778629) (lf 85771235622940) (lf 7969885246033140170794) (lf 10268778629)) (node (lf 1368103) (lf 1053936877918748716) (lf 1368103) (lf 1368103)) (node (lf 7583965261) (lf 1103478675795738646) (lf 7583965261) (lf 7583965261)) (node (lf 1085498367650955440) (lf 828755799320117260) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879456905) (lf 6711410699) (lf 8560262136579375169606) (lf 11879456905)) (node (lf 1062946280693907620) (lf 123151745450036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1558297154224209946) (lf 1103500668712976446) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140204243140798) (lf 7674638249566820237332) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10330573015638421438472) (lf 774702704428941336) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653869361651925158) (lf 136347495530560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778806339) (lf 882790198486974472) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 972878684648833046) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 85766202359836) (lf 2214846487) (lf 2214846487)) (node (lf 1613956) (lf 9372063002007264231514) (lf 1613956) (lf 1613956)) (node (lf 131407411962059) (lf 1044942874817134600) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457387) (lf 7969741125347505913888) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7674611236765148987428) (lf 1204357)) (node (lf 35736342749209) (lf 1053928081825726492) (lf 35736342749209) (lf 35736342749209)) (node (lf 1663051) (lf 9372063010803357253738) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332299202606) (lf 5682263784414951669772) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6346382602072256233604) (lf 1116987274648551468) (lf 118760410644568) (lf 6346382602072256233604)) (node (lf 15637815461) (lf 9150566939844758159404) (lf 15637815461) (lf 15637815461)) (node (lf 48933972369429) (lf 1103512761327796256) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040053) (lf 8560262104693537964044) (lf 2040053) (lf 2040053))) (node (node (lf 7748434236364146507923) (lf 139646433067019) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 126450683117620) (lf 16040452267) (lf 16040452267)) (node (lf 1826911) (lf 1103509466953613406) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 8191291198819703324692) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007049) (lf 83567984508952) (lf 119309428007049) (lf 119309428007049)) (node (lf 532525) (lf 1080987063388209216) (lf 532525) (lf 532525)) (node (lf 61029808136231) (lf 7969732104954111623176) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 882793498229866522) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 83571943604235) (lf 8781442903887011250214) (lf 1409359877)) (node (lf 725166411895472272) (lf 9150593952646429409308) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1495239061920104460) (lf 1103503963624030216) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773452463) (lf 7305586270103599759372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433745) (lf 6711312395) (lf 7674737351848366751806) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 100061195714612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966907031) (lf 134703329099814) (lf 14966907031) (lf 14966907031)) (node (lf 16577781943) (lf 6272586620770541846548) (lf 16577781943) (lf 16577781943))) (node (node (lf 83572884127876) (lf 1117015862219309152) (lf 83572884127876) (lf 83572884127876)) (node (lf 16174686353) (lf 100061195796534) (lf 16174686353) (lf 16174686353)) (node (lf 140202699612367) (lf 5682263782215928414216) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293463) (lf 7674566193072293806102) (lf 3293463) (lf 3293463))) (node (node (lf 14698143899) (lf 1053925882802634776) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833775) (lf 1144046255204073536) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870067985174806694) (lf 7305676339897124077576) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 7453250302382673575962) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 1008889888475185176) (lf 7969930279830390702118) (lf 1105927)) (node (lf 12013854883) (lf 1080958476085526572) (lf 12013854883) (lf 12013854883)) (node (lf 14966989007) (lf 1103473178103300116) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107241) (lf 8559982881516640485388) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957261) (lf 1035927979182309430) (lf 1044946177378549834) (lf 5435957261)) (node (lf 3020251149) (lf 131948912050228) (lf 3020251149) (lf 3020251149)) (node (lf 66526963769369) (lf 1103509463866605616) (lf 66526963769369) (lf 66526963769369)) (node (lf 16376496348) (lf 7969732111551181389844) (lf 16376496348) (lf 16376496348))) (node (node (lf 1253401) (lf 702645108243398680) (lf 1253401) (lf 1253401)) (node (lf 11437260579116744491030) (lf 1144014369366769718) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709890961617) (lf 6493929528659879837704) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162407) (lf 7969759134248457289750) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 9371981900930087698456) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 1053968763756265556) (lf 15235326147) (lf 15235326147)) (node (lf 136355549880550) (lf 972878683709308936) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375461) (lf 1071964473789366298) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106507) (lf 1116978478823964700) (lf 7305766433879904206896) (lf 106507)) (node (lf 10847144912193109417990) (lf 94563637755948) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 132506252353743) (lf 1103496267982045206) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 7305703363693911605260) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 128649974513675) (lf 8191327257303536304202) (lf 14027202705)) (node (lf 1433647) (lf 131948912214068) (lf 1433647) (lf 1433647)) (node (lf 122610379350171) (lf 134704134651984) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 936849887495585812) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507029) (lf 819738698689445912) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 6711574592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181459491) (lf 7969687068957837836296) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 972885281718599702) (lf 3391797) (lf 3391797))) (node (node (lf 4228112411) (lf 1008892084880834588) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 9150666047623862812768) (lf 15503777987) (lf 15503777987)) (node (lf 1071986469458690218) (lf 7969885227341442498568) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3244399) (lf 972878685319921696) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 972885282389688352) (lf 286725)) (node (lf 10805829787) (lf 1116978477548339228) (lf 10805829787) (lf 10805829787)) (node (lf 5436399625) (lf 1144040757645852772) (lf 5436399625) (lf 5436399625)) (node (lf 15906726061) (lf 7969903241739952013320) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269899) (lf 94562295316491) (lf 7674737344151785357360) (lf 1269899)) (node (lf 11879637157) (lf 1116987273641558060) (lf 11879637157) (lf 11879637157)) (node (lf 1080987069898670224) (lf 134702523695130) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023669) (lf 891813890684928012) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 139646432968715) (lf 8560289168072744091736) (lf 5570224147)) (node (lf 3154468903) (lf 1035947767908483124) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066907) (lf 1103492972668338246) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 909834886801080340) (lf 3318163) (lf 3318163))) (node (node (lf 119307280507017) (lf 1008889885857579032) (lf 119307280507017) (lf 119307280507017)) (node (lf 136351858475160) (lf 139646433132608) (lf 136351858475160) (lf 136351858475160)) (node (lf 15772442787) (lf 882793497021906952) (lf 15772442787) (lf 15772442787)) (node (lf 3162431) (lf 8191246163922941165590) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335431) (lf 3473785) (lf 107764488896548) (lf 1335431)) (node (lf 53330676293657) (lf 1080949679992700956) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291233317385788735498) (lf 1103466580228128776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735783) (lf 7305577262904345001996) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 139275) (lf 4295393287) (lf 972886383511928902) (lf 139275)) (node (lf 15637881009) (lf 9371954890327439704108) (lf 15637881009) (lf 15637881009)) (node (lf 14967054547) (lf 1103486373316771876) (lf 14967054547) (lf 14967054547)) (node (lf 8523800679) (lf 6493929535256949604372) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190542357) (lf 139646433132555) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 1053968763756265524) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101321435) (lf 5903588682303826657288) (lf 15101321435) (lf 15101321435)) (node (lf 3162383) (lf 8560289130689348747284) (lf 3162383) (lf 3162383))) (node (node (lf 7969822190145161576584) (lf 1035911484024553496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564735) (lf 131948912345152) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 882796795556839432) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 6493992588950267789338) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 702645114081869848) (lf 936856485773312038) (lf 9463472261)) (node (lf 1008894837687255184) (lf 9150638988642703196188) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5436465223) (lf 1103473177566429196) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762097385646) (lf 8781325796003048243212) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302663) (lf 128649974415371) (lf 8560226103384309628990) (lf 1302663)) (node (lf 129204227498147) (lf 1053942375476805684) (lf 129204227498147) (lf 129204227498147)) (node (lf 1108007568620961942) (lf 1103509463195516966) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 206716307161176) (lf 7674539170375017906196) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84022336846697872777953286) (lf 136348770959460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 1080963973643763766) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 882786899952041992) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 7453223278585886048278) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 8634058094784834912280) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362477601) (lf 126450683117644) (lf 4362477601) (lf 4362477601)) (node (lf 66528037642343) (lf 8781415865796572561416) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473755) (lf 8781415875692177211418) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 1116976279532273688) (lf 7305703380186586021930) (lf 1122439)) (node (lf 55528894341157) (lf 9150404810258172526636) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 1103490770289606676) (lf 14966972615) (lf 14966972615)) (node (lf 132507191877809) (lf 7453205258689818394636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 9328754752) (lf 1044953873959944280) (lf 5436088337)) (node (lf 97318390292645) (lf 123151745384500) (lf 97318390292645) (lf 97318390292645)) (node (lf 136904298930329) (lf 134703731900490) (lf 136904298930329) (lf 136904298930329)) (node (lf 1720444884563509310) (lf 6494019607249497178132) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 48930482233367) (lf 702645111464624152) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 5637767232) (lf 105015777091751) (lf 105015777091751)) (node (lf 1013431976714764448) (lf 7674521149379438624776) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162411) (lf 7969786155846221561878) (lf 3162411) (lf 3162411))) (node (node (lf 720662262378037388) (lf 774704902110019612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 1117021358502264916) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 7674701293364533772296) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 7969930273233320935450) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3506545) (lf 8560181050895361425440) (lf 548875)) (node (lf 10671579287) (lf 8264961085922410414108) (lf 10671579287) (lf 10671579287)) (node (lf 7047159889) (lf 1144046255204073572) (lf 7047159889) (lf 7047159889)) (node (lf 62129856929895) (lf 8191291192222633558024) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 80999653353768227677749252) (lf 981879285827190828) (lf 7969930285327948841008) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 1035922479140995116) (lf 11879637129) (lf 11879637129)) (node (lf 6107603027) (lf 1103473178908606496) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 7453376395475658784780) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 9328951372) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 1144034160575987764) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253867162) (lf 1103512763877933126) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 1044942875622440980) (lf 3547567) (lf 3547567))) (node (node (lf 119307817394325) (lf 1080947480969248792) (lf 119307817394325) (lf 119307817394325)) (node (lf 12013887643) (lf 1053962166686400576) (lf 12013887643) (lf 12013887643)) (node (lf 195719848542244) (lf 8560009900915381501960) (lf 195719848542244) (lf 195719848542244)) (node (lf 3440961) (lf 7969930271034297679894) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3416479) (lf 7969930278730879074340) (lf 1597579)) (node (lf 88521357631641) (lf 1080949679992766492) (lf 88521357631641) (lf 88521357631641)) (node (lf 1053955576127045770) (lf 1103478674856214536) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203907735727) (lf 8559955859918876213260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 385031) (lf 9328754740) (lf 1044949475108126800) (lf 385031)) (node (lf 1044936280432230564) (lf 8634112148975479734316) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 16577716441) (lf 1103500666968145956) (lf 16577716441) (lf 16577716441)) (node (lf 16712130791) (lf 7453160227091591118868) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122309) (lf 1080983764853276683) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124835161333678096) (lf 1080992560946430004) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101321423) (lf 882782501905465352) (lf 15101321423) (lf 15101321423)) (node (lf 3293455) (lf 6493947550754970746902) (lf 3293455) (lf 3293455))) (node (node (lf 10404368996933625331722) (lf 1143997876692058136) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 11732417495893667069982) (lf 1080990361923141696) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135805726941383) (lf 7969741112153366380552) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440973) (lf 882796796764799002) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000375941) (lf 83572212269080) (lf 1071964474594672678) (lf 10000375941)) (node (lf 3422871587) (lf 94563100688428) (lf 3422871587) (lf 3422871587)) (node (lf 6375989323) (lf 134703328886796) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 6493947545257412608012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695903) (lf 136348502523956) (lf 936857587298205766) (lf 1695903)) (node (lf 8633859947400709554314) (lf 5100798004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526963769429) (lf 134702523875376) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521933496) (lf 7305631310497920057364) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 100615582834835) (lf 1117021359509012586) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187605) (lf 1035927976699134006) (lf 3557187605) (lf 3557187605)) (node (lf 12986944728738332016672) (lf 8559955857719852957704) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178785) (lf 6494001593950499291158) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 9150593950447406153752) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 1053962166686400596) (lf 5570617411) (lf 5570617411)) (node (lf 7584161893) (lf 7674638242969750470664) (lf 7584161893) (lf 7584161893)) (node (lf 3342687) (lf 7969786158045244817434) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122313) (lf 85771235524636) (lf 107764488945706) (lf 1122313)) (node (lf 11611185315) (lf 1008900880973955116) (lf 11611185315) (lf 11611185315)) (node (lf 5436465229) (lf 1103469879702585366) (lf 5436465229) (lf 5436465229)) (node (lf 1085498367919587536) (lf 7305658327697637818380) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11879456909) (lf 119852807749643) (lf 7969930297422576746566) (lf 11879456909)) (node (lf 97318390243469) (lf 136347495530548) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232909840411) (lf 134705745166440) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 828759098391920660) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 48929945329673) (lf 9371648634557661675544) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841255) (lf 126450682921024) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859683) (lf 6125012661583527231496) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 107764488781846) (lf 3309867) (lf 3309867))) (node (node (lf 990879889489035404) (lf 774704904525938716) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13222035588) (lf 1144050653250650196) (lf 13222035588) (lf 13222035588)) (node (lf 1630361895557480490) (lf 936856483760046088) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359083) (lf 8781623041275036631066) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 8560262115688654241824) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 1008892084880932892) (lf 14966579351) (lf 14966579351)) (node (lf 1477237858288402502) (lf 9150666050922397696102) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 61030076833871) (lf 8781623031379431981064) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 95117487743109) (lf 1053936877918584843) (lf 108864805994566) (lf 95117487743109)) (node (lf 15637733513) (lf 981879283478380588) (lf 15637733513) (lf 15637733513)) (node (lf 1728659) (lf 1103490771094913056) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 8781559983183671934988) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 136347495530503) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 1080987063388209204) (lf 16040468655) (lf 16040468655)) (node (lf 15101305051) (lf 1103509466014089296) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 8191264177221939052564) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349897) (lf 819738700702728216) (lf 101715631349897) (lf 101715631349897)) (node (lf 11946770586) (lf 123152013983808) (lf 11946770586) (lf 11946770586)) (node (lf 61029942616103) (lf 882795696045195272) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457347) (lf 8781623039076013375510) (lf 3457347) (lf 3457347)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 8781415882289246978086) (lf 7158066364012550996100)) (node (lf 123705863938201) (lf 1008892085149630492) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388921869) (lf 1103490769484300296) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485263) (lf 6124994649384040972300) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187979) (lf 119852807651339) (lf 972885284402954302) (lf 1187979)) (node (lf 1044936280432214152) (lf 9371999926323713490988) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16577667223) (lf 1103478676869480486) (lf 16577667223) (lf 16577667223)) (node (lf 2089207) (lf 8559964871516177481748) (lf 2089207) (lf 2089207))) (node (node (lf 702645114753925252) (lf 1053965465221333003) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879686289) (lf 1144046255204073524) (lf 11879686289) (lf 11879686289)) (node (lf 14967070927) (lf 8190984947447971807240) (lf 14967070927) (lf 14967070927)) (node (lf 3211543) (lf 8559982887014198624278) (lf 3211543) (lf 3211543))) (node (node (lf 10537361555) (lf 1008889885857841176) (lf 10537361555) (lf 10537361555)) (node (lf 17114325175) (lf 1117021358502264896) (lf 17114325175) (lf 17114325175)) (node (lf 8781695141208057757862) (lf 6494019600652427411464) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 8781397861293667696666) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 83571944095768) (lf 8191246172719034187814) (lf 13221666949)) (node (lf 12013838499) (lf 94564711301164) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 1103512759985618956) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662138928) (lf 7453178237092054122508) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1140957193) (lf 100059853537291) (lf 936859786321461322) (lf 1140957193)) (node (lf 26941055131661) (lf 6711410740) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426865689) (lf 1103492971191943216) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007277) (lf 6272631656766815633428) (lf 2007277) (lf 2007277))) (node (node (lf 12282159251) (lf 1144046255204073483) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 9150593966940080570422) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025179345) (lf 6051207670890045292552) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 8781397859094644441110) (lf 3178789) (lf 3178789))) (node (node (lf 88521223397525) (lf 1116976278525476888) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 128649974808660) (lf 13356277955) (lf 13356277955)) (node (lf 16175145191) (lf 891813890416492552) (lf 16175145191) (lf 16175145191)) (node (lf 3490145) (lf 7674701303260138422298) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10268844169) (lf 85767007469579) (lf 7969930282029413957674) (lf 10268844169)) (node (lf 56628540137507) (lf 1080958476085624876) (lf 56628540137507) (lf 56628540137507)) (node (lf 62128917192781) (lf 134702523662358) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085497268139327664) (lf 7674611223571009454092) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14026940553) (lf 9328951360) (lf 8781623065464292442182) (lf 14026940553)) (node (lf 1062946280693907596) (lf 6711574580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1558295504352788506) (lf 1103509464806129726) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140203706269886) (lf 7969786154746709934100) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 88520954929301) (lf 8264916047727113371672) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925142) (lf 139646433067072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778806307) (lf 7305604282303086018568) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 7674701301061115166742) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 85767007666204) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 1035951066443448416) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 1071964472581406728) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506539) (lf 882802294725672992) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 8560054952304818077732) (lf 1335429)) (node (lf 35736342732825) (lf 1080949679992602652) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979623499) (lf 9372063014101892137072) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090855) (lf 6124985642184786214924) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 702640716170477700) (lf 1116987274916986924) (lf 122058945527902) (lf 702640716170477700)) (node (lf 12416491657) (lf 1008900881242652716) (lf 12416491657) (lf 12416491657)) (node (lf 186922882998354) (lf 1103473179177041956) (lf 186922882998354) (lf 186922882998354)) (node (lf 2023543) (lf 5682272796012252938260) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 123154362794068) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 128649974808628) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701915) (lf 1103512766159634536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 8560226080294565445652) (lf 3195149) (lf 3195149))) (node (node (lf 6789122479188201341064) (lf 83568521379864) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 532509) (lf 1117015860944044096) (lf 532509) (lf 532509)) (node (lf 108203214782563847118798918) (lf 8191093033839028895752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293511) (lf 7305631313796454940698) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 100064618266635) (lf 107764488912934) (lf 2483101701)) (node (lf 8264866511433774596240) (lf 1035913683048103964) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 182524098199564) (lf 1103509461182251016) (lf 182524098199564) (lf 182524098199564)) (node (lf 9372026984762366017742) (lf 7453160222693544607756) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1695889) (lf 9328951348) (lf 8560181067388035842110) (lf 1695889)) (node (lf 10994736874783114616842) (lf 981884780365135924) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1108007568621060294) (lf 1103490771497566246) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2023607) (lf 6493947549655459119124) (lf 2023607) (lf 2023607))) (node (node (lf 85771907383428) (lf 1144037459110920203) (lf 85771907383428) (lf 85771907383428)) (node (lf 1080961229026328720) (lf 981884780365217846) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 140202699612319) (lf 6124985639985762959368) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326231) (lf 8560009908611962896406) (lf 3326231) (lf 3326231))) (node (node (lf 14698111123) (lf 1080947480969510936) (lf 14698111123) (lf 14698111123)) (node (lf 140200551833759) (lf 1144050653250650176) (lf 140200551833759) (lf 140200551833759)) (node (lf 1908841) (lf 7453250292487068925960) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 7674611231267590848538) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 83571944226840) (lf 8560226090190170095654) (lf 73735)) (node (lf 15235080355) (lf 1116987273641361452) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 1103478675661520916) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107217) (lf 8781343810401557757964) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214731785) (lf 1053942375476805643) (lf 972891881875374160) (lf 2214731785)) (node (lf 3288703013) (lf 136347495432244) (lf 3288703013) (lf 3288703013)) (node (lf 8120901657) (lf 1103512762401538096) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 8781388850795878055956) (lf 2089087) (lf 2089087))) (node (node (lf 18143619768341) (lf 6715317487938654404632) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 9371981917422762115126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709890961569) (lf 828744803935240200) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211559) (lf 882802294054584342) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 9371999915328597213208) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 1080990361923141716) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 1044936277747367944) (lf 1925227) (lf 1925227)) (node (lf 3391845) (lf 7674737332057157451802) (lf 3391845) (lf 3391845)))) (node (node (node (lf 221195) (lf 94561490010123) (lf 936856486444400688) (lf 221195)) (node (lf 88859811120685952352403462) (lf 981879282807177260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353681) (lf 1103509462121775126) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252833928) (lf 128652189450304) (lf 8781623067663315697738) (lf 7674638256168252833928)) (node (lf 3288719403) (lf 136347495596084) (lf 3288719403) (lf 3288719403)) (node (lf 121510733439179) (lf 134704671522904) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227907) (lf 972878684514615316) (lf 3227907) (lf 3227907))) (node (node (lf 88520954929289) (lf 83567179104280) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 126450682986560) (lf 12416639129) (lf 12416639129)) (node (lf 15772475619) (lf 8559982879317617229832) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 1044942875756658710) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 85768618278940) (lf 6375596059) (lf 6375596059)) (node (lf 15503843527) (lf 9372063005305799114848) (lf 15503843527) (lf 15503843527)) (node (lf 1071986469458493610) (lf 8191246156226359771144) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3285391) (lf 1044936279357980704) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 999906880153960480) (lf 548869)) (node (lf 10805829783) (lf 1144000075715215388) (lf 10805829783) (lf 10805829783)) (node (lf 7047159879) (lf 1080992560946430052) (lf 7047159879) (lf 7047159879)) (node (lf 16175177901) (lf 8191264170624869285896) (lf 16175177901) (lf 16175177901))) (node (node (lf 1400971) (lf 94567328645164) (lf 7969885249331675054128) (lf 1400971)) (node (lf 12416508069) (lf 1144008871808434220) (lf 12416508069) (lf 12416508069)) (node (lf 1080987069898670224) (lf 134703329001498) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007267) (lf 891820487754694668) (lf 2007267) (lf 2007267))) (node (node (lf 5570256915) (lf 119852807847947) (lf 8781695132953935151192) (lf 5570256915)) (node (lf 7449468971) (lf 1053962166686400564) (lf 7449468971) (lf 7449468971)) (node (lf 122610245001371) (lf 1103496271203270726) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 936856484565352468) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007063) (lf 83569595023384) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819259563) (lf 1008926169741606976) (lf 12819259563) (lf 12819259563)) (node (lf 1053968771877191842) (lf 7305631303900850290696) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3309887) (lf 8560181045397803286550) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3506553) (lf 972885282658123812) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 1116978477548535836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 129207314800843) (lf 1103469878763061256) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192058063) (lf 7453151215494289850380) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 253963) (lf 9060220980) (lf 999907981276201030) (lf 253963)) (node (lf 15637815433) (lf 1053936877919043628) (lf 15637815433) (lf 15637815433)) (node (lf 14564352199) (lf 134703329083428) (lf 14564352199) (lf 14564352199)) (node (lf 8523800631) (lf 828744804740546580) (lf 8523800631) (lf 8523800631))) (node (node (lf 29138736029701) (lf 1008926169741606923) (lf 29138736029701) (lf 29138736029701)) (node (lf 11215908654132681342992) (lf 1080990361923141684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123710025195727) (lf 6051162634893771505672) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211535) (lf 6051225692985136201750) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1053925882802470936) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 136347495727168) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805324288199) (lf 7305658325498614562824) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 7969732114849716273178) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 774702707851493400) (lf 972885282792341542) (lf 10000343173)) (node (lf 2617548835) (lf 9150666010240467468316) (lf 2617548835) (lf 2617548835)) (node (lf 6376005711) (lf 1103475376589717516) (lf 6376005711) (lf 6376005711)) (node (lf 9372022478413690945710) (lf 6051225687487578062860) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433735) (lf 128652189450292) (lf 8781587032269226901566) (lf 1433735)) (node (lf 15772000427) (lf 1080963973643681844) (lf 15772000427) (lf 15772000427)) (node (lf 1108007568218308758) (lf 1103512761730449446) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 206716307046488) (lf 7969687075554907602964) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10256524826167014998022) (lf 1117019160485757030) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12282388627) (lf 1116992771199598646) (lf 12282388627) (lf 12282388627)) (node (lf 53332689952801) (lf 7305577260705321746440) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 7674584207470803320854) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 1008889886126374936) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 1117019159478976588) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7584161895) (lf 882802293115060232) (lf 7584161895) (lf 7584161895)) (node (lf 3490139) (lf 882802294323019802) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 1143997877296545816) (lf 7674638261661448142890) (lf 1237127)) (node (lf 10773132750418740527108) (lf 94563100786732) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16040714439) (lf 1103496267847827476) (lf 16040714439) (lf 16040714439)) (node (lf 132507057856721) (lf 7453223273088327909388) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436219409) (lf 5637668871) (lf 1071975471724216408) (lf 5436219409)) (node (lf 97318390292621) (lf 6711509044) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354476007576) (lf 134704134553680) (lf 136354476007576) (lf 136354476007576)) (node (lf 1720444884026638398) (lf 7674611227969055965204) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 48929945346057) (lf 8486204919017992585240) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 119852807848000) (lf 105015777091735) (lf 105015777091735)) (node (lf 1013431976714698912) (lf 8559964864919107715080) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195179) (lf 8191147084731138834454) (lf 3195179) (lf 3195179))) (node (node (lf 990879889489084564) (lf 774704903452196892) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 1144042956669141076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 8560145008904202862600) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408231) (lf 8191291202118238208026) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 7969930276531855818784) (lf 286739)) (node (lf 12819095707) (lf 85767007764508) (lf 12819095707) (lf 12819095707)) (node (lf 5973352457) (lf 1144050653250650212) (lf 5973352457) (lf 5973352457)) (node (lf 69826572574827) (lf 8560226073697495678984) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000833945388945089052676) (lf 94564711235595) (lf 8781587024572645507120) (lf 81000833945388945089052676)) (node (lf 15637815463) (lf 1053936877918912556) (lf 15637815463) (lf 15637815463)) (node (lf 5704933443) (lf 1103478676466827296) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 7674737324360576057356) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 128649974611979) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 123152013983796) (lf 11879702699) (lf 11879702699)) (node (lf 999920078253801626) (lf 1103509465611436106) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 7969885233938512265236) (lf 3383707) (lf 3383707))) (node (node (lf 101715094446217) (lf 1116976278525083672) (lf 101715094446217) (lf 101715094446217)) (node (lf 12752142506) (lf 1080983764853276736) (lf 12752142506) (lf 12752142506)) (node (lf 195720049893412) (lf 6272631650169745866760) (lf 195720049893412) (lf 195720049893412)) (node (lf 3506497) (lf 8191291199919214952470) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3359103) (lf 8560226089090658467876) (lf 1335443)) (node (lf 123705863954589) (lf 1116978477548601372) (lf 123705863954589) (lf 123705863954589)) (node (lf 1053962173398212746) (lf 134702523547656) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203773485287) (lf 8781316788803793485836) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 385055) (lf 9060384820) (lf 1044953873154637912) (lf 385055)) (node (lf 1044931881714614408) (lf 9150620983040286703660) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14967054487) (lf 1103503965503078436) (lf 14967054487) (lf 14967054487)) (node (lf 2040055) (lf 7674521155976508391444) (lf 2040055) (lf 2040055))) (node (node (lf 83418980732527781374738436) (lf 1117012563684425818) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 1117021358502264884) (lf 11879702701) (lf 11879702701)) (node (lf 17114603743) (lf 7453115184498247565320) (lf 17114603743) (lf 17114603743)) (node (lf 3326223) (lf 7453178242589612261398) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033136959498) (lf 1008889885857775640) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732696719620923834398) (lf 1117019159478976576) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 131407143297191) (lf 8191102041038283653128) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 7453232287984164061210) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 83567178874887) (lf 7453376409769309945894) (lf 11074117765)) (node (lf 6644097059) (lf 94563637559340) (lf 6644097059) (lf 6644097059)) (node (lf 7449731147) (lf 1103490769752735756) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 828747003226963980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 136347495333899) (lf 972886384317235270) (lf 1695919)) (node (lf 1417261) (lf 5637668916) (lf 1417261) (lf 1417261)) (node (lf 53332287332377) (lf 1103486374122078256) (lf 53332287332377) (lf 53332287332377)) (node (lf 1121531563521802424) (lf 7674566191972782178324) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10268893331) (lf 1117021359777448042) (lf 10268893331) (lf 10268893331)) (node (lf 3557072917) (lf 1080963973643927606) (lf 3557072917) (lf 3557072917)) (node (lf 1585320401054597152) (lf 8781316786604770230280) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211553) (lf 7453232285785140805654) (lf 3211553) (lf 3211553))) (node (node (lf 2214830101) (lf 1035911484024848408) (lf 2214830101) (lf 2214830101)) (node (lf 6644359235) (lf 123152013983828) (lf 6644359235) (lf 6644359235)) (node (lf 8121032805) (lf 7969786148149640167432) (lf 8121032805) (lf 8121032805)) (node (lf 3375457) (lf 8560081968405024210970) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9739988966106397196292) (lf 85770967187484) (lf 972885283060777002) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 94564711399468) (lf 11611185285) (lf 11611185285)) (node (lf 6510223439) (lf 1103472078725873686) (lf 6510223439) (lf 6510223439)) (node (lf 1085498367919587504) (lf 7674593209172499939340) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14026940557) (lf 123151745286155) (lf 8560226107782356140102) (lf 14026940557)) (node (lf 130303739076749) (lf 139646433067060) (lf 130303739076749) (lf 130303739076749)) (node (lf 1558297154224275530) (lf 134706147819630) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204243271902) (lf 882802293920366612) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 48930482233353) (lf 774702702281457688) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 128649974612032) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 6272586614173472079880) (lf 6913040483) (lf 6913040483)) (node (lf 3326251) (lf 891813891356016662) (lf 3326251) (lf 3326251))) (node (node (lf 1302559) (lf 8633850931400998748188) (lf 1302559) (lf 1302559)) (node (lf 13222035588) (lf 1035947767908565082) (lf 13222035588) (lf 13222035588)) (node (lf 13355938164155175485482) (lf 972885280779075592) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391851) (lf 8560289133987883630618) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 828755800930730020) (lf 1106053)) (node (lf 14966841503) (lf 85768618377244) (lf 14966841503) (lf 14966841503)) (node (lf 1477237858288320520) (lf 9372063008604333998182) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 110620845065368920025317422) (lf 8560289124092278980616) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293082253) (lf 1053936880133685292) (lf 111063829250122) (lf 95118293082253)) (node (lf 12416589989) (lf 8486484153190006341676) (lf 12416589989) (lf 12416589989)) (node (lf 14698569923) (lf 1103496268653133856) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 7969930265536739541004) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 136348502523980) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 1117015860944044084) (lf 11745452199) (lf 11745452199)) (node (lf 14832853149) (lf 1103509466550960216) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 8781559987581718446100) (lf 3260681) (lf 3260681))) (node (node (lf 119307817394313) (lf 819738701776470040) (lf 119307817394313) (lf 119307817394313)) (node (lf 104465551409306) (lf 1035951066443415616) (lf 104465551409306) (lf 104465551409306)) (node (lf 57731273252903) (lf 7453223270889304653832) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 6272613645666841002010) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3473791) (lf 882802295128326182) (lf 1089541)) (node (lf 123705863938193) (lf 8486511165991677591580) (lf 123705863938193) (lf 123705863938193)) (node (lf 182524299550794) (lf 1103492968507588616) (lf 182524299550794) (lf 182524299550794)) (node (lf 140203773485231) (lf 6272568601973985820684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187975) (lf 119856096297012) (lf 999906882167226430) (lf 1187975)) (node (lf 1400875) (lf 9150666019036560490540) (lf 1400875) (lf 1400875)) (node (lf 14967005383) (lf 134702523793446) (lf 14967005383) (lf 14967005383)) (node (lf 17114783927) (lf 8781325800401094754324) (lf 17114783927) (lf 17114783927))) (node (node (lf 702645114753925252) (lf 1080987063388209163) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16174686381) (lf 1144050653250650164) (lf 16174686381) (lf 16174686381)) (node (lf 17114587355) (lf 8781280757807751200776) (lf 17114587355) (lf 17114587355)) (node (lf 3227927) (lf 8781343815899115896854) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 83569595285528) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325167) (lf 1144042956669141056) (lf 17114325167) (lf 17114325167)) (node (lf 9076843046387410583718) (lf 828755799051681800) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 6494019610548032061466) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 83572212531224) (lf 7674755353052736733222) (lf 13221798021)) (node (lf 15235063971) (lf 1035922479140732972) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 1103464382010146836) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792661942320) (lf 7674539165976971395084) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214731789) (lf 100060658843659) (lf 972888583340490826) (lf 2214731789)) (node (lf 3020251173) (lf 126450682822708) (lf 3020251173) (lf 3020251173)) (node (lf 8120967257) (lf 1103496269726875696) (lf 8120967257) (lf 8120967257)) (node (lf 2007261) (lf 6493992585651732906004) (lf 2007261) (lf 2007261))) (node (node (lf 12282224791) (lf 1144050654123114616) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 1035927976699265078) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025179297) (lf 6124994647185017716744) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195173) (lf 6494019608349008805910) (lf 3195173) (lf 3195173))) (node (node (lf 88521223397517) (lf 8634112137980363456536) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 131948912345172) (lf 13624713411) (lf 13624713411)) (node (lf 16712016103) (lf 909828288926007304) (lf 16712016103) (lf 16712016103)) (node (lf 3514795) (lf 936856484968005658) (lf 3514795) (lf 3514795)))) (node (node (node (lf 684626317392527492) (lf 85770967351324) (lf 8781623050071129653290) (lf 684626317392527492)) (node (lf 10846928735012479320070) (lf 1116987273641459756) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7584096337) (lf 134703328968726) (lf 7584096337) (lf 7584096337)) (node (lf 974947) (lf 8560054939110678544396) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 126450682822667) (lf 8560289158177139441734) (lf 11879587985)) (node (lf 1062944631225090188) (lf 126450682986548) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610379350227) (lf 134703463563334) (lf 122610379350227) (lf 122610379350227)) (node (lf 1148553160883421374) (lf 8781442893991406600212) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 84122774184073) (lf 9150359763266782461976) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 119852807913536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 7453178234893030866952) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 891820488425783318) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 85767544537116) (lf 6375612447) (lf 6375612447)) (node (lf 6912860231) (lf 1117015860944076896) (lf 6912860231) (lf 6912860231)) (node (lf 131407411765419) (lf 7453376393276635529224) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539307) (lf 107764488863776) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 828759099465662500) (lf 1597573)) (node (lf 53328528777241) (lf 1116978477548437532) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979639883) (lf 1103458883646619656) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735787) (lf 6272559594774731063308) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 774698310208405636) (lf 1144008871808172043) (lf 127556503666792) (lf 774698310208405636)) (node (lf 15637880997) (lf 8486511174787770613804) (lf 15637880997) (lf 15637880997)) (node (lf 1531272257522515988) (lf 1103475378200330276) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523817079) (lf 6051207677487115059220) (lf 8523817079) (lf 8523817079))) (node (node (lf 29138736029715) (lf 128649974677515) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 131948912345140) (lf 16040452263) (lf 16040452263)) (node (lf 69825364451359) (lf 5460866824533992112136) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244301) (lf 8781587009179482718228) (lf 3244301) (lf 3244301))) (node (node (lf 7969714099905612644488) (lf 981868287690801176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 434221) (lf 1144037459110920256) (lf 434221) (lf 434221)) (node (lf 108203214782563847118798886) (lf 8781388844198808289288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342663) (lf 7453205266386399789082) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 9060319243) (lf 7305766428382346068006) (lf 1409392645)) (node (lf 1008894837821505688) (lf 1080949679992897564) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 182524299550732) (lf 1103512759717183496) (lf 182524299550732) (lf 182524299550732)) (node (lf 9372026984762366017710) (lf 7674521151578461880332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302667) (lf 126450682724363) (lf 7969903271426765963326) (lf 1302667)) (node (lf 10994736874783047434250) (lf 1008906378532012084) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 999917878626533526) (lf 1103492970520854566) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2039929) (lf 828747003763834900) (lf 2039929) (lf 2039929))) (node (node (lf 85772108734596) (lf 126452897726564) (lf 85772108734596) (lf 85772108734596)) (node (lf 1466419) (lf 1008906378532094006) (lf 1466419) (lf 1466419)) (node (lf 17114587343) (lf 6272559592575707807752) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 6125057705276382412822) (lf 3490073) (lf 3490073))) (node (node (lf 8043492070650799079562) (lf 1116976278525345816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019320927797406) (lf 6711574604) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 62129454243941) (lf 7674611221371986198536) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 7969759136447480545306) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 1035911486239457304) (lf 8560289140584953397286) (lf 188423)) (node (lf 15235113123) (lf 1144008871808237612) (lf 15235113123) (lf 15235113123)) (node (lf 13893198023) (lf 134702523645972) (lf 13893198023) (lf 13893198023)) (node (lf 132507192107185) (lf 828750301761896460) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288473609) (lf 1080963973643681803) (lf 999913479639646288) (lf 3288473609)) (node (lf 26941055082509) (lf 139646432968756) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711950553) (lf 134702926594110) (lf 16711950553) (lf 16711950553)) (node (lf 69826438225983) (lf 882796796362145812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 13745439023113) (lf 702645109048705048) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 9150639002936354357302) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709890896033) (lf 882787999463686152) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 7305703369191469744150) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 9150666008041444212760) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 1117019159478976596) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801099) (lf 1071957875511640072) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 8560181047596826542106) (lf 3424613) (lf 3424613)))) (node (node (node (lf 352267) (lf 94567328546860) (lf 972885283463430192) (lf 352267)) (node (lf 15503515811) (lf 1035922479140929580) (lf 15503515811) (lf 15503515811)) (node (lf 131956429430990) (lf 1103512760656707606) (lf 131956429430990) (lf 131956429430990)) (node (lf 811059) (lf 7969786150348663422988) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 131948912050187) (lf 8191327260602071187536) (lf 1543675923)) (node (lf 3288719399) (lf 139646433132596) (lf 3288719399) (lf 3288719399)) (node (lf 121510733439131) (lf 134705074176094) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 999900282278887444) (lf 3252619) (lf 3252619))) (node (node (lf 101715631349911) (lf 83567984410648) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622839) (lf 128649974677568) (lf 16711622839) (lf 16711622839)) (node (lf 15504007363) (lf 8781343808202534502408) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 1071964473520930838) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 1035913683047710748) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 1053968763756265572) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1062978719843958954) (lf 8560181037701221892104) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3309935) (lf 7674701306558673305632) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 155659) (lf 3457393) (lf 1044942876427747360) (lf 155659)) (node (lf 12819112095) (lf 819740898383806492) (lf 12819112095) (lf 12819112095)) (node (lf 5973270537) (lf 1144042956669141092) (lf 5973270537) (lf 5973270537)) (node (lf 131957302050988) (lf 8560199052099731406856) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1663115) (lf 94563100622859) (lf 7674755358550294872112) (lf 1663115)) (node (lf 15637733541) (lf 1008900880974118956) (lf 15637733541) (lf 15637733541)) (node (lf 131956429430928) (lf 1103509462390210586) (lf 131956429430928) (lf 131956429430928)) (node (lf 2007251) (lf 909834886264209420) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 123151745384459) (lf 8781695136252470034526) (lf 10134659219)) (node (lf 4228243495) (lf 1080983764853276724) (lf 4228243495) (lf 4228243495)) (node (lf 120410684874907) (lf 1103500669249847366) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 972885281584381972) (lf 3482023) (lf 3482023))) (node (node (lf 88520954912905) (lf 1035911484024455192) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819259547) (lf 119853479051328) (lf 12819259547) (lf 12819259547)) (node (lf 195720049893474) (lf 7453205256490795139080) (lf 195720049893474) (lf 195720049893474)) (node (lf 3350935) (lf 7674755344256643710998) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3187075) (lf 7674737337554715590692) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 85768618541084) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129207314768067) (lf 1103472077786349576) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192058031) (lf 7674512144379207122956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 385035) (lf 4295393291) (lf 1044943977549987910) (lf 385035)) (node (lf 15637880969) (lf 1116987273641754668) (lf 15637880969) (lf 15637880969)) (node (lf 14564352151) (lf 1103490771363348516) (lf 14564352151) (lf 14564352151)) (node (lf 7986798647) (lf 882788000268992532) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 119853479051275) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 1117019159478976564) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 140202833862875) (lf 6272523563778688778248) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 6125012669280108625942) (lf 3244303) (lf 3244303))) (node (node (lf 10404098780955983101962) (lf 1080947480969347096) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956079) (lf 139646433263680) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108608413863) (lf 7453232278088559411208) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375437) (lf 6272640667264605274138) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074084997) (lf 774702708119928856) (lf 999906880556613670) (lf 11074084997)) (node (lf 2885984291) (lf 819749693805723692) (lf 2885984291) (lf 2885984291)) (node (lf 7449747535) (lf 1103478675124649996) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 6125012663782550487052) (lf 1974385) (lf 1974385))) (node (node (lf 1695879) (lf 131948911951883) (lf 8560262132181328658494) (lf 1695879)) (node (lf 15772016811) (lf 1116992771199516724) (lf 15772016811) (lf 15772016811)) (node (lf 1777753) (lf 1103478677137915946) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 828750302298767380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256632915856673923078) (lf 1117019160754192486) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1466531) (lf 1116992771199696950) (lf 1466531) (lf 1466531)) (node (lf 1585320401457315920) (lf 7453151213295266594824) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277083) (lf 7969732112650693017622) (lf 3277083) (lf 3277083))) (node (node (lf 1946378261) (lf 8486511163792654336024) (lf 1946378261) (lf 1946378261)) (node (lf 1597507) (lf 1117024657037197388) (lf 1597507) (lf 1597507)) (node (lf 8121032807) (lf 7305703361494888349704) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 7453277323980437848090) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 85770967089180) (lf 7969786166841337839658) (lf 1368199)) (node (lf 10773348927599370608674) (lf 94563637657644) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16040845519) (lf 1103500665894404116) (lf 16040845519) (lf 16040845519)) (node (lf 132507057660081) (lf 8560027917512914272268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731940489) (lf 5637668875) (lf 1044957172494827614) (lf 9731940489)) (node (lf 130303739125925) (lf 128649974612020) (lf 130303739125925) (lf 130303739125925)) (node (lf 1794139) (lf 134704671424600) (lf 1794139) (lf 1794139)) (node (lf 140204310388927) (lf 7969759133148945661972) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143619751945) (lf 8855139800492854706200) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 123151745384512) (lf 101717107859607) (lf 101717107859607)) (node (lf 1013431976446263456) (lf 8781325793804024987656) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244331) (lf 8560081966206000955414) (lf 3244331) (lf 3244331))) (node (node (lf 990879889489084556) (lf 8043555121041219354652) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1614018) (lf 1117024657037197396) (lf 1614018) (lf 1614018)) (node (lf 1630363545429098538) (lf 891820487486259208) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424615) (lf 8560226083593100328986) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 8191291205416773091360) (lf 548883)) (node (lf 14966579355) (lf 85767544635420) (lf 14966579355) (lf 14966579355)) (node (lf 7047094281) (lf 9150639029324633423974) (lf 7047094281) (lf 7047094281)) (node (lf 69826572574823) (lf 8781587002582412951560) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000834017446539126980612) (lf 94567328940076) (lf 8781623053369664536624) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 1116987273641623596) (lf 12416508041) (lf 12416508041)) (node (lf 1794259) (lf 134702523744288) (lf 1794259) (lf 1794259)) (node (lf 2023603) (lf 8560181039900245147660) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 131948912148491) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 1035951066443415604) (lf 11879702695) (lf 11879702695)) (node (lf 990912328639266970) (lf 1103512764146368586) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 7674755343157132083220) (lf 3178761) (lf 3178761))) (node (node (lf 119307280490633) (lf 1143997876691959832) (lf 119307280490633) (lf 119307280490633)) (node (lf 12752142490) (lf 1117012562409111616) (lf 12752142490) (lf 12752142490)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 8560226081394077073430) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3383707) (lf 7305676356389798494246) (lf 1597587)) (node (lf 123705863954585) (lf 1144000075715477532) (lf 123705863954585) (lf 123705863954585)) (node (lf 1053962173196812426) (lf 1103486371437723656) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131407411994831) (lf 5682272791614206427148) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647215) (lf 5637570571) (lf 891820491110137918) (lf 647215)) (node (lf 1044936279761125512) (lf 9371981911925203976236) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16577667271) (lf 1103509463061299236) (lf 16577667271) (lf 16577667271)) (node (lf 16712130743) (lf 7969669061156398088212) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657363) (lf 1144034160575987723) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 1144042956669141044) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101321375) (lf 7674476113383164837896) (lf 15101321375) (lf 15101321375)) (node (lf 3195157) (lf 7674539171474529533974) (lf 3195157) (lf 3195157))) (node (node (lf 10671595675) (lf 1035911484024651800) (lf 10671595675) (lf 10671595675)) (node (lf 12819292335) (lf 1144040757645852736) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266394310) (lf 8560036922513145774088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490125) (lf 7674593216869081333786) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 83571943931928) (lf 7674737338654227218470) (lf 13221601413)) (node (lf 11208532131) (lf 981879282806980652) (lf 11208532131) (lf 11208532131)) (node (lf 6375989319) (lf 1103500665357533196) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 882790198755409932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842271574581133446) (lf 136348770959412) (lf 999907982081507398) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 119852807749684) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120901717) (lf 134703329181744) (lf 8120901717) (lf 8120901717)) (node (lf 9187586568371679461560) (lf 8560009907512451268628) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10671562903) (lf 1144042956669141003) (lf 10671562903) (lf 10671562903)) (node (lf 1387137825643986964) (lf 1116992771199762486) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025212113) (lf 5682272789415183171592) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 7674593214670058078230) (lf 3244321) (lf 3244321))) (node (node (lf 2214830093) (lf 1053925882802765848) (lf 2214830093) (lf 2214830093)) (node (lf 5570650179) (lf 1117015860944044116) (lf 5570650179) (lf 5570650179)) (node (lf 8121098345) (lf 8781442887394336833544) (lf 8121098345) (lf 8121098345)) (node (lf 3408225) (lf 8781442897289941483546) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9731907717) (lf 85766202163211) (lf 7674737340853250474026) (lf 9731907717)) (node (lf 94569074278532) (lf 1035922479140831276) (lf 94569074278532) (lf 94569074278532)) (node (lf 6510223437) (lf 1103473178237517846) (lf 6510223437) (lf 6510223437)) (node (lf 1085498367919390896) (lf 7969741114352389636108) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805715081) (lf 6711410695) (lf 8781587036667273412678) (lf 10805715081)) (node (lf 792728653582860428) (lf 119852807913524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1558297154224275482) (lf 134703329296446) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204243271870) (lf 7305703368091958116372) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10330573015638421454856) (lf 774702703086764056) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 7010591510958326464662) (lf 131948912148544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 6493947543058389352456) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 936849887629803542) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 819740897712701468) (lf 2214846491) (lf 2214846491)) (node (lf 13222035588) (lf 1053962166686482522) (lf 13222035588) (lf 13222035588)) (node (lf 131407546245347) (lf 999906878543347720) (lf 131407546245347) (lf 131407546245347)) (node (lf 3441003) (lf 882796797167452192) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 7453250307880231714852) (lf 1138821)) (node (lf 1318945) (lf 1035913683047809052) (lf 1318945) (lf 1318945)) (node (lf 1477237858288402440) (lf 9150666053121420951658) (lf 1477237858288402440) (lf 1477237858288402440)) (node (lf 110621361578709332567638062) (lf 5534689831825006821388) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 95118293049477) (lf 1080958476085461003) (lf 114362364133456) (lf 95118293049477)) (node (lf 11879620745) (lf 8634058105779951190060) (lf 11879620745) (lf 11879620745)) (node (lf 14698569875) (lf 1103509462792863776) (lf 14698569875) (lf 14698569875)) (node (lf 1108019663920054450) (lf 8781587004781436207116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161240211) (lf 136348770959436) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 1144037459110920244) (lf 12819226795) (lf 12819226795)) (node (lf 15101304989) (lf 1103512765085892696) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 7969930269934786052116) (lf 3293449) (lf 3293449))) (node (node (lf 119309428072601) (lf 8633895965198249279512) (lf 119309428072601) (lf 119309428072601)) (node (lf 532533) (lf 1053965465221333056) (lf 532533) (lf 532533)) (node (lf 61029808365607) (lf 7674584199774221926408) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227975) (lf 828750302701420570) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3506559) (lf 7674638259462424887334) (lf 872488965)) (node (lf 123705863905425) (lf 8855446047466539712540) (lf 123705863905425) (lf 123705863905425)) (node (lf 1495239061920104460) (lf 1103496267042521096) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773452495) (lf 6493929530858903093260) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302673) (lf 123151745187851) (lf 1044942878441013310) (lf 1302673)) (node (lf 10994466657705893576714) (lf 100059853537332) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16577716423) (lf 1103486373450989606) (lf 16577716423) (lf 16577716423)) (node (lf 2023655) (lf 6051225691885624573972) (lf 2023655) (lf 2023655))) (node (node (lf 85772108734610) (lf 1117015861950873696) (lf 85772108734610) (lf 85772108734610)) (node (lf 132503030833297) (lf 100060658925622) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967070879) (lf 5534689829625983565832) (lf 14967070879) (lf 14967070879)) (node (lf 3277079) (lf 828750302432985110) (lf 3277079) (lf 3277079))) (node (node (lf 14698127515) (lf 1035911484024717336) (lf 14698127515) (lf 14698127515)) (node (lf 17114325151) (lf 1117024657037197376) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266164902) (lf 882798994580127752) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 882798995788087322) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7231862348606289805445) (lf 981868290710913048) (lf 7969903258232626429990) (lf 7231862348606289805445)) (node (lf 11476983971) (lf 1053936877918650412) (lf 11476983971) (lf 11476983971)) (node (lf 14027448519) (lf 1103472078591655956) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792259289136) (lf 7969687071156861091852) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 3288473613) (lf 1008906378532012043) (lf 999910181104762954) (lf 3288473613)) (node (lf 24741897609229) (lf 128649974513716) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510288921) (lf 1103500667773452336) (lf 6510288921) (lf 6510288921)) (node (lf 1941725) (lf 7674584206371291693076) (lf 1941725) (lf 1941725))) (node (node (lf 6715326495144419672198) (lf 6346382606463792283672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 1116992771199893558) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025113761) (lf 6272568599774962565128) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 7674611229068567592982) (lf 3227941) (lf 3227941))) (node (node (lf 121506840682651) (lf 8855473066865280729112) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161584323) (lf 136347495727188) (lf 14161584323) (lf 14161584323)) (node (lf 16712081641) (lf 936849886690279432) (lf 16712081641) (lf 16712081641)) (node (lf 3539297) (lf 1044942876025094170) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1138699) (lf 85771235786780) (lf 107764488994864) (lf 1138699)) (node (lf 10847144907794593103878) (lf 1144008871808335916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510223377) (lf 1103490770423824406) (lf 6510223377) (lf 6510223377)) (node (lf 974931) (lf 8781415867995595816972) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 126453166161984) (lf 8781650087062056714310) (lf 14027071633)) (node (lf 1062946280693858444) (lf 128649974677556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610379350219) (lf 134703731998794) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 107764488765460) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 9371720692151699734552) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 123151745450048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913024035) (lf 7674539163777948139528) (lf 6913024035) (lf 6913024035)) (node (lf 3326257) (lf 936856484699570198) (lf 3326257) (lf 3326257))) (node (node (lf 2080595991) (lf 981870486713958428) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 9150639026026098540640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071986469458690250) (lf 7674737322161552801800) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3162479) (lf 936849888300892192) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 7453277329477995986980) (lf 1138823)) (node (lf 53330676293661) (lf 1144000075715313692) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 1103463281693196296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090831) (lf 828743704692031500) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 774704907479523466) (lf 1144008872681259052) (lf 130855038550126) (lf 774704907479523466)) (node (lf 15637717129) (lf 8634085127377715462188) (lf 15637717129) (lf 15637717129)) (node (lf 186922681647124) (lf 1103478676735262756) (lf 186922681647124) (lf 186922681647124)) (node (lf 8121147495) (lf 6124994653782087483412) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122323) (lf 136348502523988) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 136347495727156) (lf 16040583343) (lf 16040583343)) (node (lf 12913153249393756454942) (lf 5534653800828964536328) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260685) (lf 8560262109091584475156) (lf 3260685) (lf 3260685))) (node (node (lf 7969822190145161576596) (lf 1008889885857677336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 434205) (lf 126450683117632) (lf 434205) (lf 434205)) (node (lf 128108608643271) (lf 6272640657369000624136) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408201) (lf 6125057707475405668378) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 136348502523915) (lf 8560145025396877279270) (lf 2483134469)) (node (lf 1008894837821505680) (lf 1116978477548732444) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1695823) (lf 1103469879031496716) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 7969669056758351577100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433739) (lf 126453166161972) (lf 7969930293024530235454) (lf 1433739)) (node (lf 11745468587) (lf 100062269456436) (lf 11745468587) (lf 11745468587)) (node (lf 1108007568621060246) (lf 1103500667102363686) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1693419988264484952) (lf 882790199292280852) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1237015) (lf 131948912345099) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 100062269538358) (lf 3691421747) (lf 3691421747)) (node (lf 17114587295) (lf 6493920521460625080328) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 6272631657866327261206) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 1143997876692221976) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 136347495596108) (lf 4362592305) (lf 4362592305)) (node (lf 66527500755045) (lf 7969759126551875895304) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 8191120065332397817882) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 1053925884748972056) (lf 8781650069469870669862) (lf 319495)) (node (lf 8338730055520019054755) (lf 819749694476828716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972619) (lf 1103486372243030036) (lf 14966972619) (lf 14966972619)) (node (lf 132507192074449) (lf 882793497290342412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957257) (lf 1116992772475125814) (lf 1044949475913433168) (lf 5435957257)) (node (lf 3288702989) (lf 5637767220) (lf 3288702989) (lf 3288702989)) (node (lf 15101272217) (lf 16443277496) (lf 15101272217) (lf 15101272217)) (node (lf 1720444884563640414) (lf 7674593213570546450452) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48929945346069) (lf 702645110390882328) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503480342) (lf 9150666024534118629430) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709622460577) (lf 7305586267904576503816) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 7453277321781414592534) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682645) (lf 9372062965723380514840) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 1144040757645852756) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801067) (lf 882809989696569352) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457381) (lf 7674755346455666966554) (lf 3457381) (lf 3457381)))) (node (node (node (lf 614411) (lf 819749699241558060) (lf 999906881227702320) (lf 614411)) (node (lf 15503646887) (lf 1053936877918847020) (lf 15503646887) (lf 15503646887)) (node (lf 123159329751184) (lf 1103473178505953306) (lf 123159329751184) (lf 123159329751184)) (node (lf 679987) (lf 8560081960708442816524) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 136347495432203) (lf 8560262142076933308496) (lf 1812111379)) (node (lf 4228259887) (lf 1008926169741606964) (lf 4228259887) (lf 4228259887)) (node (lf 121510733373595) (lf 134705745264744) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 7674701299961603538964) (lf 3260675) (lf 3260675))) (node (node (lf 119307817394327) (lf 83568521281560) (lf 119307817394327) (lf 119307817394327)) (node (lf 136901614297241) (lf 131948912214080) (lf 136901614297241) (lf 136901614297241)) (node (lf 15504007331) (lf 6493974564656153624584) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 7674737329858134196246) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 1053928081825628188) (lf 6375596055) (lf 6375596055)) (node (lf 5973352519) (lf 1080990361923141732) (lf 5973352519) (lf 5973352519)) (node (lf 1071985919098699946) (lf 8781541966586139164680) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3342703) (lf 891820489096871968) (lf 3342703) (lf 3342703)))))))
set_option maxRecDepth 524288 in
private def p32005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8e41787e28f0f1e1c3ff47cb8f0e1f2a3e4c7c90ff91f1e3fd87c68ea31fec3a846f990521be23aac8290ea91a0640b8680901b2054340479390261a02382c80d0d010f463c983d080271c1400946ff8dfe004a37cc6f900251bde37b8012a3a3036c02d91d0a33b040402e919ca42307bc90851bd840e46f28aac08522a90c560428314a26b1a6489a512f81ee44ba214c0870851028604080a0813b020404e442b810e10aa217c087085d0a0603382808597021416546c98d321b221fec06907f9055e03281568133020404c409f8102027a365c6990d951b3e34c86ce8d9b1a6436641178106045a0dec083037947560bb91d4a2bf1aac8af5133809244ca885c0672215485618f91c0a4270194102817d02ad47468e8806ca42301ec07f81c1034d483e2c080328e6b037439a520d8c0219ca905c0e90137020404d51818086018c8c0520981ee1212903c541240b123c28752038c060bca8e5c61d0de51d1e8e587468f0b1f243c252018e321d0641387408ec301e406b82dd007e022a380c0130e021d828ffc0fd02b6050a8fec03107dd052e2e9866c8233052c08c51fb8092447a13bc05f04ed01d603180748e5317148a940b18e5202c237dc0130df6022a8fcc0f908ae033a8fbc0f923eb116406746fb8df61c728f9c331019d47c63a187948fcb203c3f251ef8f2a1e9641487a4a3db021418680ce885b021c2164337866e033a218c087086147ae033830f019d07e60fc807b23d50c9613283970649464e1aa9192a3d704041aa86fca3d300dc04751e78e261d9a8dac03705a646d404551e581da0bda8e4c05b0076091c8e482bc8e5b1cb405846fb90321bea8f1c05b02c20512391c7230161461e8c38276901f20ac4078680a3c301440c88132a3bf016c01d806ca3bb058406d82fd2325476e02d8806a35316b4262432b87820caa8c9c05b23521f243b08275001a000c8c951a980b61c5c39c91a8a3b346843a25197802602c48cb86f88ed71f243b551d784a20bca8eac107237d1e763c3879ca36b46d405847258e4a02c28ccc0b12332069a8e9c3130cd547463b88224a39f1c4c38e42b780fa0ada8e6d1a10e9d472e3fd8768a3731dac3e4872085d7020407582eb237147263b580130e031f24380517d8916134c8be47098e121ee28e3c69d0d81471641887bf90561efa40fc821103d1cae39580b08f6720ac3d951c38b7e4472416c82f105a45d28e0c45b019d46fe032821106ca055a8dec19301de08e23b1c8270ec51d7640c875c8ee31d3c389c8190e251cd602f91bc8dfb017437e472781ee157c12046fd81621c9c37e873502911d963b28771064d46f601c806c8e3720a438d5183a3060c9a8ddd1110fb14636340918d0fb146e60268098a36f20a43b251ad80be46b28dac723104e1c628d9c043008a07a28d8c72701611e5e40c8796a35f1d843e4879aa35b092413b51ab87920fda0c3c045030d46a603680010285469e0458325234b1c6c3b8c8290ee1468e0438455019d1dd63ba80b0a343206439a47758e6a206439347038e061dd2398c8270e61467e02e803b01b60584403c06d0162201c387518f8ff61d1a1d6c3ad06491d668c78758a33b07dc0a1519b904e1d623a1c8290e8546663a1919790521c923a5c0e1044a02c4403874aa32b02c439386fd0e6a051239bc7370ff61d7a8c9c14300da4646398918f904e1c3a397c8290e5d4636417880ca3171c0c3b0518990621fb641587eca30f1d8405887030e554616192918381621dbc403c8270e451c1e3838806a303039c03a514f8d3a1b8488986bea22f1a7488b47818c461bba385c4d508ea173c8a7425b8e161e0212cc25904b61a5a8bfc4750a8d45f624e917b8f721b0c384c70910491c36386882ca2f305441ba51778d3e171c35f51758d3a1b8a3bcc82b0ef11c36386881b0d8545ce34c85d70d95457e34c915ea2e31a74361516f8f6a12728b6c6a50dc545ae3e68548a2d3151c8b3c7b310561f3a408c8110d011ed641087b4a2cb1aa4377473d8e121cf28b1c7b10f7b20bc3de51618f7a20bc40d515f8ba21b228aec6810f822084408515b871e0e441a382caa2b31a5c8abc02d005e16128aac25d06320b2a18ac3150595454e36f865122a320b44178800a29f1afc243c547103e20843e8447d88fa02ec243514d803200bc1f4425384a609441c9514b810a094418b82ca89870f6c2614df7810e11741ed84308f071e0c70484011bf11e0e8a48e0d080a37da1d6c759104e1dba194c2ff06520eb43b788270f05452620583ff1bf9061e03180ef030e01d23ccc7990b4b1fec39b459f87fa167c2d28696a28f02141c951458182031c019425584a6095434b51438d5a1b228a0c6c7227f065c272513d81de08140bd8238a27719ac33983132273119c06751378d161a4425f51358d561b3a899c0ef00c6065403a42438316139211ec243016e08f2368c6990da144c634c86a90d9944be2ab8459090944b607a833aa2570c4c32144c3810e117421444bd89861a3425e51298aba1b62893c54f0db1449622b912380d20f4c1fe51218412155c22c8540a23f018c0798074a23b1b042c4911b903a1f6e41587daa233106c27951178d824456370911390364446417882c822f045c0de510f8d421b0a886c3230cad442e12b83150501442623884751781) (ReplayFast.packedGroup 6 0x373c6d9807b038a03fc0fb805d088e0c148cc5329881a39ec7b08fc9264f03f40e291dd83ee47743a281a6a64b01540195323848e0b5c15b53219a7e3bcc2068ef0a63f064c97f4eeb898e05640b28eeb1a7e4bfe1c186ad054e1b228d2c57d0d721a5a15cc2fb048e0b3c15c4eb188660b740478eafa34a0c9a754c45d25fd1dd67578eb109523aa20a3c1f10eea051a98ec5e726370e8c15a838ca6331f1441b87c30fe218342f293178cea1b7a98ac38724cd4c4e1a0838ca623444436f530f8ada1622986c54926171f4c41b53098f6a20ca983c4e30a2e158a09ec48f0a1504de09e8019026d4c1630686e0a6070c5c1de53018c021b6297fc3db07f94bf635686cca5f7161c97cc7d50fdd0fc602983ea87cf0f9c00e83f0a5ef013c1f852f58f861eb421d52f38a361522978c7b30fb6161c33d849aa5df06dc0f452ed8d760dca971d2e30bd14bae3f885eaa5d30b141c952e7898e15822f4c60d0bd14b9634486d8a5c71fac3d352e18f9e151a96fc51b09e14b76245916fa2de1f0296dc6030db14b6640e86c2a5af145496ac1b70a154b4e111854ca5a311a42a34337865e0cda967c6830db14b363158629019e4b2423d8564a59718ac06752c9846a08b406752c78b9e1b02960c7f30f5e4b02962c7e50ac94b0e35986f0a58311c421c52bf8d0a17da95ec2c50bf14aee0c881e491eb0b141c648bd917a0e5c47a52b986324ade12882caa56b01fc03c92aea56701fc03e92a6a563207c3f752af88e610e2374c6e9071d4ab63e092ab903e1b0a954c45908f6033a953c56f0bd54a9624584f2a0ab017c3cd8797231646c400482768fcb020407480ce8e9b1f942ce4225844a1d340455041881a415482080ed009e026a951c197081a3cc2934c0f724d14a8638d8794a53f037c06980dd1cf54a7610480f723e91e6602e88190f32052294dc57b0bed3a4e28b81ea9d173a4c2cc8e8a9cc74a6c6c380d31cc54a6e06d80d51a594a66021809aa52f0c4c331845b0c7d4a562818116a48b0c0c1249244a3ff0374181824923fd4a4e24785130a4614228f4c303049247a2910c71b236e4882915c2cf048e48aa948c20704814a3e2ac86d8a41f160c90745ab8b5216ac34b4f119e2205740b58f889e233aac0b28f10a4b307ec92c528d86220cea945c52d0ac14a26103823886d30d841b483dd87be0f7434b47c78f8e1482943c1e10db14a1622b83fca5071f9c3e084eca50318a4376527f891613b293ec069019d49ee12291df0eb209d293cc4471d2549de0328211019d49d62ab8240a4e71acc29686f0a4e3084c0ab526f8c0249b630e85fa8ccf199c36c526b819a11fa894c0f508fe12043339128a4d3155c11f5267877a0d041c952658c0a0bd2931c311042a47da89cc215227149860788074a4bf190c320925d8af617f292dc61f019d4966227882aa42b08440329214a4af163c1fe474d8e361d32928c46724a11e4e17e85930c9618521e8c3d10f2544e618f9138a4ab15ec2da52538c0217f23b8c771044d49463759226a3f30b5c8fc524f85a647a2926c06d0e1e1cc49175237a46e01b2925c1450b4a1bfa924c45708fd491e33286d8a437486c38752458e6a1c3c3b19240a4871a6436c51cda39a0512913c31f0c8547660a291d903513c4e21f8f0f088a111c7898f15042a489a920c2d1057148fe1248763057948f606e873500da00dc71251ff85a600dc8ff4747834e1d1c15e523b85da1b6291cc465224548de38787310289482e06e82fb059e482a91ac6990705489602380748083092417d82cf00820ae43b38757244948ce35986eca46308440838156a45f07dc0808144a45b15b488e522b85f61d9415c52298dd60c7c1de5227863e033a912c34d04c9488e3de84eca443022c00182b8a43f000c90ec71300d9486e3988808a43303b404e521787a60fb2905c247007647fe15c91e700d947e601f824723d3022c8f1d1b9057147768d0814487b3464403643d787b20f5c34b51c9809a0bb404e519d80da46448ce51aba37e04441c951a78d6614b4376519f8fa6151a417c0d7007e0b74417518781ee11fa89ec0d705fa00fc12282dd04ea1d6c38d808b037e44f28a4c75f0b4a05228a3c04b03ba482a1bbc6bb06f10dbe1b7868f06ed450e0808148905f01e48d3482b80be461a2cfc0690b3d20a60228074904f01f48e4482183e2467a195c2ff065507e618381f89033112c8d548178d32450a3c1c5bb0f0520560419146902707c48ff481180d247e2404c1f123c51ffe0f891dc8ffb01e48f447fb881a4522036c05b00d9069e03d81a684eb017c13a408f80f2023a15cc07d057106a603d81a8835b01ec0d6408b80f2022a210c07f08410fde03083f684f7017c13d427980be09e20a4c05d0291051602e8144828f01740a3414380ba050a20fc07f083d023603c808c812301e404847f788e610d215ec07d0579108e03f8422857701f415d41ab80f606aa3f3c82110211f7641087e68eff20843bf47d590421f723d4c82b0f511d5e40c87568e47209c39146f7904e1bda3d1c8270fed1e4641387a28f1f1e443c7477b8f221dea39fc7910e7d1f4e3ea87d28f8b1f543e247b98faa1ee23d7c7d50f5d0f4640483d08fe320243f847e990121fa23d6c8090f591e8640487a08fbf20243ef4705905e1c123f5c82f0fd5)) (q (ReplayFast.packedGroup 6 0xc6c17c87390f9246dc8d087931b9236ec6d38249076a0adc12a82cf1b291e4e034820708c61f94188831b05f207dc03d805d0ece0d4491481930f2636846d98dcf1b2f09242f082bc8f2701a410384630fca0c6c17c87672452064c70c91b101ca391c6d48dbd1c1e178415c87931b2e0a747064e4780d2081c23187e5076a448270cc20708c601a43b39229089a10742208e0f1b860ae478a8d9c8ecf021418b80ce8e5f056408081f700f61cbc0df91dc8ecb0374036472f840e48a411f92690a5a0ef417c831b06221cbc73e8e7b081a34a2397c1450b4a1c543978d351a5e039473b472fa53e3f8c39a8e6f081a39b21e8c041040e1a540cb868f02fa12fc05684c100d2118c0c4819302b20f4418d87e51d850f461c28351040e0e1c914806908c605641e885df0eca0c4476145df8a4608fc24cc51503d10f461a38349070a081c1c3922900d2118c04087e506220ed412a8767006a013c7e28d7100d2118c3f282f902b203741e8919904661264036870f0ec63edc12482b7059a027a24ccfa71f663eb47cf85e124150f467a285db1f560f449228fb687a33ae49058eb6825b3afc7db8fab248a3f6403e803901fa01742ef85e11f5a3f8439a835704921c3c38886f70e5e04b424c83d08ecb39247258e191a42396c723876524893b0e1a8820724521a4c1de80cf0a5a0e141c38087047e17fc0df8ec31e1f03f40808e189d87021c8ee8e491cb61ff4729404186a2081c34a81970d1e05f425f9229015a1304034846303121a4c02081051e1e390c71b8311019e0e147614f0f815a1a3c34a819702fa130403484bf08c6064c10387e50622356478780df1ec21a040278f5a8d03081c2ab86810d121b6404e860509053c5610386810d12013491d921884ab013434486950d1e0954040820706921d9a787c17d03261a3c34a8197098201a410384bf08c61f941888d5900720c5c7aa831b1e960be40ac83871e563a7e07f85968d0315440f0823e8b2f01f4124805f00da1c3c8cd86f7235a0f1c92b4105840e3a8c70b83110fc901061a882070d2a065c347817d097e48a405684c100d2118c0c4819302b21a2419e83a31e1e0be418d831700823a7c70b8ea11a6e3ad406e8597047e15441c381048b2f0d4410392291d6a118c344833d074607540f081059d3604142cb86d8820b01b408287108b2f00ec8e48e9c820b01f4124805f00da1c3c8cd91ad0b1e1a9c2cb835d0efa203c08286f9078e0ff2020c351015a01021e7c3d3009e0fba12dc03900b61cd4124870f0e221d8c8cd872f235a1a9c1ae825b248201f42ed85751bee3c542f08f350d0203fc1e786f69e2b3cb47c4868101fe1264096404182fa1a540cb868f097e081c91480409e1f081c9148693070a3c3a020c34706920e1c1c2868f0d2a065c0be84c100d212fc23181890326056434982071e1e02fc17c831b076a3c540208d571e523d2407f8f430e6a08fc2a0870f037e139c3a081aa9e873d642ab840d1ead010634a868f097e13043b381591e8601023b3c06908c600cc1ed91990466026a020c68f0d2a130425f84630d2601347be87670ed21c4c8c792012332155c7a88d550082354a900c4631e8a17e430186010986027c2738523037e120c7a88d4f01fe06aa7a8c7351e9e10347a84f7d857a0ae41248f3c9e871a3c34a84c1097e118c0ac85db1e8a4664119809b013e013c02682cd1efa35847a18f4d048e4ca27bec5e11ef9466611f81e1240d3d1623183db08553c5668f8e431c6a38cc39a82490e1e1d8c15e85db0bc238ec6fb84f70a4607a411f4f0f840e1f940678e431d8738d404385ff1c761ff62f088fb072e2312056c695032e1a3c0be84bf0a3213040c4819302b2081c1a880b30172034407b80e901ea0ef436d85350dd60e141c38349068e466405687fd1c2e38d468f8e3d1c860bec900864d088e1c3c3d186170bb617846fb8e3a8ffb0fcc0348ec3007a1ff47ab8f2f05f60b4c0e2808b0e323ddc3b183d3264600cc02a8f448ffb1ff47ac840d1aad1ff601e82fb05a61ff415d87670ed61c4c390806d011607146a747fd85a6176c6fb87fd1ace17846b047fd807a01b4388871b0ffa022c21981c51e593b0e3ba8ead081a34da056c0ad1fc601e478a8ee51d863c7417d82d303ee04040a290730e6611348db93211e1d3c5603c8f151d723ba40fb8101060239da78ac07905f60b4c78a8ec5081a34e278ac1f7020205148398733088e11048db8f1526430aec2ed8df69fc738747168e191c4e01f417d81f7020239de2239072815b03f40568fe31cee39cc7248301088e01ec0fb90729fc703f403e82fb1fc607dc0a290730b4a1c549008d2f088e34d2900c03900d93f8e17d8d211caa396c01c806d0c9a111c38787a30c2e1d962ed85e11bee394a056c0ad1fc64c9c6b68d7d05f60b4c3268765232b4c8c15b8d6904920a146b5507380ba46527f1c03d01fa36f49008d76815b00f407e80ad26423f8c8399201838a07dc16981a72402022a990d3271fd23eec990830105a60924994c73523cf479c15b53219f5e0a442088fe6815b00f407e806d0e1e1c5c3988703028a02b40fb840d1f793fae12482b69f7b3fac7de864d05a60c9a8ccd3212656016c994908f1ec6419c73e908b1f96111c18280fd00fa07140fb9198a65735bc6948dcb1ab2) (ReplayFast.packedGroup 6 0x148c2a882a3053a175c26185ff0db20bbc303409186a2010404782550d261a3c19e8695040e090411e80b901a203dc07a81bf077a0e141a48347242606ac21084991b8a034416982fb012202b415b93230e3209243a085771aa60a146aa449981a206fc1a880b9077a06ac2108499006a015404687190ec61d042bb8d591aa60bec991457783ee04040d34499816602d406881bf06a202e41de8383035610840d2808900660f541e984c1098a1b1c9148535027219c42ff85af03d21b5c1798499265634fa24cc2d305f602b453e8a7914f62a0453f82b70aee1a9c30585c5091609243a644219aae36cc0fb8101034e463c38f8091011a0b3416e803504de36320d5c1bf017602d405981a5011206ac6de84331b7636dc1ea80330852014c24c41ab817210840d582fb06060c146d08dcf05021bac8d4442185a60b5c6e58d8f086637246e283d5083b01541f441ab81a202ec05682b70576003400185db01161c643a081ab034e139c20d81f7085a3582056c0d10ed21dac8c78721011600d4000803d034e07dc09c8d36811f095410380ad011e090411e80b3016a034407b80f5037e0e141c38349068e35b46bb8d6f08660b4c17d8d751ae246541ea876b00661c8401a808a811f09543478695011d095610380ef263e090426e8382815b1a3c34a80ad011f023c1c2838723560e0c26e84c0815b081c120823d01a203d40df8385070e35b46b782d305f602448dc9194811f1a3c34a8207070a0e1c6b691ab0706137425f86c92452148c2ab82a3053a35f42618d771ade35a41828d7501b2193401f8eb080831a3c34a820706a2064c0cb818902fa12fc260846300d202b491483870ece0104044841d0986177c2108d751a7235b46be803d060a178412a87fd06360c446b58d6f0492035c16991e3011d0956231843304aa35da210c1590326065c0c4817d0d2a1a3c25f84c1015a0d441039229070e0104044841d0986177c3ba820708c601a43b3835124521dfc21093271a8d108699381f70202051439987a5236e34f46a683050bc21134210477f88c64c9c6a3843304aa35223bac20708c601a43b38d611a6e359c6ab8d4f007a071434082551ac51a0622685e1060a0364219808d0e321d8c3c884218842004415e45df8d1e1a540cb817d09820d4425f80ad03120e1c0208089083a130c1f9851902b200dc06986810bbe1dfc3c584330eea01b23c5c40d1f111dd6388871b01a600dc04681c5081a1dd23bfc351015a010434085df040e1a540cb868f02fa12fc260846300d21d9c0c483870112107445583bd0a5a1dfc3c9823e8eff081c0568695032e1a3c0be84bf09821a0403484630ece1a243bf8f5522523d5a3bfc207015a1a540cb868f02fa12fc1a884c1070e01040c48089083a1a042ef88ab077a14b411f81bf00d2118c06792290ece1a4c26185ff067a085c1d188e306b21dfc3c588fb1c1e17847af82891e99383e7b482891ea523ee1e288fa91c7238c3478695098212fc23186891c1e3d7c8948f869c1f1a242f08f6922523e42471c0d3006e0b648f448ab81a600dc1a882072452118c034876702fa06240cb8159067a0e8c17c831b062222ac7518f4b1d3e3d52455c15911561e4c93448ab9d5a3d5c7a781c504b51e4e069803702b206fc3c9921d0e391e4e069803708c6022c16982551ead177e3478695032e05f42608207097e118c034876703120e1c044841d098605642ef817d070e4a8a340c04101a600dc103868f0d2a065c0be84c1097e118c03480ad0ece0d441c39229031205641e886810f2610cc3fe82f9062201b438b8703081a3ef47e547fd8d2a065c347817d097e081c260806908c6033c471839711551e4e1e8838701121074261840d1fc11a061a88159032e062434a868f02fa12fc26080ad00820f44103846300d21d9c1c38089083a130c2efc5df0d011cbe8e7808a8d03081c914823f24d214b47ef8fbb1fd20ef42f0831b06223ebc8ff8fc88bbf081c914846300d21d9c34984c30bfe08cc2a083b5019e11fc7ef8fbb0ffa3fa220ec2070bbd0f4601b80d3249909562ab847e8083081c3478695032e05f426084bf08c601a4056876706a20e1c91481890326056402083d100f607dc08081450e661ce48db87430f921cbc3f282f9035a139c3c982551c321a0470780dd20e6113420e8ee91e3a0ae478a8eda9c1f01a410384630fca0c4417c876724523bd47718ef1089a17842ab91210db6185c32384828d030564034820708c61f9417c8e19062205142d287150e72462c70787351c8e1a0483d4e1981be11048394681809e0f4c034820708c61f9418882f90ece1a0483292572359383e01c8069040e118c3f2831106360be40ac8145234201749148e0f009e386481c844d2362037c34090369c3305142d287150ec9383e81a904b01ba113483942558f261a3c34a819702fa13041a88207097e118c03480ad0ece0f4402081f7020205640a287330e8606b4273818903260e1c397820708c601a426187e506220c6c17c808102b204040fb81450b4a1c5403d83b523ba095489081bf1c3203748398f130e6a383c82b4e19a03e421c06f91de9c1f1cd4820479386a2081c34a81970d1e05f425f84c108c601a4056876707a201040fb810102b205143998743035a139c261818903260e1c39787e50622))) (q (q (ReplayFast.packedGroup 6 0xf4678883d102ba05ac7c985e11eb10f461e881651d42178475a43d19dce178479042bb896a0aec24c8037007238a40b28e1685770f441ac815f1a3e355c01e82ba87a30f446a28d1d1a7a35346a48d3b000a110c06b82d30b320fdc91087948933165c24c81650aed165e0ae816b0b2d12d64ed89c3132e45b48e284ee86bf10a42ff408d8d5a090426e86cd242608e428b835f0ac212d404645979c7e0aec7ac45779c2e0aec75044999c520aec773444182ba05ac7b142bb81ae0b4c04591b905750f4668e8d3d1a76035c124924e86bf090435684dd0d92155c25f84910baa0ff21accd311b56384c6df8e0301ae00f416985e123d10c161da852d0dda158425e845b24f904b6103824109ba1ab411c8517010a0c5c1de852d0dda158490a812d04b701a425e412d8d5a081c120876709ba14b425e810588ca1bb2056c3590cf20d7a047c4a907be1bb42d483fc811b1ab434c869709821b241ef859e8083081c1a883a30d2a0cf43478041070a0e1c1a48383242602b4047812d011a08e412081bf0a2e137425f84c10d92118c914852d0a46155c261829d052217541de83fd05f200741e3813903d20224082825b020215dc8ee84990e9205947738ee11db21dac12482cf056d096e06e855704b63ab47508eb51d3a3aac15ec64d0bc248aa12dc07b01fe096c788816b1eb23e4c7a385e1104d096e01c855700b63d447a1870f04b61bdc1238f3c820b01a415e80df060a3d540828f4b1ec600e407f816b0b2d0c1608091dd0932059477942bd9ec21264778408d80f6016c34a868f07060d2490980ad068e0e1c1c282550d26081c05980b5017202ec06880f701d20ef418282bd07a248a42968535047a06fc0468f61206e423483281f7020215dc18182490e8a463c05887470eba184c8d6408d888204042bb91dd0932463c0b2871f0bbe12a42618e7d211200dc219808c8bbf130436382ad0356100c77744419eaa38dc7b480370d023d7c26184031eb90f4603d84bf098a1bb426e86c7047a0ab40df81ab03d21b5c28a8673098617f431f858f07f200cc02a83d10bbe3d547a58f5f1eca0c0c124844103f620aa2efc4991dd90f4673d8f6107a23bc2182c3bd0d1e1a5414082910d920c1426285ad0dd90c16349868f245212a42d742bd8706081c05c83bd0db603a407b80d10176484c0568719245214b429a823d037e0af42ef81f70609177e7a78e3d1eae0bf4389446b85a6177a182c05b0aee12648c7871f08d600dc182446b8aee1d143ae918f020201ec74b8e6d1ce61d0412491ad0162184c3a3430581160b4c16e8ee50356406215ec1bf00f6016c15e8037060a07dc2bb918f0e861c7c046808b08d60b4c39282fd060240ca182c30509521b242ea83fd07a610347bc430589821b1c20784031f090af60df805b060a1c840fb82bd0986130436381ab05591c86390874100f646c4392875d0e8615dc71a8e331c860af48d684c30b3238e2390c443088e1c842618e908e830bec17e8e688e43110493c4305837e07a436b85f9085a0af42bb84990e9238b470e8e1b1c4a1dac1828d96857b38d47198e431c760bec12484470c9a178415e86170f0e1db224cc0ff09311c661c1820701720ef407480f7017602d40599213015a12fc26286ed09ba1b1c11e82ad037e06ac0f486d70a2a19cc26185fd0c7e163c1fc803300aa1c6420787211c823c3c24c8e2a8e433c2c1e88f7a8e331c647bb857707a21d147728edf0eba0bec8d643d182ba0f4238cce3d1e1e389c24cc15d23b906ae0288138825b023c1a886950d1e01041c18349242602b41a38387070a081c0968241047a02e406880f701d206fc1de81ab097e131437686c70842126438c8faf081e3ec238cc05b05fa1c642078fed1cb23ccc7e081ff088a01e48da471985fa39547dd8713806e0b4c12485df811646e415b44218b5a0a020d5c3bd245214d40d586c70952108224ccfc9081e3f32210c4211fba100c7f34421881e10247ed41ab89821b24261829d052210840d58e4b1f8e3ed47d48fcf1f460c0c2f091f8835706ac17d82fd1f4d06ae24c8e491f863eec7d08fb9006e06aa24cc5df006e12622efce5b1cae394c72285e102ca482a24cc2d301161c7438c87130ec601b499181651f4910867178f2d1e6a3ca47958f2f1e4a00dc18281ab8c9a3ac2096c08f06a21a54347804107060d2490980ad070e0e1419e82070746137425f84c10d92118c914852d0a460a442ea84c3077a0ff405c82f9003a0f4c11c81bf027204b47988e9b1e523cac793816b04b504b61f981ab1d8a3aec0b2812c83570fcc0ae812d1f89023e1a886950d1e01041c18349242602b41c38255040e023c0488d2101d2090426e84c1079e35c2056c20701ea0c4412083bd09ba14b425f409180f609543478695040e0e141a48091048208f406880f701d206fc68f8d291a4e34bc02e81f70aee0bec8c780b1088a111c69992291a6902461c181a5040e137425f86c90982118c914852d0a46154414e85d509860ef41fe80b905f200741e98239037e04e40f480911aba04048ee85770e921dac04e80ad059a057c69e8d4d1a8e178415d40ad9c2636646df8e030bc20ae2048cd591b9a34fc080815f23b9023e02086930d1e1a2434a820706a2022404781a501220e148d5838309ba12fc36484c12452) (ReplayFast.packedGroup 6 0x100c750484987ea212406180b502b2090401080151d723adc75d815b027201a40318d4b08023512761c37d1ca93af68b384a09d7701a403280631aca10046af4eb980d2019420784031f0a05848054eb780d2018c6c584011b09212672c838110913ad635486ca9d6315b42c34eab90b23a9623788509d4701a475184031e013a8e0318d429d1701940318e8a9d430fb46e84e9f80c6374274ec40321253a6e012801507d939a609384a090c31da473483f5018602d41208063004a005435686c90bae218474b83ed1bd93a5e034806508063e040b0900890c3216423a88609cd31da474b43f59cd20e041fa48ad818601a40328f8b21d60d542cc90bf245244021fac6ad115a1b2473480c7018602d4034806700ca018c12082a3053a17542eb84851d2e38247c5905921d640ac806908b02c20bf441c885d07ea208274bce9710b213244294e9789a2135c48d4e69a5fa22b64568e689d1739f47458d4100ca018c748c15b1ab53a2e0328e7d00c6360273ece7d02c2059c7524e7d9d8e057479b4e7ba29209ea720cd6302b63522456ce7b1c821b1c7378025002a0fa473e900100d201940b088ac9cfb018c6f54e41818e02d423f8e409cf7030c0ac8e77816a0902739c3ed212d39c60ae8f6e9cdf02d4063847e9cdb39b482e90530b22417a736ce6d21ea164c87b4e6d8b2a16648834e6989c2212272dd3110f99395e72b86e29cb31ab43654e57a33e20da72ac6af0d95394e28a81b703c9212642783971091392e0b081671d59391e03480670c4616da456cf7f08123e3a43ac8751159391628a86d89c87019c03283b306820de2720c06500c63dbc6eb81611fed26be06380b5135d38fe17e882a9c7b0d041c74e3b848a0c2413b4e33a28a0ff2717c46507f938b62bd85fe9c57032c05d817f048138a635a86ee835b13ac0d6446b85f611aa713c1f72285389602e81ff0e55387e24883e30d2d387605a80b307aa014c0194e1b8a0a130a70cc30304f505260fe81489c2f07dc08081c102b64762709ce030d2d383e1cb8ac49c0711842f883e3085537369648d96944f1fc43e149639b9a380c4b18127144d380e0908129136937364c289fb02462bca456c84110a604a44244875915a219c0938874915b048c09088ac9b8f20746e1c7db0b0d36fe3118db18d621bb26d5c69f0d7d368635d86969b3f1abc1be86cc8cfb12843db87bb0fbe1dec2c5867d069d36662b785869b2f145c2b24d7d891e142475484c49af317342c34d618a36358433d86771acf17948c486de9ac3146c98c8d329aab1a7435f4d538992172c9784d4f8cf6162a6a6c8030cad34fe36b81e703ca012c04e4d3d8b8215b42c384351a771ebc3f04d398d7612ea69bc56f25f61792699c51b09d934c62b787d90fd61792691c60b0aea1792690c087010a497268fc3210ca534763ea88048f031ac43c04a81919e04a443c4a7d85ba39c253dc51503cd29e6356917293b711c432849d9810e020c28a850c93ab1aac36549af8cbe12124cbc4dd25f923ee88886e08e8f18043a3480d901a238e3dc849a91b317f42ff86010c8522c630d866c91573b1c75e81c31c3d1ff628987fc90ef1a8488e48558dae0bca425c61910871f24395482d8d421a7c46c48278ade16223fec0870106149c2864795883617923c9c41b09d91e46245849c8f171e2c3c8884b025221523c8c123024222c23c5c84310d6049c43b477f883617aa3bac081004e005c041813903c51db636b81e68ed30e0497e474d8c0a0bca3a4c0870106123c29a85108e8f021c042926c8e8b14b42b147418a3613ba390c0870106481238fc0810106145c11981e68e331f9c419425d8d2e09741c9471380fa0bec395442388920f241fb91ef08451bee07c84828def035c0708d228d03091413246798bb60b2a2efc6a30dc116a607a859f840e033a2cbc0f50aef082406744b5905a206a24cc48b09dd11062e4858d0863446c36043d187322e0212dc06504b50d7e24792d486b315bc2c543058ece033c0418392857710cc710408d811a0e0a12ac41b21a504b632980918e0e208a046c2070472090428b86ad09ba1b24366812d011a1a543498041070e0d248d582a30baa12fc2608ea908c648a42ff83fd003a04e40f48089057602441e882f881230e1c12a80911af2353c0af8d3885f32b0c1cb8b40857726441cb8978811b04b43568207048208e428b84dd0d9a1b241c98083034a074c0ea81b70366484c18283bd019a0c6c188831f011a130425e84890d2212442ab85b906be10c497f82bb05f2371c6ac8db31b42373c69f8dcd1b9216640af85e113a90be625e851907460be425a8359211e419c2f0908886b3101c206908285f311047518eeb1de50aee10382410aae14641de831f06360be411c81bf07460aec1ac84990b2e15dc82b8407209915de2bb923d04921c3c3b1919b056e46b41698e8a8b2f165c2f0859f21de1034879459f880e100c88045978aee40bc20390308aef15dc837840d20e115de2bb840720e915de2cc89d90c1a175c4eb449986b215dc24c85971a4e370c6cf8dbd1b72166421989ae8b2f017403f85e11a6a37fc6d88d4d01ae00f416983c9049203f437d45779c0237d41ff8e0286b30f441ac8d471c06057c6b0435987a212641ac8d3d0bc235321acc15f06b112666ab85e11acd)) (q (ReplayFast.packedGroup 6 0x1a403286910d161312728c60f074a177a723c6951c871a3c2624e17a126101c6e847098e12126a6ffc1891bf3146412d400181ba0bf439190730e1e00040364de1880a379a6c2cd85080e100c8544d85a14610348504357a19a1044868424d8812101c871424b880e100c20490fe8313062412583571b0a100c203824d1d3643842a790da849b0d5c6c2824b080e37841268dd69bc33a6c67d424d880e102406380b51d3609348714dd7880e100c6dcce9b21b53616125835700d2009400a8d851b7210341f590ca9b7301a46dc4d85849601a46c28db99d3643326c2c357082201a46c28e9b21a136160c48d851b4a3a6c2a7806919ea491a6d2c0b5018e12026c2c0691d36433a20fc1fd23250d5e125806900c60d5c6838063083e018c1ff8d5f9d3637aa48fc4b5238d0d5e0c4824b06ae01a4031893d123e1014683ce9b1bcd247e05a80c709023a6c2a7891f248e252e0318df0927b018c20f4937802a4864498c6050db1247e0318c3092371aa4364435780c63a6c6f7424b84960d5c0318021032222b674d8dd0907f0fb46d147c98c021f223ffc1b71c791e5e0c880208ccb199424043578312092c03483570aa61e5c0c88e9b1d3a425a3cbc24b0043008400a81388c333ffc2019000879b43742af900486af01a4010801506ae42940c8813886af100c20483570ab20f32236c2a320fd0f3606380b51d36439c67e824c86af3a6c86e418983120fd449b83cd1262171c1ab84c70d3e1afc40e87b30942246a1e6c025002a0fb412583cd06ae11b40318dd106ae0fd430c824a88db01a4012801508da37841f6889888db009400a83ed0806031c05a85d3090a378484b435783120fd449b80631236133c1ab841f9d3637b21abc18907ea24dc48d84cf079a102448d83570d890f360c483f5126e092c0348e9b1236133c86683f500d2018c27281911ba63a7423643cb8796103420790f0879743ac20890ec86af20743d984a0849701a41258e9b1e01093692384808497031c05a824b08061024203824d1e3e3c6c791855308fd09361258403049a39bc78c840708063be478b87ff0546107c778424d8496101c2018025002a09341f48f08849b009400a8d85004a00542a983e91e0d092e0318e9b1a85077e126824b0e09003e8d8879707ee003c1e683cb0dfa0d5c35f8705103506260318543028e06240ef8e6f1a91077e2a181de907b218c36286138b9a216a2dbc5c70b9a24f20efc0c7016a062423f814707ea018c0ef891f1c11077e03181471bc2375a0c4c3f5107a369430c85b70b76051c0c484071abe077a11dc3072325077e0c484070b6e20f40a383f5018e02d403381df04b6121482c829d205600ec12282a32116037417e823b10c601b493d837b0e1e22b48cd8276847701947c580c3016a05640b082412019077e0c484070b6e051c1fa8025002a174c4a281df07da436c4d790e483bf101c06380b500ce166423f905883130fd448f883d1b4a16dc6dc814707ea031c06180b500d243ac6838485135e19a487990851bf2251414e90290c2640240c4823b03be491a309c03b00d2019c828883f01ba0c240328f8102c2208403686130e1e252c91f8849058a41c26fcc5bb1abd36e60a383f5018e02d4034891f21d6174c242491f89aa132448f45b79b4a20f40a380c7016a01a42db8db90822378423f90ea9bc30fd430c4db980d239bc87645b7880e0fd441e8da50c32102406380b5028e11fc87f45b38b6e1a2c2d94da5828e009400a8e6f1b0b0fac78247ff853a3b5a20fc0671dbe0bf406e824500ca3ab4061841f1d9a392c0f887ff23be464c1a8870f1dfe466c91482770b323c7220fc0c3016a107a6afc4870d893516012801507da31824a0c037100d245648a8411080e429a48ad0a3081242b2465cf6b02c23fd244cd0930812427241ec147004a00547378e7288db031c05a806908fe42820a3c06900c6009400a814708da3ada23bc4771f360714730447783960704728446d88da10341fa847702b220f444c86191d2d22660618e76907b11dc0ac846d081a051c1fa806900ca20f40ae84e51f0120f60a3846d08ee10340ac83f500d21394786447788da10340a3847700d201940128015107a3a941f690cd1d463dd40cb803901fa3ffc430c3d91011214634e86de907b11b420681471d5601a4012801503220fb4866446d88de0fd423684d5122911b6237814700c601a46fd883d08da11dc6fc885102b206440cb8d451b0a018c03480651abe07c407e80671b4a031c061907306120c0c1838dff1b723784375854109ce0e2470b8d7290a301a40a38063018602d442882411b0921461fa8069028e018c6fc80651abe11bc30c8d4502b621423e4c5d905460a742c78dc51b261e961228e3e828f051c031840108063a6c6f8461983221392255c6b11c8d107e0cb8240828f100c236846f08ee11d41fa80631d3637446f7806300ca100c6ae83ff1bda13948a08159032212ac6c18ea303e203f40a287330e721e943e4814709ce385c6b885051bd20f2420f414780c601946ae80671b46031c06185410db6390c0a38ddf245237cc18485990c3120ee34a84c4828f01641aa83071076051a424c8991196098c4a0401380261e741fb43f587ea218442486c700d2018c01280151d423ade6e983ed1d393a860318025002a) (q (ReplayFast.packedGroup 6 0x3f4227832703be051c0c4815b0c261bf41a98eb70aaa39840318ead0ed6131c034806700b237cc2dc8599001e2512176c0c7018a196432040159d3e02d40318015013a0ba430282ed0bb237ac6db8d930b1e039403e87a48ed7018c3638dff1d2e360a0c4ce9b028e077c19380990312184e27280630d8e39bc6ff4189828e077c0c484dd10c506260a38e9b0c26077c263802101fa026442986c5103a1ecc3b584430e26150c03188570a4637bc0ff81888ed7077c26381470c261b1441187a1082d1cce07e803901b648da389c48b09351c36263854d10b111b638686de85d703f417541479d36051a175c2fd0b6d089e28281bc828f0bac0ef83270042026406380b508da051c113847e8e131a1c34184c4844f05640cb82271d6e03f42a981f100ce018c6d18dc51bde0bf4070844f20e516de0f8878c844f089c06380b500c611fc6188ec4844f01e40318d2a828f0bac0318deb05d6018c2368dc503be0c9c0cb8eb701c207c40ac8021016a00540a385b7044e06fc0e5809b1a550ade15b876b0e2516de0f880fd239911b6175832708da0a8c74f422581aa0892236c2a31b4a198c03380690b660e040318335052a37c403185b71092364a1ecc0db1d360f642a7846d21cd0bae17581df09be39ba175c02103be0c9c0cb815905d601a474d86188df30084175c0fd05d5096e362848b0e11077e04c87970806101c6dc880900421e5c0ae80990072101c07e811b00ce0194031805904b6067441c8df910b614b4291885310ca215c245849b0f621ef427684ef08920f240fb81450e661cec3a186f90f3a0fdc35181df24223fc242dc099080e3a6c870425b84b6202606380b508fe1e5c6eb80988f471f4c2a64797813224f41ff80631abe008449e809910c2057c08d806500c6067474d806500d212f420280c7018a019c031894b1b46214c26484cf10b2218c296879710ba16647538df28f2f031c05a85d109011e3607090728ee31f4c3c643278042018c19387710f2e05740af8dd88f2f1dc404c806500c6356c2038f708ee3008408d83271d16018c04c80650ee2356c2018e971ce11dc6010832702ba1e5a193c063115a026406380b500d2100c204832701b61e8c48a90ab0ee23fea3d1c32701ba1e8c74d90768f47031c05a87a30cd212023d1c09908063a6c84b4327804200e40368069064e3a6c44c43279d360c9a38bc1f10cf303f40a2454f83fe0512193c70f0e62026420184070042019484c90971ed603f4193855f10123fd2193c09900ce40ec20190970e2e1c0c38787a32336031c06280b5004612144d786470cd2427c83b84510b320c0419391ad0c2a0b3433c906a8133031c05a80691a0e02642a7885b1d363a743b890a090b7341c034854f013221846c2454f9d36153a427c2dd011521161cc8326883f0bf406e841e8a9f026468380690a9e0d5c74b87348a9f02646838069126e153c8a08d0700d2026449b854f19ea156c36c80991a0e01a401089370a9e1b1c0cb8c7702ba218c26385bb109e1b1440e87db10b60e64422485b8c06216c6cc885e98ef01a40328f74926f3a5c430ce6f04b7155c12d47718abe11fa39ad0cb081e43422a7d0cd081a432a04cc09900d23a6c7ff409980d201942a780990e6a1dc40f88e9b1ee91dc6683802102ce01a403380650ee2413c7bf9083108303f463b47719a0e00840b380db0072051c3b847358132341c06d8021007201a40328735028e21844208f6c90c31cd40a38d07081e026401080db0072210443041478a86051a430c06900ca0a8c7c247358a9e341c010806500d23dfc07e816705d7036c01c88608133153c683802102ce036c05a806900ce019400a81bf0396070471c904f1efe3a347ed81f101320b3439a82eb05ca409c83791df048a0c0c8f3473580ca01a47bf8067209e420c49b873523261c3c85c876307123fac8374e398042072c0df8069016a019400a8e6b013638e2735c1bf0042072c03480b500ce005473c809b1cd539e601080fd037e341c20781cb02ce01a475c8e831d1e0a8c73c8c77a4361cd249bc06905fa0c1c18190790712418a420c1f11d411d3e0f880db1d41153e3a781f100ca01a40fa8f8318ee341c010816700c6046c73785530a9e3a140ce893703d621023a7c0c7016a11fc683802102ce036c01c874f1d753b162ac89368e9f48743a74ebb8a86341c010816701b6089c742c06900423aec0e58e9b1d093aee0df8eb9816a005404d41478a8a051a683c06300d2341a1f4c3e91bcd3ade0318d829d3f01a40318de71bff3ab46f84d4380f20bf406b872c8f2f3a6c74f402180423a6c03187971ba124de06380b5126e12023cbce9b0042018c6a187971bfd3ab62008dea9d5702443284ea78cbe190a752c06500c63572751c06700c6368a750c1610ee31dc40364e978abe39ba010c0691d3600848498dff0f2e3c026a2c8230d89199e151907a8313051428f87cb0e75008633384031d3637fc0c480c7016a3514010819109be11fc84b4d45889e031c05a806700ca01646a28f051d4e3b74737848103fe157c2ac8669126e3b247768e2102c201e400046678812100c0c4844f1d3637fc06380b500d2019c032805911323c2c86f8cff1ef641240c8847f090207fc2af8559200e058441c80010cce420273bc24504e939ce307859a9cc3) (ReplayFast.packedGroup 6 0x39ce1cf839714352f663078bd89ce30e7c1cb8a1e97b718343088bda92d704a4093896a9cdf0f8401786990d5a131470f834102ad39ae3068611164939865cb8bb316fa2ed46c88b8a9c73122c6994d91891634cc34e8d909c33124c34b43538d524a02125c24b06a5375e2458dd7254937fe5828b11165a2cbc6fcc48b099634cc6ebd1630935371e28d91748bd715bc2f585869b734b3c9404db7a5e220726d2c129024e25726d1c29f0ce5364e88888489b2345843604d858f7a4a926b0c56f25d61f0a6afc4610cdd356e8bd84a09a9f132c2504d43819209022f5d2f90bd52f7e3058bde896b12d43614d2b8aea18442f64d23a2222512683c50b0d0e1b6263bc60d229d3006500839b15b126be2f4860d0fe220d43704961940a0e6c56e494b903e471a4a2c60f0bbd24f61cf8397142524de093812912c1249e40e8d54922b1a7488e48c7a5b21ecc3f6849b0cf617aa461c3190ce122de77c8ec70a8a3bf2456cad3073627ea452c899073e0e5c507489993ea0e6c56648978b963662436c9ff07362b5a431c86d10c5224e111895890cb2b4c56d85cd10c9223635486f090db0e7c1cb886c90eb0e5c1cf8a1890cf0c64320486595b62b5c5698add1aaa15bc95885ea90c7219c1cd88a4811f12bc04740158b7e0052430c6a31ce511ae06b846a8f3307fc3cc485f81e620a21e5c4690795019e301806686af1024756424d849a0d5a0fdc60d1ac106b60fd81ac90bb08cc983468180761a022d4c3110b51216e08091dc86570384195481980c2206241cc515107107de10781f6844f083c11346f781ba1bda42cc5bd261d108618e842090930e948b64813842a48a21afc51506bd1e5e02e88128e4b083c94a470d8be64552050c6050c02196405080bb013e0274405801d085d028630286010cb210b4215880b003a028232cc7971092027216dc2db0e1a196430086030e49215e026826e90a7174c1fe484f885a10ac1f092d49093006c00e82cb019a10aa420c6d70dda1bcc34683890a1520f603d807f00fa1ef43f592b30bd6249c279c67b09e520e60db850c90171b5c404c1b70ff7142c3e4c69507251e5e05c80bb059600c421546598e1a196416d466588ce0c640674659873a1e5c32c807f00f21f24332888c8f93196403f80790c0a199449f479792921814449478d88e6151a3c1c07f00f210ea386c2db0e1a180c3b5c397073a220a386c70d072e23e23b2c68f07191cbe3d587d50f6a128424d834d1a9d1c361cb865900fe01e403e870d258217aa386c56f11e1196648486590e191c961ce88968e1b1c341ce88868e1b181448746f986820dc2333c3810da119661ce86590c06221a32cc5cb121a4acc21cc7ef0faa366216dc8a90cce21ec37c88c70cb222e403f807908e210e43d587d50b960b6c2c6466780fe01e430186668df301fc03c86f88cb301fc03c8659118e1be63008667918622a445c8665a5661fcc3d7843a8cb3199c4618659256622e232cc659117a1be433388c300f601fc3f987ed0f8a200c32986090c1a23446d8851909e222cc29388b70cca22a232cc6f90cce230c03f860b0cb2348a37cc5cb1171199e301887b0732229a332c473256a195c3d7880a8cb31fb440186528c7b1acc377463b87ba4a1211dc1f102c208ea30cc0ed013d184e23083190bea18fa2acc467042a1bac2a0454f8492386228fc0510275141609484cf13190f664af84cf12d10f362e585c50b9e30021e5c4030e69092e125878286a7092c70687fb1c21092e12583ca849f00dc1274327848a0c1c13a431581ce4a62176c57f0065096e2d08e2e84af095c18a424f81a61cbc03641f788be14142a041df821e46fa0c4c5171261051e01c8764818f1adc2d740c584220ef2061c24f0501026631d80cd0c79019e16282f080b31d543ad402180f604040fb9196802b1a7c2b68dc70d81003e00a800f0132019402c84071d363de200ac00f0042026473780148043003c04c802100ce1024061855900ca031c05a86d91d3619947bd40c380ca3a6c63a4067801e016674d8ea48043003c04c80159d36019475284031eed003e04c806903be3a6c0078403002a030c01086190aaa0f340ff805880430c9c04c800f0806102474d801521be019c821802102ba210433340c383be0c9c04c800f0806102474d801521be1b1c010815d028e131c41e88250fa61be4386401583be3a5c06380b508fe051c010800f02ba20e404c840900723a6c0ef80fd064e019c2a9801503e20164823884107b101662a18021001e057404c8409028e077c26380fd089e153c39d84dd10a61f2c431825b0a3d00560338059200a3fbc80381ff089e0a8c0008ff2801f3a6c0a381df00420c9c04c80630312056c309800f0abe360a007c02101320c9c0ef81471d3606240ad861300d2019475b85550e12018c04c8e9b03be008419381470312056c3098eb70aaa37bc0108099064e077c0a38e9b0312056c3098eb70ab63a8c74f80fd0ed6018c02c81ff089e1b64151800f1b8a1acc35d82fd002a34ac03c803d01ae1c9437e871b06aa21d406b80c50186018c0df884f053a0ef46c8400f8132113c0ff80210312056c74d8ea31d3e0c9c0ef81470c26150c3b5806300b20a8c6e282fd002a34ac03c80d71a861f2c29086db001e1f24176400f81323a6c75181ff0042))))) (q (q (q (ReplayFast.packedGroup 6 0x7247104841837a2102427c1bf1159210679a839090171b5c405884f08c221027e4c39915b53dd61cc8ad29ec3131425d84df02ad0b6615a92a6804b0094302835f05b23dd43028f6093e7134433e42d985b20e7416c835f13e600943028f829eaf049c7a9cf570fc127ce1cf82d986be10647e48fc513e63df495382d905aa3d4a4f9c3a113e53f361cc8aca9f930094302835f13c20e6c5244fc5874227ea7e1c1b9076e142c34686f09f831f8c40d4fbd8ada1a7c8e14fb7867219ca7dad1d30ce53ece35c8374902f138440b4d39891e34e2283c5070d2d3ec606482389f5f0e7456d4fad95620e745964fab872e27ea7d4c339019d3e9e1ce8a6c9f4b0e6456b4fa38732294a7d0c6bb02a212fa7cfc5d10d953e6e3dd873f02e13e4e18c838c9f230ce48f94f898d5e175c1be86ca9f0f1aa43764f85873a278a69dc43b1a76162a751c4690c1219aa27dc69f09f52a36546839d15ed27d6304866e804b00944fa88091d463dfc1ce8f83872e278a7bfc9e1073227c2404c51510113d861cf8f609e9f15d430885e48eaf1b2c144866c84cb1d5c13247fb87361fea4fac0251e9e3dfc4fa8f37073a27927c0c3971e930e7453349f5856a106457b89f515e614542b792a724861fbc7a48afa9eff0e7c0128f4f074229327bec7ef0fe61f543d7835905c210ea7bac9ff073a27b24f5c39d13d53d861d08a569e9f3a8c0128659056a10647b08f751e9e3dde1ce8a709e9f0e745368f4f13c53dd61af89f09ee308cc09c4f619d46009432c82b5072e10647b08f698732295a7b0c39914a627847a7d2a70a2a06dc0f487ef0a16046c3da8489093d3cae22a84610bae19aa751c0251b730e6c1cf87fb874229220e8c04d013500960438f3703a23dd43fd924309fe0e441c983411b723a8c1a9842b004a0cdc06782f301da175c3394ea39eea0ef26dcc0b7019610ac00e809b1e551fee3fd8f371149287619a82f08ff73cdc43a81d11e6e3dd43fd8f31076e36e46df84191d463d3c50e8a13142e132c2ba869f0d863d7e40e87ed0bca18249194f4f83a23cdc7ba87fb1e620edc6dc8ea31b7e0e5c7a78a029b73021c2898db908560094067833708f64b141794ea38ff636fc1cd839f15b62b445698ad5099616fc6db8daa9c8716fc6d547fb8ff63cdc43a47fb9ec23cdc0e88f751ee211747218f5f143e287450985131e961fec34486830d0a06e41c68a15077a15bc7b48ea31eb13da62dd85bf142e09fc2da4f5f9ede3d2c341839714063a8c7b447659a721d92721cf3703a23dd47b8845d0736390c2898f4b0ff61a240dc838d077a0e7c56d8f5f098e34e2721c39b1ec23d923b2ce4309760ef43b24f7581720334197842b05e6007404d4f718d2a141c1c94f6f94263db61cb89f89ecb0e7c5684f619e6e21d479b8ead03a23cdc2658f611ed20e5c50a8f65143d3da64fd8a051ecb15bc7ac85bb066a3d8e17882f30ce609b4076809a9ec3132c1cd839f1ebf2b745698f5b8ade17347acc587223635527abc7b909413d4e1ac8d3b08753d461ac833504c20bc27a7c9fb002a27f2493d2f1124d3d361cb8a169e97144c36c4d5f88aa357a7a4c7d51af13d1e2378d3c9d4b15bc6bc4e1388aa10aa27dc5bf0d81074615a8f37083207446df84fb1c260e5c1cf8a15142e005450e4e139d4a21d44568ed7254e16fc21c44fb8d321aa444692430dda0e1427d8e129e8b0ecc4b0c6b50de107460e882b51e6e106443a8397073e285450692a70fde1fcc3ea87af06b210ec13080891dd5231e2e88e828bd70cd433941d1856a117479b8419114a0744921851309f61ab425d84c709c221d445692a70fde1fcc3da87af094217ac432c39b024625ea2f5c9f313f211bc21a41d188323cdc15a845d1d4a074428986d90d0e1a0c25d84c710ca21d41cd89fb0b9a17ac4fd41d188323cdc15a8ea5114a231c5658ad315a227c456b92a709961fbc3f987b50f5e12840e8843a918f3a9443a896107361a744fc84cb118d3d0e1a091a49d6f3adc597445d87b611742154f3d8d2a0e3a79bc5151a0f06dc6834f35837a499a799c68f07253cc63b286f09e5f45849524e439c860e341c8868f04161312796c34107620e32721c20d0422390c1c94f2b866a0bca434c8690736229a794c39710dd3c9e35986969d5b3ab47524f258b760cd433849c589aa136c4e24f2381960ef2790c7bf25c13c76017801d02713c561cb8b7e9e270e5c5c34f11872e2e32787c397174d3c361cb8ba49e130cfc1a749a5872e2692780c39717693bf61cb8b789df3049c8be4ef5872e2eea779c39716e93bc61cb8b909ddf0e5c5c74eed872e2e2a775c33505ed3ba635283a50dc108ae11580ce9ac32c7c59a8d6116293b9e33a86be9dcb03dc0f34ee18f8a20dc36f4edf88d2194276ec4dd0d5a12ea76dc7b90fc13b669568e389daf27f41cd8ad49d8b3a144fb494b929620ca75dc5cf0d7d3ae6105810f03793ade1d28ac28cff19fc24e4ead873e0e5c50e4ea78b92194a752ca0307362b6a739ce7318013a8e26384ba9ac3358471c4ea1903a1b12738ce7112c13a7e1d181a5071d3a6e249810709893a5e96e8e3890eb21d44364e8f834a0e8c3f38e8d867a0e3a745c8030ca12f86351860f0dbd2f665ec8be09d0b0e6c56742e385620b8c1574e838d5616ba73cc2a105ed) (ReplayFast.packedGroup 6 0x1afa463c0e10f4917b628d87c110664b7c050ce9f22e900960508025118e2a3208fc6111e9e46242ef4025804a10b406685ed06a6032c21783e107c62a541de8df70062047c165838d0d1e1d9254ac69906821abc34b45ed804a02842f68a95085a0e7408f8a66952b0e5c2f64a61877a0e321cac341072910c62188d988bdb028457d8a610bda2bcc0508dbf15ea15d420c84fb103a1fb42f28a7f8c12469a2f6c0a115e615bc0508afd004a29842f68afb1bee1064216842f0196118401783e107c629fc57a8a950d6e3d8254ac6b91e8616bc36a85bb0ac2131c7ac4a7f9e9e16fc3f788a5103e145c9738daa94c3028457d841914c236fc57a8af30aea3d7c27d4a6181422bc40128aef15fa146c20c89ed14c22bd253bc3991499298601280a115de2bf428d842d085e2b7c06680cb08aa0f841ea8a61068246942378d1094c32bf45668ab9077a0e9485a49ed9e9e46247f649eb872e279a4d2cd9911c7238c3f048c7804a047c21641c98ff607223b2c3e10ec91fee1cb839f1f091bfe1cf89ea83931fec7bf40a18142009421686b32501071e0ed82f4834f0e5c4b7411f8c0a2a52050c0251bee10bc1f081a71dba047c012842d08aa1b5c0d385650c0a10bc00e802f014210640e389e703920e741cf89ec839315842638233152e04e40f481a51bad071e0e38025023e1b5c30280a1034e10b422a85650ac2131c066842f00620b2c00e802f019610644208233027207a40d28dd71fc1071e20c8025023e1814216842f019a00c416584550dae069c0508565038e1b4c1f080cb039215bc00e802f10823f64530823309163d0c28e8139077a1a740f4838d034a0cf48ae92a483933dd452941c7885a11542b084c7083229dc5768b2114ba1bfc58541a7823e1814012842d085e0f8c2308df70832269446381c7034e072453f839d153e3d1c5554a7f873a29fa0e4c39d1549071e012811f085e0f8c21684611bee26944638605019a00c41658419038e29847f081c9073a0e5c5374a619fb207241a5cad5073229520e3c42f07c610b42308df7118e181420c81c7085e0f8c21684611bee231c20c8fdb073a0d2a4d2c025023e181420c89a5153a2a5c5578dfe934b009408f8605085a118421780cd1ac2032c369803105960f8c1f08df714c23d0c1de838d0d1e20f62e985ae8dff122c24d8f7d0f6e4a9c3ef82d506b1047e01286ff023d1d9673784e10975069e58d8b1115ce3d1c591411f823e20f40128765034e2a5c4d28fac950b049c24e49a58d3a279c77c85ed13ce21d46cb82331349279e7d28a56907b047c01289e708322a7454b883d15462a145fb4aa395461a7471c851b099636443e287bf0b7620dc3e786df1d46151a41ec83d152d2abe5428aa3873a2a7a54bca97073a2c1254ecb2f073a2aca542cdf9073a2ac24f3c025023e1064216845508c21d944f38f25072e39824f3cb05107b2cb46fc8b108ecb3c04597411f823e009437fcf2b08590d2e5518aaf1e8e2a120e4c48b0aea18443518f4f03921fbc41887e71e6a1b820e3cb1716422bb47a38b28823f00943b285ed038e069c08f834a8bdb1154216411f883210b421780cd01961184018802f078e0b2c3358a77023e15e61cb8fe8823f16ec2bc811f098e158428b88408af3174c2bc85170ac2131c2f6457993ce0e64508434b834e1d940e38025083210b421780bb08aa1184017801d0cd602742dd8b911fb20d2c28ecfc914b50d2e7bf85171b2e08cc2b08139098e07a46aa81a51e5d069e0128a9c823f122c34e83971aaa4aac40e881b0f821ecc41e84ed254a127428e812b023e0d2c0d3880f231e15e42b788ef0dfd2a762168a95866a357a530c4191fe229847778fef1ea1298620c8ff114c23b641ce869d153a072440e85c7238d07262ba848b0f7e1fb440792a5039234aa530cdf9099617b61ce869d14d22a542ba86110d86207440d87ed222217b477486e1056a29841d193129fe33f645288e390a3637e43e28b27106e3fb2528ca5115a13fbe71c851b0f8a20dc7f6839717593fb630886a30dbd3fae19f880f25b13f8e40e87db1d493f6e1ce8aa88ecb1d9401284191ac23f8c7ed4fe9873a29d27edcfd91fb62b6c6fc8ad09fc73f841cb839d14d637e453a4fe1872e3f761ce8a689fb729446fc839914b529461cc8a509fb32b3c7e7c399149d35865c88a77872e0e7453b4b9194ba0e6456e4765804a2e446b087649e6b0e8c19e838c9ac31064216845508c2358479a8f51872e2e6a79acf0d1dde38e43e087c30faa1fc495382b51ea135866b08ed909163bd41cb8fd916cd3bd61cb8b929db30e5c5c24d618d3a132c76c8fcf1e251d965c880251bee1064216842f019a115423083e11dea2c7c5758b090916358479a82b5098e1d9277acef5161a2b8c57f848b1fb3133c79a4ef589963bd47e7c56f1e4a3d6277ac4cb0d3a3b645804b91804a3f3c20c8ef517220e5c5ce4b919e1e132c1cb8b9116e6122c79a4fcf804a10645908b0b166a2c5c24584cb15da3cd624d87b70fbe1eb43f8835908764a9c1308089056a0bd20e3c1bf038e21d20e4c2b50391071e1cf81c69d8b048c4c7484f8d061a142d741c9834a0cf41c941c7804a213c0df8419085a10bc06680bb019600bc00e83d5013604ec0e382b51081071e0df92a70fe63b143e292a5038e)) (q (ReplayFast.packedGroup 6 0xed431586ee8cb3145c96686ec8bc705cc28b85271072202c683449b944e44620b9c9e71536279c0b98aa5073a2c6a0b9d033067a05cc4f386f51552178c7c08a931512146c245849a8bc705cc4f38f8113ce05cc37a903315520d7c28c869d0d861a5428a81b70a1e206c41291110fa61964371449b8d3a1b0c6fc881d10361fb440791110bc6177424d5033a2aa1bd40b989e715523e04549851b0d3a44d45444bbd88362ef27c0c4cb151119662a483a3042e0e4432c81e689e3179451384f09eff1adc34b82ed8afa0bb2777c57f1efd34ae0db838e93cf29440b98d2b09963e044f34d2b93ce3bbc69540a18916207440d87bf2222028427749e782e6279c2659033149945761cc897aa06705cc4f384cb2065279e77789e6a26b12d41d1838f034a44d225ac69d096945068a085889ddf05cc7ad915c8af315e454c4b099dde2c228b1c3bd22c30c7c18d85b2a2bb1bd46b047e7867e1a943f35155836e2acc0db80310a2a0d7c247914f8a6610ac287511d8f6643fa790c6bb1e4144567a983589f5f146c3a091c522d92e9630690432312179a544ca89073a2bca37ac6f5223a1bd41cc8ba49c870e5c55f4ba5873a2b4a5c8caa707322e9237aca51200a3fc40b98faf222a1acc721839709961acc5388a692292122c5c88d911aaa25bc0d282b51df21bd434f881d14de1b143c085c914e5390e2658a4f14ae122c8a78a471b2235540d282b50dea207472186c514aa17243c08a58a29f15bc350910f103a203c19e838f071a069415a86f4a22b132c1d99115072e45265388a6914be15bc2458feaa22b132c52b8a47214f3f8c8874faf9fe20e6480290a7222915e61ce8b0882e705cc7d7857914b53ebe0b983991f5d450e3118dbf0cda498c33551418fbe351289ad2ad0931446e29e86ec90ef098c2b78876a16b0e648464439887239aa854d0a90d891bd63df87ed09de39ac17dc5190c121bd215bc2fb056d1936072864d0602460a1e8c3d1151d3fae3508fea94ef0e5c53b50a9a236209a7cfc6ab1f3d421684283589db73b6c1ac4daba4461f6254dca9b073a2c3247dc8fb100127ce09389f282e705cc528cdab14a142863ea87d0a113122c8504aa995520e745905087a61a1b8a83cce6b23121b9224dd3170bcd05ce85a8173215241e48448397093541e685a90a902e6421c83c8f80a10f126c8434e8d834a3a323b4c4e10ed142a60b990a8a253088c2668548a24319dc277511d9f4e294a7a7c3971e9d1f5e3eb8ad8a22b0e745674e5b9cb61522883c397164139ae2b785e68e4339ac3058b2882e742d434c81b70a2a1ab4390835f091e14dc299850f04ba11742158341069200748209027017204e404e84e103ce05cc260425d84ba2aca880c397174543fe26487128faf0e74539473f8e7e1f5a87bc5cb0916269287ac01b005a04e2549cb8707322a4a879d2a521e3289c2f250efa0be2bda82bd05709313e9e1cb8fa6a16b42d47f850eb883610d27d1d0eb072e3e8a875cfa715a542d687590b4a1db34ac4f350eba14e0e5c8028fd8a19f0e0475a50b5a14e42d41ce900514d142d68028acea153423c7ee467d824e098c33e4fdd9fba2b3a853d079211240c44f55079a0f2428e6958ad6a0f341e4818839d14c93d0e0db8f4285b3106c3898dd70f6e06943f882d90725428626489a4a11f0e5c7ec508d9e922b32844c3971495421e532839d159542163de87d8a1071c4c76d858c9d13436c86a84331d1142062388434a0ff07940f3907b809604e283cd031159541d688a86c2a0e7032c23f50718c1214647c3506f8d621bba793c4911e4d41ae22f842ca0cf124434b50658c1a37fa831c1a52031126e53b84c90935417e23784c920bb45a438950578f821ed4389404f809e07a2829c3810d9541463068ee8a09f0df4367504d87264c0c1c7504b8646194a824c1972575411e186838ca087183435286dea0830ef48ad503988be10aa81bc51906bd40ce1cc8acc9eff09f42da4b9182a22e42790c37b22f1126e245846f09361c4c20d87b31efe4b82699c51b1e4234ca818c48b083640be264849b88de126c21a87ad0f6d40a6350917b0e25121e24386c2a04f07940f480e9013940662459118a017006c8fe5009883637e23a0c48b0e81401629a835e9ff713444e5451d8af214727f9cb81072e2bea7f8cf8114ef29dc5664fef8a36454a5a9c4c916a53fa619f86a106b53f6e26a8b769f9b1a7c5944fc99f922c542648afa9f9313542678af09397272c26489bc9f4b3b741c64f85810600a45594b5b8d3a1a8434f8b5a9eff2cbc28d8b049efb10b47bbc45f08c23e1a7bac41b14973f345254f61956e3d7e1cc8a469eb311bc3284f4f94b20e6456c4f439d460e3c79ac20703c93cbe2e78b2a9e570e3c1c880851db93c96041808507213c0605980bd04821dd276ec347069200ca76cc083010207a2751c1e503d203a41204e9f861a0b2a5c8c34107661ad45c883789cdf106c0fd4e618aea184498e85de9bff04b48e34df78c1e170c3284dab873a0e5c53549d58baa27526cbc5d5226936461a083b3071d35561a083b3071934ae1cb8f769a2318243364bf7872e2e7a5a8cb51171e0e945f84b9184ae0e32559c393071e0c5c1654aaf8fb635e2555c46f0a8d2a8e1ce8a6e953f102c20290ca953b1a4c1c64a8da236) (ReplayFast.packedGroup 6 0x7147cb52d59286226c13188cea59f0c7c32052cd80560faa965c4e703794b1607c8480a58302dc06584809c9301f403d8e48a57b163c1228276a577180c8be4a35946a25941118a169483172c52052b181de081412052ad808a04e2955c0ef0481002e005801110554a8e22984470a8d4a7e8c082a8a5331814178522d8d3e48b294ac31d018549f602a826ea4f316ec72c526d82461282934c57d07f216d292ec6910a16143c1f190388e331c6437152578a2a490a7cdcf9b0941493e35986ed0a6a493622f8428a48b1a5434784be92e349144b984cb12e1491626c84d3150d49062388d1d8ca234742c3523f8af616c26afcd5f0c3e17da91ec7e9106928862388a20875308041d4923aa37725148dd8858a477039422291849ccb0ad416b8e64a46f0e5c7e451f58fb61ecc2c681a9869a127a057d29d08ae12ea055c2c7057e05ca009c0af0156029c009406381e6018c10a91f481ff03fc0f781a8a457115430c809b003a0134033842a90cf17d443352298c3a19b2912c61d0bf13cf62bd92048dd306dc79e44b5896a0de2346c68f0d1a06dc37492d69e8714547a15223883217da25ac3a3096948864988172a43b040c07e849ca437098442c52158b923a9c048c0910d8148460ae815b1b15482e90282c51539481630192bc8e03091438083268e2f056c38b51f98d5a47e280bc601202d29de28a8a769b03144c6c041b58a2a06d2282c1230a0948063af871500da000c13b51ff82f2082a8e2c513238947f635486ed063e22328fcc4dd0d9147ce35891ef8baa1b228f4d1430f01479e3048650a3c71aa427186cca3bb137c2b351d981ee47028e9c4dd0ac1473e15f8390a39b18a496551c9853a0bda8e2c5270ac9470e28d916ca37302e405d8640a29f03240658640a26b09346f6415382a613048a784be86eb054c1ba4aa186862a82480c083010202cc05e913481cf0a8412540c787f61894063409d81ce02723a1c8cf072e2402388c7430e2146de245849e831f06440c782b0a36b1ae42da50fb9f920e5c8c750f98172350a795c03303663caa1f2c49107c943861a08b52a16741cc2a050678d76419a08cc12f0231428e578871315fd407e1c481e29d23081c8264e7d8c4217e26c0c5230279350673e8d811d22350280bc61b0bf1386635b8e189ccb399480f82d3202d41860988056a02b428c8594a7da0c229f480a5091a122426c36e909ea17b43e487d86dd2179428e87086dd21c906d60da90a29b43123c6d051ada40e14328d5c30d062617e2839c0b720e5082e105810f02ad2fee3de92de97e32fac5fd8c19179240c45f843e187c210a2445c6950d26222a8d4c15506e9453e23183fca293145424b81b5229e14548a4850b085606d48a2519f8362142a8cbc673232e19b28ccc6b906861a5a8cac30f0b612a8635d8e1886870d0c8ca44b39542132454744a78966129c34b519788b611fa8cac3450065464e22c847ea0eb1a7483a446d8d3a11b2000c05f000145561118bce9ff745547514bcf88de15324e5cffb1396135c5e745598d76124c1a2869686ef15642a0821306ed2d4e35d9178969f2d4c5a7518f9fb62e042648b9a9fb7133c7ed518980a604e28c1cb8f0a362e6a8bec517248545ee085810d0d2d45d605d80cb048108ae118822aa2ab08240f251498a2a142289ac24103c542d63639096a10b11bc84250a98a36417a851c4970a153f3636091c71f992ba62378ae8a10b132486d5041874a3eba4a5c94b10a140ce04a82f2a04f180c7f5c5170db13eb696b8839092a10aa7c2c2a30b693d6e268898893d727ac9824f4f8b920e9488b4db789b625fa544c0271511277e26889de96771adc2d84aa9a0d60092552c5bf0b922c9253bc1b70a1d293e8429118948f02e405b83bc93cf08cc2b4488b87ca3b72444c47908f60c1243fc56f0bc921de15892250555202e2e08c1287a336dc35f42d9a1da3fc42b782d906820cf41e8880b10fe0e5c2b7887f0732293c43b8a4690ff21fc1ce914890ff2b3c55b887789161a84406480b82e6145c34486d90d2a15e455442d9a1da0f4416c8f5b1ac1178e18883bc85b3279c1e8888921da3eb440585e31f0a05cc2b788771116122c16c839914963fac43f8a76911705cc1cc888b14ed21de7d685e310ee452452448779f5a178c43b82d9073a292a43bcacf1676173443b488993ce202c7c28173216a222453bc52d0d6619624f5d31b1cd5279e3eb8f4f154a29dc4f583970732293c24589e6954b0f447a7902721462a941ce90f7159d409e2e48acd16fa299c13190a89e9f0f440db85e3071e0e8c81387d79e9e1f5a813d033204e27aa819d0a3204f172463b8d609f5b05cc7b8c3b324e534fe2968dbe87a30f4469f851c9db7137c11987449a7f1a3c0b985172486181c26e8e8a95530d041a4869502e6145c0db92d70a1e14a42928087208210ac05c801d1a7e3dc48134a89802e04e476c4a598a5a2a2493949e793ce29622bcc52725ad0f4676d8fad07a23b6c2bc82d915062aa41318aea8af33b6c0b98f810af10f4676d83d09f03148c1af4edb82e6145c92184dd0d5a181c745c5d70d9137e655a82631661341e3ed8e8a95533b6c3894aa594d243dc5394a9b84660232544c51709ba265c42e8563046a02324f3c5cb1349203e15a8e6a90170edc0d7838e8deb))) (q (q (ReplayFast.packedGroup 6 0x49607684550901047634c83971351010e2679330800b01c434c800512fe136c57d400580e200141cb899a800b0bac038804302361a240af816902d604740928005230230b46128c2107b207541b2838e800b1b5434c81e9000a0d4428240058daa07ac0f48745145a30ec6108c1d05220a7415181df00f230a46138c2b185e017c1838701000a0c9a516c2a105360a9c1478c7b140733646578c51227a330a3a2cceb18e630b462482a5053e0a4c6658ca1227a32d2282c383041631ca1ecc699070630b21e3c6d524e6469c9458745063e4cbc8ec42eb80e21a6417583c70a0a04a41ec495fa31a161a282c3c70d3214144ac43c78d32134c093812314050bae0388a2d05d60e7c6db42eb945a136c4af414d99fe051e02a921680e3010c0a38071262e485c1f683d505d60f1c0a686992632176414f8293054a163c6508cb519963384671824505fa112413b91af07ed4c66021814700e24c5c90b83ed07aa33ac175c159054e0a840c9828f030234246868cd9192e330c63d807f08920baa98bc1470086337c1538cfe8eb3103467c4147a63a393c1f3814d02b2010c34c8fa119fe17642d385a1053a0a8c2c78cb91a0232946678e3b0eb2051a8bcc30905fa336a7d0d31d1ea30f9c5eb4ef5848a39f617e827697af131c5eb824c9c9f0f9c66f4a8198760a746164a3f9ea22c52295cef51619068636a822f0a5e158a0cec6850da639f20a6c4c700ca06845408a3f02361a243698815071e0e340a6852f0a56033c8f683190cda19bc2ab8e4f0339053634488150daa1a0c34384bf0ac615840a7814d046602bc0de82c7179b009428441a1950228fc26381a106f62f3434186890d0e01947d091790a560c6c18241a1898e2a045e6806900ca06825e6c6d5045e08542b141a1950228fc263811b0da62f3498b9139263219ac33782a3054a068298cc6d30aae498c0ce866ca62f2f3426386830d0e12fa5e6ca81147e131c36a93170ac608cc5e65317947e1b4c89c8e4f0cda19ac19891f69c9f12e41f38bd799ea337c20382a718612f3634286830d121b4c343819f077a41341c48331063e17e43378557097e00949498eb8833f47348d3419d833a0a9c0cf4b4f8a7a4a02057d32f00ca1a0c34380af019d28fe2638a810daa11ec98b470397ae13245fa4073899e1c0a021c04300e628fa540c69921f52916369866b1f6a019434186872276033c23284ba947f133c2e6870389aa2f32039c073147e16ec26384050816104498c86830d0e0f9c67a8cdf0e06155c0be84be8e070dec323811b0daa1b4c2b18c910972067463a82a10e2e19b4667873910261c0c1958cee80e726d4021ca3f098e01942dd86990da62a04202840b08224c6402189cb08f211ec1f38cf5186201d48c0801d250a01cc997931f1c9e033a039cc4b02363a4c5224043a632131c0218073169d4c6667c8c371a0a012490b4b4f9502131c032811b0d061a643698687263201c49909217266a4c8c25f819f18ea0dec14782a1169e32e43368355227233ba99ac19319bd4c8e0c08cdea643131c341868709820604670531980ca1b4c9918c311866115c89280cf0c4e393e198866c80e701cc98e4043808601cc23d8c3680872a0403286d50da6010c98c856080872a0408d86830d0e11e41f38cf51862010c18a8c4b148a05ec2ab84be948b2a0403286d50d321b4c2b18c910a5e148c95481cb09860cc45128cf70cda1884727404380ca1b5436982330ac63a4c52284b900860cc40cf866d05364c82765c0cb0da6116489d4a458456033c1078eca947f4cf499c9335098e046c36a86990992291458f8bf502524cec51f4a45a672046c36a86990b962cc45fc8129148a4cee119933b0ac54ce634c9338a67b133c2e685cf17a94cee29585691d264cde0768480a66b4cd44dac4cf09b617344da53358d324cd499b933997ae172c5f35337824e4cc299ac6992667274c2e589dca6631a64268898ca65f1a0c3438209040a12fa996c5c313a14cae34c838319bd28b634c8afb137a04845165329945a049c5014ed982361b5476c878a97bb2f5c5f385bd17b94c9e1cb8b26a6471a0c343814f097e08240ce4a8182361b5434c8ed915022482034c68910290196341868700ca01a4260532186320bc298fc62723b14c761f38c30a63314bc89d5317846e15a2989c6b906f113c620d84f0a623180c986c57b0bf14c1e300861d0cd64a6c33653038af618b42fc52ff812a0bda97dd0df216b42d486d52f98baa437a975c2c107254b9e31685aea5c303748ef4aa1954200ca96ec6b30a7e1bc296cc5cd124d4b3e1c98349027120be1e082ff105d008e01880290046006c7d2529b9f0e498c8b252558a36214204ec5130a2e06f2021c043013940a62659028a2a71a742184dab891615bc2c3841b1b553e5e75284cf15193b2630685e68a0f141c1c94e4d88ce4b3a3b9c57b202d1d567648f971c99001616e80d700220014192c75b0eba1d543b98324821b0424086850aa24316f430786a322a53e6630d929a9d971b540f24ec98396393213cc30704f13b0604c863f08ce1bc272fc51b22221ef489086de9cbb158407b85629c9f290c20d8a30838b393c0e281c11cbd393e72781cb1f31388e72e8e229d7f190492a864283873afc0e18ec89cbb3b2c0e18ec09c9b39740e08e4c9f2f) (ReplayFast.packedGroup 6 0x1b3c2cb8e0d2022036c8558701227644e4109820f21863e3c7f381610e6a0a54816803b23391cd633983550512416a380c6011f6d1b4625b85e10da20d5c86f86f7880637c2368c6010ce612dc2f082a1213a100484b40e781ce1b4225bc4a9096e1b22367c0172599178630086730bc2205c07880750542012484945e18bc20f9c6f345e187ce1cd227acec320160a021fac60112361d1c30e93071f0e19ac2a983f48027004c2e688bb072e23ca202c27f05610fbe043808524a50e56239854c843302040429264826b005c0148134828302040429202826b0cd41374013826a101449081410432004c4a689171272021c041903123d50db620d90f109d9004e09a814104322534202893900260db449080870056005c04284a907da1324872906d0bc243521b6d3170281086609a8747128625442de89470c5a0db20a0c405026a004c06080bd010e02140418219072a481c36b81410bf90e560158027002e00a41ca857b1c650e5649c8955072a24b428d80c1016600ac00b8085003e405c4a88483122e0fbc23990dc872b021c042808308ee144436b86910bf9086609a8405043211dc28a839488ef030405e8087010646b210cc94d124224e4496848b12aa146c042808302020e441c988df07460cf435287190ade250a09ac013002e00ac01480271c6610140598135002e02f42dd86ab20a60904040808303c6009c09c41358d5616ec8298101002e009c09a80b300ea03040158013080a02fc05e8087010216ec3c58f25077a246c2548dbf090a0fb410c84771a8e0aec6a44477881e3c12235c2d705a63b52202c5bb23f21d0a1f4c3350cd90f263018d20872b21e41cf88ce86db021c0428e2c835b1a3c34985ae8027004c0d6874286d70204042874c8607497c2fd41ad8b76205c0d642b7817e02f4042808302020ef41c841ad835a1dd42dd80bd016647e4120425d8b76102439a41ad817a02cc11c81ac84931abc82741ad802e009c09980810106092420481ac849321ac1cb8870835b11dc7114013802604040d68943010a020c2e089470b96254479282490d62188c921883c849302fc05e83bc848f02cc00b8074835b1ab42dd81ad0d95086648585cb122106b60d680b3002e066403a41ad8b7602cc00b86cf070201d206cc08501060ecc1ca401381b2004c0d692410b763b0a0d6c5bb1d86251a080c3411029036600983e901b2165447b8397117d036605f8029050200ac00b883e803f030405f8087010a2362009c08501063ccc00981ad01b204fc41d88148027021c042808300261f24288401380263c9408085bb018202fc05e801f0166021c04192070e0213d435b80850106490c05e85b50d2e0dac8b14101810e021404185130f92143a06cc02b002e040410c80d8835b004c1f480c1017a00ac00b8541035a154c1f68356843312b40d6c3e90056005c1f784051bd904067928013010e021404185bb020235b46dd8d571b8213ac10c4101820216ec0098f25017a06b48b1808706ca37520d6c5bb00263c941f481ad043302f48b1808701061ae41b2836d236a1a4428886cb125906b61e484490b1e02f404183f70f36462c8b1835106da153c6b584eb1b590406015801701b30fac6ae4021820206b2009c08501060e442dd92e700263ad44a68087010a36d46ea80210bc23772010c0130b763ad469a894280270fa444d82490d3216ec97386b10b1e0204042808301b2004c010828505120bbc10c86eb1d061a44349825c843300340418219048e35a40d68d9a843302140418d6d1b8206b640c91f1035903662dd891b00420a241c080bd0102036469486f701ca1c9c69740d981ae036406a8dcb0e4e35fa010c6b1056d004e2dd8085049200840418d6d0432020469383c908921ac42c78061017a009c15b82851b1a0e0401f81570026355a15bc5bb251508662c7835106c60d942d98d570dd604043cc8dc0804309241e484490b76246c26392e70d62163c010928a82831a4c40a402180c202f40408027010a020c1b1828507020a240ab82ef028235bc6948d8f1ab200fc009c101002600820a0c08102820b4c1678d24828302f401381570166211c4428881111e0adc16c8219028208e46a842498b76246c26392e7017a02cc0438081010a34b46dd8d9d04920a146ca8381051200fc12382d705de37244238885111e11ac10d82d90472361a124c085010e36ec0418d750b1e01dc2dd8da70b660c0c12486eb24b238126cec087010234b405e80d91cc638040cb8726913716ec9738943129a226c69ac6230b96254244dc081010a16cc142828905de226c7328d350bc2349c6c682dd1b6534d669a8dcf05ba3672732c087010202146968e651b754b9e358857b25cd4c5e3758f24a517020c04285b524871a4c1c943e98056005c1f452418b82250a8f5c92d091e1442155c2ab055a0dec8c082f6a35f1814921518d8b9a3e5a89ec2e506220e4c10680ce9b6f0b1403382f501d6026a671c5cb248132d629a92329893158436b866a954b1b5426f8568945b30ec1ecc3d91a250536201814c9327100c653495b92f2264c094895a8e8b1a6413f85d88e031b549038083019d14162dc85d8829b053468443d988063422175caa51632170c58e411d81be037466a4071a3d616c2021c7db0b19001603880050086049c267811d0085)) (q (ReplayFast.packedGroup 6 0x47e426e852d0baa15a45978b1b164611a489045738702478a220c1b1165a1ab4048855503622cb436485bb0d9a2b5c11a8519033e2cac2ea837d16462c6c52c8a9b165e026475b91210c1e21841ff90c8836302440d88d8a825b04b436041b1833e3cbc0488519238e20743df891f07461b6c56b8eb7068221d41c781a5036e2c1424c8af681232bdc58d8091165e15cc0d884c70882249c5964573833e2174220c4dd0361099637091510ca906c656b819f165606c42dd8f2f165a1b243558b230b7a2c6a0d8c19f16560244597892d165a1a7436088230e0e06c432b910d103a1ea43ed8ae7033e2cac58d8b2d0736161c21e84410ae61d8401f82650e3924b649689ff8d5647ba496c1b101222cbc59189ff125a2cb24ffc19f16561a8c36088230e0e37da496c19f16562cbc30786a31ade367c75b486d8c1e1a8c6b7485d9e5e2cb2333c4e30ccd1a6e267871283632b9c0cf84711655024604889ff033e2cac0d8847115cd06c60d88f45158506c604891a70c121a840cf8b2b098e3cbc7558eba812306c42b08469033e024446288c1036239742b18561234e08de22d859e81232cac44686f10de63544596869b0c1224b404841b18a2e21b20cfc8c1118a3654573885d0362067c5968353111a47f47c3891b0cbe15842b38513040e167c57b83e71efa1f9411b8f5b1d11067e0d88d9510ba23044628d9d1cba158c9398207033d06c657b81b113ff137459641b189be26242638d9510ba36fc59188c1118a1a7c35986c3103a1ecc38984a1160a048c6c089ff0362196242ecb2f10ba2cb46c684c71b362bda6c6c85d165a36746c689891b2a158c119887490bb36344c48d9510ba21d26c6caf7165e13446c68d9b165936366c686991fd621d26cecd950a262bdc58284cf0e261ee44129177164636fc8b88b2e9b2b2bdc6ca8d8f0a5a2cb45978d9ba5b22c6a6cacd8f165a133c57b4d8f8bae47e26c6c60521d9362e2968b2e94af295c1d0817313fd306672e84810ac1305e691910b0719304e09484a0981f303c6098611182d303e306860f181d305660a8c1b0c1630624a0c07900b6034c4a04325848a0b7406b803f0649361e2ba86110b391cee29b873a90c315b45f0923d10c1341e3068d071b3135fe2fe85f71aeb0c643214d6f91f619426aec60f12851e666ae87991c6935b63078945247a16721f6c05307d9348e18d82808bcb348c3ec449b8836126c2f24d6b84c23ef2048c0910ca1197632e86d89ad304840938a0e8a631ac42988d638c6e1bb21f6cf1d07d9357604487991e7e0b747aa4d5981723ec24dbc5d51d8512de25b89b7024604a44c349b7936e048457a409f81d2027a6abc60d1cd5354635886f09a9311542144d4783ce012c0f24d3580a201340f44d2f86f6349a696c109037934a65ce8397162d349e13f90e09a4b187431e4d1f8a36396a405c51b1cbe45aa1e6c3cd101617342e38bfe90170f3460483cd10152a3648585cd151934762e891e896b3172488b4a2b842a1e02500c603058a0bd24e5c60504da3baa4d9c61d0ddd25ae30d8f3c92cb188492d457d8afa0fe42d7449d8cee12724aac9550246049c50049559456048457c49518246049c4fb4577810e117c2bb48f791ee39fc73382cf1ce925360178428928f181424049438b7a15b468e492d9646170c59549118c064c4417886091a3d242e2e6858c917f180c16285fc8b3f0c7c2cf482f82b204dc6a0479781c222fa39bc1cb105d09e61aa87970e6e09e247bc8f720d20b5c81048f785ba0b4c80d48df8626198c19d48d98132190c23085fc8287050c8c891de917f0c048d848ab8b42176244dc3d304b5223e30182f684530f04114487181f221c2005d05500160fda442c6ed11031a2c2fb487186264702393c17f0e4d211e00e8074864f0d54193483f87ce388213dc3dd07f900360fe805d06aa20fc8d886fd0eba003413d483f800e002473d472383e60bfc39143d787ae4c9241dc09503d5206606791cd2502116433748159bda100c86d47c993961e7626784db09aa26ca3aac755115512be25784a50d2d1e6e8878b588f331e6416b82cf1c6d1e6671882d31e811e2e2cb89be8eeb055435d84be8e7714548cf47359196374215dc2bb1e091c060028c568da304d417a46cf8d56178630d923e8a9f0e4c106838c845f08bc2b344f58aba461a25bc9651452049c4fe40118d32004430091270a9e13d425b82c505e512de30083f5002212dc0e4459792d63b14502454f81da464a27ac60100221a6489380f9232512de34c912708b2495c859447784c2019a221c48b22de13b20fcc54108ee033a073d2f11061038e98487128023180425b867301ce1b4400880f10092138403a40118c0219ac30d84b70bc2110c10a81f901c610242008de31f6a1b441078d7709ea36a42ca830706aa389c39c873b23161e742a7827b1b7a00442fa83f708923802221c6010cd619cc36886cf0c3e3ed40078fa883f307e425b85e1088610242008d62888707e425b85e10e02100c6b241f98c0219cc25b84ad01cd038e00786010cd619cc25b85e10da21b3c380840301c6379419c913881c712dc2f087010806376c00786010cd6187c7da8673096e178436886cf0b2e1c042018d8b01c6110c19c8289227636bc10781f91af51c0600786010cd6187c7da86730da2) (q (ReplayFast.packedGroup 6 0x1b8441887db261e16fc7c48eac844f15ec0878c010be23e24096c9fd1d5a043c60081c9058a180c43588630bf648144fd86930d1616041c6854f025a27bc6aa83af1ad606ee162860300ce0cdc2128db700322102096c5bf06a248b41308067066e0cbc22f92810779043e4fe81c9058a180c43588630c8e13fc113869325d20e342a789fb021e3ab409686090c1e17ec73883b5245a09840338a0101d6033c2128db7003206f2096cead03921a7c096922d064211da087c64713fa13fc11381c9058a160434289fd0c06043c304860f0bf639c47bb8f870db213dc214410f8c8e07241628693071a0e8c97489fb0a9e1604345856b0d2227f4301886b10c62164329832100ce098459791bb261e06ec0878e710fb235543f189ef0d4e166c1f985fb1eee10a21f9c3f324a2131242cc3a303920b143018863100620043ed911110b2177c1308e7100ce0ed419980cf1eee18cc2fd44ff8b7a27ea113c9f1039222fc90284610c1227f41628603180221ac43189fb09fe194c40188050fb6207c42c826100ce28048d5912b01d6355406789ef076e153c27d83911d5a06e411344ff839222fc43183211b82019c02682611f7a3ab427f8dcf084e3b72488c1c913e20b1479e862d0c1239c45ac834113de3ba441a87071baa172c4884dd593e2072479e862d1ce218245ac834113de3ba4419881f0d4a0d242bd808710c6376c2e48dd49bb727c404381c910c61b046eacb2f1d5a109c6e74b5983923cf43168e710c1215ec162838d09fe0e8c5ac8eac9b9f072427f868f0d2a0e6c1cb8dcf13de481430488bf058a089c1c88813063e37541db8765039248146c088be9bab031426184c4844f0e6c1cb89f706921a3c34a8419034a0e1c1138eb9111a39c477488310f7e12fc96f84dd13f113fe6e78699240a22fc162860325d20e342a7831f0db20ef427f86a9022e1a5a6e7c699117e0b1454a86af06823cb4283811725d1210642080cb085102d61998dc10126019c05a80b3084e2cbc76e81bb25d1253605d80b7017225344204dcb88f619ba388c5d9056503fe07f87111829372688585f89b87154c23e4dc1858a480a4a0c15d128136f689b8b3a8ccb0214332480781ba016c1808451100d36ee05b80cb090929f688791131dd1259e2938db088d725544b3812913150b56235883e85a329f416882d5203936d676e904c955b2ab455a85bd154d305601c80db02ce01b2607cc0f182936ce7a985869b5f1a3c34985b09b5b17047584da98d6a149c3784da78d46146c3714d9d9b3a135c2688af09b3b260c264897e9b37175c0084d9782fa08f2458c5d31161365623986569b1b05441bd92ec9b17174c2554d8788b612126c0c46108511e2e29787748b2f165c3c58a2f02422bf26bcc02f003a04ea6afc5cd170d2cb62b1817d040a2cb25a7c4c307c21302597c26b04da00ca596ce5d0472158a4dec7b30f2125a64b493290246048457d4969937a25a4094898c965744442ef4b239d9e484479d4b1b9392269c10f896696232e8c1cb8b1c960b187465a41058a7a041257bc39701212b9e792915a846f03dc11b43e98d46361a1e3c5d707d1019603283c68def100437b4ad7841249d2561c0ed24552a6e3008d5e923f00b448f44ab89561e022bec6b70af91b3e2e886ce91bf03e446f4727840a1c9a375c6eb1c99068626f81a082f705ec9584a598d6e49a2433c46110cd03fe0e080fe94af180491249898d662d3a496c6011f31249e03c8e4886ef119c1bb464d888e19323b2c3db0ec9247e00c9148918b08d454d44ab8956450a460c53b1f85217e2ed80249097063442f481580a209ba3e8c20d0ecd1c762618d812491035e06b8eaf01151c2e10086dd10951b363668815080e0ffc6f546cda19a432c2068de686a7132c1e841b189aa2aac3e787d10fb6207c7738d7881232bdc58d871d01221364596409183622bdc3858b2306a62cac2e2871d01222c443668b0515ce417c28c87131f0e1edc30487071eb10d4e56b88750122295c38e8b1111822314302925715ce2c142378af720be122c28c851b205e1c4c59784eb0f6e1ecc44683530f5a1f3c1db843d179e0cdc044822307860bcc4c4838909c23f2a385c8750122295c58888c1118a247c595860524ae2b9c68e8b050e162cba48fcaf701222c440d88ae708e61c7448f86cd160a417c38985190f6e3e1c38391e68d9b401443a41b190ea2cbc57b8927160a14540db925d06be123c28c81b1152a1b32493c0911622146c82f8ae6923f172c58d48618a2a488242ec5d7219d1c760488b1109922bda385c51b21dd1b363528ac28cab14e4940454b8d4a146c72b44d98b9a11069788ea081f7025407d4249a0221b1c7fb41b181222c4412484411312205c59684d515ae3da40d8824901222c44597833522e211b441286090fa64b443384441a1da02445888ad7049206c45978605066a110459686ad1f121b243398eb7098e11a472b4441844613648b8846d104a18243e9867108d2152a124c1b10ba609242eb8b2c84932c8c0488b1109aa45dc41287d315562b9a0d8cb1b165606c45918091162211d43858b2d0492131c2a38af71aa61f3a124cad70baa02445888b2f1b2e09241c08eb71312135c72b41b1965e16f45f0819f8ada370c418409190ea110428b81b1165a024428c819f1656) (ReplayFast.packedGroup 6 0x4c4c09f816f081e1532202c27f0b7616cc6d78f7f00de0d0c7da86b900261e2c2028fa91b160e6430285cd14a51e2e7bf8d2f096a1af4272806f04fe16ec2d983fb16761a4443b8fb51f62088c1a180131b7e1dd47d48ec322e219c441284690f4512d61a1806f1efe09fc69f8fa90d3a45c440d91110f161824312862710a21b8428c83a309691e2e2dd8f7f0d7209fc2d983fb1b5e01bc69f8fa906861e2c258837907623dfc00985bb1d8619c423d83af019d21de2e689848f1716ec35c827f0bc229642d983fb08564a4c6d7840516761a440488d2f00261e2c6de8c491d8611ec33688770c0a0d9485e8f751fb10d0e03784cf1f5501be697806f072e0d0c26985aa80df3dfc037836f87661e02037cf7f1a5e16ec13f8a590d7217841cb8f990d3a0d0c037836f0b660fec215929317990dbe1cb806f1efe34bc1a18f990d3a16ec13f8a590d7217841b78bcd9abe3be42d5c5cd16f10dbe312842b252501be7cc8d2f0d7a139435c827f1efe16ec0378daf0b6610141fd8b3b0d223e942f080130eea3b0c33884690b560dbc6af45ab8d3a146c243436f86c21a445e643618dae19b21a1c5cd134101be7d28f7f1a5e45c440d91110d3a1af430486e108da49541d185191abe139424786250b7609fc52c86b90bc2004c25f87751d860dbc1a1836100dd12d62dd8a590d721784215929300260d049898155019e11ec6e68eb9071d101628c84b909690dbe2478d390b561b4c36a86731c261422037c6270c4a09fc00985bb06de05540678ec300de10121bbc52f0a6e0dda7dac5cd15a53ec62e68b0c9f5717345794fa98b9a2c827d2c5cd17253e662e68ba69f2308540674f8f872e269a7bfc5cd1e7d3c5678a8af89eef14b40964f698a4634e27adc6bd079930062898c009eab3cd450a48ad872e22b277ecefd15e53d061cb89a09e7f173c58e85cf220118de31c8637019d3cee7d58a149e6b0e6c1cf8ad29e670e7c51d463189223aea317c62f0c62033a3a7c03b0e9d3cbe1a0820f071d0f1e302861d078d3cb630e866a9e571acc29a86f09d833b043774eeb8fb21fac7354ee78dae0bda096c12d0dd93b761968333019d3b6e05d80cb04713b5676a816502c6360a76ad00302c237b2219d097212a10cc7404d638d6614f46b1483b819e398c41d4ecb84221312762c20d1e6919960b981c8801f003c3324477801e11da113c00f044d04b6007812c893b003c24e4b2f801e2cba6dac00f1b6908de00782368fa3003c3e84ec3801e3e422bbc00f0aed37360078dcc85db003c1764ebb801e3dfa68ec00f1a39259600789649d6f003c8d143d7801e0f5a438c00f10e1167e007859e9033003c40c4eaf801e44f2755c00f233107e600781f89d43003c7654e89801e4a6a741c00f1f4939fe00791d89cf7003c8e64e75801e3caa115c00f0455222e007888a9113003c4444343801e0d0a733c00f1db9399600791ec8ecf003c3b34305801e0c122d4c00f0b510cde00783368fcb003c3f24e63801e4b2272fc00f25513976007929c9cb7003c89c4e4d801e498a724c00f23ed033e00780ce8067003c0194aa18c3a0b145504e378836435271ac60509552a8655086ec9c67145c76d4e318a2e062498082d89bbb003c354852d09ba3772716c1b71b2136361a083b31b19389e6b592048cb3003c35a86f107761962711c5c9088119ee33d858693cf4bc43e788030f1a41c47ac48e38d52144c26e8c0086a70d4c33a867711c6161a271c4e313cd388620c892c9c1b18141e34aa1a4de2a8452b4de593f637943354e058c3a469a6fec41b1a6d221600786010c3a19ac4fd8747110a17dc931868b1365379600786b51c52498c37644ed8836122c6f285bb1236131c38987b70f621fc43de887f20e213b26f2c41b1b5641c469b4db1801e1ac46d885310de2182418f8edf1b99377609691a69bb7439c86c84eb1fad2a761628a9d117d375635586428dd31ba453b4dcf8d2a29da6bed1ab01d60cea6b5c00f241d300600785270ffa04b45964b598c5a3cf2596c5270dd92b0e2eb83f49543160492649fd812a37024fdc601245104f6359813d041635f24a6c00f10124b5c1608226922318b46d8414381ba050a112c03d044921ae30185f890c7139c21447718ee20f1242cc56d0b7a161a027c053009d210630192e525d11bfe37f8fc514a51bde1c586968797437c1e586f71bf918861dd92dc8be3137c11745018da619aa27fc6d50ac113de280845f07c112768338aa088ef1a5c113c497092a00ca0ddcb2d097d04b63788563046e1582087c7b3093902d60e48603016a06ec2bd810f180218741e3812c837702d40e482c5240a295c3168476816b072405a80b703760cd46e081d100cd06ee0e482c5044e481427b88bf0c06300446c891113f502d60e48227240a13dc0dd83f3117e0b144358863077a033c1c68391069202d40de44f78c62188423bc10f1801089e0dd81c9058a180c349857b071a153c08783bd18020c7c19785fb1b822b0c33741bb83920b14301886b10c60d04796838d075e089c0338a0101d6033c1f985810af6043c6008965037617ea1f9c8bf08c24812113c1c9058a0d041c683af1e5a218c11388bf240a118418281c9058a02d44a6422784c207241628341071a0e8c73886030af627ec4fe810f0d46300411385fb0c12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39f684b909d081e374239fc73f212d36a612283251cf936967a98d988e7f3a746e841cf839e10f20b8c73f02e1353e2de8b118ada36ca124c249201919662968658954b3f0436046ff876636a21abd1a505da3aaa17cc605066a09fc2e9835705ed089611286ff05f11d2e18e86ee8dff0d3c1128e430dfe133c7c78b388dff3f8c36246bf8a2a06dc92e42258d7e089457b467b8cf647d2368c4731eb20e543c6865725460c040fa874a8d7f0894350834f16fa2e841e8c4cf07a116ae042808105e910c6567839f14210896218834f044a1bfc2d586a10d8220743ed8d991159121e30280850102121a2d5c6a10d82206c88884df0466145c38f8eaf0ac6146442486a10d8220743ed8d99220d121e36882f28863089437f84df0d420d3c1f3843116f22b4c55290e30b56426414e9024844b089424386bd246d121e7ed8225844a2c448874225844a0e5c887881d0fb60d3c7cb86bf0d420f44295846f090d1afe6d28ae48433086419b92ff019d089633286a10dfe0d3c1128f5507a22292112c1590d421afc41287d3103a1ecc3d487db037e0b347d4918d17262da42378bcf155610f40fa82251a9d3a8e95c86f2912f39d444b80329b4b1a846b4c34f086134b605980bf067510ee20d843a962320743ed8ea51a212bc61cf8a0e95470e4c2a78d2c8e7b00c419a8b2f0c0a1cf253fc399072e25b253ec39b072e2562535c39b1ed927e67b28a128dff1bfc4fc8a6b099e25fa535c39714d529de1cb8af094d72a8c37f49f989b61bfa4ddc21d14d526d610d8a1a933736946b4899a912f06cc7628db48dff1bfc17c86ff112e25267af89f9156d225e1a786ff112e1b1440e83971e69225e37f834f12922d0c362881d0fb6225c59f4949967e15bc35e914104c23cfc79746ff92921bfc5d086ff069e1a8453e49498dfe2bda39dcb6308362dd2235c46b12aa26ea37fc73b1292429c37f4949936a1cee853873b115a429c39d8a7712922c4488788250fa6208c383834f072e2614572915513b629fc5864a778c0a443c41287d3072e26141f38ae522aa2c349958fea8e773e64853834f0d421afc40e87b313422b4c7aa81270f222e1c1af8515091e1cec7c081b714ee40e478e8ea29e5f0e0c7974fa99d4a2de24a4c39712913cfe19a86050ba63cfa797c3350c0a3cba7d2cd590fc93e66887881d0fb63e5e7528efc9ebf0e5c7af4f8f872e2ae27bbc095019d27961cd839913c93c7e78f8e1102ce404a7a6c97b073a25ba79dc39b13dd3cd63ed8ea5157d3cbe17882f722164a7a50dca1b044628da047c105011d3b5e1d88f2e9d5f1acc7bb494d93b225321a9c4cb06a506c62e681b089c7145c2714ea18a2a4bba2f8c52f0be13a0e188912c820b1acc0824db781763a0a56bc0f715ad247e017891e864b0bf4192472381023aba070c0e10e450036183800c829b103c0a64a878c0636da057c0f7015d12ce54384b28ecb1ab43b24e8381823a8252fcf251d0527e61ce8a5e8ae315c42c348938736224c4fc494996422afc58e894915a52a1e26784d5150d34e67cb867713492a8e26784db13350e8653383a1141d29f61e88b7c94c3153c53049bf899e136c4df434b87f216e2182c3b7076a0c1213ecd3915460d2a12fc27d04bd121e350839715e6132c8148487206e2c024a4c60d14f924fe4a492b3127d097e160825e98031ac46004e5f843a1532726c60d180538d676b839f1e99379e7c7898a8c83116c3204dd99c9a1bb2194c3c10651356e02881e29397025c4e54d119e6a3cea5fbc0250a192d261db92dc8f27122c3c949b585b23e8a385c4530e1526566ec82f0869f171c2e6834f1632171c2e6834f17ed0d5e8c082ac84bb09741ab8de68c4f04dc41f45ab869a356a0e8c6050a9e0bc41798689031207421a7c34f0b9e17347bf8b11002616ec71a434f9cbe189c4da86271efe17348b8881d0f660d3c2e789d1163a39a45ea434f869e2bcc1cb85aa869f0d3c19a86050b7626546888ad2932b0e5c1cf869d13422e8450a8ef9170e3e947c08b92869f01bc19a86050d3a1af42dd8abf132a2d24093834f04c23cfe17b918107060aca313c6271cbf3ea42e68f0e8c4f189c2e68aa5099e0e5c5794aa5899e2de2313c5cd1e7e17347bf8f990b76181419a8d111efe0cd430285cd002616ec5bc8fb517420e7c50a8fa51726062426f82330a2e068455285630cda189c72f4fa5a2e220943e98b6920122aac81b8b869f3301bc7214d119a2229f27bfc5cd1f45390e7218b3e9eeb169433c46258c4a0fec2d94f69809a01440f544938c5219aa1b1c2b306c60ab20a9c49302a50ee61dc862b1c513bee29685648ef30d04730467fa52611747b4434f8d8620743d987790cfe0d3a6c3d1b91b0d230e10a8540861b0b2c18688c282a71aec0a949c7946a086c10f89c69bcb40e40124dd983a20bca6decdd91df6059c7fc4daf8aea0db26afd15722f534e61cb834a9893180430e8de48ab3455c2ac4bcd88b219aa037c5c70b9a01bc5fb8b1894b30e5c5944877802616ec30283370ce521462e38c028e77123c39d47a38d2214223c5c0b70176150239ec2c105e112d61d783b1019d1016369867286873934335416f845604c40cd406f9efe34bc13f806f1f6a0d0c43b84b51f62088c20286090c463ea48b89075104a0e8c39e87d30682) (ReplayFast.packedGroup 6 0x38ac26245f58c0217d47b642c78bae47e46928f890bae26cc0268051008e007400c8173058e3a8430090731a9224b4061888102ae396414a919701ee37645918fa30b8209f26ecca7f1e99220630085d707020ac48b988df110134962eb8251061a483414a8e589367094413744558c3a1d1c300888513f63cb407c84551a4a399452b868b1bb226ca732ce650a760edc8e54d25910a1804796845513f603e430e84291cca0edc6924ff7a5d21a4c45f4fe78ade446424d87c10f861f543d685870c9243aa7f1c263158d350e1038209111917ce8ba85f31a86190a5ecd0b717b2377a6c1cfff0812360a744c6631d113f6e70f8e129e7345d48c34e919d220e3a6b2d17524112ace6b281bd1565374e05c926a9b133b346c4815d1e71018602d80611ba53f5e229845121493f2e2e08a349f8b116c3214fc3868a45627e0c8110b713ede016801904dd3ed603791169f6711ac2cb860f096d3ec63f282f69f57146c8b487908d774bcc8b3879086eb1aec1ba4d6d8d4635b27d4c6a3210d3e5e2a3930b17c11ca6307872890db17144364c078c1e301a79ad1ab1e693d5e30089650cd53d5697887cf22a93b8e7ab8eb085ab20fc16a82dd1dc53d4e1a083350c0a370447a92e9058a02541d885811ea527f61a088f51a8a4ba41d785811f2e0ccc4fe45818b0206cc6b58b2f012e28021bac34506e93cee2688e688bcb179442c4b27966216f459348fb91f6412a71ac34111e938a61a08d451c512eb69938bac9b732edc1cb8b3094bf1ad452f4d4586820ecc47a4b2b84fe3eca1abc34106ad2a3679785fd08c2167a011c2c100452a1e3448fea94bf0ecc37c449d8d2a1272517c1b30725119e23385f6825f06cc09742c9859239d2514c20b02ae0d241c741dfa3aa077c0f24a1fa176166481f4a0b839218243078f3d1c6927e679d8ab6833b0b14498819d0d122982456c2c514c10b261648a5e8f47182479e40eba61e2cac3ec404380860e5c0218225016b0e6c05a40438b9a03ac1cf8225008603ac04e826115ba3ef46dc8b5915a903ae2e689f101d6089404e82610f46287c7de8e4d1c691e8e04e82610f461a847de86c1103a19ec51483a116b228ba3d1ca0906a6282a212c69d09aa2a32075c5cd0087027413091c70086207204ec09d115a3d5404ec0eb072e0e6c05a88751f5201bc04e8ea514d61f7c26a8d4481d702744fc8fa900de0d4c452409d83923ea4037809d1ee221d48a98e70813b0d045008a8725d223d403380eb003208340de809d07e6149421287a29f5308940e4860300ce0b1419080151c6a4c0c988896b1ce21824739869d24293e6627384c29163180445849d9812215bc3068ce290a32c5c1a98afc8e7b1734428413d8a4e144c09e47238a2a27622bfc0290e79097e2bf825e82a700bc0a941d1816e07420b7c01702dd1c2e185870a84bf0d1c12f43778a7e0dda075c0eb0e45203e407809086db15bc1b6467b8fb619ea7cbc603058a48142a7862f11b13e4e1c28888884736b426a8aab08de3a9428d84350846104a7c7c3a3238514f629e8edc9ef71af487d4f79812e418274ece9d0ad13d964ed90810c12488a714c3b31c523e4c76046318c6200cc34a83f90989015e02b8032825f04bc0f24a2388de288a775c18509893b9604a8ee49d47452c7514b8f9dd6209a550c2c51eca2a8231acb711766106c5c746338c6a18cc06742198c0a0862725c60501720cbc18b899497b72f6c1564be587ce11f43e484e517c9390620d8f46944311d4510474b9c963902140c2811a461d2a7b6cd490cd53d963458a569ebf49c47af44298bf217ec2c084289ebf46fc3784ed385aa3b4a7a9c9650bf10a0e14182870cd927a611189e89e4715b42ce446788ce35fa76fc4df1d5d373676f8dcc9c9b18b48d349e9843627a26b3d2850389359606482cb0a9d352e105904d04220e3a5fcc6091acd2fa607c928d208e0cea591cb231aca352a5f2cbf921b52f7e85b8ddf081242ba5edc04923f63edc03a45ef8b0635ac2f780851e5d27664ec82270a152f6620790b08e07081c9554591819a3c8a134cbdf17b62f62133c5930b2240f2001c267000609a22f9c0b90176190a2f7c0991ad617cc2f780bf1c9901ce039870297bf2fa45ef8be4953f3d4c54f90df07fe43427a9d0e321b6100486649e597ce18345f549b193620aca1d0c9e5074127762de89dc93a34ccc2e785cd13a115f62ea857c94f329e42724f3f819202dc19d4f03938e268a759c6b30c66446a755c68f0d2a08547654e4d8b023cbc8a286429c33182c7264b5b96b61b02703d2470d9937c655385cb15691c1624587049bd70acc2d382a887cb1a2c1f24de1898a05e425d4d3189d6381a591cb2302ce0584759424b8496485c126cdf11a6210442058dea838b44d41268de11d55070e0e281c3107d18c670c863100650aee15d8f029be334c46f8840d21bd3b568038df102c23dea6b2d2111ac9272676a8f789363168c15449ad9362272423889ac936311bc23a89b09c2f385c84c4bf9a2122f1c5f3908517f1236646c85f89e6b3cbc89588d90b024512797c5f90bf6021c6b54d31a1c6436c2078dec939f0f9c36649c387ce1cfa4dcc9b9139e420c4e146078c0e4a3a37dc4570df50f2e6988826806f00e401b883e84bb09741e54eab849a37c274ec4590ac5)) (q (ReplayFast.packedGroup 6 0xe9c6ce847d25f50e9e4c28003131a13744c28003131a263c4be81cf131611c46ae83a687d30fa40e7c1cf131d0fa64c2809112fa1a644bf84ed130225ec4308a7c839f25f41f481cf130d0fa64bf8985000626348af897d09ba26141f48959073625ea1f4c98307d242a44c043e98006263428a91af1241073e4c2897f1b5a1f843d787b90fa60fa44c18d9d1e8e073c55587130832256428c883913010fa64c280031b1e263202cc003131a0be402c43a793fe261a02cc003131a25ec1d391f3130e25f402c8a7e874f131c4c18003131a25fc4f3897c80071af41d3822512f2000c496898e874f24841f4898f122a262c6a283a6922b24541f48b05131d245648a898b07d22a844c743e98d7a0fa248ac915131e0e9c6a28920922b1af448a43a78d7a08941d3898f122b0fa449043a7931a0e9c00a8986874f26342e4897f06a6260c726897885f324544c383a705f2188c4c549158b1e25f44bd85c11b5a1f7c3ed88231006251c48a869922ba262c4b6818914f9251e27d898c922b11c4886891512d924b6048856f076624b48b2888d12f6182428c8a7d07660d040488e2d071e26040d284f112f924b64c6892d130e251c30483b30f02262c4c1834f0122355415a8e6b0fda200c7ac897c92f3263411280031ee2263a4a3c225076641ba001c003131924b64c6869f03b1248653f897a87d325ec1f48921130d0fa6162898d12d64c444c586090b920fa2490c015131924564c3805988e201644c28dad0fc21f6c3d788030cae10f419080891b81016604880590c16338c4c24113822600bc12d84ba8c7712f492285a10c751c2e5218a3108362892322cf450449157605f80c10c8915462ae8551013e19ba0bcc1790e151a3636c8689071919567f18b56860b18140db8515126236443468689066a195479b8d2b060a204c772866e9103373c1c94879a6161b82317c62f1e79189e4b486268243048c0908ab890af460441481e28e1b079c6a380ed0e19210e8c080aa839f11bc0e78bce8fd32c743f48af90883133c22047e98b9a2c720eccd69012104ce3048b8e82130e8c71e404b809604240ec813287d3263488b8f4f074638d44bc43a785f2182431680910ade338c4be42f992fe3e1c28c91a7196a260c4c0905f12f9000e4bd8a7f069e471c40e87db012201640018827130901662b7898480070984166822506820d3c8e388230fd220743f68351012225ec42183a3074e0e3415a8ec913160be44c3861107d239ac73b80590005210e1a791c71036444434e8091260a0b7c4c5861105f2261a40ac4cd13cd167634f8aa50b390e2e018801d04dd0bae175838a8edf025c179461794ee2dda189c5150c2d08be7318527165a0c7c37840b98d3e08ba038c0b9062601c23b3c55723251c364a3921886570cac070876e82eb198c9604045820e01140ba81388b7f16fc99689d28b7f16fc4ee470b820e462231fc3e72075187e63486d88c2f06dc420405180a22c6a02ac0551e0517d615f863e8b0b065c11e4567883222fc2c08ff6898703b46e04491857e0bca1b4d12b1329038e07191c2863b3484317412982524bf215dc099063a442c46c4129825209342b08517013e159c15d89ce8253159c27f812923f10aee0c982a71db635646ea86c8849b158427f8567123604a428b888d226246f44e7422f8d4e1a8c5b0409f87ce158436b8517013e027411788a5049a0274267829d213108be14b8da28253096c97e86ad005e124425f817d040a0da40ab409f857619848fc85610a2e159c15d8335013e19841f38513153e119426181291d8608bc09b89691e163c1c2058f048577158428b86d70ce6175c7564129802e009c43c8917119e248409d81290575116622c8f90884b05cc11e438b964e2c7a16ac2d51da50d5e35e806f07050c365e28bc717c22f220a1c0fd02850b7e1a79116858f08543b342518a2e3772075c61101d505be1a7891481af0d3c832406da24e42ca01bc03700d9034e17e8e76815707ac0f381092559018636b8e7880ab056451a89c7043a2e52028ca1b043a26d45cc404782020d5a01ac9b3009a015402389b3006a0a741438299037e191c81d8e8120ee0bf416f80d6808f0b1c12880610a2e26cc00e8055008e01440268f691a6a3a841198235045a0e240558257256e3a7c18683190aae157c33686d31d46191c0b785850b1e0e2c212834f137e441474c8e112206431c03c805b01a61c2a212cc0d17d6277c718438ba02a0e2c2088def1bbe1b746f9438ba1ce42dc36e90e882df2cec6b340ab810a180498085f512ca4afa030c17301561804163825104c202144d9927d102a215c00e80471d42349436a85f5125a22146a48d67098e38ac12e907300c2182430f870d1cfe078c1c4838b17be129c0b7837b1ac22944212846d0a39109628d8b51084a3e8a030c25d20e6221430085db0c8e0d8414185f7052a3b0c72490e10d221a2c21f859111022f7c848909f1d0201847fa830b0c2e01e406a81f3108538ae71792850cd5359e6b3824c9a9302142728d490176032c7ab9249038935262728ea10bea24b41fe81c49a4b09440b98857102a3a844d98047003a49f405580851ed234d41018d251a92186c717825c9a9309444d980470ce20a5493e8e7c9a4b49f43008d49230e39fc72e85f708ae1a4434581c51103) (ReplayFast.packedGroup 6 0x1fc03e8f7d1f720ba494382da89ab4ba4162834907220edc1f442db80f601fc03e8f7d1f723e741728fc70786238447588e709da23e20fdc1db00f601fc0fd860524ae0b6c26a8909120e238448292df0a361f0c3e287f1106e4acc424890d11aa0d0497444d580f601fc03c84d5124a185c97a92a489ab135447583971165135603d807f00f24bd496f43f791e20e5c45c42db85b6240a0fdc1db07ee13640fd807b00fe24ec4978919256a1e9c6c2892283f7076c1fb84d9012a025c0fd892111d907ee03b807b00fa07ec9748603058a1a4c1a4847d1e5e3eec1c88a8d1cb63e542a28fbe83f701fc26a890503f6243226cc07b00fe24d447e895312564b7c28d87c30f8a1fc441b884911ba0d04974893e87ef076c26c83f711fa243c4a9846f09ee0e8c1d28e3d11b913de28a847d012a025c03d807f00fa3f7c7dd8fd3062e253422f821503f10fde04b851500ee0c4c4a6891f24ba14640198495152a13dc47088f907ee240a27bc2db00fe01f427b890d11aa1a941d289ae89ef4ad41fb87a71b26236a26cc51503b6025c03f807d11da24d449d84d90626253492e893309ee18342f48a950fe2235c41a8ee889b301dc2878497092a00ca26ac07b00fe01e495783f70f4e2fec49444418bde22fa16dc39711a10b0e04a8097062606bc0d982c500ce18bc16185ef1e69076e0ed869905b61b62209c2db22f90fde03f807900fa4b8c95741b18d320b6c72240d591d6240c08688ec807f00fc30b85cd088100fe01f84cb09b100fe361803f01170e5c56f403f8b9a010c0df845509aa06c423786c5002a207441188250fb61ea43d087d30ae2242c21a843d08262f3c22580d5007e022c95083f68d87089422a86bd231e260c26c8b6314ce2ce430186a10b9a11bc00a86c316f6207441187a90ad610d47108b7e93071af48c784d90c2d26061a983c692b72c1455044558d7a11541668399231e358496c8ff088ab0e7435e895b0b760d3c2e484550d6d256e4ad839906a62b3217dc65105f6151a4bfc4e50f92339a4bec7c91b7915fe2bf90a11b590c0e0428087017e0304181474b8e96362229ec53f0a7925ee8eb82f692f33ab42fcc0431a210b0e01882c28283050414a85aa8587180c2c182c30bf100ce0198e6725d50dc615183708bf317e46c085fc8047008c0b944bda49212f24bacc5d0db1256e1ce83c68243256c0908a09024e27ba4b9c48f022d25be70381c492db0a7414a86708b7f16fc4eb85cb1399259e73d80cf0dde0c4433749598f9e4b4a4abcd43255509ee082827a843f25644ab896f043e25ca4acc9e91376278a4a3c6050bae17aa490c397078d23ee8d780250a2a41aa0e3c6d7038d22060db888091c73c3458f408d86ca02321a2c34503aa3b6a43bc4751aa635323fec5d107e91f8e28b8eae8f2b262431083b9019d1d9e03786c08eaf17448fc45518ab615422cdc7e30b3519566c190068af3186c2bc43458406195206bc5db01ad04661a281188aff135c8aa451f81ee1d9a085c10b0a3d09ae3008f2c805b00b42bf425f84d6097a35bc7e9166118c635b86308e433bac27246cf8076476a2f7c57b0bdd1ac62b6895e8c8b01bc8e3463983b63702303c5750f2915ae38387ad0fbe161c2b58f64878f04f458783c716262b8c238847d0c0e2c341f385cb25f1181e30b83c716262c547e48e2316190f1e528813d161e25ac04883c7162a0d3c30b8fc91a722c321e3cad114d62944302925701222b8c57f8a510c0a04f458785d122be131c85187b70f5a43ac23485ea827b04f42e08b0c827b163c56883c7162e04f458a8fcd103644443588abd1dd22124304851914a2089430182c52416481458685910d22010c96b8428827b0f1c58b858f15a218e458986071ca2251455e86450682024473087ed10060efc09e46399f1218e2322ca51074638d231cc3c715a22af45288b171c1a182477486078c7220c21e3c6450c0e2c4c52883c7012215d4322860716262c342c387d90fd6294430285d71c1a0cd43048673232e39ac07682b505e51ac632286071f122c4a322cb150d3e1b0440e86398fb63ac4586460794a22c3457185fb8ada11c46d68ce30fc21f6c304860b0f5e200c04886570c060b1419085fb1b82106421bc089086d170e3548e288a631a9c30785308af31aac36786010ba21d5a298c3a511f5124e30285bb092621da248c32f0921149e2af8d648753049c6d9422f90b21f6c40187d92222183c4a28d5d17c239441d486528317183c2e18dfe827b1c84329410d8a4e04f4488864511c63ab4086813d0d621ff4298822f1ca504360869005026d04362898527021a04f44b386391222354460085311b7e1ff40c591c50af21434284820d07121a1c067887101da06dc28f82ef0c0d15e609e8c010316471429389110d6215e434386951fb515e609e8527122215e449046ff8dfe290451d46ff8b82171451e413d8ffa144c76f86ff027924866bc8e12922b01bc175891512422eb2496c97514b6049c5474921824e16fa48ac06f17b921864b4804312c519560ea8fa48c67266c4f843e98c66389a1d3c65514c50be61cf800280b30e5c001c1cf130a000c4c585cb00b1000e0e78985000626341d382f907ea0fa21d3c985039e000c4c685bb00b2175c4c541cf930a000c4c6897d039e262c1f384710b96))) (q (q (ReplayFast.packedGroup 6 0x2e0c452851507e90aae00a88270fb2444430b806d16f63fb428c851b114a3cdc5ba416f82de3e245c0416f80da3ef45bd401582de2e045bc806d002a2dea0b7c699211a2de40368b7b0bae062456683e70cce04dc4cd85c11e1501b65668f490ba601b45c08b790b9a23a43028335095622c45c1915316f901b63ab806d06de23a40368b79007e2e0468e86051fe101b6566806d16fa25ac7a4406d9fe2176c5c1860516f215bc0368b8102de089413085d304fe0cd4155406d8c0a176c5c18acd0c2e1a644a38e0d08b60e7c507925711f60f9c5ba873b00da146c86b416f82de2e021fac61716c611bc2eb83f516fa1cec69e8b788c5318a430b861916f2191c23a85cb0c561b1c23e83e721bd18ae48d91f3053a0a8c5bd900516ea3fc40338b631c822df2314c61911d2094230ccaf1159914fe29f8ecb25b918562fd80cf1cf619b418886ee8bf718a45e692808bdf2e9c63b8ba08a0b01bc3628f7b1ee21d9c34f806f238e17bc5d783970a0917be03786c5238e34bc4df450580de3f32197c785065d0cae3428504800f001c19545e9800e492a2dbc0070d9d16ce00386d08aff001c4034571800e231a070c00701c113e6003879689ef001c8ed44ed800e48ea253c0070c9910ce00387a48863001c2db4001800e0002217c0071c4910960038e3e8827001c39640b1800e02c21fbc00723610cbe003872a85b7001c41542d3800e1bf213dc007104109360039184814b0294673422f9a82066c03b416b82d63b3a10fc47515d107ee9868bac827b1b6c35481450bae1b2426e813c83971aa434c827a835b28ac6df413d8db6051442e813c833b0834107888c827b04f47798aee827b02a435481451d16072c09e819d0ffa36fc3c086230ba23e7c25484ad1dde16cc0d691611c1a0b2c1448285051e10940b98671026e254455986191646453416a821f1b0506765818397171104f60e5819d027a2b3c2bf8ae0833b17040e580a90d52051474584c7024e36940ce41cb80060e5c4ce419d958606720d8c6a90d32265c93984dd0a5a469c8fc83650c7609320a2c1b1028a06c40e5839715dd072e0d883970362072c3b480a90006134445a908f0b960e6c1e192f113ee200c57083e71eaa17ec1e38b030baa47cc6d88555200d072e2e580a910ee0f1c2b9800309a24bc4401865708e22b820d8cfdd171a2b3c5ba85cb015206c41c0899d09a2049c1cf8a1116ca279c6d28b8525762e2a0d8cb75015244c475a85d5171221643f087b909c23cec4ce419d9dda02420b1c62b065e19b20a2c397160d03561cb8430815b008c73a40a99de22c2a053c0a705ae0b7466340a7993a0b4c64f40a5800a317201ec1670079028e0c28365237e48d408884a6807b072c01e81f5049e0e648e8407f830a082a03ed28501e6211a03dc3f1086501e6003822e80ef01644d44009944e1dfa003c07700f201ec40e80070ece1a7c45e80d51c9a002203bc07900f62074003806f0d8a191416d400980f2001c03d881d00de3dec362400780f6207403c800700121a849634007800e002603f807c800f01ec418807d00ee0e94774819d00f6207403e8079221e1e243be80d50bb6028c00480070152029405386150ff21e1c8d0875d0eee09dc056814502c621141e2419d80f201ec40e86a10d821df427d85931fd222e203bc07900f6207435086c1033a035403b895316b21f5a03bc0d500f201f403d881d0d421b042dd80770c0225ac25581b080ff0e5c450407b83f60fdc209807f00f61efc95280d5120a22a41cf831310e5104e03e8399110d0fde3d4878283f701f41cb88ae81ab03541fb881c81ab07ec06a8079082608921fbc7a901aa1e0c48641fb87ee035403c834f12660d4c48e40d587ee01e41a792b30fde207c362842f00f20d3c1fb92b30fde089440f86c5098e19143f987c500f601fc0fd867f01a910be03c807d072e22bc26583c6882719140fd894e85b7133c49141fb80f23dc4112419d8b8e22f206ac92f254a248a03ec8a70ed6104c0ce80d511fa01e403f807d05b6207440d87ed222210bc48185e911f238d41d18fb5128a07ea217c2db103a1fb40ce8d4509ee23e216dc079033a01bc03b86c50c8a131c48187e3085e23b20cec8a70ed623c403c88d30d42089406a88fd00f601fc02185c90d8220743df831311d64a9447340d580f213b445380d5044a0e74441819d1c0a240a0cec0790db613b406a822505b621bc28b819c81ab229c27682db10de145c03b80d50c020e7444192db150e1a1419a8a9b1b8223d404a84b481ab13b4478854300f201ec03f88f925661fbc3f9881f0f8a239c32292a501a913b603c84ed11e200fc22a888305b621bc03b8f5289db23b447c84ed103a1fb427bd2b311e113b603c834f0d8a10be26588e680f310bc03c8868885f0e7c21744d99b2213e47a2442f80f23ca2209c86f05b70e7c45341fb8f4622f203cc079119a01e41cb88fe80f3104c03c41db824e185a03cc07903b60e643b5887a83b701e4441839d114d06c61cc889c80f3076c0d8807f00f20f9c74341b18362076c0fd80cb08be0b6c3b2842e85b701dc16283f30b02249a0fdc077085a37041628927035e3b720edc0770d32076c0fd84d905b60fda26cc095012e14544608e45129a0ba429c8391076a033a16dc077012e025426a869900f6) (ReplayFast.packedGroup 6 0xce419883350b2a164c02f81551d8601cc1578d0b11be103c68242af8962204452240739866119461e405f8d3200d45d685930b2a0a2c00f833902da15ac72792350d061a241bc82af00e6017c61e42af9a16396c3844073866a01cc63e88df081e31e2039c28b0d121a0c00f869902da00d42b580771c9e48d41bc83310da60584039866b1932081c408407385161a24341801f02da00d42b58e4f246a0de419c805f88ca12d201ac28b0d32007c0b6833500be02bc01a806f070601ca0b6c2a31c9d00d619c8699066a1b543698501015e004c037834f070625941578fb7035625d443080351d8a1a32057ccaf052a33aa02fc28b003e0ce419886d50d121b4c3438e4f246a0a8c1a8806f198630ec02f8d15000a187c09b8a89015e291428083770ee902be68a8663015e346c64b830901b605b493d405f803e0a2c34c8e4f246a01bc1518cc300be30ec1a8838b0cc6346c1848e770eba13942a9855f1a32325c22981f501b60fda1c5c5ab0a01007e26184fb003e198c145838a8b3b1a141f782250ad50e2e1c5853f87ce33fa1c5c3e70d0a1a643698c311a0232e4204859319ea2eb475485f7044901ce1578ceb185a0e2c2049285083a424a00fc4fb09860cd434c853f0672147428086090d0a1a64112801f12ca17c401f80730b3a16ae516923919fd167639e85c720ea2d541d28b9e8a7f13ec0d3856b0672262428086d30d061a1c4b3853f247230c467f840f19f115ae19a8699002604d496a8cae89f713ec19a86990a3913ee26186690546198434286d3044a17dc75484ed985a1356672840319c1130e14586891e410a2e1458289051a30b4675840f0812337c672912519c112ae36985ab1a59002600487408773146c1dc43f58fde0fa624587e68773122c38c43ada2fa05ca1d5c095012e38d41a084b525d20fcc0d98d6a8743087c1e3436fa30220a4749432f890e3d4a17dc7ef106627aa169c1ff05a5069e0a981a705f60894282881d0fb63a9443a42fb82a634420d3c6bd02a625e46a281c882a7054c0d3803f1f46089417ac2c50c060c1c17a8dc1066609b417d8ff7010e135217dc2c50c060c1c17a826d1b820ccc04182fa860f020404a809709aa0bee0d981af07d10b461898aa082a7054c6a281a700de3fc47d1835314a1093e88087e882a736340a9416b866a1814819881882a7069c33281a70f3a069c78082cd00de06fc35e82d1077218146c589cb05f61e544c48621012a0864272829b053a054c1258e111d3204e407b816b049d0bee16881a700de1af41dc89890c42086427290ad050e297a168c1a70a0a0ecc41287d310461c1c03786b305a2185c00a8f15072e0bec2398ade85a3069c35e806f0a0a207471683b3104a1f4c41187070d660b441e386b708ea0bea168c7b30fb60e5c168848b0f222a141a689a1104e26e2168cb85171a354c5c341a79ee20c1c0d382510a2e0cbc35e822516b24b6c16885d91dbe0d0e1c18cea85a308945ac8f5a84a3145c38f8a88834f04340d38fe1021a3f620d3c3430b9e1af47b883071c660e0c19781a706de02140408d2d04a20b4443e436f860e3dc41a1836f044a208c38391a70c1249cc18f8eb30a5a37320d3c3071ee20dbc40e87b31fe2122c0d384d315090dbe1128e4d0d8a1b04263882d0fc5069e1ce83071c66069a1a1c7d7065f0cbc7028224865f036432c83079ee217e2137cf131601099e345868f00ce0b142a783f31db90946014801704dd062e10385e282d73c7c0b6816a82df19b437783430dd9034e2828b5a80db099c50f4015802a2dfc5b1816f033e2e0428288230e0e20743f6806f211a034c5bd8b79114a062c30b8f590c1201b479e8b8316fa355471682b50e764a9a0c5c01516fe05bc0cf8b810a0a208c383806f06a223947b88b8300da37fc3288fb512960bfc07284450402062a036d08d01a62dec00a8b7f0c121834036419f81a62dec4db816e83170cbc1d540d396f205bc1a8801516fe15b42de8acd033e2e042828fbd073a208c383818b0b3a3a9c32880e501a60bf41d6418b83162e0c566801516fe05bc1ce8a670c1635145be419f83162e0c00a858f02de170c7f8418b802a2dfc30785bd0ada05bc472819f0bca2b345f083a304020dbc1288b810a0a16740c5839d10460c1c38384ed1bed0dbe0b786170a3622943ff8b7484a305bc26e8d9e82df18641d0816f16f62de41b78b81002a2dfc4748b6308e235741288b82874300545bf836f17022ce40b78b7b0d4e185c23a83a10a321ca45c183e708fa18a484b43a1914a00545bf861708ea2de41b78b8102de2dec1af8b7507422e0c7c3860912850e8628d912086df2de400a8b7f02de2dec2e28b390d4e1b0440e87db10b105be846801516fe2de40b78b810b9e2ce43508b630d82208c11286030ad505be00a8b7f0baa05bc3148eb482df00545bf816f0c2e11d45bc85cb16722e0c352836f16fa00545bf8acd073a299c4528f3d062618247f78b7486df00545bf84750b96341a0b7c5d523f101b679e8b7c802b2de40368b7b0ada00545c084fb155e207200ac16f04c200547f882ab8bae181419a894723ca465a0b7cb7900da2dec2e0801502de00fc5c082ab16fa18047f88335128e175c26191968557176c00a82ab02e60e82155c605002a05bc01f8b810d3201b45bd89310556)) (q (ReplayFast.packedGroup 6 0x176205ec699224a176401a8caf19e634248978027987600ec0068cd905fe1b543698c9703e6009c2248d0d25ee0f5462883f10e6e187a013cc3b001a336406e84f7080e009a01ac3e7006902960ac800d0322061460f8c5b18b2317c20f8c54806b393c14e80a5006902be26f847c814b393c14e8c3119fe029434286830d3216ec1e682850b61029634c807319fe01a41e68cfb050a163c2588c75014a27442938161192102960068ccf19720bf40348cfb01ba05640c781972402318464885a50e2d01ce34c88aa80e301ac01a4069882233fa01accff19ea102461840278daa1b4c61d8c971a2a059c0b0861f02f231ea00fc0a518e5003600f86850d06009c00683350662174c19c80c70b3a033c7278289246a17840d08664801b1a2401a8be900e20a8c672800d02b2007c03882a5051a0a8c14c858f185a18fc65080df0806477c670870f0b42466c71d8cec801b007c03882a5051a0a8c01a80270b1e1b5434c8ce512fe30b431f80df080610340348ce119ce33742d084b119da31cc223800c80e300d400f8d2d1e7e01c419d80f101a244b403980270daa1a1434186d3017a0a2491a85b502b202fc64b8d13187602bc20691df1a2a1c3c25881910e6231ec38b861e817f1f5c34c85cb0b9e2e4205ecceb19ca103c61640718d0a1a0c066807080e73cfc69686850d0603e44389195067501a679f83111d064a341de80f91df500d6013801f0daa1a6401a806900e6081c10a80bd070625fc9608564817b007c01a802700d201cc10a82110e120fe43418687097e02fc106820703da1b5436981a10df6034c07a813b017a25d209dc215041a081c36a869902363b146748c8f190604ec67240f582b21b5434c82a12092064407a8c23186e309461c8c1f027715140e08a390b9a28ca07ac40f192a31943998c7881a7056436a86d3192e321c63d922f19d6169415081910e2a30ec60a861e817f00d400f802700d201cc10a8211040e0a6415182a5017e1a644bf8c73194230b4647854302c20be43a740bf829e066c38483f9017b0fc466f4073865a3b746b183bc806b393c00f86850d061a241518289052a2cec2da84ab07f63b7496e88f5229d009e0138155019602f400f86d50d0a1a0c34486990d0e09fc5958f2126260a8c2d48215167612fc27281750ac9009e00f86850d061a2401380bf019a0c44187837100e1009e01a801f0daa1a2436985d304fe18947908ec3002e009c0098ed9151204ec30f4035803e1b5434286830d1200d407a827f1e42034c11c8a89019e0fec2da82a3054a13b201ac01f0d121a6413f8f21006a01bc06980731ef625fc27282a31a2901ce36a856900e61592069c0f901a6030424040d38d0a1a0c4388fc080e7007c13f86850d061a240b640358d12007c13f8f210d3201dc01a807301a505b625684a91f0a2caa069c01f0d0a1a0c1f38cdf19220a8c15085b519fe30c42588811081e058463c40738d321d0a01ac6d5006a3a749628568806b1a645f2401f8d32007c2ec8034808b271422a8970806b00d400f86850da601140b68ceb054230ec06991ab00e644ac7e2846507b101ce3428045003e1b4c01a816d01a633ac1448cc30d322eb468d80730bed034e34c8099181e346a052cc2d02c2323a022c01f00d21b5434c80451dbe49cc8d383cd19d60d0c15083bb10e216aa022c699006a2eb400f804505d63c3434c85bd1b71011634c803511c61a6400f80351b721a6401a8321147e21dc7f94035803e00d4052816d034e034c40e86850da646ac46c8269008a3144145867b052e295417080ae852f069c00f80350d0a1b4c8d582c511b10a2e57a839d058a2a2a134c01f014a05b40d3832117fe034c411870704d22fcc6ca8bc284d302940b68b191e66069c601869d17a22c642678d1509be273477c8f8117d905b600f81358d320f32052c5c70d0a069c00f80350da646ac46c813510ce346c052828919d504d60d3801f0d0a1b4c01a91ab0d061a1c2338d7f0bee3f142328709026a12ea022c2e5008904d65168cff0092060c93040a5998601ce2cc8ea91a11011634286d31af900d600f81a7069e026468d8269006a01cc0488bfd182201148e34073834e01cc70c8bfe80e70d3c0394035869e069c01a86110c16302c039c2250a0a207402fc7db1b3100d61a781a7012200d41128505008b19ec40e4035980e301200fc685066a011400f80850102004c1f781350ad632bc6648c51034e0b5c2ae8895113e22443088d1a803f011401a801f06623b0c6db83770e11007e01a8045003e03c414586850d321b4c19882a1055e33ac670863f0b2a2eb41a789651eae3adc2fb4045854a007a01ac01f054a007c19a82a1006a3dfc67540358516007c1508035052e032c34c8bad066a1b5434c8ca10c7e33ac2ca859319c233b446f8ce5074e0114639835519ba204c2d48ce9191e15942a285c117e9011602284b1014900d634186892351007e14586830d121a6400f816d006a15ac5d680771c9e48d402f8cc3187601cc065815518f60de40b085a9192d01ce19883351d860ddc68485991a36237c516405f803e0a2c34c816d006a15ac03b8e4f246a0cc402f8c2900e60c2476183779022119428043098d061a24065815506f231bc2d48161191501ce2048cba80bf007c34c816d006a15ac5d68e4f246a) (q (ReplayFast.packedGroup 6 0x163c17e8403081a003408e8ef523160f9c67a8cfb0b4212c468084a918ea111c2178cfc806b0084005800d0d3233546158cb3023a00d4387919b0806103c6678cd119b2051c44d85d9193e45e495e4035801a333c206840319ae33441e983cf07e2316c01b84b102ba31c2010c00b006a1a64010803b079a344a01dc29119c90086006803b006a1b5434486d300e6029414880a7059a031c885835106c60dec1b3838f004233646578cf318f60b740fe8c5100960d1430f8b23028500860068699004224542df80d318e2316c0b0813703a63232069c6990c9e30245db8df91946315c1e0813703a63222063c291026a02be0068cd9195e0b3c66440a7814a0a44039800d007600d4053910b06c60d9c207800d0016016c66c8cf318f607f425385ab1a35029e052829100e60034005803b023a00d436982f1014e33646578cc9145a16ac7548d1b057a3432053c69900422ab2052c073001a00d434c871080e700ec143814c806b00d403985a70a7d01ce005803b006a28b414884d480cb264c654403b82da00d698e800b081e009e1f38cf880431a1436981a700de0d3c15d8dc88017002c2dd8035001a1a6415683cd04fe009c36a86850d121b4c23e83e72582071422b85ad1832120407680210bee0f6c9278e1b20990086369800d05ee1a641a782570041009e00585bb006a003434c83cd05660ab413f80af246900866f8801f801a029c6238c41059e3112005d31d006a002c010813b0d32002c00f800d0bb2163c01085a7004e00ec90b83cf00a600140788c5a8077002c34c801f0bb2163c01085a10b4e009c23e86850da603d465c80df1dea0204092919b0bee1c3c03280d2804f115c0068cd7197e36a499b8c4e80433d440a7401f9876345405f8f508017031c0138035001a1a6400585d906c60ab4691803120164a14038400b8042002c0bc8519004e031c0528035001a163c0398155055232846478ccb1bd633b43a2831b0076036c0fa83011fae031400f84f682ab02940068155052212c40bf8c9f191a336c6598c7108a645e413d417f80b603740bf8c891962326c63681f508a613e42128161243d05fe0bf8453089633146878da9024a314a0bfc0dd02fe322c63581ff086505fe06e81f508663314637830104f501ce0068cd9195e325c4278d1b09620c04229827b18f500860058179004e031c01a800d08b6489c4d8802106c605fa010c45b244e1b4c18f86411a42163c052800d0daa1a6403985a3031e00840c2923124ee077c076886118b603c462b402188b6489c2c7831f014a1a240ba8159077a29841c481ed10ce066c0108ca7192632ec681844b0ae1008606e844f004231b42198c6e8043113c0008cbd004231fa0cdc00d19a231c4640802119a5002e0bc8519004e00d400686830d321bb400583630bb201cc4d8818f86f60d940ba400b82f2146434186ed018e00d4006869902fe176403985a31362002c1f38cce8017146434386830d321c8408686ed0c5a163c05284c701ba063c6448ca7193607d422782fd0015063e06e85190d061bb422d81a7266e003436982f7031e0b746218c3f189a0bf412281f5089e0b6a0c7c69915622ad454c8a8f21ee2a9a0bfc45b001a0ab40bf83e700e105fe2d6842100620ff20bccdc302a10556341869905220caa0a8c3e719f9031e0528027006a30ec61280c70aa630e40aa81f50d3230ec2ec858f006a309c0068c2b185236a42b88c1d0896049461a40c7984a1a642ec858f184e003461584e502b2031c61081f102aa0aa461481911dea307c7ba875e818f0034341818502a212b415489b10dda0c6c06240a58d320292013c699018e009c052c55f02f205fc2724027818e029401a8c27185e003461580270b1e30940f9816d185236a42b88c1d087e03b40928485186a154c2258c3882db30ec0aac2911859038634c816c814b02940aa80c7004e00d4006869905660ab413f80e102db157c89f40e1801a3364679803b0daa1b4c64b923503e60f040ac819123a2073430f40a582aa031c013858f006a00340b680e102f211f42a18553014a066c6f58174814b1a0c344829106f248d40ac80a5031e0374970870f0e2a466c3a88ef51982322c65b82010451063e0068ccd191a32cc13c8c7082f303dc897855f090a115c38440e18d3203842af824281c3046c00686830d1203842d38deb06f2029491a40e1801a05d40ac8191136203841f38cf481c300340708ccd191a336c6388451061609ea070c05b25c21c3c1f38cef1922340422880e082eb1a6427285530e1105b6063869902da12c4272855f0aa6009c2c7800d1c9e0a441f38cf519de333c6488cfd19720bfc06e81f3089e002a0b6c1550076031c0138035001a05640c2817f1bd626c41f38ce119de333c6808c9103e615fa0aac03507ce3292063c0c71f42053e1f38cfa818f00d4063813b995632941e983f10e01031e01380c70b4e115c2c7848107ce03b406f80f5801a333a078cc591b5220fa06fccb91b52312a069c69925c2340426d84d1019b27945f140c79876345405fc6d50da601a490b8053017b001430f4027817a11f405f8c3b19e634640138d15080e01a48928d08804f003466c8c3b006a32bc17f855f192e009c75484b11a1a31ec225827a804f30ec01a8caf1a12009c03840bd817e02f467f40bf8d32) (ReplayFast.packedGroup 6 0x480a01dc2c50c060e345308591063e10a201bc39715c2009c583800f027a276405440358c1a0242013c00f211e46bc09e80a9072e251c706833515c211a43048ee910621ea43f6843d011221546e0880e803f00040c4401387562802007c26f00022c2400782250026001c01f85172601003e137800f1612141440e87db00de3662007c00f152e0004003800f1612004c3008feb003e1154549401fa11e29a2007cb090a0a2074037801f004e003c048402780260cbc003401f8026001c2438f5317dd004e00f8b0900260894282881d0fb602447528b00803f2c2400381531e222c24054869d00260894282881f072e2e1c5c5860d06820bea009c0131e222c1a009cb09003e09bc01391c7103a004c01a867b002900d61cb8013803e2c2401391c7103644441378acf1fb200d455d8f4f1ca2182400940359fb222d44fe8006804f02a40138acf1f9e0bd40034027800e02a41ce839705ea29a200fcb090b9209ba009cf3d1605003e33d8bca801b182430781fa800f001c06a89f6800f0e7c742400581ca08842a64001800e393c0008005001a1b4c153866c800f393c00280010d0a1a0c34c80070a7e0f3414785b0801708543e88db4800f00041f382a719bd00160008e4f000e06340cc800b000a053a005c3e718c1001e00580071c9e000400686d50d321b4c14d918110860bdc4b480130c4e315c62d82dd054e0a3c630861f17b637c2005c0071c9e000400686d50d321b4c07781930536061c03a82472302006c02482a705ee31844968969003e46cc18c82cb0406259418e83cd0a7d001e7278001001a1b5436981a7000e064c14d800b06ae061c8c082a705ee314466c8caf0c3e0b74013400b8c12393c005907507460004003829b03264604153828f246a000400686830d120d440378a0306f1002e0058e4f0002001c0c986d50da6131c1ab800f09fe212c15380bc801f131c0058e4f0002001c14d8193001a1a0c3698687008a4cbc25d82f705e2119418c87e48017393c00080070536064c0778609001a1a6436985190412003c178800b08da252c02285bb069e155c339831d0799002e00686d31c9e0004003829b01de082400782f10326002c1ab8035054e02ba01ac1a712ee134c548400b9c9e0004003819300160a9c1ab8d148017393c00385550015009e4bb8a91024e2972003c027000e14640d38609000a00d423685cf069e173439e861b181500d60138005000e14640d38e4f0c1200044a5803503320a9c68a403580021b544218596804f393c00086d50da6009c0cc818d18ce133c01a82a70c3d00d62e7834f0b9a171c5ea861b17a1009e00086d50536210c04e40218c2e24dc1e340138002063409b4007800e393c00086830d0e3dec0058cfb0092485c25d400b80021a640cc84e4800f393c00086d50aca158c079819905360dbc04e4001800e002c25c800080173e84009400180264c74010800b004e0f9c63a80070aae32440f880f5082202fc32f8d010602059406e8463098e1a0c3698523169e33dc22680010b6e32e41418ca4804f003436980348043004c98e8407098e001c005800d0d061b4c34380270982008401ac4050cde226c3ac40218d06004c26386990d0e001c98e8407004e13047e487c9082202fc28f9249034603b41ce80210965009e00286990f9212e4631817719c1008600686d32391004e98e8013029e12a4003401387ce008403880070016003434c8035199e33d428f85530cbe32442728d01095a0564180845118ea10c466f80fd03223182003c6830d0e001c00984ba80432f5c67d40138026001c0a88e4f263a008400586d508ae00dc2a1847b0ac60f9c013803b0daa158c3418687097e00140be8c611e3a214a01dc3e7004e197c06e805b0d061a1c68b830108a612fc0be808d19e2080436e87c7016100de00383e71c9e33ec34186990d0e1f2400284bf02ee3182013c06919f5004e1f380f4800f0f9c0108e4f02a24c7400580e119221a0c34c8687000e1c842729249032203b4630803d1895001e2a18027000e114c2258d0119ee3aa430d845c800f03846488543004e12c463a816108f211ec0068ccf00b6191c36a86990d0e00dc680865f19fe004c0038cef063e033c106850b190a1c7467b84eb01fe31840c880770b9a270201bc4b118ea05840fa800d199e03743698609060219b42db829d1949009e0708c9103ea003466780dd00b601c467a865f089e340427c83012342104c3e5802718ea05d40b081910cf23182013cc9103ea1b5434c81850a421b7467791d506ca077c4308c608043009c010800b001a1b4c3378405006e0f9c67d84b1006900de384889b18e900d667a8cf9080630c2013c00d00161b4c3378405027e1c2412d801d005e226c67c8c31199e33f422281ff004e000465c829119bd009e0ac815d02723182010c021001630dc013800518c9009e36a84c70ac20034369866f080a1a0c34c86870f921d6444d8de08043103498e400b806a00840068699004e30a4618800b055a309c2ec858f1b524bdc60e400b804e30c40058c37083a0f4c61984011501009e0058027004200dc1f38cb8806f100c01b814d053a337c0a38ce0806f00d417e840d0042002c0068699055a176401b8065194a32ac1e983cf113612a425883f1188232c46568c6d18ae111c0ff8940806f))))) (q (q (q (ReplayFast.packedGroup 6 0x4264205909d05262d4a038c259040e03dc120836b00e205ec0ca8dd308b212f2038c20704b203dc11f8605019e0c6c24881e100e20ac2067c20704b203dc12d836b046e116406783bd087e0d4407b924907ce41dc84f909b1c2e37441808727048603747b58ef701fa0b4a12dc36b0c0a0ed4359881884b318142a8808c84af36643f087af0f7243ac0d190ff031d093e0cd824d872e06620bcc3970335059657b8178800b00140b240cd800a0332123c00511c5053e002814e801b0014006422f800a08ba03bc00500ed08e6002870a845300145d64227800a0c32112c0051b7108860028ff2841b001451f4201800a1d0a0fec0050c6907ee0028c0e83e300145f841ed800a460a0efc0050a3907660028eac839b001448b41c5800a233a0e0c005127106d60028b9a836300145c041a7800a2eda0d1c005177d06860028b46833f0014541419b800a2baa0ccc00516e106460028bc6831f00145e0418d800a244a0c4c00515b506160028ac682ff001457d4179800a2eca0bbc005168904d60028a74820300145dd40d7800a306a058c005179102860028bea813b001459a405f800a2f9a01dc6b50766258476b878106820e3c046872509b204d40de4035a39e033a013c517004e0edc1da883a804f3cc43798d510be9004e0028b35006a1ada007c1b5000d001601d8027001e3d04009800f1a22009c34e80a11df2001c2698005013a069c007801f062606dc1a782251c7a0e8c1cb85ef174500160078013000a3442009c027034e003c7874005813a003c013869d000a0c4c0038ef91df90016009834f001e00ec4e29171104a1f4c4118707013a0b340138397049e14ac5b488ef0009004e04e89cb044a003c01d89c522e2004c1a0805f02fd00ee0078d110162009c1cb809d001e23cc01d80d59ea627f2058c027072e069c007834f174e2e841128341238e0dec40e881b0fda44447308d27173d02860328027804e003c68840278142069c0078b21016222ec7d189fd004d02c63f4800f0122183406b82df077e2b4a050c0a10a2e023404e40a1834e0f1c0078af3164222ec2659171103a206c3f69111013a272c01680a101220894572834120121de40038b19044e247c06a40a1801e2b4c45d83131ea6001c0bb8abe813b003c7d1408b8c3a1d1c0b7406f80d20fcc45f83e1117e0b14058405f903e003c28d85ed01422ef45e94013801e14aa002c47325a60012007c03b034e003c0378505103a1f6c045805f0c060c0c2c682610026027202fc05f0a0a20743ed806f0b0e19d4282881d00de19ec0ec405f914a0404282881d00de017c032809082030d0400781010a0a20743df87db00de4ba40098313034a05441308007083213cc2c4408b80de141440e87db011609842c6408b8a0a20743d98185000e1a6c00a81890c2e022c28288250fa6208c3d0881d0f521f6c037842302f10626007801f0139061600780e5013905e60c2839702f200520c2c06f034e21420bfc007123e04e47a141798a0a2074037867b130100fe2848006801f00ec282881d0f6600fc0e48ff11f02003a01fcff1007e2944037835282ef2c841e383a51b8d05d610385a91f6105b61af800682cb2d7c5ae8e6f168d058680f82f2819b2f8c5df80cd06d9055600092ac82a7394c00341518b0222fa0a7c7810de21bbc5d685190c1236ba072c60501c904ee1838a008253426c84a84eb1fa1044e26e8573234e14b448d91310d5206c4094813b02263d7a0a6c18d2559051e6b884eb1bd104a60948f86800b1e347ac8d9508a60c040024145899a049c7d54143821a001a000c0011abd04f6000896e8277000431d40478002011a09ac0011f85049600092da823b000431840ff8002409a07ac0011e9503c60008e1e81cb000472240e18002156206fc0010ded036e000847681ab000475d40d380024c02063c0010cb902fe00083d6817b000425740b18002141a057c0011b4102a6000917a814f00047f540a580023c9a046c001126101d6000825880e700041ee40718002491a034c0010d2d01961cb801480970004348849c809311f439f404587420e7c021ca21144628da01ec0010db100ee0138001007e010c112902712921a847f885cd07a1009e35e81a7044a3bf44bc8fa3099e0c4c0138007103a1ecc34d4027a2e21e6a002c78d072a00140fa824c801f1a6c003c00f004e001c01d8469007a138c5c2846f16c900f601d800f004e2e1c003899d033e00f45c68b6508de2e1400f8a6909a2009c33e8ace807b009c01d847116c900ee0138b8700762e3400785d7102e009c4ce8027159e003c2eb91f9033e27cc1ce8261055629a201dc027170e0f9c013800f027a02a42e58d07171600ec5c48647000e2b3c1ce8a690baa4aec23e90de8077191c0078d5d028900de1d58dc0804f0e5c5808397004e2aec0078037136e2c0a01bc397004e2aec0078f89160e00dc09e80a90ada16f401d8271077e35b201dc397004e2aec0078f89160e0df409e80a90bca003c357803a806f0e5c0138abb001e3e24583837d0d5e04f4054803716061a8c2de860f0ca6201440087dd22223c8c2ef827100770e8c37c4037936e003a013c3971f9e0e5c0138b07000e003c09e80a9074a1a941a88ae1006e4aec16283c708e600ec3499205117e182420c8ee904ca20c419087a9086e) (ReplayFast.packedGroup 6 0x38e40d283c70a2e2102031c5190a3605b201dc5cb08e202744ed88012222341c0b2803b03120e8c7748e35030900ee2e5847119c619d46b7402d8626076200bc3ef12c9000600085d7002e00b400085bb0d66077c072803705a2091c00386f102ca14641108dab02f1005e00b818900760e7409a403b802e00b40d886b30332039401b82d1000e0594245814e805b07244ad80010076175c4bc40178bae000600b80010c0a17aa00bc00104d6033a000c01700c600b400086b501b20ecc1a08c491e8a0e3c0b98ed71e5602ca000c02d0002005c031910b00e205cc045828100ea0d1c05d803d013e0e4c27e80b28177018c0b980170cb6027c1c986ed0a0602ca045c6a903be00b6000801701161a3c35a802d182d022e05d860502c6121c0008017011605bc01d86632216030c17840bb8c0a058c243808d0002005c031851515421acc2fd816f1692185410c8e7f01e60a1494a89cb22e63634070813900ee13944be40019692000204fc3b701922b9c1078f308003000435986f48003005c03180c101b6033c1668605011a03748cb866d01a203dc07680f30c121d3477382b504c2000404f822902ca091c2e08b8e813f1aa4364888d09521b6c32383e70caa2f7c256809f206a371411d80ba813f07cc1944001811a1814031919701da3b9c130874d056a25ec336860901e603dc00b86e7076600dc1c483850d921b2c0e580e9017e03ac0b0885d0002027a075c0eb10e902fe8a680be81d719546888b8f219e3f2a074c1bf07ce070c00091e081bb005c72492971d1200dc37940db93f6221407c8eb6819f018c33240b3837a045c08a80b28183018c3a384870cc902ee7b384091eb902ce8ab8068813f06ac0aa8139013e0ab203ac0750501027e00d828080e3005c8858a570d16160c140402b8a6a001a00bc623002e00ac302814a8057005c03188b10cc9005e00b81ad13123b0a00bc62300c6005c0158087016603043a3847f0e92001c038866b0ba207040b281cd07d611bc12a40718e8e018c302866480c7044c031819b00e20e740cf40718226007c0ec40639c0a044c086800702ca106c0898165048e34fc8d38063045218242e083ca80c7059408691a71a7e001c30482290b82018c6fe819b04c6067a031d273006f018c3028a1d00c600dc1db83b50d660764243816a806f018c04f83a3006e033c3b98229048e15b413086a300e20e5c2c581d90fb20c4c88881ed0dc501c62b683c70b1607643ec83132222369c003403784c2018c01b83a302ca091c0ec80710452036c0d281b70176001a06dc16501b6001c067811f083605e40fe40db8ade220428a841903ce047c0448d3b016101c60ec806300e206dc44088090726117410a83410ba6458a038c26102ca091c0038071034a02ee110824f0916293a038c1d900c600dc1c98071012e356a042c349145d01c624383411cce174c1fc8eab22c5018e19a81d900c6001c1c480370a2a036c0f34063858a091c04f81650712139c55483e700e202ec23482570b761704114827f00c60dec3e484e51c6e093a031c317010a04a403182e2817700dc162809f01ba1b6c27383a3056a059412381d900e20f9c5548389059a03a405d80eb212a425c09490771fea3f4420d851903de0634253907881d70d941bd80770f92139442b89c881d30ec42738389062e021446184b5043204a414d80fa80e3027c15a82c501ba1b6c18b83bd20e6181403840dd81ba0e2401b80e903b2036e162838505820e2418b8085013e1afc1828515123e025404b8bf70066036c1f3821503f2117c23183e481d329ec0ec40dd83b2001c1628165048e15bc18b82b5013e00dc30281f1076e037405d809504320584130811b06b21f643f087eb0f721dfc8db81a281bb0edc12d409f866a0374074836b0c0a029c72580f5006e0f9c075899505e60bc46e5847b062a024c07e834102160ef4409829d1542009404f822f0962222a07ec39315463ae414e822e81d70cd406e80e90b7618140538e4b048e0ad4162838502ca22244fa843881d318140538e4b1ec63e4c33940dd866a181407a8007048e029c04683b70762074415a82c502ca01c423480dd0b760d843048e6b0fe61fc43d7883521d606640d08ee9016103760b28d990fb21fac9538239073607f2038c165048e19cc33785bb0c1210e201bc335006e081c302825901ba0bdc0388241053a03dc3394071806e0dec03840dd80e20ebc12c83b3006e07641b58207012a07843f283ab03aa025c120816524ce064c0cb82c101ba091c1f3824b0d9a16ec2318723041a0884844800681bb115c1f3813c80e300dc0ec8259040e0e0c118825b077a164418f83172532461c4b6403783b20dac03883a30c0a00dc1da831f062e0ebc248867125321dbc0f0914703aa16ec1308253048e225c2e9802f04523cbc0b280eb019f0274057c397020100de1b5807104b2081c30280cf006e09048ba80e902ea0bcc6e08261056a059405784930cde04cc12340af9b8218141798385148e03743c586bf015d03760b280251f5a065201bc36b040e08c4115825b0b2200dc038836b046208ac067816501ba03f441c8195800e091c1f39097212a374484d840f081a13a420d89a5034503f623189c281bb15dc42f40cf840e0964077825b06d64aac11585910682065403883e7212e)) (q (ReplayFast.packedGroup 6 0x20c3f787b5009600dc02381e4806f08cc28b8139006e07a2025c517012e07a4023c11b236e088200bc00500de011c10a82b7002e1a541c9904d0582012a00bc00500de011c1238517108205942b7801f042a14641d18035056e005c01780851b6a002415a8119010601dc3f787f10f6a20d4038867709161b8c0504071819a049c24f4047842a0adc28b80971a6a351c8d9804f00e208d42aa8557209a12d423186cc802f001400f851700de210410a86eb0a320e8c01a82b7048e00cc023904d077a1a3c349831b00120d2c00b404782ca15bc1a08047072608a40fd82b5010641e43f780d70faa2162038c341070a178c177406f800a01c410b83a3006a007c123806f06820e4c97482b502ca15bc04187ef0fea1fcc3ea87b50f1e1ebc6cc8359017246dc0d1801500be106c21a864f078901be0028071046608d40378035056e41342c883830d260e142cf886b01e60f9c094407180de001415b8517003e351c0f381e5012a046c03885911b6a12048ee8f1c80e302240028035003e091c1a080710726059415a856f01061fbc3f987b50f5e46dc21d81a28107179c3bf810c80df00d400282b70a2e0324065822d076208447628d4700de218c019812f07060fc4094406f800a145c6a38035056e007c018802f005a190c1f383cd0bb2389c0798dda806f0ba401e4035800a145c01a809f000d00d600282b70a2e00d40f3806f046a00da037c51707220e3c15f86951cc603740034035800a0adc28b8097012a01bc06e808301b600d2041c0050a2e0adc04b806f012a00da037c00f000e02fc0194037800a002428b884101ba0b1c03780ae800b00dc00280b501820adc01e808307220e3c15f82e90d2a0d240f381e901d6001c81c845f003a08ac09c4083806e001405a80c102020e8c03782c105d20e140f381e91d22081c07880ed01d6481c05f80bb010503c60b28419023e08a435c80f1207210ac0078083a2ea04c48a2406f8746059405a80c107261a543478693068203ac003841908ba0504409811f063616e41144037800a02d4092400580de001404182c5072200dc112408380de04041238165010600dc004813500120e4415a8e3d0ade0554953817707ea0052041c225000b04040378247010605943068005031e106c43f87ef0faa1ed430b8359236e02e61a68008800b059430682470ade146c73781a30916001415a8ba520f204240d040058a36191c1c8839307460cf41a087190d4a0012041c06f058a3fdc97483910d260d041f9920510c60c7c40983db018a391a037c009023a02e40d28101048e01bc004808302ca15bc0b2851b000a1a9419f81511cde410c41887bf0932068a0a8c19108364a0c245805e8107002403781010a3606940418a9d2416106430492df0f8a0e5c41b86df0d4a05da041c0b9001201bc08081af072e06640a885e30c7101be03780830f7e1f3c08080b90a3600241128397231e1e320a8c225024a39bc0b2408380de0694041810125be058420c815102c901be05c81a50202091c1a0851b034612643e187c50fe220dc11386b902c605942bd806e82c706440868d5726361b9205cc1a5017205540cc40b9806e04041238155036a02e40b2856f02c21f043e187f10efe0ad41c68009068208841f481768173146c01b896b153a482c71a82290832182405c8ee125bd058620d92df2032185a07cc7ab0faa1ed40d48358816302c407c80a0820304040aac3970011053e11283970c1a040200bc165045207ec12683970202005c00a414b89e209320a0c3930722085498a40d1819e03440fc413d88c203ca09ac41b049904ce20d8225044249fc3e1820d0f5a1fda076c0c1016a03b208ec3970369045e26884a0822b027c01f410d83221834058410b9c2a34c46bd40fd8f5a43aa07dca470b22121207cc48b1fcd03de04f802b000d03d6273854081e7139c21640078a16001a076c50d000d03ae287800681d3144400340e58372001a070c427000d0376292800681b714a400340d98a76001a06ac539000d03462998006819f14dc00340c38a46001a060c1b7000d02fe24a80068177125c00340b58a2a001a059c513000d027e2478006813b180c0a0408b80023b0203ac397016901c604083aa80bb044c4ab403b879218ba016c2ed0239004e02e85e8801b1b5c3864009801a004c1e3800903360594003903102fd0026004900503b1004e0cd800d02ca0024123856f00021adc009860919c5004e8d3800980261adc00680088027066c3238247001a004c01d40259cbe459c93640178aea1a8c303841b09161fbc8798e8f023d00260ec8189000202743028037014e0f1c0bf80170dd2001c0048391071a06941a090410309002601b80170dd2001c00081890c0a029c0bf83c702ca091c2b7809d056a00240c286a5074a0ee47468fae801300dc00b86e9000e000430280a702fe0f1c0b282470ade027471e81a50012066a00bc0370c0a029c0b282470ade000404e84191bca00941f183db0a3207dc4f6838f1c7a08a43478185107a1a945fc400d838a0b1400686b7006e076454e920b0722118470181af066e005c04a874c801b07640e2800d0ace00b2006c189001a0bd404e400d9062180c16281c5001a3ba406a8184805b00b400387db0f7e01d4038809c80eb091c5ac813b243608a2038c17f254a) (q (ReplayFast.packedGroup 6 0x3f600280b1099a03f205bc2c90045003e0028017001e002c0588eff1ee603f40af815d02b642fc6f18ffd226642c200bc00f0162005c0be8047840a28a200bc005008e003c00580ef0162042c08680f902a6122c0808159099a082c51481071a6602dc1098419201e43f40b386c70962215c00b410d81623bfc7fe90c1095a42fc0b480030302378c25690bf0972101c85c410b8a36054a023c00501de150c0588d970702010644c800b01de0444001400f800a02c400786db06ca08441c08034801f0014077800b001e042c02080b106fa00140d283a30a861b6c2c88ab901821a9428d80472386395c41884c70f7e1ab425f848909dd010600280b10702150c001810d22ea0104060410d80060e24058874b021a088c8c0829b05420bbc52482d502b61e62086c4cd034a15343e787bf0e820302085c005001603bc2a180b111320424001823d021a27c41be810a801f003c084c005070202c2007c00f1132002c0778543000608f40848111821627c4086c21d02463b32085c00501de226400184cd0016150c44992d31d9a27e403a81c90f9a02444a3911120a22552084c00506fa02c2007c00b01de150c36d800f0006042402080b5013e001e7fd80068083150c36d851b008e0102084c00501620df42c840419e323e340ad815d201e1c0c705400f800a06fc00580ef0a861b6c058815906fe1644007851b008e3e3442d8fe4801f001436d837f056e150c05a8ec503d20794824904d0d2a001c0078041012e3d82007c0050b22085490386ad013e13041ed8db48017001405880fd000a014c08d80ef0a861b6c05881591e3a04dc26b837d020e291c2c880b501820adc9488d4720fe4b3c005800e80a703bc08084d7000a02c41be810102b204dc077811b020e02d487a8f1d0db60adc73a80530182351c10b854d0f9e1ecc85884a101f1041e7d58ab901f2152a080c005016203f61c0800281eb03041c840ad859202b2078c1710a9903be1e3800501620df407780f907460e0400184d101fa474c26e91f90a5e03c42b482a3053a0a441538a2901e903f600280b106fa03f455b80ef0702000c28b813701e227bc090855b04363b3207ec0ef074a001435684dd23f23a2c2ea8ad915aa357456940f9802a0e9455c40f5a11640ac82c8e091f160c9c0ae83251e2e077474a40f1800604dc44c84d11e2e048c09083a50c6503be00280b10702000c1be86db09ba47e415380ef026e226426890bf1c123c5c523928902ce4032077c00523f21754058837d09ba0e043568e8b0006145c2b48561118a146485f84d115f22bd48908af281db2ee42e58ba681c7172c78d83ed21bd03763b4800481b7265c00240d99e3a0ff206bc4d109ae185a06ac10725590336002847d07420922061c005132e137435680b3013e030c0dd40cb86fa0012028c46b00a103267c48004818f106474b40bf8a32146c05dc0b5004d02e6979911d0f9d005e08580b90802005a05ccdfb1bea13ac6b940b187ce425a057c41725e21e7a050c51b013d026e23a8f96807f001435685190a36131405a8ea9007d02560ed83c68113275400240879bb6021c0448092802f005c6bb4093a1a613ac7ea4089881e051a043d0dd081e37ba041c0c1071d01ee792860302760b14500920b00ce0e440e380c70585014611e805100f5020693c800480f704dc7634077881e2562038c1d3047901be2ea800480bf175c002404f8e5e1fda002c00503b1012e26480e2808f085407a403d81fa1eda01dc0b301b6001a01bc2c524162a7423083910c060c0c01b803b01ca026c00e886280770b149058a9d08c2180c01d8368806f0b141c6834907222a7405b80932596038473340359a9604440ab4033813e030c013c0c1000d005e70084eb1c15003623088628013146c82e400583be00140068d910182069435a83b3048e005c2b78009006a3d12006c005006e009c00683b7076a005c2ed8009000200f406080b501aa00cc0f381e92412011c100822a808f0e0c78e824f207201ea019c0811eed009e002852d001b001400480330286145c01b83b7048e005c00082510d6604b437684c70c12003411a86370452093430387ef0faa1ed442c871300bd00360028047070601dc01986b30dda145c128812d014e005c2ed80010aca116c1f38843001a009c8ff8734808f00147198033800a005c2ed8009000200f406080b5000e03b400780bf010e00cc2158d351a8e46cc0278f7922e900f6123824f08360e5c0d381b5002a122c07c87f6806f001401b8f25008e14f401e40478d66001201ec6f1000900de00b8005001200dc00091a70de6146401583970266066201bc037056a091c00b856f001218242f387f30f8a00f40d280c1072e011c0cc403d848e005c01b8609057e3c942ed800500120e3c34786f10116146402580b501b200f431b82e905ce1db411880ef070626c2025c56f056a179c3f987c5072e06643c98014808f406400a4037848e005c2b7800500120e441c681a501821a3c37880358dde1464304814a802f001417a8164800b001401b8017000a030400f804700be122c01a4047848e15bc00b80c1034a02c4306824f083643cc110403781fe059201ac2470ade005c06081a5000a007c0048397029e126c0cc4017800a145c00f8247006a005c1c8838f056a0b141a481650ade) (ReplayFast.packedGroup 6 0x183c36d8609002600c406a401380be00461cb839d014615b419f86110c1e1a8c30480130192004400a4013872e032c2cc859304e6028c06c877d0f3e20c4351833f06ba04fc8b6851903fe005408080db09123ac4081848d097e1f8426387b9082a39a425080390025036e2b686a312bd0366065859301461f6c75840d5976202c453940cb872e0e74051856d067e184430786a30c12170400a801101920d6c33d877c802304040868131098e2034538839f0912122c00880bb13c503261d18bb1241629ca05bc4571d520ff41ef85f681470e7405140b180ce482c90282c50bc61a4c2a740a38c1e18241cb8ba3026229b200cc14d003101fe03f80188143028c00c409d813a0062030c0610031026e1478018812b0a9c00c408185460062038c2a10031015e144801880830a5400c4031853a0062017c29b003100b60208018804f0a4400c401d80de00640aa8197003a044411e401d82aa04441f3801902aa065c00e8ad7041212a49558048803b00640138155032e45d400e80b509ea075c0f080f3010e0a8414d8ee702e5007600c8155032e3ce400c802702aa065c0388901003a00b410181d5255605cc0d9825f165e015a016c07122ea10ac040401d8032032c018802f003a484c0164081822a021c8c081e880e345d478e842b022a01c40c38086804f00640aa81970296149c2bd917521f203f41f38089004e16bc75f828f0091009e00c81550112065c0a585270af6131c07e84a509520fe400c80cb0052085c15b80ad004e1b5c05a81d71f3201cc2fb860914a225246b086a51a3d009e1f38217024a009c7cc8095034a037c2ff86090102294204ad1b3010d022697384a9122102064058d6080e70b141c84055958a2b641d28b3280a3032c00c404980321b34020825c8033012400c83b300920064084811d258612b41a083728093036c04480190092026c039404980e6006409d83e7023a045c00c80950c7e0dd495682a5009241dc0df902305fa047408b918100320d4473b875b0e361d847404049823a045c02a8ef70092014408e811712c600847d98475128501ce03983e71ba101ce00c810901420204942834100e5020608e80a10962045c05880811ed601244d688cb02ba45d406c8ef68103047405880a10962045c00c8109224645d405b800302720e5c04040b780d6047408b83ed1a81028600c80a1019211f2050c06b1385026e14f813a812b0064149813a80ab08f425b805480b311cc82e40198032012608081388033047402c81170962044400c809502ae45340244095823a01642588111003236ec4e1401980b204740c1820b01aa4604088817b03c6014400c80b108ea1d547b740199b76447c00c815a811b11d42378b6e8103267c23a89a680b3047408b805880fb02d4046405980fa040409c80b70112036c02c89a3133e26844d384751ab9016602c807d81b6020449080950102036c05b81010272022408e84c70446028403e85490f9e1ecc0af809b169639a4560415f823a131c5a68e69158902860408223012a02dc0808139011204742638121007e15243e6911101422f845a68127158902865a581271581025604081010272036c05b8089023a131c35283a5012a088c843803f00fa014425b847510d9025604080db12410206080813901b6022408e84c7002a02045ca8b93012a353c5cc4081802a036c08081390112047426380a1024e057c0408bab16222e8a0afc101027205c202ac0551d8d01f60808519007e146c11e8137013e20bc45b807d098904a61cb8990816f02dc000815f01b604a41cb83a0825300040b740b782be0e5c05b815f01b60474590812902eb045c00141298b8215b4694811d098e056453c8b3308ea161c85092d2816f057c04480db02ea000409485bb072e047426383c7164a2c6405b8af525e21f3c0b1c1630a9905d60af808914b1057e04480db020204e40ba815f02dd05d600a811d022e131c0ba817715ba2e9c5dc81271a9d05de0bb8b9302e22e8a0bbc17701420f1a0bbc0150ada04a42dd811d098e0ea20bac99f134e05c623a816f88fa02c20b5c3971355014608e811700a1028623e821f016100fe050803e82d30e7c1cb8a0682cb165c09083a5133618cc432801482c7132497883c31a9905861cb899e82bf2eac23a8b94816f0f1c23a8b248053291c948401b806200a400d80b682b703740ab415581fa0432049c09321b900166cd80048227044c0024151855600120a7c3ad0009052e2bc800482930674002405d80ba00120a3c8150009050e4a380048283363c002413b9caa001209cd173000904d62be80048267205c00241319c1a0012097d0b5000900460088004825b47e400241299d6a001208fc91b0009047697e80048233457c002411789c20012088c4dd00090436364800482131abc00241018d5a001207ec6ab000903be354800480831b1c002401787ce3c12007c00501620df4005c00b01de150c0588017001e03e407e81010f9e1ecc08683a50212044400385850081001e2a190ff013e001a088c0b100063e2c78b921d029204440ae873920b238248c58327053640aa088c0b1000605741478e08821b042400181170a8643fc04f8003024627c4003c0b50182001a080c0050d5a03bc0058017001e03e407e854d0a8e085c28c851b013e054c25f84e10081)))) (q (q (ReplayFast.packedGroup 6 0x213433d87cf100613242d9400d800a379a005c005000601b417c800580160064002400b801a002c0288055003a04b41e3800d0016014402684cd02b200140b284750a9a1f3c00b87b30746006c02683c715ba0e6452e90ff0085007609683c7001a014401d400b825a00ac1a88159001a0f1c06b8023042e0074014823d0be635940058b33164a3ea4023803e801711d400590c5218600e456e402381ae0f1c015800d005e008c11180cc80470f1c1a88022805f0f1c0158351001a00bc01dc22300472b640118adc805f0014017815908d6172c4b1402f81ae0f1c015800d000a046c01785cb001a0f1c23a854d0f9a444459083c72386054a017c11b16661a940859086805700340968051158a2b241e3802388ea005e23e800a800b04b4002800d005e0144015803b004639c400b8037958a0e9456c4017801a00140178091078e00ec0158023006e056411e81371ce2183476884751b0e005a011c3c700a2013426683a301220564011804100861aec0228b32809b03e457e404582b201441d180230086024402083c708ea0f1c2a681070f9e26f457e4043816a020c07a80c10d2a0d2415f80bb01d641fc06780d11ff62b5c22f8e1d003a4aac78e83fd009101061e38159042e088c56c8add0082054c0308083069241ea020c3c71cde2b2a01dc15900a2003401d802901f600141e38159001a01041d08f1d001e0fc456e8223200100ee0028159001a010c78e83a100760f1c26b80f104462b7423e8052807701ac1f8803a8073192c324803880870014020c3a1008900ee23e8bd8806f088c10e89f0805f00ac301800d060601440028159005e0cb402b8041066622b450080b104ce1a54349834907e622fc83d8edd1d7e3e64072803b09060e8400b402f80560b143018051001a370401780ff006d00be0158067005e370402682c50c0600341818043010a2cbc22083d507b611f402440439b820b143018051006f00dc523899480571f5c7d1800502b204b41e3847508fa038a010c47508fa003a002c12d072e0084002802b008601445a18051002a13340b4804f016a030402c83a3010601cc34a8b4101d6183420c8b3f0b9634da02cc015013e02fc23a917f1cae043c3e7404f802a13347d58473166d010e0028051129100ae1cb800500a22cf2010c397004100161cb800500430564096800d17722e7423a847d002e3c7400683f101da437a002c397002a00143d88f3a800b04b40158397002a0e7402180050ff61f5c010809f018202d407584191f46013c5324021802a11d47d54005872e010c1ce802b2222056419f800d0042017403182b722221a9400a916d0dbe0e8c3048059000a03245d5801d026a02b404b8061088617743824059802a410c5f08ba9003a04d4056809700c201645b64061818202d40f3405d826e39cc23a804588fa005a010c39f0d4a00540108e73142a282c37083a3141a2a7420c804e8043027430182c5010a00841368b2f0882031c070402186a2008403d8f8f0169010e01591110d4a0e5c00a8b99127a29440218b970a56353c7348b950f763cf43bd86091e121b8413083a300f5010e49e91110d4a4c141d187eb0f7a010c15a8d570a55010e00a80f50722418c5b3402b872e134400a4021858a019c500807b010a41ec76285e28033049c032400d81ba0f9c089847d023e044c043805d00e24604017800d004248cc00c81e30392018403380f7027a0114049401981de0064054808f1d3500860068087005e4604038805d0a3200ac01081e30eda046c17b8ff1023e131c3c887b30f9e010c0898a508087151c23a87d68043047c089802b0a320034043918100ba131c09b81c300d204dc021801720ba0082006c089023e021c8c0807100ba014407781a500fe0034348808f098a047c0158519098e415c034c02f230201747f888a500c202aa006c14901de01a405480a50946027c4b992c3246607ac1c4800d0dae21542fe814e8113047c043809b005e460403884c701de1a5434980890b6a022c054808d0832028401580a30c7a184c05b81a51bae3fc205bc02f230201c402e81c303c61bfc47b8f8313c1028e3498089010e02a40389181005e026c07785b5011601741c381e30391028607792c301421312046c695011a00ac05180e8811b021c8c08693011201c4017809b01de16d4045808c815303bc0548018811703bc177888f070a0afc045408d867a01447f889490fae09f47d1848b0d4e17143584089823e044c043802f0d26460403884a9011a028c17780890cca021c8c0802f00e20234177805d0bfa1db40e44089823e04140444087823e012408284a50952023c05e80a3010e02261ed8ea9011210aa043c08701d1028e1c392c2811b047c04780bd09520e149614075800601b61cb895c809702345b38471173100e6111877125a5004601c800500a2183c7078051000a18240084039800a183c3048051168600460988948800b00e4008860f15b22b4c30880910c020d442c786db0c12170406e800500be073c335866d016e0cc403880571cda1b7403685e3031603145919073014e04da01cc3990c12183c3088011074a0d4436d809100ea00e4098860300ea232490582c5240a02143498d6b115a0c443b740398fae180406980a7016a0f1c0258a4c8027017c58e4011872e00441ce83510c22) (ReplayFast.packedGroup 5 0x15b442c8d5d0fb20ffc2cd400781ba379a001c007001e0034037801301ba014402f800309a22bcc57c80f90bc9004e0068af501ba1344001400d800e017c006800f000e16ec028806f002e0f1c0098019164a2be401b801101ce177a00cc4750016357457a4013878e003c00380210025005e0038031010201bc028800f0db600b42dd800d002e2afc0098b190a620044529806701320f9c8724017800e01bc028800f002e2c9457c80370022177c41887b30e2602cc01980c2802f001c018802701020254006800f005a16ec1f3907d1bda4114812832305fa016c12286810ea6466c13b807904e9003e003805f01ba01bc001800f078e044c5908afd16662ca426888591ce21f8428b87b90e2600ca007c00700be150c06e8d9d000e003c00b8012801f150c06e8d9d000e003c57c801788ea0f9c23e812e801f150c06e8d9d001a000c00385bb25e21f3c1d092d2800f0034002800101ba000c09683c71b3a001c576846f25a61f3c3d9800f1ac1001e00b812d078e007404f80bf025a006c00c811b002e003406e8003078e44a43e787b3000d007600d800d01ba000c09683c70446367405c401b802e003406e8003025a0f1c1118d9d00a200140008afd157203e43528399210e293428d807c80330014000801908d2050c6b0800d025a0f1c06e80031b3a12843d987cf2252146411180170d7605b200cc00d01ba000c09683c71b3a3af49694017801a0374001812d078e088c6ce8899047a04dc00b8ecf044612847cd87b300ed005e44c800d01ba000c09683c71b3a001400080510b2e0484091816507321a944f08143026211a4304887925a5003e0008afd0e2649b403e8a04801b2b4c00683c702262b74007800515b201bc56a8d5d08e22b2a007c00d02820f1a006c00d08de2b2a006c01501ba000c266800d15a6014400b800100be2b74007802513e200642e08ad502960b6200cc4cd0a8602bc03583e720e63ce401a8ed4802f005406e8003001a2b4c0028ad90b7601bc56a8a4b1aba051c6b0400d802a0374001801715a600341e384cd0032001456c85bb00de2b5405792f11a9e1f3c0b3854c8033005406e8003001a0f1c266801700022b7401289f1001201f2006cad3001a16ec096400d80322b5407e806f021a0014006814b0f6e02443ef8d988033044c56e8051156e037400182cd1146005403c8ad900be007c4f8813707ce048c785401780a22adc16688a308d2050c0028ad90b7601bc569847515aa01e41e3811315b9003600a84c70e2601f44f8926d02e9002e97887cf08ea058a002c0dd000a000c005800d072e06fc00189a1133204b44cf85cb002a)) (q (ReplayFast.packedGroup 4 0x2c5d38001000e00345cf400b801603744d0400f88fa1324097400b800e2e7c005800d80de0012005cb691f46001c5cf814b174200542688003024e002c1cf8a148017181400a807d08363a5c0538b92800f000c032800f0b82000c00384d11dc5001e007800b0ada1a9c003800501ba00346ec8003067e0e7c406848b00fa01d2007c0070022003c09680d68023000c06e8f40801f000c0328003000e00140008f0f0006003c3d98e68801f000c0058397000e04b45c980110d4e20c436f851b013e02fc688400b80a2390c00180650016001c006c4c702020432005c0030016014406e81288017170477140078006002c02f9101000e00342dd80030ada003c1d48014800f002c02f8006801700340188081012a017c016858f00161b6c008801307ce41f46f6902521ca4b8404c870f0bb61d8c15c906d1aea116c23280488027000c03283e70016004436d800d0062020402f802d0b1e000c0938d4f21ca3e9c03380988017003402f802d0b76000c005800f174e044c5c9847507ce11f486d400f872e000a005c06510b21f843dc8e6910b21f843dc8c130fa6004c0078d4f22fe11d42a6812b001607d48e880ae802703740b5400d80be0374001806509a21324003800d02d6003e06e811302c1003603284d10b7603747a080110d46) (q (ReplayFast.packedGroup 3 0x2ebc23880810062341c1ce8ba900ce29ba004c00700120504002806f175500261f38007001a0024234801108de003c5b54011800e2e54007c14b02861992004c015000e000c0048b9516ce04640a584c7172e19941cf8a1300fa00f438940098002017c004800f029600540018b73073e04cc5068999028a01f433240098016000402f800f02961994001839f002a003c0a5800900fa132450c81330c66445413081508013005426490ff0f6e1eb487580091769003e00a800700062ebc1cf8133142e268c0a2807d04f9003600a80051732012c00740018002001400a8113000e0f9c025847d025e13240378b948017) (ReplayFast.packedGroup 0 0x183970012191c002806f001600040048647000a16ec003800316d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32005 : (runProg 6 (evenMask 217) (s32005,get4 s32005 0) p32005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h34 h36 h64 h84 h90 h93 h96 h100 h102 h106 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32005 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R Z7463 u34 34),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z4949 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1824 36),(R Z5855 u114 114),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u126 Z2800 126),Z6869,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4196,(R Z7710 u34 34),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,(R Z5265 u102 102),Z969,Z969⟩,⟨(R (R Z2079 u100 100) u102 102),Z6250,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6993 u28 28) u34 34),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4464 u96 96),Z7845,(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R (R Z5391 u90 90) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2332,(R Z6626 u34 34),Z2332,Z2332⟩,⟨Z3325,(R Z7145 u34 34),Z3325,Z3325⟩⟩,⟨⟨Z580,(R Z4791 u90 90),Z580,Z580⟩,⟨(R u84 Z1440 84),(R (R Z5615 u96 96) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2550 121),(R Z6783 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,Z7274,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,Z7520,(R u65 Z25 65)⟩,⟨Z776,(R Z5005 u102 102),Z776,Z776⟩,⟨Z1894,Z5962,Z1894,Z1894⟩,⟨Z2855,(R Z6893 u34 34),Z2855,Z2855⟩⟩,⟨⟨(R Z298 u102 102),(R Z4255 u90 90),(R Z7749 u28 28),(R Z298 u102 102)⟩,⟨(R u84 Z1013 84),Z5296,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R Z6362 u28 28),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z7041,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z452,(R Z4584 u106 106),Z452,Z452⟩,⟨Z1182,(R (R Z5407 u90 90) u114 114),Z1182,Z1182⟩,⟨(R Z2426 u43 43),Z6715,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3378,Z7169,Z3378,Z3378⟩⟩,⟨⟨Z596,(R (R Z4832 u96 96) u114 114),Z596,Z596⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5639 u96 96) u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2645,Z6807,Z2645,Z2645⟩,⟨Z3656,Z7308,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3974,(R Z7606 u34 34),(R u1 Z43 1)⟩,⟨(R Z809 u96 96),Z5048,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1981 7),Z6046,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2875,Z6915,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z326 71),(R Z4298 u90 90),Z7788,(R u71 Z326 71)⟩,⟨(R u93 Z1054 93),(R Z5322 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u107 Z2239 107),Z6438,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7061,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z499,(R Z4686 u114 114),Z499,Z499⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5439 u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2451,(R Z6738 u28 28),Z2451,Z2451⟩,⟨Z3441,Z7204,Z3441,Z3441⟩⟩,⟨⟨Z653,(R Z4877 u114 114),Z653,Z653⟩,⟨Z1614,(R Z5736 u102 102),Z1614,Z1614⟩,⟨(R u36 Z2669 36),Z6826,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3737,Z7341,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R Z7633 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z5214,Z864,Z864⟩,⟨(R u71 Z2019 71),(R Z6138 u34 34),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2911,Z6939,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4427 u96 96) u102 102),(R Z7812 u34 34),(R u7 Z342 7)⟩,⟨(R u30 Z1093 30),(R (R Z5365 u90 90) u102 102),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u107 Z2278 107),(R Z6542 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7103,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4744,Z551,Z551⟩,⟨Z1370,Z5508,Z1370,Z1370⟩,⟨(R Z2501 u128 128),Z6758,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3505,Z7243,Z3505,Z3505⟩⟩,⟨⟨Z693,(R Z4921 u90 90),Z693,Z693⟩,⟨(R u65 Z1703 65),(R Z5783 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z6849,Z2735,Z2735⟩,⟨Z3782,Z7384,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,Z7470,(R u1 Z13 1)⟩,⟨(R u71 Z740 71),(R Z4956 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1828 36),(R Z5860 u114 114),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2825,Z6874,Z2825,Z2825⟩⟩,⟨⟨Z247,(R Z4214 u106 106),Z7719,Z247⟩,⟨(R u84 Z1001 84),(R (R Z5271 u106 106) u114 114),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2083,Z6294,Z2083,Z2083⟩,⟨(R u121 Z2953 121),(R Z7012 u34 34),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4531 u102 102) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R Z5395 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2342 u125 125),Z6646,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3337,(R Z7149 u34 34),Z3337,Z3337⟩⟩,⟨⟨Z584,(R Z4795 u90 90),Z584,Z584⟩,⟨(R u93 Z1487 93),(R Z5627 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6788,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3615,Z7279,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,Z7548,(R u65 Z29 65)⟩,⟨Z783,(R Z5016 u106 106),Z783,Z783⟩,⟨(R Z1919 u102 102),Z5978,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,Z6897,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4271 u90 90) u102 102),(R Z7759 u28 28),(R u7 Z310 7)⟩,⟨(R u84 Z1017 84),(R Z5302 u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z2220 107),Z6382,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3045 121),Z7046,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z459,Z4635,Z459,Z459⟩,⟨Z1206,(R Z5411 u90 90),Z1206,Z1206⟩,⟨Z2431,Z6720,Z2431,Z2431⟩,⟨Z3386,Z7176,Z3386,Z3386⟩⟩,⟨⟨Z621,(R Z4836 u96 96),Z621,Z621⟩,⟨Z1571,(R Z5643 u96 96),Z1571,Z1571⟩,⟨Z2651,Z6813,Z2651,Z2651⟩,⟨Z3672,Z7321,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3986 u90 90),(R Z7610 u34 34),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R (R Z5195 u90 90) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),(R Z6062 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2884,Z6920,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z330 71),(R Z4304 u90 90),Z7793,(R u71 Z330 71)⟩,⟨(R u93 Z1067 93),(R Z5326 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u36 Z2253 36),Z6486,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3118 u128 128),(R Z7074 u34 34),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z519 u43 43),Z4711,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5467 u106 106) u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6743,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3447,Z7215,Z3447,Z3447⟩⟩,⟨⟨(R u30 Z660 30),Z4886,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u1 Z1672 1),(R Z5752 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2677,Z6833,Z2677,Z2677⟩,⟨Z3756,Z7348,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4059 u90 90),Z7641,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z890 u20 20),(R Z5239 u96 96),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z2030,Z6162,Z2030,Z2030⟩,⟨Z2923,Z6959,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4432 u96 96) u106 106),(R Z7817 u34 34),(R u71 Z362 71)⟩,⟨Z1112,(R (R Z5370 u90 90) u102 102),Z1112,Z1112⟩,⟨Z2306,(R Z6558 u28 28),Z2306,Z2306⟩,⟨Z3256,Z7117,Z3256,Z3256⟩⟩,⟨⟨Z559,Z4749,Z559,Z559⟩,⟨Z1377,(R (R (R Z5602 u96 96) u102 102) u114 114),Z1377,Z1377⟩,⟨(R Z2506 u128 128),Z6765,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3522,Z7247,Z3522,Z3522⟩⟩,⟨⟨(R Z703 u94 94),Z4930,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5787 u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6857 u34 34),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3789,Z7391,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,Z7481,(R u1 Z17 1)⟩,⟨(R u71 Z748 71),(R Z4983 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1838 36),Z5865,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2836,Z6879,Z2836,Z2836⟩⟩,⟨⟨Z271,Z4236,(R (R Z7733 u28 28) u34 34),Z271⟩,⟨(R u84 Z1005 84),(R Z5276 u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6318 u34 34),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2961 121),Z7021,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4544 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),(R Z5399 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2347 u125 125),Z6678,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,Z7159,Z3352,Z3352⟩⟩,⟨⟨Z588,(R Z4800 u96 96),Z588,Z588⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5631 u96 96),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2619,Z6797,Z2619,Z2619⟩,⟨Z3620,Z7286,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,Z7574,(R u65 Z33 65)⟩,⟨Z795,Z5034,Z795,Z795⟩,⟨Z1923,(R Z5998 u34 34),Z1923,Z1923⟩,⟨Z2864,Z6903,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4276 u90 90) u106 106),(R Z7771 u34 34),(R u7 Z317 7)⟩,⟨(R u84 Z1021 84),Z5308,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u107 Z2224 107),Z6398,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z3055 121),Z7050,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z477,Z4654,Z477,Z477⟩,⟨(R u84 Z1215 84),(R Z5415 u90 90),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2435,Z6727,Z2435,Z2435⟩,⟨Z3422,Z7184,Z3422,Z3422⟩⟩,⟨⟨Z629,(R Z4856 u102 102),Z629,Z629⟩,⟨(R u93 Z1591 93),(R Z5647 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2661,Z6817,Z2661,Z2661⟩,⟨Z3707,Z7330,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4006 u102 102),Z7614,(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R Z5201 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1996 7),Z6094,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6925,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z334,(R Z4311 u90 90),(R Z7801 u34 34),Z334⟩,⟨(R u30 Z1078 30),(R (R Z5345 u90 90) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u36 Z2257 36),Z6506,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R Z3123 u128 128),Z7081,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u107 Z529 107),Z4724,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨Z2484,Z6749,Z2484,Z2484⟩,⟨Z3472,Z7223,Z3472,Z3472⟩⟩,⟨⟨(R u30 Z669 30),(R Z4891 u114 114),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1680 u34 34),(R (R Z5774 u106 106) u114 114),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2697,(R (R Z6840 u28 28) u34 34),Z2697,Z2697⟩,⟨Z3760,(R (R Z7354 u28 28) u34 34),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4072 u96 96),Z7669,(R u84 Z181 84)⟩,⟨Z917,(R Z5243 u96 96),Z917,Z917⟩,⟨(R u36 Z2042 36),Z6190,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2929 u128 128),(R Z6972 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4447 u96 96) u114 114),Z7828,(R u71 Z366 71)⟩,⟨(R Z1124 u94 94),(R (R Z5375 u90 90) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6586,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7123,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4774 u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1389,(R (R Z5606 u96 96) u102 102),Z1389,Z1389⟩,⟨(R u57 Z2515 57),(R Z6771 u34 34),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,(R Z7253 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4939 u90 90) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),Z5837,(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114)⟩,⟨Z2757,(R Z6861 u34 34),Z2757,Z2757⟩,⟨Z3806,Z7419,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7507,(R u65 Z21 65)⟩,⟨Z764,(R Z4987 u96 96),Z764,Z764⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨Z2850,Z6885,Z2850,Z2850⟩⟩,⟨⟨Z294,Z4246,(R (R Z7744 u28 28) u34 34),Z294⟩,⟨(R u84 Z1009 84),Z5290,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2140,Z6346,Z2140,Z2140⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7032,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z436,(R Z4551 u102 102),Z436,Z436⟩,⟨(R u71 Z1171 71),(R (R Z5403 u90 90) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2401,Z6702,Z2401,Z2401⟩,⟨Z3372,Z7164,Z3372,Z3372⟩⟩,⟨⟨Z592,(R (R Z4827 u96 96) u102 102),Z592,Z592⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5635 u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2632,Z6802,Z2632,Z2632⟩,⟨Z3647,(R Z7299 u34 34),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3895,Z7587,(R u1 Z37 1)⟩,⟨(R Z805 u96 96),Z5040,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6018,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2869,Z6910,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4291 u90 90) u114 114),Z7777,(R u71 Z321 71)⟩,⟨Z1046,(R (R Z5317 u90 90) u106 106),Z1046,Z1046⟩,⟨(R u107 Z2233 107),(R Z6418 u34 34),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3059 121),Z7056,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4668,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u84 Z1227 84),(R (R Z5433 u96 96) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2441,Z6732,Z2441,Z2441⟩,⟨Z3428,Z7197,Z3428,Z3428⟩⟩,⟨⟨(R u93 Z641 93),(R Z4864 u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1597,(R Z5651 u96 96),Z1597,Z1597⟩,⟨Z2665,Z6822,Z2665,Z2665⟩,⟨Z3713,Z7337,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,Z4022,Z7623,Z88⟩,⟨(R u65 Z851 65),(R Z5205 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2012 71),Z6118,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2905,Z6930,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z338 7),Z4352,(R Z7806 u34 34),(R u7 Z338 7)⟩,⟨(R u30 Z1084 30),(R (R Z5349 u90 90) u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2261,Z6526,Z2261,Z2261⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7091,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z546,(R Z4735 u90 90),Z546,Z546⟩,⟨(R Z1362 u28 28),(R Z5498 u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2491,Z6753,Z2491,Z2491⟩,⟨Z3498,Z7234,Z3498,Z3498⟩⟩,⟨⟨Z683,Z4897,Z683,Z683⟩,⟨(R u65 Z1695 65),(R Z5779 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6844 u28 28),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3775,(R Z7376 u34 34),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4116,Z7698,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5258 u102 102) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2064,Z6214,Z2064,Z2064⟩,⟨(R u57 Z2941 57),Z6985,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4455 u96 96),Z7837,(R u71 Z370 71)⟩,⟨Z1129,(R (R Z5379 u90 90) u106 106),Z1129,Z1129⟩,⟨Z2325,(R Z6610 u34 34),Z2325,Z2325⟩,⟨Z3319,(R Z7132 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z576,(R Z4784 u90 90),Z576,Z576⟩,⟨Z1393,(R (R (R Z5611 u96 96) u106 106) u114 114),Z1393,Z1393⟩,⟨(R u57 Z2525 57),Z6775,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,(R Z7268 u34 34),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z719 7),(R Z4945 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1805 107),Z5850,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2767 u125 125),Z6865,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3821,(R Z7449 u28 28),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R Z7464 u34 34),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R Z4950 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1825 36),(R Z5856 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2807 126),Z6870,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4203 u96 96),Z7713,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),(R Z5266 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2080 u102 102),(R Z6254 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2949 121),(R Z6994 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4467 u96 96),Z7849,(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),(R Z5392 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2334,Z6630,Z2334,Z2334⟩,⟨Z3326,(R Z7146 u34 34),Z3326,Z3326⟩⟩,⟨⟨Z581,(R Z4792 u90 90),Z581,Z581⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5616 u96 96) u106 106),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u121 Z2551 121),(R Z6785 u34 34),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3606,Z7275,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R (R Z7523 u28 28) u34 34),(R u65 Z26 65)⟩,⟨Z777,(R Z5009 u102 102),Z777,Z777⟩,⟨Z1897,Z5966,Z1897,Z1897⟩,⟨Z2856,Z6894,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4261 u90 90) u96 96),(R Z7750 u28 28),(R u7 Z302 7)⟩,⟨(R u84 Z1014 84),Z5297,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u107 Z2216 107),Z6366,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3029 57),Z7042,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z453,(R Z4587 u106 106),Z453,Z453⟩,⟨Z1197,(R Z5408 u90 90),Z1197,Z1197⟩,⟨(R u107 Z2428 107),Z6716,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3382,Z7170,Z3382,Z3382⟩⟩,⟨⟨Z597,(R Z4833 u96 96),Z597,Z597⟩,⟨Z1553,(R (R Z5640 u96 96) u114 114),Z1553,Z1553⟩,⟨Z2646,(R Z6810 u34 34),Z2646,Z2646⟩,⟨Z3661,Z7309,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,(R Z7607 u34 34),(R u65 Z62 65)⟩,⟨(R Z810 u96 96),Z5052,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u7 Z1984 7),Z6050,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2876,Z6916,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z327 71),(R Z4299 u90 90),Z7789,(R u71 Z327 71)⟩,⟨Z1056,(R Z5323 u90 90),Z1056,Z1056⟩,⟨(R u107 Z2240 107),Z6442,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7063,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z514,(R Z4688 u114 114),Z514,Z514⟩,⟨(R u121 Z1276 121),(R Z5440 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,(R Z6740 u34 34),Z2454,Z2454⟩,⟨Z3443,Z7209,Z3443,Z3443⟩⟩,⟨⟨Z654,Z4879,Z654,Z654⟩,⟨(R u30 Z1620 30),(R (R Z5738 u102 102) u114 114),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2671,Z6828,Z2671,Z2671⟩,⟨Z3738,Z7342,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,Z7636,(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z5220,Z882,Z882⟩,⟨(R u71 Z2021 71),Z6142,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2914,Z6940,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4428 u96 96) u102 102),(R Z7813 u34 34),(R u7 Z343 7)⟩,⟨Z1103,(R (R Z5366 u90 90) u102 102),Z1103,Z1103⟩,⟨Z2287,(R Z6546 u28 28),Z2287,Z2287⟩,⟨(R (R Z3234 u61 61) u64 64),Z7107,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z553,(R Z4745 u114 114),Z553,Z553⟩,⟨Z1372,(R (R (R Z5598 u96 96) u102 102) u106 106),Z1372,Z1372⟩,⟨(R Z2503 u128 128),Z6759,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3517,Z7244,Z3517,Z3517⟩⟩,⟨⟨(R Z699 u94 94),(R Z4924 u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5784 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,Z6851,Z2738,Z2738⟩,⟨Z3784,Z7388,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3831,Z7472,(R u1 Z14 1)⟩,⟨(R u71 Z742 71),Z4959,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1835 36),(R Z5861 u114 114),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2826,Z6875,Z2826,Z2826⟩⟩,⟨⟨Z268,Z4222,Z7723,Z268⟩,⟨(R u84 Z1002 84),(R Z5272 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2089 57),Z6298,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z7016,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4532 u102 102) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R Z5396 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2344 u125 125),Z6650,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3339,(R Z7150 u34 34),Z3339,Z3339⟩⟩,⟨⟨Z585,(R Z4796 u90 90),Z585,Z585⟩,⟨(R u93 Z1490 93),(R Z5628 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z6791,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3616,Z7283,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7557,(R u65 Z30 65)⟩,⟨Z785,(R Z5018 u106 106),Z785,Z785⟩,⟨(R Z1920 u102 102),Z5986,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2860,Z6899,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4272 u90 90) u102 102),(R Z7761 u28 28),(R u7 Z312 7)⟩,⟨(R u84 Z1018 84),Z5303,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u107 Z2221 107),Z6386,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3046 121),Z7047,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z460,Z4639,Z460,Z460⟩,⟨(R Z1207 u20 20),(R Z5412 u90 90),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2432 107),(R Z6723 u34 34),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3388,Z7177,Z3388,Z3388⟩⟩,⟨⟨(R Z624 u29 29),(R Z4837 u96 96),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R Z1574 u29 29),(R Z5644 u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2656,Z6814,Z2656,Z2656⟩,⟨Z3674,(R Z7324 u34 34),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3988 u90 90),(R Z7611 u34 34),(R u65 Z66 65)⟩,⟨(R u1 Z825 1),(R (R Z5197 u90 90) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1992 7),(R Z6070 u34 34),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,Z6921,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z331 71),(R Z4306 u90 90),(R Z7798 u34 34),(R u71 Z331 71)⟩,⟨Z1072,(R (R (R Z5341 u90 90) u96 96) u102 102),Z1072,Z1072⟩,⟨Z2254,(R Z6494 u28 28),Z2254,Z2254⟩,⟨(R Z3119 u128 128),Z7075,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z522,Z4714,Z522,Z522⟩,⟨(R u30 Z1294 30),(R Z5468 u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2479 u64 64),Z6746,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3469,Z7216,Z3469,Z3469⟩⟩,⟨⟨Z663,Z4887,Z663,Z663⟩,⟨(R u1 Z1674 1),(R Z5764 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u36 Z2678 36),Z6834,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3757,Z7349,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z141,(R Z4060 u90 90),(R (R Z7644 u28 28) u34 34),Z141⟩,⟨(R u84 Z891 84),(R Z5240 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z2031 36),Z6174,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2925 u128 128),Z6964,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4439 u96 96),Z7823,(R u71 Z363 71)⟩,⟨Z1114,(R (R Z5371 u90 90) u102 102),Z1114,Z1114⟩,⟨Z2310,(R Z6562 u28 28),Z2310,Z2310⟩,⟨Z3257,(R Z7118 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z561,Z4750,Z561,Z561⟩,⟨Z1378,(R (R Z5603 u96 96) u102 102),Z1378,Z1378⟩,⟨Z2507,Z6766,Z2507,Z2507⟩,⟨Z3524,(R (R Z7249 u28 28) u34 34),Z3524,Z3524⟩⟩,⟨⟨(R Z704 u94 94),(R Z4931 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5788 u106 106),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6858 u34 34),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3801,Z7394,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,Z7484,(R u1 Z18 1)⟩,⟨(R u71 Z749 71),(R Z4984 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 (R Z1839 u34 34) 36),Z5866,(R u36 (R Z1839 u34 34) 36),(R u36 (R Z1839 u34 34) 36)⟩,⟨Z2837,Z6880,Z2837,Z2837⟩⟩,⟨⟨Z285,Z4239,(R (R Z7741 u28 28) u34 34),Z285⟩,⟨(R u84 Z1006 84),(R Z5286 u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6322,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2962 121),Z7026,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4545 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),(R Z5400 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2377 126),Z6682,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z7160,Z3353,Z3353⟩⟩,⟨⟨Z589,(R Z4803 u106 106),Z589,Z589⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5632 u96 96) u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2620,(R Z6798 u34 34),Z2620,Z2620⟩,⟨Z3627,Z7289,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7577,(R u65 Z34 65)⟩,⟨Z797,(R Z5036 u114 114),Z797,Z797⟩,⟨Z1928,Z6002,Z1928,Z1928⟩,⟨Z2865,Z6904,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z318 71),(R Z4283 u90 90),(R Z7772 u34 34),(R u71 Z318 71)⟩,⟨(R u84 Z1022 84),Z5309,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u107 Z2225 107),Z6406,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7051,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z487 u90 90),Z4659,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u84 Z1220 84),(R Z5416 u90 90),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2438 107),Z6728,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3424,Z7186,Z3424,Z3424⟩⟩,⟨⟨(R u93 Z631 93),(R Z4861 u106 106),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1592 93),(R Z5648 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2662,Z6818,Z2662,Z2662⟩,⟨Z3708,Z7331,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4010 u106 106),Z7615,(R u65 Z70 65)⟩,⟨(R u65 Z845 65),(R (R Z5202 u90 90) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),Z6098,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6926,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4319 u96 96),(R Z7803 u34 34),(R u7 Z335 7)⟩,⟨Z1079,(R (R (R Z5346 u90 90) u96 96) u114 114),Z1079,Z1079⟩,⟨Z2258,Z6510,Z2258,Z2258⟩,⟨(R u126 Z3204 126),Z7083,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4727,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1355,Z5492,Z1355,Z1355⟩,⟨Z2485,Z6750,Z2485,Z2485⟩,⟨Z3488,Z7226,Z3488,Z3488⟩⟩,⟨⟨Z679,(R Z4892 u114 114),Z679,Z679⟩,⟨(R u65 Z1689 65),(R (R Z5775 u106 106) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u84 Z2699 84),(R Z6841 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3762,Z7365,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4079 u102 102),Z7678,(R u84 Z184 84)⟩,⟨Z932,(R Z5244 u96 96),Z932,Z932⟩,⟨Z2044,(R Z6194 u28 28),Z2044,Z2044⟩,⟨(R Z2930 u128 128),Z6977,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4448 u96 96) u114 114),Z7829,(R u71 Z367 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5376 u90 90) u106 106) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6594,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7124,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z573,Z4777,Z573,Z573⟩,⟨Z1390,(R (R Z5607 u96 96) u102 102),Z1390,Z1390⟩,⟨(R u57 Z2516 57),Z6772,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,Z7260,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4941 u90 90) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R Z5838 u114 114),Z1765,Z1765⟩,⟨Z2758,(R Z6862 u34 34),Z2758,Z2758⟩,⟨Z3808,(R Z7436 u34 34),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z7510,(R u65 Z22 65)⟩,⟨Z770,(R Z4988 u96 96),Z770,Z770⟩,⟨Z1879,Z5872,Z1879,Z1879⟩,⟨Z2852,Z6888,Z2852,Z2852⟩⟩,⟨⟨(R Z295 u102 102),Z4248,(R (R Z7745 u28 28) u34 34),(R Z295 u102 102)⟩,⟨(R u84 Z1010 84),(R Z5292 u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),Z6350,(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨Z3018,Z7037,Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4562 u106 106),Z440,Z440⟩,⟨(R u71 Z1172 71),(R (R Z5404 u90 90) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2404,Z6710,Z2404,Z2404⟩,⟨Z3373,Z7165,Z3373,Z3373⟩⟩,⟨⟨Z593,(R (R Z4828 u96 96) u106 106),Z593,Z593⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5636 u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2634,Z6803,Z2634,Z2634⟩,⟨Z3649,Z7300,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3915,(R (R Z7589 u28 28) u34 34),(R u1 Z38 1)⟩,⟨Z806,(R Z5042 u114 114),Z806,Z806⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z6022,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2872,Z6911,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4292 u90 90) u114 114),Z7780,(R u71 Z322 71)⟩,⟨(R Z1047 u29 29),(R Z5319 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u107 Z2236 107),Z6422,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7057,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4671,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1232 u96 96),(R Z5435 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2443,Z6735,Z2443,Z2443⟩,⟨Z3430,Z7200,Z3430,Z3430⟩⟩,⟨⟨(R u93 Z644 93),(R Z4865 u106 106),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1598,(R Z5652 u96 96),Z1598,Z1598⟩,⟨Z2666,Z6823,Z2666,Z2666⟩,⟨Z3715,Z7338,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4026 u114 114),Z7625,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),(R Z5206 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2013 71),Z6126,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2907,Z6931,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z339 7),Z4355,(R Z7808 u34 34),(R u7 Z339 7)⟩,⟨(R u30 Z1087 30),(R (R Z5350 u90 90) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u36 Z2262 36),Z6530,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3211,Z7094,Z3211,Z3211⟩⟩,⟨⟨Z547,Z4736,Z547,Z547⟩,⟨(R Z1363 u28 28),Z5502,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2493,(R Z6754 u28 28),Z2493,Z2493⟩,⟨Z3500,(R Z7240 u34 34),Z3500,Z3500⟩⟩,⟨⟨Z687,Z4900,Z687,Z687⟩,⟨(R u65 Z1698 65),(R Z5780 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,(R Z6846 u28 28),Z2719,Z2719⟩,⟨Z3776,Z7378,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4191 u90 90),(R Z7707 u34 34),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R Z5260 u102 102),Z943,Z943⟩,⟨Z2076,Z6226,Z2076,Z2076⟩,⟨(R u57 Z2945 57),Z6987,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z386,(R Z4456 u96 96),Z7839,Z386⟩,⟨(R u7 Z1132 7),(R (R Z5380 u90 90) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2326,(R Z6614 u34 34),Z2326,Z2326⟩,⟨Z3321,(R Z7133 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z577,(R (R Z4786 u90 90) u96 96),Z577,Z577⟩,⟨(R u84 Z1428 84),(R (R Z5612 u96 96) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2544 121),Z6777,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,(R Z7270 u34 34),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4946 u90 90) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1808 107),Z5852,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2769 u125 125),Z6866,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3823,(R Z7451 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R Z7465 u34 34),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4951 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1826 36),(R Z5857 u114 114),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u126 Z2813 126),Z6871,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4204 u96 96),Z7714,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),(R Z5267 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2081 u100 100),(R Z6262 u34 34),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2951 121),(R Z7009 u34 34),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4523 u102 102),Z7851,(R u1 Z405 1)⟩,⟨(R u7 Z1145 7),(R Z5393 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2336,Z6634,Z2336,Z2336⟩,⟨Z3327,(R Z7147 u34 34),Z3327,Z3327⟩⟩,⟨⟨Z582,(R (R Z4793 u90 90) u114 114),Z582,Z582⟩,⟨(R u93 Z1484 93),(R Z5625 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2556 u114 114),Z6786,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3611,Z7276,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R Z7542 u34 34),(R u65 Z27 65)⟩,⟨Z779,(R Z5010 u102 102),Z779,Z779⟩,⟨Z1911,Z5970,Z1911,Z1911⟩,⟨Z2857,Z6895,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4262 u90 90) u96 96),(R Z7751 u28 28),(R u7 Z308 7)⟩,⟨(R u84 Z1015 84),(R Z5299 u114 114),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u107 Z2217 107),(R Z6370 u34 34),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3031 57),(R Z7043 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z454,Z4623,Z454,Z454⟩,⟨(R Z1203 u20 20),(R Z5409 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2429,Z6717,Z2429,Z2429⟩,⟨Z3384,Z7174,Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4834 u96 96),Z599,Z599⟩,⟨Z1560,(R (R Z5641 u96 96) u114 114),Z1560,Z1560⟩,⟨Z2647,Z6811,Z2647,Z2647⟩,⟨Z3663,Z7316,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3982,(R Z7608 u34 34),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),Z5054,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1986 7),Z6054,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2877,Z6918,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z328 71),(R Z4300 u90 90),Z7790,(R u71 Z328 71)⟩,⟨(R u93 Z1058 93),(R Z5324 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u107 Z2241 107),Z6446,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7064,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4702,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1277 121),(R Z5441 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2463,Z6741,Z2463,Z2463⟩,⟨Z3445,Z7210,Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z4883 u114 114),Z657,Z657⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5745 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u36 Z2672 36),(R Z6831 u34 34),(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3739,(R Z7345 u34 34),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4046,Z7638,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),(R (R Z5236 u96 96) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2022 71),Z6150,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2916,Z6953,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4429 u96 96) u106 106),(R Z7814 u34 34),(R u7 Z344 7)⟩,⟨Z1105,(R (R (R Z5367 u90 90) u102 102) u114 114),Z1105,Z1105⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6550 u28 28),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7113,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z555,Z4746,Z555,Z555⟩,⟨Z1373,(R (R Z5600 u96 96) u102 102),Z1373,Z1373⟩,⟨(R Z2504 u128 128),Z6762,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3519,Z7245,Z3519,Z3519⟩⟩,⟨⟨(R Z701 u94 94),(R Z4927 u106 106),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,(R Z5785 u106 106),Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),Z6854,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3786,Z7389,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,Z7479,(R u1 Z15 1)⟩,⟨(R u71 Z745 71),(R (R Z4980 u96 96) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1836 36),(R Z5862 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2827,Z6876,Z2827,Z2827⟩⟩,⟨⟨Z269,(R Z4231 u114 114),Z7726,Z269⟩,⟨(R u84 Z1003 84),(R Z5273 u106 106),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u57 Z2091 57),Z6306,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),Z7017,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4539 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R (R Z5397 u90 90) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2345 u125 125),Z6666,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,Z7154,Z3341,Z3341⟩⟩,⟨⟨Z586,(R Z4797 u90 90),Z586,Z586⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5629 u96 96),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z6794,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨Z3618,Z7284,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z7559,(R u65 Z31 65)⟩,⟨Z788,(R Z5019 u106 106),Z788,Z788⟩,⟨(R Z1921 u102 102),(R Z5990 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2862,Z6900,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4274 u90 90) u106 106),(R Z7764 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z1019 84),Z5305,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z2222 107),Z6390,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7048,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z462,Z4644,Z462,Z462⟩,⟨(R u84 Z1209 84),(R Z5413 u90 90),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2433 107),Z6725,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3390,Z7182,Z3390,Z3390⟩⟩,⟨⟨(R Z625 u29 29),(R Z4852 u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1577 u29 29),(R Z5645 u96 96),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2658,Z6815,Z2658,Z2658⟩,⟨Z3675,Z7326,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3997 u96 96),Z7612,(R u65 Z67 65)⟩,⟨(R u1 Z827 1),(R (R Z5198 u90 90) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1993 7),Z6074,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,(R Z6922 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),(R Z4307 u90 90),(R Z7799 u34 34),(R u71 Z332 71)⟩,⟨Z1076,(R (R (R Z5342 u90 90) u96 96) u106 106),Z1076,Z1076⟩,⟨Z2255,Z6498,Z2255,Z2255⟩,⟨(R Z3120 u128 128),Z7077,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u107 Z523 107),Z4716,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u30 Z1305 30),(R Z5470 u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6747,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3470,Z7221,Z3470,Z3470⟩⟩,⟨⟨(R u30 Z664 30),(R Z4889 u114 114),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1675 1),(R (R Z5768 u106 106) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u36 Z2680 36),Z6835,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3758,Z7351,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4070 u96 96),(R Z7663 u34 34),(R Z162 u20 20)⟩,⟨(R u84 Z902 84),(R (R Z5241 u96 96) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z2035 36),Z6178,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2926 u128 128),Z6966,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4443 u96 96),Z7825,(R u71 Z364 71)⟩,⟨Z1121,(R (R Z5372 u90 90) u102 102),Z1121,Z1121⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6566 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7120 u34 34),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z564,(R Z4768 u90 90),Z564,Z564⟩,⟨Z1384,(R (R Z5604 u96 96) u102 102),Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z6767,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3525,(R Z7250 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z705,Z4933,Z705,Z705⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5823 u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R Z2745 u61 61),(R Z6859 u34 34),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3803,Z7395,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R Z7502 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z751 71),(R (R Z4985 u96 96) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 (R Z1842 u34 34) 36),Z5868,(R u36 (R Z1842 u34 34) 36),(R u36 (R Z1842 u34 34) 36)⟩,⟨Z2848,Z6881,Z2848,Z2848⟩⟩,⟨⟨Z287,Z4240,(R (R Z7742 u28 28) u34 34),Z287⟩,⟨(R u84 Z1007 84),Z5287,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2126 121),Z6330,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z7027,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4546 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R Z5401 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2384 126),Z6694,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,Z7162,Z3355,Z3355⟩⟩,⟨⟨Z590,(R Z4807 u114 114),Z590,Z590⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5633 u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2623,Z6800,Z2623,Z2623⟩,⟨Z3644,Z7295,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3884,(R Z7580 u34 34),Z35⟩,⟨Z799,Z5037,Z799,Z799⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z6006,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2866,Z6905,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z319 71),(R Z4284 u90 90),(R Z7773 u34 34),(R u71 Z319 71)⟩,⟨Z1023,Z5310,Z1023,Z1023⟩,⟨(R u107 Z2226 107),(R Z6410 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z3057 121),Z7052,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z488 u106 106),Z4663,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u84 Z1221 84),(R Z5417 u90 90),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2439 107),Z6730,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3425,Z7187,Z3425,Z3425⟩⟩,⟨⟨Z632,(R (R Z4862 u106 106) u114 114),Z632,Z632⟩,⟨(R u93 Z1594 93),(R Z5649 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2663,(R Z6819 u28 28),Z2663,Z2663⟩,⟨Z3710,Z7332,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4012 u106 106),Z7618,(R u65 Z71 65)⟩,⟨(R u65 Z847 65),(R Z5203 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),Z6102,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6927,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4327 u102 102),(R Z7804 u34 34),(R u7 Z336 7)⟩,⟨(R u30 Z1081 30),(R (R Z5347 u90 90) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u36 Z2259 36),Z6514,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 Z3205 126),Z7084,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4732,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1358,(R Z5494 u114 114),Z1358,Z1358⟩,⟨Z2487,Z6751,Z2487,Z2487⟩,⟨Z3489,Z7227,Z3489,Z3489⟩⟩,⟨⟨Z680,Z4894,Z680,Z680⟩,⟨(R u65 Z1692 65),(R (R Z5776 u106 106) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2701 84),(R Z6842 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3763,(R Z7372 u34 34),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4082 u106 106),Z7684,(R Z189 u100 100)⟩,⟨(R Z938 u20 20),(R Z5245 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z2047 36),(R Z6202 u34 34),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2939 57),Z6980,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4451 u96 96),Z7830,(R u71 Z368 71)⟩,⟨(R Z1127 u94 94),(R (R Z5377 u90 90) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2322,(R Z6602 u34 34),Z2322,Z2322⟩,⟨(R Z3263 u125 125),Z7127,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z574,Z4782,Z574,Z574⟩,⟨Z1391,(R (R Z5609 u96 96) u106 106),Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z6773,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z7265 u34 34),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4942 u90 90) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1771 36),(R Z5841 u114 114),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2761,Z6863,Z2761,Z2761⟩,⟨Z3809,(R (R Z7445 u28 28) u34 34),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7512 u28 28),(R u65 Z23 65)⟩,⟨Z771,(R Z4989 u96 96),Z771,Z771⟩,⟨Z1885,Z5954,Z1885,Z1885⟩,⟨Z2853,Z6889,Z2853,Z2853⟩⟩,⟨⟨(R Z296 u102 102),Z4251,(R (R Z7746 u28 28) u34 34),(R Z296 u102 102)⟩,⟨(R u84 Z1011 84),Z5293,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6354,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z7039,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z443,(R Z4575 u106 106),Z443,Z443⟩,⟨(R u71 Z1174 71),(R (R Z5405 u90 90) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2417,Z6713,Z2417,Z2417⟩,⟨Z3375,Z7166,Z3375,Z3375⟩⟩,⟨⟨Z594,(R Z4830 u96 96),Z594,Z594⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5637 u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2635,Z6805,Z2635,Z2635⟩,⟨Z3651,Z7301,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3931 u102 102),Z7598,(R u1 Z40 1)⟩,⟨(R Z807 u96 96),(R Z5044 u114 114),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z6026,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z2873,Z6912,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z324 71),(R Z4295 u90 90),Z7783,(R u71 Z324 71)⟩,⟨(R Z1049 u29 29),(R Z5320 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u107 Z2237 107),Z6426,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3071,(R Z7058 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4674 u114 114),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1235,(R Z5436 u96 96),Z1235,Z1235⟩,⟨(R u107 Z2444 107),Z6736,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3437,Z7202,Z3437,Z3437⟩⟩,⟨⟨Z647,(R Z4866 u106 106),Z647,Z647⟩,⟨(R Z1604 u96 96),(R (R (R Z5711 u102 102) u106 106) u114 114),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2667,Z6824,Z2667,Z2667⟩,⟨Z3733,Z7339,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,Z7630,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R Z5207 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2016 71),(R Z6130 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2908,(R Z6936 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z340 7),Z4359,(R Z7809 u34 34),(R u7 Z340 7)⟩,⟨Z1088,(R (R Z5351 u90 90) u96 96),Z1088,Z1088⟩,⟨(R u107 Z2274 107),(R Z6534 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3231,(R Z7099 u34 34),Z3231,Z3231⟩⟩,⟨⟨Z548,(R Z4738 u96 96),Z548,Z548⟩,⟨(R Z1364 u28 28),Z5504,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2495,(R Z6756 u34 34),Z2495,Z2495⟩,⟨Z3501,Z7241,Z3501,Z3501⟩⟩,⟨⟨Z689,Z4901,Z689,Z689⟩,⟨(R u65 Z1700 65),(R Z5781 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2731,(R Z6847 u28 28),Z2731,Z2731⟩,⟨Z3778,Z7381,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4192 u90 90),(R Z7708 u34 34),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),(R Z5263 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6230,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u57 Z2946 57),Z6988,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4459 u96 96),Z7843,(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R (R Z5381 u90 90) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2328,(R Z6618 u34 34),Z2328,Z2328⟩,⟨Z3322,(R Z7134 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z578,(R (R Z4788 u90 90) u102 102),Z578,Z578⟩,⟨(R u84 Z1429 84),(R (R Z5613 u96 96) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2547 121),Z6778,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,(R Z7271 u34 34),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),(R Z4947 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1814 u100 100),(R Z5853 u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2770 u125 125),Z6867,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3824,Z7456,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R Z7466 u34 34),(R u1 Z12 1)⟩,⟨(R u71 Z739 71),(R Z4953 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1827 36),(R Z5859 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2821 u102 102) u114 114),Z6872,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4211 u102 102),Z7718,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1000 84),(R Z5270 u106 106),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6286,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z2952 121),(R Z7010 u34 34),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4527 u102 102),Z7852,(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R Z5394 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2339,Z6638,Z2339,Z2339⟩,⟨Z3335,(R Z7148 u34 34),Z3335,Z3335⟩⟩,⟨⟨Z583,(R Z4794 u90 90),Z583,Z583⟩,⟨(R u93 Z1485 93),(R (R Z5626 u96 96) u114 114),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z6787,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3613,Z7278,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,Z7547,(R u65 Z28 65)⟩,⟨Z780,(R (R Z5015 u106 106) u114 114),Z780,Z780⟩,⟨Z1914,Z5974,Z1914,Z1914⟩,⟨Z2858,Z6896,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4263 u90 90) u96 96),(R Z7752 u28 28),(R u7 Z309 7)⟩,⟨(R u84 Z1016 84),(R Z5301 u114 114),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u107 Z2219 107),Z6374,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z3033 57),(R Z7045 u34 34),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z456,(R Z4627 u114 114),Z456,Z456⟩,⟨(R Z1205 u20 20),(R Z5410 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2430,Z6719,Z2430,Z2430⟩,⟨Z3385,Z7175,Z3385,Z3385⟩⟩,⟨⟨(R Z620 u29 29),(R Z4835 u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1562,(R (R Z5642 u96 96) u114 114),Z1562,Z1562⟩,⟨Z2649,Z6812,Z2649,Z2649⟩,⟨Z3671,Z7320,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3984,(R Z7609 u34 34),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R Z5193 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1987 7),Z6058,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,Z6919,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z329 71),(R Z4303 u90 90),Z7792,(R u71 Z329 71)⟩,⟨(R u93 Z1064 93),(R Z5325 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2242,Z6450,Z2242,Z2242⟩,⟨Z3117,(R Z7072 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R Z518 u43 43),Z4704,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5462 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6742,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3446,Z7211,Z3446,Z3446⟩⟩,⟨⟨(R u30 Z658 30),Z4884,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1659,(R Z5750 u102 102),Z1659,Z1659⟩,⟨(R u36 Z2674 36),Z6832,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3754,Z7347,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4058 u90 90),Z7639,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z886 u20 20),(R (R Z5237 u96 96) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u71 Z2023 71),Z6154,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2920,Z6957,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4431 u96 96) u106 106),(R Z7815 u34 34),(R u71 Z361 71)⟩,⟨Z1109,(R (R Z5369 u90 90) u102 102),Z1109,Z1109⟩,⟨Z2295,(R Z6554 u28 28),Z2295,Z2295⟩,⟨Z3255,Z7114,Z3255,Z3255⟩⟩,⟨⟨Z557,Z4748,Z557,Z557⟩,⟨Z1375,(R (R Z5601 u96 96) u102 102),Z1375,Z1375⟩,⟨(R Z2505 u128 128),Z6763,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3521,Z7246,Z3521,Z3521⟩⟩,⟨⟨(R Z702 u94 94),Z4929,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R Z5786 u106 106),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6856 u34 34),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3787,Z7390,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,Z7480,(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R (R Z4981 u96 96) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1837 36),Z5864,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2830,Z6877,Z2830,Z2830⟩⟩,⟨⟨Z270,(R Z4232 u114 114),Z7729,Z270⟩,⟨(R u84 Z1004 84),(R Z5275 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6310 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2957 121),Z7020,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4543 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R Z5398 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2346 u125 125),Z6670,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,Z7158,Z3351,Z3351⟩⟩,⟨⟨Z587,(R Z4798 u90 90),Z587,Z587⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5630 u96 96),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2613,Z6795,Z2613,Z2613⟩,⟨Z3619,Z7285,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7571,(R u65 Z32 65)⟩,⟨Z791,(R Z5020 u106 106),Z791,Z791⟩,⟨(R Z1922 u102 102),Z5994,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2863,Z6901,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4275 u90 90) u106 106),(R Z7769 u34 34),(R u7 Z316 7)⟩,⟨(R u84 Z1020 84),Z5306,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u107 Z2223 107),Z6394,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3048 121),Z7049,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z467,Z4647,Z467,Z467⟩,⟨Z1212,(R Z5414 u90 90),Z1212,Z1212⟩,⟨(R u107 Z2434 107),Z6726,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3413,Z7183,Z3413,Z3413⟩⟩,⟨⟨(R u93 Z628 93),(R Z4854 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1590 93),(R Z5646 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2660,Z6816,Z2660,Z2660⟩,⟨Z3677,Z7327,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3998 u96 96),Z7613,(R u65 Z68 65)⟩,⟨(R u65 Z840 65),(R Z5200 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1995 7),Z6086,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,(R Z6924 u34 34),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z333 71),(R Z4308 u90 90),(R Z7800 u34 34),(R u71 Z333 71)⟩,⟨Z1077,(R (R Z5344 u90 90) u96 96),Z1077,Z1077⟩,⟨(R u36 Z2256 36),(R Z6502 u34 34),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3121,Z7080,Z3121,Z3121⟩⟩,⟨⟨(R u107 Z526 107),Z4719,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5471 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2482,Z6748,Z2482,Z2482⟩,⟨Z3471,Z7222,Z3471,Z3471⟩⟩,⟨⟨(R u30 Z666 30),(R Z4890 u114 114),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u1 Z1677 1),(R Z5772 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u36 Z2683 36),Z6838,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3759,Z7352,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4071 u96 96),Z7668,(R u84 Z179 84)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5242 u96 96),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u36 Z2041 36),Z6182,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2928 u128 128),Z6967,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4445 u96 96) u114 114),Z7826,(R u71 Z365 71)⟩,⟨(R Z1123 u94 94),(R (R Z5374 u90 90) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6570 u34 34),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7121,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4771 u96 96),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1388,(R (R Z5605 u96 96) u102 102),Z1388,Z1388⟩,⟨(R u57 Z2512 57),Z6768,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z7252 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),(R Z4937 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5824 u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨Z2746,(R Z6860 u34 34),Z2746,Z2746⟩,⟨Z3805,(R Z7415 u34 34),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,Z7506,(R u65 Z20 65)⟩,⟨Z758,(R Z4986 u96 96),Z758,Z758⟩,⟨(R u36 (R Z1844 u34 34) 36),Z5869,(R u36 (R Z1844 u34 34) 36),(R u36 (R Z1844 u34 34) 36)⟩,⟨Z2849,Z6884,Z2849,Z2849⟩⟩,⟨⟨Z290,Z4243,(R (R Z7743 u28 28) u34 34),Z290⟩,⟨(R u84 Z1008 84),Z5288,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2128 121),Z6342,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7030,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4548 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R Z5402 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2390 126),Z6698,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,Z7163,Z3357,Z3357⟩⟩,⟨⟨Z591,Z4809,Z591,Z591⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5634 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2626,Z6801,Z2626,Z2626⟩,⟨Z3645,(R Z7297 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,Z7583,(R u1 Z36 1)⟩,⟨Z802,Z5039,Z802,Z802⟩,⟨(R (R Z1947 u34 34) u54 54),Z6010,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨Z2868,Z6906,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z320 71),(R Z4287 u90 90),(R Z7774 u34 34),(R u71 Z320 71)⟩,⟨(R Z1044 u29 29),(R (R Z5314 u90 90) u96 96),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u107 Z2232 107),Z6414,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7054,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4666,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1224,(R (R Z5432 u96 96) u102 102),Z1224,Z1224⟩,⟨(R u107 Z2440 107),Z6731,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3427,(R Z7192 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u93 Z635 93),(R Z4863 u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1595 93),(R Z5650 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2664,(R Z6821 u34 34),Z2664,Z2664⟩,⟨Z3712,(R Z7335 u34 34),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z87,Z4018,Z7619,Z87⟩,⟨(R u65 Z849 65),(R Z5204 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2010 71),Z6114,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6928,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4343,(R Z7805 u34 34),(R u7 Z337 7)⟩,⟨Z1082,(R (R Z5348 u90 90) u96 96),Z1082,Z1082⟩,⟨(R u36 Z2260 36),Z6518,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u126 Z3207 126),Z7090,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z540,Z4734,Z540,Z540⟩,⟨Z1361,(R Z5497 u114 114),Z1361,Z1361⟩,⟨Z2489,Z6752,Z2489,Z2489⟩,⟨Z3491,Z7233,Z3491,Z3491⟩⟩,⟨⟨Z682,Z4895,Z682,Z682⟩,⟨(R u65 Z1694 65),(R (R Z5777 u106 106) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2710 84),(R Z6843 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3764,(R Z7375 u34 34),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z194,(R Z4084 u106 106),(R (R Z7689 u28 28) u34 34),Z194⟩,⟨(R Z940 u20 20),(R Z5246 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z2048 36),Z6206,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z2940 57),Z6981,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4452 u96 96),Z7831,(R u71 Z369 71)⟩,⟨(R Z1128 u94 94),(R (R Z5378 u90 90) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2323,(R Z6606 u34 34),Z2323,Z2323⟩,⟨Z3317,(R (R Z7129 u28 28) u34 34),Z3317,Z3317⟩⟩,⟨⟨Z575,Z4783,Z575,Z575⟩,⟨Z1392,(R (R Z5610 u96 96) u106 106),Z1392,Z1392⟩,⟨(R u57 Z2522 57),Z6774,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3551,(R Z7267 u34 34),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z716 7),(R Z4944 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),Z5848,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2766 u125 125),Z6864,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3818,(R Z7448 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z7516,(R u65 Z24 65)⟩,⟨Z774,(R Z4990 u96 96),Z774,Z774⟩,⟨Z1893,Z5958,Z1893,Z1893⟩,⟨Z2854,(R Z6891 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R Z297 u102 102),Z4252,(R (R Z7747 u28 28) u34 34),(R Z297 u102 102)⟩,⟨(R u84 Z1012 84),Z5294,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6358,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z7040,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z450,(R Z4582 u106 106),Z450,Z450⟩,⟨(R u71 Z1175 71),(R (R Z5406 u90 90) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2423 u43 43),Z6714,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3376,Z7168,Z3376,Z3376⟩⟩,⟨⟨Z595,(R Z4831 u96 96),Z595,Z595⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5638 u96 96) u114 114),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2642,Z6806,Z2642,Z2642⟩,⟨Z3653,Z7307,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3967,Z7603,(R u1 Z41 1)⟩,⟨(R Z808 u96 96),(R Z5045 u114 114),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1977,Z6042,Z1977,Z1977⟩,⟨Z2874,Z6913,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z325 71),(R Z4296 u90 90),Z7787,(R u71 Z325 71)⟩,⟨(R u93 Z1051 93),(R (R Z5321 u90 90) u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u107 Z2238 107),Z6434,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7060 u34 34),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4683 u114 114),Z493,Z493⟩,⟨(R u57 Z1239 57),(R (R Z5437 u96 96) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2446 107),Z6737,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3439,Z7203,Z3439,Z3439⟩⟩,⟨⟨Z652,(R Z4867 u106 106),Z652,Z652⟩,⟨(R u30 Z1608 30),(R (R Z5715 u102 102) u106 106),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2668,Z6825,Z2668,Z2668⟩,⟨Z3735,Z7340,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4034,Z7631,(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R Z5209 u96 96),Z859,Z859⟩,⟨(R u71 Z2018 71),Z6134,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2910,(R Z6938 u34 34),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z341 7),Z4364,(R Z7810 u34 34),(R u7 Z341 7)⟩,⟨(R u30 Z1090 30),(R (R (R Z5363 u90 90) u102 102) u106 106),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u107 Z2275 107),(R (R Z6538 u28 28) u34 34),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7102,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z550,(R Z4741 u106 106),Z550,Z550⟩,⟨(R Z1366 u28 28),Z5506,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2498,Z6757,Z2498,Z2498⟩,⟨Z3503,Z7242,Z3503,Z3503⟩⟩,⟨⟨Z691,Z4903,Z691,Z691⟩,⟨(R u65 Z1701 65),(R Z5782 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2732,(R Z6848 u34 34),Z2732,Z2732⟩,⟨Z3780,Z7383,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4194,(R Z7709 u34 34),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),(R Z5264 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6242,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z2947 57),Z6990,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4463 u96 96),Z7844,(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R Z5390 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2330,(R Z6622 u34 34),Z2330,Z2330⟩,⟨Z3323,Z7140,Z3323,Z3323⟩⟩,⟨⟨Z579,(R (R Z4789 u90 90) u106 106),Z579,Z579⟩,⟨Z1430,(R (R Z5614 u96 96) u106 106),Z1430,Z1430⟩,⟨(R u121 Z2548 121),Z6782,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z7273,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R Z4948 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1823 36),(R Z5854 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2771 u125 125),Z6868,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3825,(R Z7461 u34 34),Z3825,Z3825⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32005 ok32005)
