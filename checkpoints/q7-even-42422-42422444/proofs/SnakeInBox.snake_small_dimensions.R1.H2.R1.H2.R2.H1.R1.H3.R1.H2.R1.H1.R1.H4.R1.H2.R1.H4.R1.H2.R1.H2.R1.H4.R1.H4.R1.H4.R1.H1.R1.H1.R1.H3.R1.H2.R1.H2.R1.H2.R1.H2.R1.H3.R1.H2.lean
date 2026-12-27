import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s22615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102262098051083) (lf 57349) (lf 57349)) (node (lf 15637881009) (lf 1008906379606097974) (lf 15637881009) (lf 15637881009)) (node (lf 6376005711) (lf 936849887495585812) (lf 6376005711) (lf 6376005711)) (lf 17114783975)) (node (node (lf 385035) (lf 1116987273641295896) (lf 385035) (lf 385035)) (node (lf 3959857203) (lf 1144019866925006912) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568218308758) (lf 936857586492899398) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3178765)) (node (node (lf 10256632915856606773254) (lf 819749697698054188) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 1035947768579670106) (lf 105015911276699) (lf 105015911276699)) (lf 1892579) (lf 3408193)) (node (node (lf 2885984291) (lf 9371783757939645825076) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 6493920523659648335884) (lf 1597507) (lf 1597507)) (lf 15973761226) (lf 3506553))) (node (node (node (lf 1335435) (lf 9329049672) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 1035930175722291258) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 828753601236353050) (lf 16040845519) (lf 16040845519)) (lf 17249018041)) (node (node (lf 3288473613) (lf 116553870278680) (lf 3288473613) (lf 3288473613)) (node (lf 169328347742228) (lf 1117015860944044104) (lf 169328347742228) (lf 169328347742228)) (lf 999920078253867210) (lf 3227927)) (node (node (lf 8043618172539877081226) (lf 9150449846254446313516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548469) (lf 1103472078054785036) (lf 1548469) (lf 1548469)) (lf 9003056068993060733092) (lf 3457353)) (node (node (lf 55528894275589) (lf 1144013269854945332) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734143692867) (lf 6493947545257412608012) (lf 46734143692867) (lf 46734143692867)) (lf 13503584177088541343790) (lf 123151744958475))) (node (node (node (lf 1613957) (lf 1008926169741606923) (lf 1613957) (lf 1613957)) (node (lf 4228259887) (lf 1026922977138868282) (lf 4228259887) (lf 4228259887)) (node (lf 15034097808) (lf 828755800930730020) (lf 15034097808) (lf 15034097808)) (lf 141304358953199)) (node (node (lf 1543675923) (lf 1008926169741606936) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 1026940568519524428) (lf 105015777091735) (lf 105015777091735)) (lf 15101321435) (lf 3211559)) (node (node (lf 2214846491) (lf 1144008871808434220) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866551) (lf 1103475378200330276) (lf 140200551866551) (lf 140200551866551)) (lf 131407143526567) (lf 3391835)) (node (node (lf 125905692565637) (lf 8043618185729653817398) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 8560036924712169029644) (lf 56630151028807) (lf 56630151028807)) (lf 974931) (lf 1008900883859898412))) (node (node (node (lf 1155211) (lf 125353654616164) (lf 1155211) (lf 1155211)) (node (lf 35737416622125) (lf 9150539929242110165056) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681647124) (lf 999900283486847014) (lf 186922681647124) (lf 186922681647124)) (lf 17249018049)) (node (node (lf 46732801155093) (lf 810742495758942252) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526455) (lf 981901274516242516) (lf 12953526455) (lf 12953526455)) (lf 53332689952801) (lf 3473717)) (node (node (lf 14966579355) (lf 9371972904725949218860) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 134703463465030) (lf 175926222913568) (lf 175926222913568)) (lf 66527500755017) (lf 3309929)) (node (node (lf 12416508069) (lf 954863182198439990) (lf 12416508069) (lf 12416508069)) (node (lf 99739700883462732043010058) (lf 7453376395475658784780) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1108019663920054450) (lf 1144013269854748683)))) (node (node (node (node (lf 155659) (lf 981890281211904064) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 9371972910223507357750) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 8191291198819703324692) (lf 6375989319) (lf 6375989319)) (lf 16577781943)) (node (node (lf 1302673) (lf 1035926877187244056) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 125351037075528) (lf 12148170915) (lf 12148170915)) (node (lf 16711950549) (lf 1044949475108126800) (lf 16711950549) (lf 16711950549)) (lf 3293453)) (node (node (lf 18143619768341) (lf 837764093791649836) (lf 18143619768341) (lf 18143619768341)) (node (lf 855787295844221082) (lf 9372063002007264231514) (lf 855787295844221082) (lf 855787295844221082)) (lf 1859747) (lf 3547567)) (node (node (lf 11476967587) (lf 8486367063997741006900) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 7305577262904345001996) (lf 5033746499) (lf 5033746499)) (lf 130857051963562) (lf 3416479))) (node (node (node (lf 1597603) (lf 125351037075467) (lf 1597603) (lf 1597603)) (node (lf 3288703013) (lf 981886979388571706) (lf 3288703013) (lf 3288703013)) (node (lf 62127843418185) (lf 936849887898239002) (lf 62127843418185) (lf 62127843418185)) (lf 2105565)) (node (node (lf 5436219409) (lf 7516782616) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 1117018059967332424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 999919527894007962) (lf 3408153)) (node (node (lf 14832378011) (lf 1026915279751938092) (lf 14832378011) (lf 14832378011)) (node (lf 69823350956091) (lf 134702523580428) (lf 69823350956091) (lf 69823350956091)) (lf 61029942616135) (lf 3178833)) (node (node (lf 12148056227) (lf 981883682330198068) (lf 12148056227) (lf 12148056227)) (node (lf 55531042054213) (lf 7305604284502109274124) (lf 55531042054213) (lf 55531042054213)) (lf 17114718415) (lf 136348770959384))) (node (node (node (lf 11074183301) (lf 119856096477274) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1144016568390123578) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 882806693040783396) (lf 6107586627) (lf 6107586627)) (lf 140204310388959)) (node (node (lf 5570224147) (lf 1144034160575987736) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841239) (lf 123152819290188) (lf 105015642841239) (lf 105015642841239)) (lf 17114603743) (lf 3326247)) (node (node (lf 2080595991) (lf 9150539918246993887276) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833759) (lf 1103496268921569316) (lf 140200551833759) (lf 140200551833759)) (lf 131407143297191) (lf 3277151)) (node (node (lf 56628540137507) (lf 9371783759039157452854) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027736546106338197510) (lf 7305676342096147333132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 679987) (lf 1116987274916986924))) (node (node (node (lf 1155085) (lf 126451354222603) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 8486484164185122619456) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295802005) (lf 828759099868315690) (lf 14295802005) (lf 14295802005)) (lf 3195139)) (node (node (lf 12147925139) (lf 8412526040109193527340) (lf 12147925139) (lf 12147925139)) (node (lf 16711622837) (lf 1026937270790029396) (lf 16711622837) (lf 16711622837)) (lf 15101321425) (lf 3408183)) (node (node (lf 53330676293663) (lf 1144008871808729132) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744801) (lf 134706147819630) (lf 141300197744801) (lf 141300197744801)) (lf 66528037642313) (lf 3285391)) (node (node (lf 1450151) (lf 100063074943030) (lf 1450151) (lf 1450151)) (node (lf 14698504387) (lf 8191264172823892541452) (lf 14698504387) (lf 14698504387)) (lf 2007221) (lf 954863182198259723)))) (node (node (node (node (lf 548883) (lf 105562445316160) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 1144014369366868022) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 6494019608349008805910) (lf 14027448519) (lf 14027448519)) (lf 206716307161192)) (node (node (lf 1433739) (lf 100063074762776) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 1035944469373550664) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 7674737351848366751806) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244303)) (node (node (lf 10404224882845061103626) (lf 837764096207568940) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559227) (lf 1144037459111051360) (lf 12953559227) (lf 12953559227)) (lf 57731139018789) (lf 3342661)) (node (node (lf 12013854883) (lf 1035926877187407924) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 8559955859918876213260) (lf 15235326147) (lf 15235326147)) (lf 827469) (lf 3441023))) (node (node (node (lf 2483134469) (lf 136347495530507) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580123812) (lf 102262098198586) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 101553310987325458780586000) (lf 8781587012478017601562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1810621)) (node (node (lf 14026940557) (lf 125351037075480) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 136347495825480) (lf 1499191) (lf 1499191)) (lf 1843421) (lf 3293467)) (node (node (lf 14832377997) (lf 1144008871808401452) (lf 14832377997) (lf 14832377997)) (node (lf 106115691405495) (lf 134702523645972) (lf 106115691405495) (lf 106115691405495)) (lf 61029808136231) (lf 3342673)) (node (node (lf 125906229436579) (lf 1026919678603984948) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 8781343810401557757964) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1144045712428351662) (lf 819749699509993516))) (node (node (node (lf 319495) (lf 1144034161448697946) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 105560633049152) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 6494019617145101828134) (lf 14295916691) (lf 14295916691)) (lf 1153061708850118846)) (node (node (lf 14161191059) (lf 125351842578456) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1117018059967332428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17114587355) (lf 3309867)) (node (node (lf 6375596055) (lf 8486484153190006341676) (lf 6375596055) (lf 6375596055)) (node (lf 9371810785588751483038) (lf 1103489671985922086) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9076843046387410583718) (lf 3408225)) (node (node (lf 10847144912193109417990) (lf 8412580088802280210486) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 7010555458514021908492) (lf 44535120453701) (lf 44535120453701)) (lf 2007251) (lf 98960878764043))) (node (node (node (lf 9887797121270329483274) (lf 139646433361931) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12953460911) (lf 8486511185782886891584) (lf 12953460911) (lf 12953460911)) (node (lf 1728663) (lf 891813893100847152) (lf 1728663) (lf 1728663)) (lf 3293443)) (node (node (lf 14295408773) (lf 6863008545114027376684) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 1117009263874408532) (lf 34638576050203) (lf 34638576050203)) (lf 17248821409) (lf 3359035)) (node (node (lf 10625756967207516225552) (lf 7822239241346715402292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197695649) (lf 1103509466014089296) (lf 141300197695649) (lf 141300197695649)) (lf 15638257893) (lf 3359091)) (node (node (lf 1908903) (lf 954863184077553718) (lf 1908903) (lf 1908903)) (node (lf 5167996997) (lf 6272631656766815633428) (lf 5167996997) (lf 5167996997)) (lf 8121147447) (lf 100063074762763)))) (node (node (node (node (lf 1204357) (lf 125353654517832) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 7822284280641524072506) (lf 12550758563) (lf 12550758563)) (node (lf 14966972619) (lf 8191291199919214952470) (lf 14966972619) (lf 14966972619)) (lf 141303956299961)) (node (node (lf 1695919) (lf 1008911876090232856) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 1144034160575987784) (lf 1482805) (lf 1482805)) (node (lf 12765570287405265141786) (lf 8560226106682844512324) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195157)) (node (node (lf 12550627475) (lf 7822284272944942678060) (lf 12550627475) (lf 12550627475)) (node (lf 12953559221) (lf 1144039658134306916) (lf 12953559221) (lf 12953559221)) (lf 125909316706469) (lf 3260743)) (node (node (lf 8338730055520019054755) (lf 1008905279020564532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 6493929530858903093260) (lf 14161633475) (lf 14161633475)) (lf 69826572574823) (lf 102263909990424))) (node (node (node (lf 4630814725) (lf 116555749425163) (lf 4630814725) (lf 4630814725)) (node (lf 846773498580074636) (lf 954865383100809274) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15034097870) (lf 7674701306558673305632) (lf 15034097870) (lf 15034097870)) (lf 1720444884563640414)) (node (node (lf 11879587985) (lf 139646433067032) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 1035944469373550668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 69825498701903) (lf 3178789)) (node (node (lf 990895282853200012) (lf 1026915279751970860) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200686117047) (lf 134702523662358) (lf 140200686117047) (lf 140200686117047)) (lf 135805726957799) (lf 3473749)) (node (node (lf 12148056197) (lf 1144013269855240244) (lf 12148056197) (lf 12148056197)) (node (lf 116561454579844) (lf 6272640659568023879692) (lf 116561454579844) (lf 116561454579844)) (lf 62129856913457) (lf 94567328743468))) (node (node (node (lf 106507) (lf 1117015860944044043) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 1116998268757835840) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 882806693175001126) (lf 14698569923) (lf 14698569923)) (lf 17249067257)) (node (node (lf 12013756563) (lf 136347495825432) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 136347495825484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114587343) (lf 3309873)) (node (node (lf 12819112095) (lf 1008900882047959084) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 1103489672657010736) (lf 35738356162593) (lf 35738356162593)) (lf 66527500755045) (lf 3539297)) (node (node (lf 12282355879) (lf 100060658991158) (lf 12282355879) (lf 12282355879)) (node (lf 1477237857281687620) (lf 936849886958714892) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 2023603) (lf 981883680853491723))) (node (node (node (lf 774698310208405636) (lf 954857684640038936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460881) (lf 1026926275673751616) (lf 12953460881) (lf 12953460881)) (node (lf 2023623) (lf 1044939579503476798) (lf 2023623) (lf 2023623)) (lf 3449251)) (node (node (lf 30238247673875) (lf 7822239236948668891180) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414162721943142426) (lf 1008926170815397978) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15504023779) (lf 3522875)) (node (node (lf 15100813457) (lf 9371765743541136310324) (lf 15100813457) (lf 15100813457)) (node (lf 9445602264933595545760) (lf 5903624713299868942348) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040878283) (lf 3375481)) (node (node (lf 1515685) (lf 8486484158687564480566) (lf 1515685) (lf 1515685)) (node (lf 5167947789) (lf 6494019607249497178132) (lf 5167947789) (lf 5167947789)) (lf 17114800375) (lf 954865381221548043))))) (node (node (node (node (node (lf 155653) (lf 1116994971498381370) (lf 155653) (lf 155653)) (node (lf 1908913) (lf 9371954895824997842998) (lf 1908913) (lf 1908913)) (node (lf 7449747535) (lf 1044936278552674324) (lf 7449747535) (lf 7449747535)) (lf 2089207)) (node (node (lf 647179) (lf 1144008871808172056) (lf 647179) (lf 647179)) (node (lf 3959873587) (lf 9372062987713613070400) (lf 3959873587) (lf 3959873587)) (node (lf 1843413) (lf 1044943977549987910) (lf 1843413) (lf 1843413)) (lf 3195149)) (node (node (lf 12282159251) (lf 9371765739143089799212) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 9371981937213971415130) (lf 105015911211163) (lf 105015911211163)) (lf 15504007363) (lf 3440961)) (node (node (lf 2886000675) (lf 864790089602433076) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 828743704692031500) (lf 4765294659) (lf 4765294659)) (lf 15973761194) (lf 3539321))) (node (node (node (lf 1597579) (lf 116553870311435) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 102262098165818) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 7674611231267590848538) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712016057)) (node (node (lf 5435957261) (lf 123151745351704) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 1144037459110920264) (lf 101716973740181) (lf 101716973740181)) (lf 999920078253867162) (lf 3277079)) (node (node (lf 10805797013) (lf 9371810775139363586092) (lf 10805797013) (lf 10805797013)) (node (lf 1548461) (lf 1103473177566429196) (lf 1548461) (lf 1548461)) (lf 1099004218327990436) (lf 3162443)) (node (node (lf 10773348923200854310916) (lf 8412670159695316156468) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042021443) (lf 828747003226963980) (lf 55531042021443) (lf 55531042021443)) (lf 17114718439) (lf 125351036649479))) (node (node (node (lf 10000375941) (lf 1026940568519524363) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 9371972912422530613306) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7010528450110397169700) (lf 1728595) (lf 1728595)) (lf 141304358953183)) (node (node (lf 1812111379) (lf 1026940568519524376) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 119854284357708) (lf 101717107859607) (lf 101717107859607)) (lf 123710025195727) (lf 3227943)) (node (node (lf 2214846487) (lf 8043735273822407524396) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 1103478676735262756) (lf 140200551866543) (lf 140200551866543)) (lf 127008828350631) (lf 3440987)) (node (node (lf 125906229436549) (lf 8412553067204515938358) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027628456416746422278) (lf 8781397853597086302220) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 974899) (lf 1026915279751708683))) (node (node (node (lf 1269899) (lf 1117018059967332363) (lf 1269899) (lf 1269899)) (node (lf 35737416605713) (lf 9371900858127027437632) (lf 35737416605713) (lf 35737416605713)) (node (lf 186922681532436) (lf 1044936279760633894) (lf 186922681532436) (lf 186922681532436)) (lf 17248821441)) (node (node (lf 46732801122309) (lf 810742496027377708) (lf 46732801122309) (lf 46732801122309)) (node (lf 136902151184567) (lf 9371927890719907987540) (lf 136902151184567) (lf 136902151184567)) (lf 193520556818512) (lf 3506485)) (node (node (lf 12819095703) (lf 1035922479812231212) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421857) (lf 134704134553680) (lf 106115691421857) (lf 106115691421857)) (lf 66528037642341) (lf 3342697)) (node (node (lf 1368229) (lf 981884780365316150) (lf 1368229) (lf 1368229)) (node (lf 12175202411205714526218) (lf 8560181039900245147660) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2040053) (lf 837769590141796363)))) (node (node (node (node (lf 286731) (lf 1008911876090232843) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 1035927977370370102) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 6272631657866327261206) (lf 7449731143) (lf 7449731143)) (lf 2023607)) (node (node (lf 1433745) (lf 98963563118616) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 7516815432) (lf 12148170899) (lf 12148170899)) (node (lf 16644833492) (lf 1071971072872398928) (lf 16644833492) (lf 16644833492)) (lf 3326221)) (node (node (lf 1261025489527685140) (lf 7822257251347178405932) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 855787295844155546) (lf 1026943867859796064) (lf 855787295844155546) (lf 855787295844155546)) (lf 1876069) (lf 3178821)) (node (node (lf 12013838499) (lf 864790092018352180) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 7453151215494289850380) (lf 13356277955) (lf 13356277955)) (lf 925797) (lf 3359103))) (node (node (node (lf 873787397950750852) (lf 126450682920971) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390292645) (lf 1008908577555447866) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 7674701303260138422298) (lf 62128917192781) (lf 62128917192781)) (lf 2105533)) (node (node (lf 1187981) (lf 116553870311448) (lf 1187981) (lf 1187981)) (node (lf 9002857885867424759956) (lf 126451354222664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15101305051) (lf 3522841)) (node (node (lf 10403094669) (lf 1035922479140896812) (lf 10403094669) (lf 10403094669)) (node (lf 69823350956087) (lf 1103509461450686476) (lf 69823350956087) (lf 69823350956087)) (lf 61029942616103) (lf 3211601)) (node (node (lf 15369281699) (lf 9371927873127721943092) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 7453178237092054122508) (lf 55531042086981) (lf 55531042086981)) (lf 17114718383) (lf 810742494416699403))) (node (node (node (lf 13221666949) (lf 1117012563684425818) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 9372062984415078187066) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 891813892295540772) (lf 1745107) (lf 1745107)) (lf 140204310388927)) (node (node (lf 10134659219) (lf 1026943867054456856) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 1117015860944044108) (lf 105015642742935) (lf 105015642742935)) (lf 140202833862863) (lf 3162411)) (node (node (lf 4228112411) (lf 9371900847131911159852) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 1103509463061299236) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 135805189808295) (lf 3318163)) (node (node (lf 10846928735012479320070) (lf 864791188845625398) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503777987) (lf 7453250294686092181516) (lf 15503777987) (lf 15503777987)) (lf 1666396739890462770) (lf 819754091852234763))) (node (node (node (lf 9887652990688889487364) (lf 126453166243942) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124835161333678096) (lf 981890279399964736) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002017000365523092) (lf 7010555475006696325162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227907)) (node (node (lf 14295408787) (lf 810742498443296812) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 9150611997831264501844) (lf 16711688377) (lf 16711688377)) (lf 17248821471) (lf 3424567)) (node (node (lf 53330676293657) (lf 6863008549512073887796) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557105825) (lf 1103490773510832196) (lf 106115557105825) (lf 106115557105825)) (lf 13282160193960349040712) (lf 3309935)) (node (node (lf 15637815463) (lf 1144014369366573110) (lf 15637815463) (lf 15637815463)) (node (lf 981897982089117834) (lf 8560199054298754662412) (lf 981897982089117834) (lf 981897982089117834)) (lf 2023543) (lf 981884780365135883)))) (node (node (node (node (lf 548899) (lf 1144019866924613643) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 9372062982216054931510) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 882806692101259286) (lf 14966989007) (lf 14966989007)) (lf 25233924214)) (node (node (lf 1695883) (lf 102259682131992) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 116555749425224) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275482) (lf 8191291221909447508030) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260687)) (node (node (lf 10404368998033136959498) (lf 9371783753541599313964) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685107381) (lf 1035953266137808996) (lf 12685107381) (lf 12685107381)) (lf 6778560549) (lf 3162439)) (node (node (lf 15235080355) (lf 98963563282484) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 8781316788803793485836) (lf 13624729795) (lf 13624729795)) (lf 827437) (lf 3506559))) (node (node (node (lf 4630618117) (lf 139646433067019) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 1116994970222952506) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901283135817486237712) (lf 828753601639006240) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140753864720572)) (node (node (lf 1319057) (lf 126450682920984) (lf 1319057) (lf 1319057)) (node (lf 34638307581975) (lf 139646433361992) (lf 34638307581975) (lf 34638307581975)) (lf 1810645) (lf 3178785)) (node (node (lf 846764701211852940) (lf 954857684640301100) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115691405487) (lf 1103489670777962516) (lf 106115691405487) (lf 106115691405487)) (lf 108203214755541699262988326) (lf 3375445)) (node (node (lf 12148121765) (lf 9371972909123995729972) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182403) (lf 7453205258689818394636) (lf 125908377182403) (lf 125908377182403)) (lf 7584211025) (lf 837764092583575563))) (node (node (node (lf 581639) (lf 1026943867054456843) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 1144019866924679232) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 828755801064947750) (lf 1794259) (lf 1794259)) (lf 1153061708849987774)) (node (node (lf 10403111059) (lf 1117018059967332376) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1144039658134208588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14967070879) (lf 3178801)) (node (node (lf 6375858207) (lf 981879284283686956) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588483047582) (lf 1103509463195516966) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 9076870067985174806694) (lf 3440993)) (node (node (lf 88859811120685952352403462) (lf 864791191529979958) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 882806691430170636) (lf 57729259987013) (lf 57729259987013)) (lf 2007219) (lf 98965375221812))) (node (node (node (lf 95117487743109) (lf 819749693805658136) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953460909) (lf 1008911877164236864) (lf 12953460909) (lf 12953460909)) (node (lf 1827015) (lf 936849889374634032) (lf 1827015) (lf 1827015)) (lf 3318163)) (node (node (lf 14295670933) (lf 7084369473998944649260) (lf 14295670933) (lf 14295670933)) (node (lf 1414164371814629418) (lf 1144030862041284692) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9445746397716005126304) (lf 3391803)) (node (node (lf 12953329823) (lf 8412535051706494795828) (lf 12953329823) (lf 12953329823)) (node (lf 141300197630113) (lf 1103512766159634536) (lf 141300197630113) (lf 141300197630113)) (lf 16712016103) (lf 3391859)) (node (node (lf 12416589989) (lf 9371900852629469298742) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 6493992585651732906004) (lf 42336231399437) (lf 42336231399437)) (lf 8523800679) (lf 1116992772475125814)))) (node (node (node (node (lf 1335429) (lf 126453166161992) (lf 1335429) (lf 1335429)) (node (lf 6862972516324592599178) (lf 8412580091001303466042) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 6272613645666841002010) (lf 16040714443) (lf 16040714443)) (lf 16712130793)) (node (node (lf 927837191354318986) (lf 1026926274868150296) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 169328347856932) (lf 1026943867054456904) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066907) (lf 7674755370644922777670) (lf 122610245066907) (lf 122610245066907)) (lf 3227925)) (node (node (lf 14698111123) (lf 8043645201829859950636) (lf 14698111123) (lf 14698111123)) (node (lf 12953559213) (lf 1117019159479058534) (lf 12953559213) (lf 12953559213)) (lf 128108474179749) (lf 3293511)) (node (node (lf 1351717) (lf 1026919677798481972) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 7453160222693544607756) (lf 15235375299) (lf 15235375299)) (lf 69826438291535) (lf 5100470283))) (node (node (node (lf 1155205) (lf 1117009265149542484) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 9371900854828492554298) (lf 1433647) (lf 1433647)) (node (lf 14027440272) (lf 8191291205416773091360) (lf 14027440272) (lf 14027440272)) (lf 1720444884563640382)) (node (node (lf 14027071633) (lf 981901273039798296) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091763) (lf 116555749425228) (lf 105015777091763) (lf 105015777091763)) (lf 69825498701855) (lf 3195173)) (node (node (lf 990895282450497676) (lf 1035922479140929580) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 140200686117039) (lf 1103509462121775126) (lf 140200686117039) (lf 140200686117039)) (lf 131407277777095) (lf 3490133)) (node (node (lf 15369412773) (lf 837769591081353270) (lf 15369412773) (lf 15369412773)) (node (lf 125357547602052) (lf 828753600296828940) (lf 125357547602052) (lf 125357547602052)) (lf 62129856716849) (lf 954857684640038923))) (node (node (node (lf 221195) (lf 1144037459110920203) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 1144019866924712000) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 891813892429758502) (lf 14698569875) (lf 14698569875)) (lf 17249067233)) (node (node (lf 14161240211) (lf 139646433361944) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719541) (lf 139646433361996) (lf 106115288719541) (lf 106115288719541)) (lf 17114587295) (lf 3375413)) (node (node (lf 14966595743) (lf 9150593961442522431532) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028272) (lf 1103509463866605616) (lf 175926223028272) (lf 175926223028272)) (lf 57731273498697) (lf 3391845)) (node (node (lf 15503581351) (lf 1035927976699035702) (lf 15503581351) (lf 15503581351)) (node (lf 1477237857751474246) (lf 1044936278015803404) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 1859795) (lf 1026919677798285323))) (node (node (node (lf 139275) (lf 981879282806915096) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 9371972915721065496640) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1630359) (lf 909834889216999492) (lf 1630359) (lf 1630359)) (lf 3514795)) (node (node (lf 30238650343447) (lf 8043600165833586163756) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834533905444192282) (lf 9371954915616207143002) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1876195) (lf 3326271)) (node (node (lf 15101075617) (lf 7084387492795500675124) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595480224) (lf 6051198665889813790732) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16040878251) (lf 3408249)) (node (node (lf 15637880997) (lf 981884781841825846) (lf 15637880997) (lf 15637880997)) (node (lf 12248998395249496195084) (lf 828759098391920660) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16712130791) (lf 954865384912748602))))) (node (node (node (node (node (lf 286725) (lf 1144016568389681163) (lf 286725) (lf 286725)) (node (lf 1908921) (lf 8486529194683838267446) (lf 1908921) (lf 1908921)) (node (lf 5302214727) (lf 7674701299961603538964) (lf 5302214727) (lf 5302214727)) (lf 17114783927)) (node (node (lf 81605370723245044590002182) (lf 98961147199512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282405043) (lf 116553870311496) (lf 12282405043) (lf 12282405043)) (node (lf 2040021) (lf 1071965575314260038) (lf 2040021) (lf 2040021)) (lf 3244301)) (node (node (lf 12282224791) (lf 7084387488397454164012) (lf 12282224791) (lf 12282224791)) (node (lf 102816351084699) (lf 1117012562409291866) (lf 102816351084699) (lf 102816351084699)) (lf 15504007331) (lf 3506497)) (node (node (lf 3422871587) (lf 8043645206227906461748) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 7010429357724455305228) (lf 5033730115) (lf 5033730115)) (lf 15973564586) (lf 3187075))) (node (node (node (lf 1335443) (lf 119852807847947) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 1144016568389795898) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412361) (lf 8191120065332397817882) (lf 53331750412361) (lf 53331750412361)) (lf 9445854497302812360888)) (node (node (lf 3288604689) (lf 125351037042712) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 1035953265466703944) (lf 99517816152213) (lf 99517816152213)) (lf 999920078253801626) (lf 3293463)) (node (node (lf 10805797005) (lf 94563100852268) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 1103475376589717516) (lf 1564735) (lf 1564735)) (lf 1099005867796758692) (lf 3195211)) (node (node (lf 10773348927598900822020) (lf 954862084565925940) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 7010456379322219577356) (lf 46734412161093) (lf 46734412161093)) (lf 16040911055) (lf 125351036649483))) (node (node (node (lf 11074117765) (lf 1035947770391609434) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 1035930176393625658) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 828759099465662500) (lf 6107603027) (lf 6107603027)) (lf 141304358887647)) (node (node (lf 5570207763) (lf 1035947767908483096) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 1117012562409111628) (lf 135802102669479) (lf 135802102669479)) (lf 140202833862875) (lf 3260711)) (node (node (lf 4228128799) (lf 8412670155297269645356) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 134702523777060) (lf 140200551866527) (lf 140200551866527)) (lf 135805726941383) (lf 3490139)) (node (node (lf 8412526040113556504708) (lf 837769593765707830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 828755799320117260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811091) (lf 1026915282369413164))) (node (node (node (lf 1400971) (lf 1117018061242564708) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 8265123235300205346880) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916741) (lf 1071957877524906022) (lf 14295916741) (lf 14295916741)) (lf 1157564758855778496)) (node (node (lf 10182981044251920580612) (lf 7822230229749414133804) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 1008922872280514644) (lf 16711622839) (lf 16711622839)) (lf 193520556818464) (lf 3522869)) (node (node (lf 14966841503) (lf 9371981911925203976236) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389089) (lf 134705074077790) (lf 106115691389089) (lf 106115691389089)) (lf 62129454227529) (lf 3162479)) (node (node (lf 15637733541) (lf 1008906378532192310) (lf 15637733541) (lf 15637733541)) (node (lf 13893198019) (lf 8781541968785162420236) (lf 13893198019) (lf 13893198019)) (lf 2007269) (lf 837769595577647158)))) (node (node (node (node (lf 548875) (lf 1026926274868150283) (lf 548875) (lf 548875)) (node (lf 10994466657705893576714) (lf 9371981917422762115126) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 6493992586751244533782) (lf 7449862223) (lf 7449862223)) (lf 2039929)) (node (node (lf 1695889) (lf 100060658843672) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 136347495530568) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1071984267011932264) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 153933775577108) (lf 8043618180232095678508) (lf 153933775577108) (lf 153933775577108)) (node (lf 846779546229620890) (lf 1035951067114553440) (lf 846779546229620890) (lf 846779546229620890)) (lf 6778806309) (lf 3195205)) (node (node (lf 15235063971) (lf 9371810779537410097204) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 7674512144379207122956) (lf 13624713411) (lf 13624713411)) (lf 925773) (lf 3383707))) (node (node (node (lf 1089541) (lf 7516815371) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 1026922976333365306) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 7674755346455666966554) (lf 62128917192777) (lf 62128917192777)) (lf 2007261)) (node (node (lf 10805715085) (lf 119852807847960) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 1117019159478976584) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832853205) (lf 3244315)) (node (node (lf 12684845205) (lf 94565516771372) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705591) (lf 1103472078591655956) (lf 69823216705591) (lf 69823216705591)) (lf 57731273252903) (lf 3244369)) (node (node (lf 99517413499043) (lf 8486511179185817124916) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 8191048000041778364428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 140203773452495) (lf 810742500255236140))) (node (node (node (lf 13221798021) (lf 1144034160575987719) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 105558217130048) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 936849888569327652) (lf 14698586323) (lf 14698586323)) (lf 140203773386943)) (node (node (lf 10403094675) (lf 123152819290136) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 1144037459110920268) (lf 135802505322647) (lf 135802505322647)) (lf 140202833862815) (lf 3195179)) (node (node (lf 6375596059) (lf 8265123224305089069100) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588751548590) (lf 1103478676869480486) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9076870068535266394310) (lf 3342687)) (node (node (lf 10847144907794593103878) (lf 864791189114060854) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503843527) (lf 8560054939110678544396) (lf 15503843527) (lf 15503843527)) (lf 2023669) (lf 837768490630152203))) (node (node (node (lf 9887797105876965343236) (lf 136347495825419) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702701) (lf 9371927879724791709760) (lf 11879702701) (lf 11879702701)) (node (lf 1827027) (lf 936849888971980842) (lf 1827027) (lf 1827027)) (lf 3252619)) (node (node (lf 117110136283283) (lf 9150395803058917769260) (lf 117110136283283) (lf 117110136283283)) (node (lf 1116998273120780468) (lf 9371972926716181774420) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 15101321377) (lf 3473719)) (node (node (lf 53330676293649) (lf 7084369478396991160372) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288670369) (lf 1103509465208782916) (lf 106115288670369) (lf 106115288670369)) (lf 13282196222757368004680) (lf 3342703)) (node (node (lf 1515687) (lf 8412670160794827784246) (lf 1515687) (lf 1515687)) (node (lf 44535388921925) (lf 8781559983183671934988) (lf 44535388921925) (lf 44535388921925)) (lf 8523817079) (lf 1026920777309929483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5100863499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 864793387868880954) (lf 12550774955) (lf 12550774955)) (node (lf 16040730831) (lf 936849887629803542) (lf 16040730831) (lf 16040730831)) (lf 25233924200)) (node (node (lf 1433759) (lf 102262098051096) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 1035947767908483144) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224209946) (lf 8560226103384309628990) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293455)) (node (node (lf 12550660251) (lf 864785691287486508) (lf 12550660251) (lf 12550660251)) (node (lf 12685107373) (lf 9150621013826612281444) (lf 12685107373) (lf 12685107373)) (lf 13134550210374361710628) (lf 3211591)) (node (node (lf 12013887651) (lf 954862082686812212) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 6051207673089068548108) (lf 14161600707) (lf 14161600707)) (lf 630829) (lf 3539327))) (node (node (node (lf 2483200005) (lf 981901273039798283) (lf 2483200005) (lf 2483200005)) (node (lf 846773498580123788) (lf 1144016568389828666) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 101553901350691461298487312) (lf 882806692772347936) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2089087)) (node (node (lf 1450129) (lf 7516815384) (lf 1450129) (lf 1450129)) (node (lf 11437512784544503578662) (lf 1008922871206674508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1826911) (lf 3211553)) (node (node (lf 990879889287708812) (lf 981879282807177260) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200686117051) (lf 1103509461987557396) (lf 140200686117051) (lf 140200686117051)) (lf 131407277777123) (lf 3391829)) (node (node (lf 11611185285) (lf 1035926877858742324) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182341) (lf 828752500785184780) (lf 125908377182341) (lf 125908377182341)) (lf 7584210993) (lf 837764098019508268))) (node (node (node (lf 1179780) (lf 1026943869671735392) (lf 1179780) (lf 1179780)) (node (lf 11745452199) (lf 1026926274868248640) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 828759099599880230) (lf 1728707) (lf 1728707)) (lf 1153061708313116862)) (node (node (lf 12013723795) (lf 1144039658134208536) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 126451354222668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 140202699612367) (lf 3211569)) (node (node (lf 10805829787) (lf 9371927868729675431980) (lf 10805829787) (lf 10805829787)) (node (lf 9371806279240076607646) (lf 1103478677137915946) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1908841) (lf 3490145)) (node (node (lf 11745419427) (lf 9150449851752004452406) (lf 11745419427) (lf 11745419427)) (node (lf 57729796874311) (lf 891813890684928012) (lf 57729796874311) (lf 57729796874311)) (lf 2023651) (lf 98961147199499))) (node (node (node (lf 11611021453) (lf 864785690750451736) (lf 11611021453) (lf 11611021453)) (node (lf 11879686289) (lf 9371954901322555981888) (lf 11879686289) (lf 11879686289)) (node (lf 2023647) (lf 882809992917844030) (lf 2023647) (lf 2023647)) (lf 3326211)) (node (node (lf 117110136283269) (lf 819749695013699628) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629402) (lf 8412724223781565628506) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 6913040483) (lf 3440955)) (node (node (lf 15100813471) (lf 8486322028001467220020) (lf 15100813471) (lf 15100813471)) (node (lf 7121298999747529801888) (lf 5534689831825006821388) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16712016101) (lf 3424627)) (node (node (lf 1450149) (lf 8265123229802647207990) (lf 1450149) (lf 1450149)) (node (lf 44535388872717) (lf 828752501322055700) (lf 44535388872717) (lf 44535388872717)) (lf 8523800631) (lf 1144014369366392843)))) (node (node (node (node (lf 1597573) (lf 7516782599) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 864793390553235514) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 6272631660065350516762) (lf 14966972615) (lf 14966972615)) (lf 17249018089)) (node (node (lf 1187857) (lf 105560632983576) (lf 1187857) (lf 1187857)) (node (lf 169328347856916) (lf 1035951066443415624) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 8191264204709729747014) (lf 122610245001371) (lf 122610245001371)) (lf 3162391)) (node (node (lf 14698373275) (lf 8412580083304722071596) (lf 14698373275) (lf 14698373275)) (node (lf 1581245) (lf 1144040757645934694) (lf 1581245) (lf 1581245)) (lf 1099005867797004484) (lf 3408201)) (node (node (lf 29140078338053) (lf 98963563315252) (lf 29140078338053) (lf 29140078338053)) (node (lf 8338874188302428700867) (lf 6051225687487578062860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826438291503) (lf 119852807421959))) (node (node (node (lf 1220741) (lf 1144030862041055243) (lf 1220741) (lf 1220741)) (node (lf 3288719403) (lf 981886980865081402) (lf 3288719403) (lf 3288719403)) (node (lf 123159329751184) (lf 6272640672762163413028) (lf 123159329751184) (lf 123159329751184)) (lf 1720444884563509310)) (node (node (lf 14027202705) (lf 1026937269984591896) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 1117009263874179148) (lf 101717107957927) (lf 101717107957927)) (lf 12913153249393756454942) (lf 3227941)) (node (node (lf 990895282853150860) (lf 94565516804140) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200686117023) (lf 134702523744288) (lf 140200686117023) (lf 140200686117023)) (lf 135805324288199) (lf 3539285)) (node (node (lf 15369281669) (lf 837769591349788726) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276495052932) (lf 7305658327697637818380) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7583965233) (lf 954857688331354156))) (node (node (node (lf 352267) (lf 1035953267949748324) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 8412670166292385923136) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 909828290939273254) (lf 1744981) (lf 1744981)) (lf 17249067201)) (node (node (lf 1220629) (lf 6715425585324827770924) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 1144050653250650188) (lf 12416639157) (lf 12416639157)) (lf 9371954918371161129118) (lf 3391797)) (node (node (lf 10671579287) (lf 1026915280557473836) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028256) (lf 134702926594110) (lf 175926223028256) (lf 175926223028256)) (lf 66528037642343) (lf 3457383)) (node (node (lf 15503646887) (lf 100063074910262) (lf 15503646887) (lf 15503646887)) (node (lf 1477237857751474244) (lf 1071957875780075532) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 1859763) (lf 98963563118603))) (node (node (node (lf 139271) (lf 1026915279751708696) (lf 139271) (lf 139271)) (node (lf 1466419) (lf 1035933474928508992) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 936856486981271620) (lf 2023575) (lf 2023575)) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 8264961094718503436332) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105016045559963) (lf 1026940569324912730) (lf 105016045559963) (lf 105016045559963)) (lf 15369789635) (lf 3350935)) (node (node (lf 1008911880453079184) (lf 8486340042399976734772) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933327044768) (lf 6124985642184786214924) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040681643) (lf 3424633)) (node (node (lf 1908901) (lf 9371927874227233570870) (lf 1908901) (lf 1908901)) (node (lf 5436465227) (lf 882806691967041556) (lf 5436465227) (lf 5436465227)) (lf 2040055) (lf 981886979388424203))))) (node (node (node (node (node (lf 286727) (lf 105558217064459) (lf 286727) (lf 286727)) (node (lf 1044936280432230564) (lf 1026920778115612726) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6375989323) (lf 7674755343157132083220) (lf 6375989323) (lf 6375989323)) (lf 2023655)) (node (node (lf 1187979) (lf 1026919677798285336) (lf 1187979) (lf 1187979)) (node (lf 12550840499) (lf 119852807848008) (lf 12550840499) (lf 12550840499)) (node (lf 2040033) (lf 999913478834339920) (lf 2040033) (lf 2040033)) (lf 3260685)) (node (node (lf 100066162565266) (lf 837764093523214380) (lf 100066162565266) (lf 100066162565266)) (node (lf 855787295844221098) (lf 1144034160576168026) (lf 855787295844221098) (lf 855787295844221098)) (lf 1859779) (lf 3522881)) (node (node (lf 11208532131) (lf 8412580087702768582708) (lf 11208532131) (lf 11208532131)) (node (lf 5570601027) (lf 7231790286609372577804) (lf 5570601027) (lf 5570601027)) (lf 15168258218) (lf 3219847))) (node (node (node (lf 1597587) (lf 123151745384459) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 954865381221695546) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 7674638252865355120666) (lf 53331750395977) (lf 53331750395977)) (lf 2105589)) (node (node (lf 5436088337) (lf 126450682888216) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 125351842578504) (lf 101716973625493) (lf 101716973625493)) (lf 990912328639266970) (lf 3326231)) (node (node (lf 12684894363) (lf 954857684640268332) (lf 12684894363) (lf 12684894363)) (node (lf 35738356244535) (lf 1103478675124649996) (lf 35738356244535) (lf 35738356244535)) (lf 1892455) (lf 3457357)) (node (node (lf 11611185315) (lf 9371900851529957670964) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 7231817308207136849932) (lf 55530505183301) (lf 55530505183301)) (lf 16040911023) (lf 7516389387))) (node (node (node (lf 13221601413) (lf 119854284357643) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1116994970223247418) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 7010555471708161441828) (lf 5704933443) (lf 5704933443)) (lf 141304358887615)) (node (node (lf 1812127763) (lf 119854284357656) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 1026943867054456908) (lf 105015642841255) (lf 105015642841255)) (lf 123710025195679) (lf 3309863)) (node (node (lf 6375612447) (lf 954857686519414828) (lf 6375612447) (lf 6375612447)) (node (lf 140200551833775) (lf 1103489671851704356) (lf 140200551833775) (lf 140200551833775)) (lf 135805726941351) (lf 3539291)) (node (node (lf 1368103) (lf 9150422830154240180278) (lf 1368103) (lf 1368103)) (node (lf 12027736546106405347334) (lf 7010528436916257636364) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 811059) (lf 94565516541963))) (node (node (node (lf 1663115) (lf 1144039658134208523) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 8412697187890150195264) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832804037) (lf 7674701309857208188966) (lf 14832804037) (lf 14832804037)) (lf 3162371)) (node (node (lf 10182981059645083369476) (lf 8043591158634331406380) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 8486529211176512684116) (lf 12953526453) (lf 12953526453)) (lf 193520556703776) (lf 3359031)) (node (node (lf 1318945) (lf 1116987273641852972) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 134705745166440) (lf 106115691323553) (lf 106115691323553)) (lf 66527500738633) (lf 3244399)) (node (node (lf 12416589991) (lf 1026920777310109750) (lf 12416589991) (lf 12416589991)) (node (lf 14698537163) (lf 7674755338759085572108) (lf 14698537163) (lf 14698537163)) (lf 2007253) (lf 100060658843659)))) (node (node (node (node (lf 286739) (lf 105560632983563) (lf 286739) (lf 286739)) (node (lf 11745468587) (lf 1116992771199991862) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 828753600967917590) (lf 14027448523) (lf 14027448523)) (lf 206716307161192)) (node (node (lf 1302667) (lf 1026920777309929496) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 139646433067080) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905947) (lf 7674728344649111994430) (lf 52232909905947) (lf 52232909905947)) (lf 3211535)) (node (node (lf 1269787) (lf 8412553061706957799468) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1117015860944175200) (lf 855786745484361882) (lf 855786745484361882)) (lf 7047258149) (lf 3227973)) (node (node (lf 11476983971) (lf 98961147363380) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 8191020978444014092300) (lf 14161584323) (lf 14161584323)) (lf 925741) (lf 3408255))) (node (node (node (lf 1409392645) (lf 9329049676) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1035930175722324026) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 8560226083593100328986) (lf 53331750363153) (lf 53331750363153)) (lf 2007229)) (node (node (lf 11879456909) (lf 123151745384472) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 1144040757645852744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810651) (lf 3277083)) (node (node (lf 14832328845) (lf 1116987273641525292) (lf 14832328845) (lf 14832328845)) (node (lf 96114251522628260181950494) (lf 1103478675661520916) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 61029808365607) (lf 3260753)) (node (node (lf 125905692565667) (lf 1008905280094470196) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115943859833552900) (lf 8559982881516640485388) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 140203773452463) (lf 819749693805658123))) (node (node (node (lf 188423) (lf 1144034160575987723) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 1035933474257174592) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 7674701308757696561188) (lf 14295916739) (lf 14295916739)) (lf 1153061708850118878)) (node (node (lf 12013707411) (lf 1144037459110920216) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 125351842578508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967070927) (lf 3244331)) (node (node (lf 4228112407) (lf 8412697176895033917484) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588751548574) (lf 134702523793446) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 9076870068535266394278) (lf 3375457)) (node (node (lf 10847144912192639614982) (lf 7822284278442500816950) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126457663250626) (lf 828759097855049740) (lf 126457663250626) (lf 126457663250626)) (lf 2007267) (lf 837768496066019380))) (node (node (node (lf 81000834017446539126980612) (lf 136348770959472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 8412724209487914467392) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728711) (lf 882806693846089776) (lf 1728711) (lf 1728711)) (lf 3260675)) (node (node (lf 12147925125) (lf 9371756731943835041836) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 1035944470044786772) (lf 1531963) (lf 1531963)) (lf 15101206689) (lf 3522871)) (node (node (lf 10625756950164884619280) (lf 819754093328646196) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 141300197695665) (lf 1103509465343000646) (lf 141300197695665) (lf 141300197695665)) (lf 136904835916005) (lf 3482023)) (node (node (lf 15637880999) (lf 8486457137089800208438) (lf 15637880999) (lf 15637880999)) (node (lf 44535388921869) (lf 8781695091172493295628) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495) (lf 1026920779927552054)))) (node (node (node (node (lf 1138821) (lf 119852807815179) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 864793388137316410) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 7674701301061115166742) (lf 13893198023) (lf 13893198023)) (lf 141303956300009)) (node (node (lf 1695903) (lf 981890277923356696) (lf 1695903) (lf 1695903)) (node (lf 6863008549520194945170) (lf 119854284357704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558295504352788506) (lf 8781587032269226901566) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326223)) (node (node (lf 14698143899) (lf 864785691555921964) (lf 14698143899) (lf 14698143899)) (node (lf 1548475) (lf 1117018059967430756) (lf 1548475) (lf 1548475)) (lf 128108474425541) (lf 3227975)) (node (node (lf 15235113123) (lf 981883680853688372) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 6272568601973985820684) (lf 15235342531) (lf 15235342531)) (lf 1957999) (lf 94567328481304))) (node (node (node (lf 4630683653) (lf 1026937269984591883) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 8412670162993851039802) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553901350691461298454544) (lf 936849888300892192) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 69826438225983)) (node (node (lf 1712273) (lf 136347495530520) (lf 1712273) (lf 1712273)) (node (lf 11437512784544503578646) (lf 1026937269984591948) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825498701915) (lf 3277089)) (node (node (lf 990895282853200020) (lf 1008900880974053420) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 106115691372703) (lf 1103478675795738646) (lf 106115691372703) (lf 106115691372703)) (lf 128108608643271) (lf 3424597)) (node (node (lf 15369347237) (lf 1116991671688364084) (lf 15369347237) (lf 15369347237)) (node (lf 125358554259650) (lf 7010501415318493364236) (lf 125358554259650) (lf 125358554259650)) (lf 62129856913489) (lf 94563100622859))) (node (node (node (lf 1138699) (lf 123152819290123) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 105560633081920) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 855785095410728998) (lf 1728659) (lf 1728659)) (lf 1148553160883421374)) (node (node (lf 14161207443) (lf 126451354222616) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1117019159478976588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 140202699612319) (lf 3244337)) (node (node (lf 10805829783) (lf 8412724198492798189612) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 134702523875376) (lf 1581121) (lf 1581121)) (lf 62129454243941) (lf 3514795)) (node (node (lf 12282290339) (lf 9371810780636921724982) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874309) (lf 909828289194442764) (lf 57729796874309) (lf 57729796874309)) (lf 2023635) (lf 954862082686615563))) (node (node (node (lf 11610988677) (lf 94563100622872) (lf 11610988677) (lf 11610988677)) (node (lf 106114751766673) (lf 8486529200181396406336) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826967) (lf 936853188446388286) (lf 1826967) (lf 1826967)) (lf 3350935)) (node (node (lf 954862087049461892) (lf 819749695282135084) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814563866) (lf 8486511200076538052698) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 6913024067) (lf 3506491)) (node (node (lf 12953329809) (lf 819754095744565300) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595545776) (lf 5682263784414951669772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 136355080093924) (lf 3252619)) (node (node (lf 15637815461) (lf 8412697182392592056374) (lf 15637815461) (lf 15637815461)) (node (lf 5436448781) (lf 828753600833699860) (lf 5436448781) (lf 5436448781)) (lf 7986798647) (lf 102259682131979)))) (node (node (node (node (lf 1204363) (lf 7516782603) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 9150449853951027707962) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 6493992588950267789338) (lf 16040714439) (lf 16040714439)) (lf 141303956185273)) (node (node (lf 2214731789) (lf 5100863512) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 123152819290184) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410684874907) (lf 8191291228506517274698) (lf 120410684874907) (lf 120410684874907)) (lf 3211543)) (node (node (lf 120409073868947) (lf 864785693971841068) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058221) (lf 1144050653250650224) (lf 12685058221) (lf 12685058221)) (lf 1099005867797004452) (lf 3424585)) (node (node (lf 55528894341157) (lf 1116991671688069172) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 6272586616372495335436) (lf 1613893) (lf 1613893)) (lf 13503521126143398363182) (lf 119852807421963))) (node (node (node (lf 1351813) (lf 1008926169741606919) (lf 1351813) (lf 1351813)) (node (lf 3288719399) (lf 1008908578629353530) (lf 3288719399) (lf 3288719399)) (node (lf 123159329751184) (lf 828753601907441700) (lf 123159329751184) (lf 123159329751184)) (lf 1720444884026638398)) (node (node (lf 1204243) (lf 116555749425176) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 1144030862041055308) (lf 105015777091751) (lf 105015777091751)) (lf 12913288357382577569822) (lf 3162407)) (node (node (lf 1302559) (lf 1116987273641558060) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 1103509462792863776) (lf 105015911309487) (lf 105015911309487)) (lf 131407143526599) (lf 3359067)) (node (node (lf 99517413499013) (lf 7822257256844736544822) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358554259588) (lf 7453232280287582666764) (lf 125358554259588) (lf 125358554259588)) (lf 62129454063665) (lf 981879282806915083))) (node (node (node (lf 614411) (lf 125351842578443) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 954868681635692608) (lf 1450033) (lf 1450033)) (node (lf 186922681647172) (lf 936849888703545382) (lf 186922681647172) (lf 186922681647172)) (lf 17249018081)) (node (node (lf 46732801122323) (lf 7084360466799689891884) (lf 46732801122323) (lf 46732801122323)) (node (lf 136901614297269) (lf 8412697198885266473044) (lf 136901614297269) (lf 136901614297269)) (lf 1843297) (lf 3424565)) (node (node (lf 12819095707) (lf 9150611975841031946284) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 134703329247300) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 62129454243913) (lf 3228009)) (node (node (lf 1035927981531652258) (lf 1144014369366540342) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 7453340366678639755276) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 1116991672963498036))) (node (node (node (lf 253963) (lf 94565516541976) (lf 253963) (lf 253963)) (node (lf 3691421747) (lf 1116998268758130752) (lf 3691421747) (lf 3691421747)) (node (lf 14967005383) (lf 1044942878038360132) (lf 14967005383) (lf 14967005383)) (lf 3383707)) (node (node (lf 10256524826167014998022) (lf 8486322023603420708908) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276715) (lf 9371972930014716657754) (lf 105015911276715) (lf 105015911276715)) (lf 15369789603) (lf 3375425)) (node (node (lf 2617548835) (lf 837768494254080052) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 6272559594774731063308) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15235375275) (lf 3449251)) (node (node (lf 1515697) (lf 8412724203990356328502) (lf 1515697) (lf 1515697)) (node (lf 5436465223) (lf 891813891221798932) (lf 5436465223) (lf 5436465223)) (lf 16712130743) (lf 1026922976333217803))))))
set_option maxRecDepth 524288 in
private def p22615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x138a3b8c23f0ed7028401882270ed51dbe22283a508bd1db6050823f006205fc11381cb0d821a0c03542d78c160b42167c2cf0bb20b5a365c23d0d951dae02c8d3c8ed301646c0476580a21e223b1c09f1a8d082e02e820a8db3100436c426b848209aa07ec14301f9044602d8110839701440e5406f80b201ba106c05d0419044e02d8112878b014c1e2406b80b201aa1f1c05f07c50f0e02983c28793014c1e443c780a60f1a0e7c051039d074e02881d28203013c08040ff809e03fa1f0c05f07c101b602c806c80e30164038475f8efe1dd238fc77f0e3d1bae3bf86ea8cd71ddc33547578eee1d7a35ec7770d791a6e3bb869a8d1b1e1434646678f0a199a391c7850ec91c263c287228e0f1c2438346f98e121be2372c7090dc91aae38486aa8eab1d5c3aa47458eae1d1239dc7570e751d763b7875c8e4f1dbc39347218ede1c822e5c78d0b951bf637e876c8ec31bf43b1474d8dfa1d32398c6fd0e611c4637e87108e971d2c3b547498e961d82386c7690e911ade3b486b68cd31e1c33446bb8f0e1c3233ac7870d75172e3b885ca802b19d400a466f8cde0052335c66b002919a633480148ccf199c00a4ceb80ca33aa674c5e319d10fae03383ea80f3018403c451f8bca147a156c5e90559086e032821a831f01940c745258bca1492290c5e50a41148e2f2852288d7179c23542ab8bd20aaa157c5e9055d0aa62f482a88c4b178c3124cd38bd2334a6cbc0411995365632d86329b2709746aa46cb8d9608326c8c1570d89363e283802a826b055c0834133826a18c40994d8d86e218ca133c241014a0d641334d8b807602ac02a4d89817610fa6c3c4dd1b0b114c253437d817610ea1bac37d0c560dd2363c0590142089c018806a8ce3005433886c681fb030408480fc997b055c04d4693808232f20e6c05103990216349808483a3014415981d09b0702f4208809a9b033514037427184e2026a6bfc5bb086507460e880849afb1c54392c7870e4935ee127809a9a571ca421946978d2e0212197c637065d33162708cc48d1b1a3404247899a5607323b9c7890ee6172a6bcc4ef087d09ae1ac826a8db3138421b41d18db207426bbc6a10d5934d600a80851a6a19a2368c74b0da135d604c843e8e1f1ddc3874d73831208d26a2cd4501091a3e3478084998b021421b8cc50d19082e178820a9ae301741054d6f86520d6a6b6c78f0de71e243794d6b8e621bf43454d698da21d2c3444d678efa1c0a33bc6770e6119c63a586709a4b1114692467b8cf61cea6b2c5ed0c2134163c787418f121d02378cd050de11df63bf877c8d2b1a5404247358f121cd26b1c1090539337e140829c8d971b2c66f82668cff0d6c33f86f09a3b347414d4d6185020a6a6afc15f06a9357637287091ab71e0c6564d598dca1c243c186129aaf0a0c19682f48f171e343c58d209aab105404d4d53884213726a8c7850d951b0e3bb86c29a6f013c0428d370201353e3c686f08dab347430846cd8d9a1b541344d4d807a332a68fcd1f0c211a0e3c386829a5334a41344d4b8f0e1b3236cc6d90d8535260bd837e9a7f014469f4d47828202140368d458d1a1e143404d438142089c1344d41807600f409d4677810a19dc34b46918d22021238bc7770e2d34fe0c181cc9a7b01ac1338d3b8d061b563c386d49a73103c04d46a18eee1a8269bc6a10db31ddc34846738ce61b6234ec7850d3934c60278d308d5f1da435747138f0a1c4a69ac7870d1d34ce359816e9a63031c336c0850d2219b435080fe8d8b032c08346a38d461da43624d2f8d6a1a663c386989a5b19cc3634d2b8d8e021433986948243018c06981209a53021436987850d19349e044808b06a933e60318120996b17b465a434f8f1e18ea1a6c34f012a0d32377c09706a119f633e86ee832733e437841918322064c2f04d2588c21cec309867b8cf61e02691c73b050219ec371829c9a4317b431e4cf399e61bc268fc29d1a3b1dec36ec7890db934662f48d188cf31df433c870306b5346e12f835a9a330a141554d1781ba0a7268ac5c90539344e2f686129a23333c0154d0f82d6139233fc67f0dfd343639b84609a171d5433d870506b934262fa863c9a0f05ac1ae4d058cfe1bfc1ae4d038dfe1b9e3c686e69a03138c67fc7350f121d4267ec16b10f91b7e36f835d0cf21c0a67dc78b19f31e3436d4cf784fe0a723bac7750b951cde3bf873699eb17e4328473f8e8a1d5c37b47338e661e3439f4cf38f1a1de2678c6790dd60ada677c77f0dbd33b618e863299d7095c10d475389c611063be877f0ea510e621c808d088114762f2851c99d319643124ce78bea0cac15a4ce58032009c1dc4ce3866a0c22660c393198133862f482e706320aa235fc2690d7e337e3c286d299bb0c541864cdb8cba336618d863299af181c1e74cd58e3214f63b486a28a6f0f3c29b853d0bc1334e189828705513346049802a999f062c0c685e0999b108404d4ccb81660152664c413087d331e3898cc58f0a1ca2661c2530b613306033841707d532fe1c583ce997b02dc02a4cbb838606c40154cb9864618ca0c7c18f04351d6e3c4875a996f034406d8136996b1844659c63b19631de4657c78d0f1532b62f886129957113c228802a9953184c653c5c305353296141832705e5328e0c7825503bd3286214842d1595) (q (ReplayFast.packedGroup 6 0x1fbe1b6806100ca09cc0d982328fcb06cc15747c58b2621923dec22717891ee63308da08f63019c03184af09491eb62c9885486db3a341b6479980ce01946d847978376147a1b8c4ab10750db63cc87b886cb0bac1b8836506da3a243d882e70f8a12cc3d6879705061ef407087ee8f8b0b9c3d68797050617c43e287bd0f9f03843da47c585ce179c18e8d8d18391e6603380650f311ed66ac829c8f3316446d887c486db0d943da82eb06e21f94749819b06da037415387cf04fe357414f436d86360184032806302660db411a436585d60dc41b287990fc91fce18e806100c6200a3ccc2e70f311fbe6ae829c8f331f3c13f879900c2018c18e8cad0ef61b7414e80dd01c204ec25987fa86cb3a043f782e7063a30741b683651096018403287f3173a07b45d08227172e0acc5dc4ba198220acc6284b9d80c201946358227178d1fce173831d183a0db41b2884b00ca2e740f687f2973b0874033801700ca008474d484b843a019c030801700ca00845ce82f117a23a6c4254b9d843a019c00b806500422e8474d8b9c987b0cb465a4bd18446087c5e84bb78ef61b746b04ba180c2018c111821f1741212e5db8221188d20ee0338063098a1292401c4b102f604e23f9cc4318160acc61e47df888a11823d4c06700c612b474a437190061fcc141831d00c2007c00b806305ce1ea43ef8c1d06e220ec09d80f70bce18ca41dc4b3095e20ec4258e9f888a038474ec4611baf0a7460fc6e50e793076030801f002e018c6eb8132973b01840328063173a30741108c1e9d3736c40e24e99863a3a5e030806504693a5622684a69d270c74748c06100ca08da747c65d0ca514d629a85e09d0f0c7c7434e89863601840328e889d1b019c032858f1b62164c4304e8b80ca01843188e8984e608d2743c1b3046d3a162f88e8499e333c43c84e85856e184c33e87828fdf019c03285930fdd3a0e25b84928fdf36c43f74e81803e023c0834e7f808e01e273ec195032e178273dc7410ea21392333c05102fe199a73cc05f080e1a3273bc5f30c7539d605c8e7382b2026a738c0b91cdf056c04d422b849a08ac736c18904350d9e0ac825106ce0d2a555c5670ac62aaa735c55d0ac21564553478b8f161de2705c4531c1539a62f8860e9ccf0fbc1f68b869ccb37fc6564e63883e193a730c473072e193c29f83ce9cbf11cc2a64d69844235a26b8c04901ed35a60358d691ae139762a481de9cb7197c3194e5980ca095c04d4e5781b233e2336c04f0cd93956026802a9ca70d2c1a6825d0992394632d864e9c9f13241a6420d8a0618242f04181847a060410f820c9c9b102c29483c49c9734ec13443bf882e0efa724c28506420aaa723c15f0606095c1a54e4599de1c0a721c331051a0c1a720c421198538fe65786389c7b059c2724e3b89ca38e63aa87929c6f1cdc3c84e3583660aa2719c453094538c612b83529c5f02c421e43bf87260f3a1dbc3b7003a0efa716c0471c570e341dc4e29896e1392713c28706193896226846a9c470ca417b4e21850e0ab270fc60b0901387630582d29c3709fc19582b69c33176c28f851d009a0e3c1dc4e178dea33bc66f4e15842a3372709c4fb0b0138460bd83789c1f0c941844e0d895e382e08e84a2892b12dc24a4d0d80b6017c6f784451a1a1d0a704c25706a1381e0b584e69c0b13fc27e802a9c07175c2504e018bca18ca6ffcd6706b905d60bc8175013537f607982ac9bf7179465c4869864a0d72415c82b0b1a21a26fcc2150b0537de27d851e9beb08541834df385020be26f8c27306ed0bee141832d05f537be22284969abf095c1818d5e9bdb014438d87171a5a1a4400581cc9bd71a0c38a40fd805e013c04f806b01fa1a743404de98a0216026f3c4b1027937965f6853117c1378e06981349bc3133c22984a09b3702342808d9e9b1f16dc294859e8d9b0574083469b88a612ac26084a08cd7028c01983f500dd0e8e10f81810d99039e34d86bd0cd60e8c0734c9f82b205f2209c4131b3532762848d8e9937327420084091935327664f83ff1939151629f85450bc1377e2598632872b0e5c1ca85e09bbb0c841544ddb807a01521b9c4ef08710dae1b9836b0c65376620883ce9baf03dc2598138892311142484dd58baa18926e9c28505513746200868c9b9f058c04d4dcd8c06196c26486529b97094c13d4dc989f614726e2c35106a60c5c6e24dc78cba19426e2c28d0619370e0b28db28d9f060410686cf0345370605a80549b7f16c46dec5010b0d36ee1c183c29b731bf43644d9382c6364a35ac16f00da1a0c35a4db7839a004c1e24dad884236b2166c2cd059217826dac23f0a5616e42cf4db384ba33326d8c4fb0b0d0e8e1d181a49b5f14042a84dad8c9a367a6d5c28105e536a61fa806c9b4f2f842968bea9b4b0a6c36e870106b519be07f853d0cdd368e1c583b89b43178c31946bf847e14ac2dc86bf039934ce3468d329a571a346954d9f84ba16c26cec0e9035200aa6cdc4e9087d35de07f8d77022536663a585a08f1b1e341a54cbf883e32fa6c0c5e90bc60bb26a3c03f00a934f61a6834b0c061e3612e864e8d9b08f4366820c8f13193412e83528f0f0e2c1de46cb80ba087c0c086ca87230e441c785e08f0b097432383528eff196c30184c90c9d1dde37386da8d9f1af436747758eaa) (ReplayFast.packedGroup 6 0x3e3e146834106113e361468341060d3e2e1148f609ec719647b14f89820e12027c3c28d15553e162ee83069f0713fc0d5851e9f03181c2f04f7f895a1134707c04d009211aa690cd21021e383a7bec5e3051a17fc2f046798cf218426d2c32b1b493dee07084609ef303847574f778752117a7aec1dd1eb93dd60708c469ee7082411b4f718bfa17827b7c5cd0b9e15326ebcdd708c53db63a4871a9ed717fc17182d090d3059c4344d1b864a346a7b4cf6104520d6a7b3c60905a92ebe5d78cac9ecb0b943124f638bf2193a7b0c27f05353c2e25783171e153d7e188828d06620c227aec6091e01345612f8230988f311c68a4f5b868218143294f318c0e153278bc1b7046134761c68f16975f09fc68e4ba980b2016c5d88ba91e6220ac2948575175d3d6630185e09d5f3abc3094f578b6a0d6a7aac09706a53c4632c8f109ccb0cac7324f53812e041a7a8c2571e9f057c1a84f4d804e007407b4f4b804a33e27a4c0e1053f09fc14f4f4783ba0b4272dc5e31cb53d1622a802a9e8703846924f418bea0cac31d4f3f8cba193a0c9c1931b553cf61948d6519e636aa79dc73f1bdd3ce6300855287370e6c1c6851c832f065c0c4851e9abb15746ae4d158c261dec36e87351a293cde0cd839f0a453cd60cd8d1d0c293cce2b8851c9e6315bc27c8f2e8d4f15bc35346398be6166431c4f2f8bf61532796c1ff04713abe757877a9e5700ac14a8f2988ae1782399c4451bde1ccc22f4f2799de1d0a792c27704713c8e04a817c8883139c22086149e4337cc0c98d609e3f15c428f4f1d8e7a1b9467b4f1b8382148a73bc5991ced3c660aa809a9e2f06dc2914f15836e147a789c27306e93b1676284629e2317e43294ed39ada18ea68acd1508c1390e2588e42800709040014e6188f239826cec1b91b3936ce0528ed28d6b027c35a4d8f8816363a66cc0611b6501be018806e9557179c66c45598ab22aaa6d4c0a31b5139d61288e748db3029c36c426b814a09aa786c4af1e193bae0b08eea9d9f00bc7674e5d84b63972705c32b1a111e260b287888d9b12bc70540d381a61b32671c31119c53bee32e8efa800b05840024cf58cb233d20c7c255031d3c3e78387fe9e1b04742524f0b823a3c2625185df06193c1e02d805d1be53c162108f0384b2026a72fc56f1cbd3bfe2ba8efe9e030a341684eff85d633a277ec3350ca13bee19c81109b8f180c6e34ef98bba1542133c21f04cd3bde21081650c9a137277ac4d11c6539ae32d8652962b15942af856916292ab630484f90a992aa62ab85650ac62ab2552caa91cd62a92002c0db000936ce0558db29de705fc12381ca9de311342514eef8a0a00aa776c53b0b11127e06d849f19f100e601c83d70a220eb2775c419093a1372073c215046100de01b80e69dd3010402a45d18ba217342404ee7896611aa772c44508bd1ad601786b49dc71b040e541f3840207ca770c143014a19b276fc2430d193b0630a84451d813b763aa87049db70e241f14ed9828603fe06080fe9daf054407f4ed58452068a769c22700d5388618b8e208e9b12cc3a64ed184ca0d820f9c1f30a3d3b3e04f806c9d9b176c235474d889611aa037c22700dd1a9e27c851c897b12f43a686a68e4b1c941f146778cee10d234bc6970e9a12f2765c17f039519ee33d86149d9317542404ec78b320cac73b4ec58e7a1b941504ec38bbe17642404ec18cf6117a75fc1830ec934fe1228d3e9d7b0824652478b8f16359275dc5f10daa33da75cc11d051a0c226accd5919bd3ade27d85229d6b1dec36e8cf69d671c6438b853d0d22002407f4eb189f2147a3b1c05b0ec53abe36e82a09d5b11742454eab8bda18e26b4c17f1ad13aa618b835087c30e241f04d31829234c2674c5f919d13a4e18b8e929a6b19842f1831d1bbd03e607d80f91a691fee2ff82e30ff53a9e2fe86249d4b03842314da584fe3692751c1d30d471a8c0804e3f863a05f23a7ce3f0e9d1dd63ba863c9d4317f43fd47758eea1e4a74ec32b1a123a6e1ad8e958e0e1e52749c4af023a04da746c4af0c65394e27c85509ad308fc3b246d1851a0c5418446b1895e04f2343c17f049207322c4c41f079d126e2808588865f025c046817c85e31694280854c84170e341f541118c0a1942002c49b19f1000e1788221000a0444001800f1ad1001635886af0da21a1c105800500d5054e0a9824b065d35a611e8d689aef0524063810095ab013c0a88694948b11541cd85e092c7052406381091aed0b262f7877f0592258c2f885ef1b9a0d04729877e92c7168c52242c985de37343bf825d0992196c2f785f10592394c1a48e8f10d616a4258817509e63a3456a859512c53a3e2d1877e9d1b026c0ba80b11c870c8c09c8de7019a33e2164c2ef09921dfc2f785f10592390c5e88e538b46282a721c5a314f90b266e684ab099238cc0af85eb06ae394c2f5845309921dfc34d82c90b462f1a164c77f1b9a17bc2f582c90af217842f285a315aa16445894e2b82ea310a6dec3111c85368618886329b1b18043274d5d8bde183a66cc44b18d7182c2f04c518cc63362623c5c10b863a72621c4b109e52f4630283391d1d2f1e22984a1077e12025e2c1591cb12e8617587fa973b147c28e804d1c55215614580ed0559212e195835c9077019c0328dbc900717ec3fdc6610c49))) (q (ReplayFast.packedGroup 6 0x42fe18e90bd8bce377a3dcc31d0f713f561928fd4a17714046fc436181520d8285cc11d216f0c5c18450b58de642ba859c4af19d9118606480c108c142c62e68e8ca15f0a0417a47b9895e1ee2856c45309a21202855c10906b942a62ee85d505a9429e1418327056937d618a8df49d9b3b3429150a59bf208547c2467182fe19c47794db3805e36ca76cc1091db13e9e32e8fa6880f12d42034cd982ca3362073c31501cd01be050806ea0d712ac835502b895e40aa64dc313193503e602780f89d67013c7594e5f8bf6397a698c05b1a6109de13b826f0135426632d84ab2131428e1918e5a9c6b0c7c71a45af8c0216bc32850a180960ee284fc28b0555427605d8d549bff37fc3084e7184a639c284dc33d0676026a84cc4c509e53e9e1888fa69c8b391482d479789f21e5a84bc4b71a113c9603a8f24a12b011c0258132a127160c0c785529f53018c0308fa8a123018c03384a6a11f040c16a508da08e41427e0c31700c6019404780911b8a3f02845c0ab00f1422627e83b30a39421e665813c80070284001507b895e41ea842c5250a3e13f41dc508389fe06ac0eb828f033142062a385e0a0ff0c740bd8de6a0fb05941a8507ba06e129c6f08161013541567d79054a0870ed482150799c1205640af8138a0ab12cc82a802aa0ef022c791507582aa33e2839c04b01ed2a0e1488cf89427284c5415071805604647da506f88aa0e727f2c60b1fc9348625b8d209977070c65d506d864204f409c80e920c90836142820ca0d713047195069843e0d6a833c3b3089e11aa794c6071e514196031802a98d3018c032830c988318ac09e47bd98d21ef46204f4b9e96086a7d4c087011e3ea237dc0670df523c6195832911e1418e19482f4a0c3411c635505f864e25e2815c11b205531ae2298c6a9b0f361c252424d849a094c2c1443d811210f282ec04d0a3936a60198da899370a1c15546fd82be33e237dc38d005516862d086fd0df5101e2038c9a9e130e641f54e1b89f63c2236fc6df053532ee1908cba949717d470d4a1394960c9c509505b86520d7282cc28518d51dde7b087771c35415e08b84a2a0ab03ac08c8fb8997732ec826905493ab182482385e0938f271c4ea505581d20aaa4ddc3291375035e16a80d70bc1414e045808906a141463058f28a09f03a4015504d85120a2c015504386420ecc8215047851e411a825d03719f111f623e84710bc1412622990369e133c242c15047852200aa659c5ed1965410e0799042a07305ac8224a1fa0723e924eaca1f065a2752822c42709cd410e42a82ad051200aa820c0f3055d3e5e305845705221782769c6dd1f2d0bde1948ed305ed286619482f2939f286419689ce938f0cac19489c69adb041470f463f86520bcc6b6863ea07f2acc2138adaa07b1bac3c8503b819e03442f0503982b604da81bc4af094140d6195896ea0672edc6b25031819a04e2784c4fb0b0e106c0db8f089e4f3c9c6b0502f8c4631f273bc3291ced390e0ba809b00ea390a815c45b09453c26191851f046215c4661496d92da0cb44bd4d1d864613ec10a85832056347408e84af1e120c2c12e864d02ca3712816c99d084e264a682c32b1a0940ae27d82150b06161c03383232056347408e84af1e12370c1854d1d842a13ec2c38583083634741f54c5189623142815c32300ea09dc11a50198402154200fc01f203140a6303854ea04f17b42f88a10a04b022c0448352a04712c418b8d94a043351c103501f8ab62c6a80ed00d0551406e195835aa033005c07b8fac8d9b130436644359ad610d2800c55b2001405e74a863aa02b0c5c72dc4b11cb5404e2c889409ddf181c2f085031ddd404608e83089a431dec3bc8741195e3484249500f8b162b82806c1a9037200aa805c27f0bea1d7a804c4550419341625b8e831a0a3422803c4d90c9d40161d583a91515400e13f80e1053940067c98b009fff043c09b4e3b9c7618f27c9c2eb1f253ff613287388e9f1d3c2724ffb9c1633ec7b04ff987523b927fbcd071c8b391414e4ff58036009407b4ff3826e04e402180f69fe303847624fef84fe3a7a7f6c0e11bad32ce65986129cbf13e472f4feb84b2371a7f4c6010ca110f604b843c9fcf11547ac4fe588aa17827cdc42b1f353f8e6808ee4950b2aec2168a849fc310ac2138a929fbf3f3c7eec04702753f6e1cf8ee49c630c3471883089fb315d45d04fd781c21f7a7eac4b50ca53f4e13f82b69fa31764328473982d60d82393c7270e711d4e3a986129f9f04dc09d80ad00f13f3600d802907713a0e2228e829f972b341d28aa29f9313443664fc78be217bc4f74fc58bea18ea7e1c27f0be20ad27e0c0631f693efe7d78306941b17b42f885ef1419263e215842d131d3ef620c841b1ec53eee0b3813c9f730c5c7d283091f6f056409b4fb586120c2c0328fae9f67018c032830a9f63112c7ac4c1d810e023c0be8c1c9f5f0a4c14a802a9f5b018c030813a9f5713fc0cc4fa982fa04e27a9cf5309013e9e19a83789f4b04dc09d80ad02f93e8e1ce802a9f4315ec2f04d2f81ca34bc0b74f9f8cba0cd432947b58bda1ed27cec5e5052613fc2f04f9b884e24b27ccc60903ba13e42b8854e9a2f110c2e48d169f2f09f414d4e9b9d3618ea799c4f91e65345e68b846a9f2b15cc3124f938ae6200a7c8c167026d) (q (ReplayFast.packedGroup 6 0x16e46c746c996f637c43644bc5883e02cc0328bc504b22e1404d8cbd048e05545ba8b77056635dc3528d2d1d9633220a6c25900ca02cc8828b8d029a026a0e9c473171d053e0a7804f0566378c3488d370d86003c0e94de38012002c7514cc5880233126dcc5bb04d133263b38b7a94f702d404d4757828a0904346456b87223952276cd97170e13b42398b89016633245c68d4716f615ac343ca1b172105360bf823f07fe014c054808d0842106c5c78b8b00be05345bc814709c21a34394868707a23ba45c3468787fe10c47748e66829b017c1ff805314f60e2438d87171a5a1a440e58151029a0ac45ba8de316ed0f261e485310e3634b434346d384062e0235dc4b31c4915ae1c18a7b07fe0f0c28883830e2a1aec8648b8b0e361d2453d86d319ba106c5c085bf0ad614a45c9852d16fa096c38b855707fe014c05487570166026c09f81590d2209045c246d39b2e2e1c1c18b930da616dc5c081f50e95363e5c08cdd83fe2e0a21bc0a90b7e10da53dc3d11b2e2e1a3abc05f171601745bf86d30afa2e4a3a5c529170e37c41e98e4d1eda15aa34ac05d1d7d167e2dc852b047e167c00587568b3f08fc02886950e96167a3b3c1f917051d5e2cf87239b720732369c5bb048602a436982690a520ffc391876721c91c8e2dd824301521b4c134852907aa1d5c2c9856a8da7090c36987231b1d290e23b8b8e943708145c143c98a620e0c20583c89427385c857453989da120229ac5390a69270e19180750279244e489887d0b2a22c2491c5932025244e2c9859110ed240e225911691e323c44818593120b282453d83271485240e2c988f391e627441968a1a91e70cac19489c288f311e423785e091e323c44798905065a248a478c8f112060c9c48949c7938e284a606ccad14112e6618a8cdc972b2e54111821f17312e565ca82211819415e2c8893e980f12bc82b43f3a27e301c1f98b8ca27f0fd41f68b8a874702941d150dd87da43726b5cd6b086513be277848a802319b475980110785337666e815f060d44f626e8d87013544ee05b8dda93770cac4dd4a6393e628ec1938a6285fb0bf48294e379c6e3b9289cc44b1f013eb6079832109663eb289bc1bb1e3d44d621584e6861f019c032806306160c3c31885df094d33ce6568cf319493a1e03080651d0d44ce2588d949d2b3a547054d878126023c03380631b0d44c6314862b1f512fce03080650c5608da437c22304422fca3e4c31118d1126e033806509351f163e287c890cb21bc2c5879910c939161408e44a25f0244043827a8aaf1e642ab4ef98bb23be2888c087002e0152713c21f170137c65bd8511170d21ae03380650b0d218603280631035217618d8df090370c44185481980ca018c1898e268ab7180428091108aaf20ec40d855b1032155c410455b8ab6157c430481b90ba206c2b2886aa25b00a40138296823f13ec0138215052a37e46d88cdd0836047c1f54f1b876a3c6a80bc329202e416a6cfc41b1b3d44ae0598d46a253154c2bb4ed781823b5a6bdcd7b0a9d06160bf818505351b562f886d51ec1449e08e8f5ea24b2d6c5a58b2b0eda2d4a891c2151b79448611f81cca23f447c563858d1615447e2c8858b1591447605c8238a237174c317809118d20d2a3c3c0410f0d44662b3856915d10b6630482d8a22f162424051158a02160a889c5010b46160a68ac327194a0d6c1048d149bbf179c1918ddea05f197418d83391be132668178c98a223168c2a64efb8b463bea72fce5f1ec54236846802a9ce310847384f658bfe3d92887c60309b6194a886c2ed040d442e30085a30a9d44262298f0882e313840b8508b862e0c34151829501ed1dae1ac82410ed53aae25b8eaa9a5f03040a18d2e807700ec84542f3865a0a0c179510785ba374a882c06504b242726f6c52d1bd919fe65283270cfd440e32e909b0ca53a5674a884a9b5f36bc2d842c383d20b0a880c31d1cb543fe0638112a1fb0c7409c50fb9cfa086a87cc419041543de207843a9253163c2c5892885eb022404b843a85970a0c17a41c5809a00ac1d981c485870b2c1618374a1eb017402d8b9ea1e714640e246cb97022dec3658b7ea1e300a40138297072143be0848b82a1db02cc0ab817ca1d713e42b7851ea1d33e940ab8136a1cf00f407b4761816605f2364c52b0d0e1b243b0856a9bdb37b41e2800d00261d92872c58f0b3d438e206840309c50ae602780510571438625584c509453bd62568ef48f2f1e5c49f893d0ad2249286fc19b175d43761fe8432838b01340e247978aaa1e5c471893d124a15942af8939127613e4353851f073e066c24289331fe221da3cbc5550f2e24fc6ea893921ba24f26eac2e90376437c154862b1baa147a86fc5dd0a3d43762b289248f2f1e5c49d855d12791e5e2aa87971272158c49e50db8a060f2c2a850d98c06193c26890d788320faa106c5e9041943562cc855d1879432e18c90caa1a709cc0734f1f89f63c7a868c3e90941433e12b8354a19b3e4c17585750ff63466651820685b70b6c68c50cb85b6374a69cc04d0df51dde2fa877699e317d46788d088177055403180bb1a7135fe0548d7ea1930fb401c425580ca095404d4389880a0e241e1436981860504089436386d20d8c31950c782a20402862c4fb1e29430e27d85829de312b477850c18cba) (ReplayFast.packedGroup 6 0x33419886fd093a001458a80631b5a366c29d853520b20a3c87380f108d23e8a106cdad04ba05943268b7516ee0d4408e878908420c5c09e8303051a140455585871e120fac1068f4c96ef04e487e8ea896eb12bc2588ef6962b19340b2825d0842370c72c80631b8a43f43f984af1aa516b62d6864e962719741bc83771ce21942581c04b1e9a0ef2034c069172a302c1138c1095ab01a411087bc955315cc7b24aa58cc63682541c6010ca51e363c6865294a70c9c1968a5294f704e4021813694870124022813a943703447a2474f896e1d3a249c4b71cf6124a4fec5870836082a0e8c1d1162a27f42b38561162527f658a89fd162d131e2638c0693fb142c58a901e8a43381429049f9842a0c5411b49519ec233ec7a048b7863e413415642db8632432c02482da8bd70c8c09b44c98bd613243bf45eb899217b42f5885195fe21162c58b068a9b140c1e5854c8bd717b42f889fd0bde3e6458144c98bda132457d85ed160e17ac4d585c3108a232430a877b0dba0a74070848315c521162f68569153117ae2f885ed13fa0a142f488510bde2c0c2f585a70b4a14047f29051108a077480682d105aa432c66990531b9d21162f885ed05ba27f23b3c31f0366441a264c5ef0be2168c2d585a9160227e457b84c90cb637347ad8349108a163c72189508e1b019c20c8e6e8d972b0c2c88afc85af16342c58ac085a70b4c70e870d0d950b4e16b87fb00ce0b4c16780cd063a1afc09183790c4e1974775860b1c3e06441c9802b01e2122a3a5c31106f11c9646c858d116d1c3635f82d70ff6025c0aa831d06f218a4169820b08d6122a385c16119f11b2e1468a8285af0b3c16b828d05221b2c67c42d38bae177c16946cb82aa07ac1ba46bf8cc60c7470842d78d960c7435f869505ae07ac1bb866309f61b4e555848a8d9718247a346bf8aee1a5633087fb1ed607ac1bb46718b2e430a325c3211bf9167e1f485808ab3029469445438b1627fa276c2150b0d104618b90bc878b17742ea82d0870306dc78f435984ba39ca135c0c1056619c2133c31d06f508ee3148c4083a7029c6e841d1954a15645548ab0839b011c37d41838b62106c2c3414d9aa20602007cd8f0ece286c5c882671726155c0e98b8d016e07440c1841101362dec0a68a1b172216e411d84ed001e2de4295817f039a1afc361821f0dae2dfc13582571709099e50d8b910aae074c5c680b703a2060c208809b09da097c0078b7904b209745c283590ece1b2a0c1c1d3171a02dc50d8b910aae003c5bc81d117120e040c18b93082a026c12d825904ba2df45bf8b851a7e1b0c36b82671991060e5c481d3171a286c5c885b90ece1a4c0c14381816e286c5c8855703a214b42948b7d1726096c6aa41d3829a286c5c881d316ea150c1e2823f07fe0f5429684370e5a1c5c3618db683a708fc2768a1b1722003c5bc814303a62e241ff83d51bd9074e0078b790286286c5c884ed03a62e0c2cf81f917260e045bd41d38802074a2a5c41b04a629ea2a1c00f16f21384521454187163bb21e1c0bd078514f67238d5f0cba36320a6c14d16f9072e15981ca897f021438684be87fb150c2a585e087e7150484043e38c963e821e3c14719890e0611f800f16f2029420f814300a20f1c29383cf077e11cc1c0838b17162e3c5c38e791cce0814385803917210f1e11f80a5028605fc0e68d2d08e62e3c2008ad50d2a14f21e1c2531aa90e1675983c283a30e140e882f5171a0ff41e38b89029a2df409f8097011210046a3805516f6007402083cf170e149c1eb874b1ad20f8a0e8c2f5171a07442008385971e0f1c2398b8883a30bd45c6800f16f207445c28165171e13841fe87250e9605345be813f0112351c02a8b7b008205fc5c3876504922e4c1f9838483a31c941e38b890da605345be82f5171a0ff43a5813f048e07423a5c2f5171a0ff40a68b7d00b602045bb815d02be2dd40a78b8487fb029c1fe47258a4e1d2a1f9c14d16fa09142be8b7e870b0bd45c68b8b07e60e1421887250e551d2e1e38b89012e02241e78691803a015229ec05f0a7a2dfa1e3c14d16fa014417a8b8d078e2dd40ab8b79014e0ffc0ae8b7700b604fc0b18b85048e1a4438b808900aa01045c3868787a236ea1e3c2f5171a003c5bc80a707fe05345be8051027e1d2c5c2815f16ee016c3438bc51a621a4438b83c707aa2e045c84bc5829a2df411f8d8e8d0f05343438b7c97030814877474b85ea2e340078b7907fe029c0a68b7d048e053c343c52d0d0d1c661598ef28da711ec5ba46c98a0215f42a7453d8afa2e2a276c0a507fb003c5bc43e38da62e421e2c47b1711073e1fe838507c5060e5c383830e95003e007814d83da2e0a007ca1b172202cc5be86c91b2e003c5c48bc51996351c5bf801d005a2dec6f881831a6d003e2768b8f1b2e2e1c3648b7d14362e442ab80b30a5a0f4c1c18409078a1c6c38b8d2d0e5a34fc5bf8259001e2dd40ab8cbd213a106c5c68b8b19ba2e0405485bf21b9003e5be8a1b172214b46cb8b8707a60e0c2768b8f08120f1438d8d2d1a7e2dfc38c853d0d92003c1598b83170a07e40ff815916f605345c0400f839e003c8634d378b12149c69f86c10cea2e0c0d181ff1c4d1b266cb8b931a6e2e1c50d8b9116fa02cc89586c907a60f5c5c48b8d082235e269bca1b1722)))) (q (q (ReplayFast.packedGroup 6 0x2c2a4a2c58f12893bc62c788e89ddf2c2c2c789569c4f34b40c7911299c30c548524a1b85ce326c1438ce1035206e42f4850114363e02697c4551ddd294e03b83ba944b03747734a158336434a4efca7b1de5272e0848d2e93773eb471342cb865a32bc6a78d09096a0b2c0878ef08b4b16942d3809a882f26ec4e589bb14a62852178c5a505e2105c6f449bb944a0c9c4dd89dea12709b413a809aa11b18042d18656a103320c5ed8c890cd631fa83dc11504ed41c626c809a98f731ec1f783ed17a531ee63d83f517ad16b630184d90b593dde7bb813aa0d30c744b1506399f243f2830d0f10775417e0b18480840f37041035059a25a413a82bc20700823702715c0d321d102c67158175013602c46f34fb782be3eda138c27904e141461a08dcca09f141c7f343ab8756227a817c58d1519407e64e8df88c8f191c6fc4fff8b223ffa497c58f125d380e7018e5092c718144b14fe99fd22a2a553c501212524a6494858b0b2624b2494c929154d258e19c8962a02707746965005a1ae1602800c55b19822e027ffc58b15153fae2d48f6295133fa4545858b15113fa62c68591154d1e1618a87849f0b08547c284ec9fbb0c5c7464fdb88b643440154fd5895613142ed85d5094215e47284fc1993a17827d1c1bb1bed3e862d190ba9ca313147284343868616ac3284f9d80ea37aa338c2090ce138ce3018e3301a62f1a7ccc5a31b19342e68584e684233c2c706821108b53dde83a813c9edb03bc8274f6b81e6326a6a4c663063a35227b2c0e11ab1192e079864b0bbe3b9a7adc5f5065a38ea7a3c0f31dcd3ae618b8eb89e8b12341f54f25a266122a78cc4c1178d3c160d9864a9dbb0c9c8348ca486bf3b741af4f038cb63fa21d6c58b07593bce2ef845b1d7f0864186404b80963f723c2c2151c2a0c2c2e985dd051a059431987851bf10c162f0830521f53ace4ae8595159d07960f29128945b16042c3825921f5243e5168595121d397e2d18e5e9d5717947ce8f2a830f13fc0c3851e9d53018c78c40a181422f640548bce814302840518c72976b105c88446c581121b121c2c21f176900461918238801b004400683849757016402f8baa9d4732ac2354e7b9fca423273cc5991d5539ce2f0845b88b611640154e71941e29fc1938a469cdf13ec733cdc516f5398e2ba8f649cb313b420d8df89cab025c1f54e4f94a22ac455989931e7a288a726c5090426160a725c4e9087137ae18a821504691f9618f87e48cd71a1c6f5866a9c9301947824bb7976e183a658ccad19623d02437c86f001d35f61a68faf1c611ac609986b102412f2602e805917910f861f08d7d0711391e10a90c29c5f0b747244e278bbe113c228900d0c9538967128ad10b2a257a712c59320ad387e30284c51cd5385e0db8eb6833314240cc45478a8e0d7260fcc1f0fbd1cfe39f84949b9f162c52e45438a862802378c3270de2366a6a1c58b1b9d34ee0378d3b1a8528964dd8a249c23162c52f4dfd8b1627c26f8c7510e0205ac6f88d068cf7159c33d8f769be33f542724ded9fb63ada220c42d0ad211026f1c41b07d5375612e83509acf0d746b38d649ba716d46b74dd1946216445204dcf8b22295a6e2c5a71bd134f67278d3c9b6f069c0da802a9a47348c3ef496b86560ca44b54dada0be26026cdc3270595363e2c5899c9aff18342454d7989f615d478a4535864e0a0c29a8e0a9aef22c42c588b49aab15fc2f041cb847e05fc36181ca920b328c0ef825b218523ce47989049aa713647314b9382d62e4a0e5c247039534fe2f39138880b100c6bf414b863a3c92001c14b00050f8620283e0839f0fb40e7468787fe1a1a264c4df09911536303854c8a97019c2a54d37811e446a698c2e1205d34b6280910a831b06348794d118c0e436a681c40f1c5d31ae0118c6a99f7016487a412182ba0482678c5751ba9337618b90709993114c83d40d78522035a662c565200132f619d8fea98d7005c7e04c418bd2416225ec4bd01fd30462c08587083e3c0a1fec417077e11bc1fe85372051302e0248d10978b011c1c683ba972f0c0c044808b0dfa3d2c06689c2972b057c72c406b8142392c0354b93a0b6359c689496385c2258a5c8c31d04f205dc1bf49638cba258a5c7c4b70ee92e362fd8eb103c2394a5c5c0dd1ffd14860d5852097130c6c1398f16887f105421f46c38d821b0c34186d700de16346a14b8789aa026c26b910289ab13542d48f3e970b41ec1f3809b1707134c6034b818b4637a25bfc317095e04747e74b7d81aa0a5a5bdc5870b022de612c85b096ef11a4581406980d22e545cb4b7589f23e020bec0b902f90e568968394962b071c12f8206962708640cc40f7809611a467280f68ff715d43fd4aa585be374a4b1cb130ca5151e68182b48a6b33c43c787950dba1bcc3838cdf20b6258c83142c7976e344a0c8c1dd0a8e0fcc0c88296841b0b1c3138b1516ea083418e813d04ba05943268b7708422a947758dbf1abe0b8429a4aa58bce17a4066864d02ca097421084c119f20c0c6df8f4d07d50b1e12e81650c9a2dd45bb820d058e0d5408e8aa51ded1e268028a93074e2aea29ac27906fd0b1e12e81650c9a2dd45bb820d063a04f406683310dfa2c54031860b0a6a36b46cd8c6b058e436c01e90608a6b09740b2864d16ea2ddc106831d027a) (q (ReplayFast.packedGroup 6 0x4e2678c11d095e11641f484a699431e2486d4b1982b21d821b6c0991ea9096e12d8cd303760a1c71a82ae84b7096c1b645038076421a20fc5df0a05096e12d85070b020e34568841e95d715cc797441f873a0aba12dc25b06db4394743836c84b7096c1cb82e7083e0f2c5bd439d83763ada173c0670726439212dc25b19e20b9c5758e3503660e7482083b695d7432c12d49bb811602342d8439d8bbe17741ce886b21c9096e12d81b32082122a12dcaeb0206122c0d880f3096626ec2bb82ab1c56176424084211c8216c4045825a95d744dc15742e785ce2b460d98f6c85cf2b441738ddc95a32b4403390e507d22c640d64ad18bb2019c872838d0732007401385790902427c083808900f21ac41528523055d298e7a38af2939f32845688aea937f298c4e78329065626fa3f7c06501221fba568c3a507522b42650c3a707522af2546cca115193be60f18ef886330c642c6858b15a1234e82f88d29aef35dc2c6859111a1427e0ab909ea19733c4157505f8ad2159c4684c798b22162c4f4454d98f207c42a650078116077a7b6c1ad1b163ace05a82389bc30254044827a9b8b16a432a4b178b5244e250dc6030b52401a49cc5d90bbe059482f47ef8a0e445c66885b08d8714046e2914486ab0f9c6f0431995b2164458b42e783760abe15782db8b1e16342c58938855f3acc2c88593127906fe10d913e835b351c02a803d055d040e17383190bd206b486582db050a182c0f182d500aa040c0d480871eca40720d6c7ef21ca007401383191b161b0c02a808b011209e41bf83750c5219741aa8139143604745cb8c9d227d03be07781ad037e3db2697c5e90aee34bc87250dba1b62ba26c8cd910a7103b61e580ec9a7f305463b82b318bd03b60768d3f05160a2487a509f9b22427c08351498a023ca28a3c4790aa13ca67948d2f00552a861058b7a877b009c1de46c3a2561b0a546cab1151a10ac55048a989660eda451c8a9113e10ac45151459cda161a8a1c5d9145923668a188cd085222ba469c8d90aca234a8a1c427085a22d2642d1430a5614b4642514398b614a463251419d6e1bec6d8513f8306160a89cc3e50b01446e88b8cc30306141c66851178b0616140338c9c8d873534157450582fe1b0c89045038bba0e72076c5dd0a06141407682aa900715bc401510b884e2b627cac5fb05d23e52700c4af1c0138167028b1da08e2aaa4b2cb1d0b1e2592884c6051ca13b368848ecc9b2b12ac6ca510983823a8a808ccdd202200aa882c58f11c941c60d78522a0870ecc826501182323edc6be500d836e354a7dfc97711223dd44f84fad885a24da7c2ce651ac6292a7a3c58f1295136e26d90709cc326ec7a341b1837606c26a9cd8b04712e365c68e60861f0c3c8084a1b9032286a108c7b1042105c60538170836340347d681b097570c547c24b8d8c06354a1a4c65b069127f602d8baa87fb0e4c1fe46c3847e1b0a34ac9fd0b050b8e171869484d701441354b858ade2e3256ac45317091d5e12f8ad4848f02943ab41d3828e074a0a7c247029d05c60a3817099773ecc7df4c83997603ba63fcc7f19060f44644500d9f5a410a63cc6070bba403482648ab87520e9c45548f191e231e2820c32120813f9e2818fe6a01b0f2c2a94609850a182416e81dd05aa17a40819009201943d6076900d055d43ce26d8cf889b3371c26c909aa1e305ec258907f019a43f2325c3170279070e3158230836303cc3258ee7038606c2877c27f138943a646a888f0656226a872c0ef037206a47b64f899706114c8158f88a0230c5c7d7901081df0c846ee82af01de41327b6c3211eda413415549db8f6a276c2ae89dc95272a442ae8a92836306c465550dd8b2a21fa31dc5ed0c7532c636d86e719cd156665687830e0e32c42068e652036051c2ac47cf8be21f3a86dc3a5159d434667b8a4b02123992742c1091d091f3e13f87ce978f179428c8dd48093430c6d885a907d501160228049027912b60158e051fc9114626884ad178d113e2278451218d43262c788ee933b16544ce493b8b1e163449d4f158b1e220a676c4b10cc633b23dac7b50c1617942ab855509f637dc6e490a51e2a3e0c8638d390ad60e3c1468a2ca18f06f40d5802a9aeb022c6ba50bd884e1b5a852c5e509f63e5a6eac4650bc12b4e0af8dd4869318141a484cd0ca525864b0859515a5404e48e859514a93e0606e88689d731654563486990d23ae27b2c5071cf538be25586329b3b006403c425b84b640826acc44b0901349653d807921f92e0e2298b829a2305cc1bc4b198112023426e47538bce11342f04347868e026a07ac323046d03b607a80ec8daf17b425b875284d31b5c1344a9b89062a4a3dac7b50ace2a22434c8691d251ed630681d11f021ed4688848313622ba446880e115362c642f68d251eca2bf43668a409537373416483411ab22902076c0ed00551d2e198874a8987130c1f384a08f6b2a6c7c087b50ece3aca688c3210aae1554717910703ba34446ce47b58f6a2e4e30681d08f6b07747c089b10aae15545c9831d05c2258c7ae8b19148217b414088d11eca1ed41638ae901ba066c22590571dcd2e4e7c0855514f223445c9901316312e4e0b58b931a2629043c087830eaa1c1c7148d0715fa0c9475c4f818ad22a227aec33105c23d7254dca9b0ad2) (ReplayFast.packedGroup 6 0xdee22584fb0f3217943018fb11d561532079c60f0ef61cd414480f30b0907ce19a83110cba13ec7d381f306f5119627984650c9243ea304c2150d29091612286ce8bb7181c79545af85121616772853c81e70a242c78ee501e5156e14381e105962b6c2ca8968832b2a841738099032a44fa2a6c5e50bbe176427d8a2d00920fac04c90fa8a7b2b0c2ca895287e71784221845f0511095675b84fb1f9a33941f985ab04aa086c8a045398b1a24ec2c78941122e3b1c47b44d78cc638ba266cd990d4912f62aa8df6883f054425e43f3a186384c10d809904150a1e14389090b1a24421d5c2130d290e76328865308da0fca19dc5a321850c863cc82e8863f0efc2c485848627290c7e742e98b5616a404d42dd8c8a167a144c289157616544a342898b1e163449942878b2a163c51842858cba0cec2d741e78b1a162c52a41e1920216544f441b995ca163455a41b383ce248a076c0ed127e16344b341a98b2a163c45a40f392a601ce2c68934808732f473640238046010c40c831300e6182488340738a7201cc0218287062617a40118fe70c02206428085a32076407423c8f3903de3cc2039c0431c4214e464d81e10045010e011810300863e5420f862b0cb214e455291310c11010e0118073050a17a416e9009226e1d9c02187c521c901ce14480730916040c01181bb0a7101ce079807303721f940d4407385d206cc03942f19b9a196c835815f1a790ba629c80231c4e2ed48894289808606e471241bb8cb6168c88a8f991e06083c14441b9a26e008a039c02305ba14e430085a3107644540dc8de9176a1b241f383e900e506e62d19001176a44520d8c4531eb106a60218e24804717a40d881bb10320a1c66990e5035206e41748f6500450ba60d881bb050e206487285e9209d06ee19081b115a206c415781bb12c20e72173c1bf01322a820ecc1d703b206fa156c5db0a0e0eec23542a98b0e16042d58e6c854701241c68db083630a8c0d981b105d2010c6fb831885470ba40218e2503623e8a144c4cd069506c6174832103620b7429c82e911b106c60d8857684ab007400d85ab0b52086c2a641e799d6095c1a580291ca903b62ca858f15b1010e14481e70ece14e442a8b8100860b9c2ad40438512079c18f87670a72215428085a31d0e183402181eb1e7203b43bf4043851206cc3b388551d0e14e418f81e705521f942d18b810a02180411c8043209a0e4c0f8855283cf0a243b3853910aa2e042d191150c023a1c0d98bb51a5a156c1789001072601ce03981e7075501ce2d18e4d0a0218042f480730546010c73940738b46445418f82ad116e177c039825509ae42346c6853d0c52128a5dacb810a02168c0f78f39079633045da90d909a218a4846853d0945215614481b310aa0a1c7108e15025627e242ac85505121d9c29c85e9063e44cc6bf4c0789ae301a42ac2890ece14e42f48103063e44cc0d98f0501e6398442a84b30bb2177424d8e2b1ab211448798a1e99073b9455d48d98bd23c92451c8d911450a2615781bb05120b741428ddc85130abc27d839d0f3214e430685e905120c84792477f8efe122a144c5e905123ec25f8c86f17e131fe63f858d21b931fe45a858f10ed258627d87990bd2320c6ee838d071e450a324c6492009248e1f590f91b891ea649189608b3f445c0328c9d0b3e00aa3a9c7a90ea507ee2108b7a83c307ec0f08d2c8fdf31fc2c787ee98ff247c2c5891c8d6b0fc435a4753993a1d4a53bc16b1a15285e82d90170e02165c3798ebd218514e60118539037608146fb48f18ce232d2450c58f0b1a2502435c58d11ed1fbe2c98a788d8b162c53b430981a638c40b183088a9b0fac2c3430d860e0d4c183815f061914e601181ff03f2362c1d582ae89370efc65f858087570c7c11c42ab91420eac45242a59dde164c2c5895883cb14240f2428b849a09ea144c3b52085096e47983a9137d081e103832d0656285a103c9bd065227320f2c7ef193906b62348eb680470c8401140e98f62116c251402380460a1c64d80e919a606e440c8c9d03ca096c0dd8f6b0bd2121c2bb8a8903a20edc89d847918fd008e12d8e5b035a0aac0748ddd037206a40f2825b0962008c8728cd100c6018443581390bb617541e78d90804706b46ee81b9055603a40118103037638d41a681e51a5e074447841ad8bba21ac872801d0bb2177c12d84b10a72081c12d85df0bb214e424381e50bba21ac872801d05160a2425885e9035a15dc75b838b0c662a842758f52840f0a940d9828b1eee3f3c03c808919f106b610390070359107e32f8f9483cb096c25881030bd2107c71a8ddd055606a40dc80e903ca126c872906500c2021c048813904f61b142a690208d8b181c6c885db03c6154224dc0232291079620f82ab1bba06e40d491370c0e096c25886c500ca008c03080670122024c83681e50a76126a0f2c4871b22176c6df81e48d8b17a48a4441f883e439404381ac8a9b397424d441f84b6107c00e83cb0bbe181c25885e90c663be427580551eda140c36284808a7312c4848869b098243941c98f88883f107c29c849b21c914e620f8023003a153220fc5710c0e096c29d8539090617a420f45398512177c25890e5002e0184740853920d9107e1db85df0c0e12c4011841f0836169c0ba863309d612040698e419b16))) (q (ReplayFast.packedGroup 6 0x52c66d8e890b9a2e1a278c5d7206d12962c8858b15b511967ba8ab687e713b472c83ea871f31e42c582f31ba10d5610a8bab1036338420d907a85cf08546fc8b990b4a44fa144c5911b1d09564748595133507568968a44837f018c03384a483530c8c700403b9e3e06a42a6803a83531834245803b0bca1e6475b84fb0352181489983170646156c30284fb0bca095470f8453059a0a8a0d4c03b0a9a06fc0d484b109e237ea0d4c1d5097a008c30a877b07e606a20dfc02300763adc1f984fb214a41cc1c784b11f9a0b9c0df83550d361304045843b1c5a08ec62141a98de60a2436782871eea0a040d4888308ca21d21f9c4bd1d6e00ec68e828d0c2a1dec39a839f09f6179430583f2871f339419184fb0962379c09b80771c5a0ee47098b7b071e025c210904a8ab70ed41d990471ba915363cc8eb7214a0eaa29cc58f1261135e2ca892c898f2bcc24dc58d157d119650c832911e1104604c86ee87570ed41d98e0486f712cc00c80f11eed0b2e6ce82ca86c705ec258831d1a490bc6794802b0bbe0f2c24042cb82f612c48789062854712ac78c41d580761e6475b84fb03aa0ed41d98b1c83ab18340d9c48b032b179467640f3864609cc806403b81e612cc01d85e50c1a37dc3cc8eb709f60ecc1da819503c20c8c0d98cdb03aa15c41d5849b005611a41b141b381e600ec0ca81e11bbe1e64306866503660a8c2c689e513b210b436b87e513c506ce4f48a011422277421386d70fca27ea0cac48301e712f401d8eb7073e03cc0d986150ef61cd42c68194836727c476089fa832b278477289e281e7065427d8eb70046179430684af03660b2c1788dfb01e61992178c03b03c10b2e01d87990fca07863b381e0854716344f541b3895e3adc18b8d1d023a33c48508fde832b13ec75b803b004612f42f28ced032a06cc7df82a306461a5489982090b1a27344b789bd1e7a27aa151c1b3032a3adc27d8f1f04aa3f3417341b3807606542f28eb7073e12f418b8d1d22663c7c50686110ef61cd43b385ae832b17942588eb70f32008c0ca83231bf644cc70d820f19ca41cc1654195804600ec3b38fbe8077065475b803b0f3213ec19182f1075611a478d83b30056377c3068df70366179415186650ae2126c1b1c4b30c063ec47158d5901b2287a151c1951d6e00ec27d832305e211a434a8209097a17c4308877b0de612cc68e81b30046179466d838105460d8c14182f9021e365c09b43638c221de4657858d146a28ac5178e7914510a8e2f886110f021d543bd86f305460d8c3388df315662c4456d810f1f2241121b1ca49146228f451190bd147d0bc601d81950c1a06cc17881d59d6e377c27d8df70cca15c40ea42f180761e643f241958c1a06cc24540f39f9a33940ca403b9d6e00ec17880f3076a0ecc1bd40f39d6e0bc425e839f0be203ca178c03b1d6e13ec78f81d5893613443018f88832b0a5c0d8403b80763adc27d81b30be212f42f2860d0cca184423283630966104431982f11d6a3c7c0ea80dd154206541738099011a025c7d58e7f1e9638fc0994363897a17c43088eb7073e3c7c1b14465897a06cc306803b0cca17947ee8f1f05e217c43088779195e1dec36e8f610a720a1c2f886110f061c1c3bd86f311b100ee3cc85e5063a00ec32e8e8d0c6642fc12a81f3066a05dc0b9812905d23f44671403b9d6e13ec01d8f1f1542023477443638ef232bc3bd87350a9a21542ca8818861f04647ef403b897a008c18e8eb700760c3c25785f10c221b3c75a80dd1fbe043c1b185f10c2222843bd86f31aae0a1a1b1c5f10c22156c3bc430f9e3e13ec4808eb68077179418e84af1d6e0474678804b061e0d8c01d90fc85e312f42f886110ef232bc3bd86f300463c7c151886b0ce24322151c9b90ce225fa0d9c2f1036617941919133097a12c475b84fb1a3a1a546768dfb04120a8c78f8aa1012e3aec06e84f1096217ac67c848319c90bc60d983230bca44cc26b8d1d1c360824151820f1c022fcc25e85f10c1e1dec36e8cf701ba0b2e27884b113862b52151c4bd0be2183c3c187070ef232bc3bd86f300460a8c78f886b1a2a263486a89888547262c679897e836712c42f287991d6e13ec67682cb05e2196c89982a3062e09541d981b31c2616a42d581750d261192178c5e519da12f42f8860f0ef232bc258802305e2131c47185f10c1e1e0c38387790dce1dec37986dd0d9e244446c8f60898f3adc1da83b30f320c5c7d784c708d24042263c4fb16263c7c0ea42f18bca33b41658eb7073e12f42f8860f0ef232bc3bd873511c616ba165ceb7059617946768799098e0bc2165c4bd0be2183c3bd86dd0bca33b43cc8eb7098e224c3c187070ef232bc379890911c63d843738911059622da488c27f143a29247c28894921317943cc8eb7098e13ec78f890199ca3f340df80991cde010437d48e39e3e14e246cc671116f2a0476e89688ce330f433882f29127008c367486b930225f4763897a898f33b42588317023a33c46ca804b1f6a3bcc2638d7c90ab256449e89531f361b5c4b4481999062b0a3f2cb83029612bc191835515aa09dc3e2c20f04611b3e367877f933a23aa3b3c58f10d51b3e2c6858f11c51b262c689988d4b163444941d589f6328c48281d5227d16165518429159915362c6858f127624d449b8e791281) (q (ReplayFast.packedGroup 6 0x317c04e8c5b016a02ac059805307fe0f441ea8c55177630cc62c8c6300b21fcc3408683029a3194121868f03a6193a0a6c0b518aa02dc62f83ff016630cc0558bbb0fe61a043848d51008220840a68edb18b9053605a8c550afa314c0a68818904302dc62f83ef18ba06061c6857d0776314c28d8181187d1fce020881f07de31741c687f3077211a45fb481f80de20660fe8c3e8fe70eec6d9851b187d1f7e11e87c98afa314a386c58d09590e261c486d38afa3172327c14318c211dc60745f79d9e2fda2d0cb350c6515362fb832b0b323a6a205c11d042a102a291c0231345069e0d3855a88fb0c8c11c823100ee206222ac19b0979108e0cd82651b49102e3c28f0a867f18a41918075223a270a198ce37212d0c4656b858d16350b4e41d85a48227127486b40c38186016c029840b048602143578f4502250b0e234907284972624444816b1359083619f8bf083af18343da838f05d9054e66c820c8253054c094852282a71fec27d87990bca04a405d860b214a15348638455145a1e643fd81290a9a431c1cd81290ff607f42a6412985c21fcc3ef827303ad02ee19882e10d7e02ec19882e1051a3874161864e817736f410b828d0f920c444b180bb1eba448c094891d1c260aba094c28d05c20cc470e8dbd042e3d7c0bb8ea901760b8c094857b0da504a623b847b084502ee6de8f5f224e02ec313857f05c20a34198847d05a502ee6de83110afa0b8410b8f5f06620de41bb80bb04f21c3418882e106620ddc1bc8f5f05de0ac4094864f1b4207ac5b48b6516c62d745b385b7049610340a986370b4107ee0fd84a08c9f182c327481d8c063cfa26bc19b162912b6256892d0046264c2aa8ab10f6a2a246fb819b175e2772256c92d1562008c4c984ad14460a0479a892d103e2a22256ca89125a2ac401d84d7156624b401189931562066c36a89dd062e3e340c48f8f02320a345448821037a179425644d795122a2c40e8a510206264c4968ab11aca1dec36e8869033635845118d1d09ad21a6496881f80762ac240ec92d15622a2440e803b064a0ca45118317065627741468307031220840de85e509f639ea40eca8910d2137c1ab892d156235943c187070bda18d440f8821103a32d43c58d6706b6165c121840d096a059c0a380a51a66430c01182091326393c18b88a5152e3d0c54d4869925a2a7c5588d650f061c1c3bd86dd1512008c4c98aa115460a6c1508d610b9209f406e8a23062e21a46908a96954724b45408ab0954324b455889dd151b3d84540c19b0075064e0c98cde889f113c2f0492d925a3fa252ac5fb0e95290e2fa82b5207a3422517c27f06563fda496ca2f1af224b2517c595151528a60cd8df693bf03846f889cb8dba1cd44e549cd836e00ea4e5c29d0b923dea4dec6591cc526763088d650bde2aba4cdc1c1035e00aa0c5c18b16f926662f08ccf01b234e2066c13d0272033487349818c623cb21aac33506a925f670a85dd09d925ee6d885711cd90c06180829692d30c0472b496782b2056c78845b1865e26ec79185b092c3083c11b417d827a05f409d43bd80320ef24acca4507d525061978d889277362c8738d4d206124d63158629047604ec0aa87609247248c213842912b1248e7d6893c923b10542d84911923a33f44ab45539b06154a3efc2e11a91102662d840918c11d2e2b7862489ff13fc8384663896e34043ef44c3898638a22a6c54d0915148e0db82731712433424581b70a9905f60aa817c898733fc3ef42cb8c16130a138c1fd0a45075e331817b1722075c3a58271059524261cf8dc8920317cc71d463989c638e431c4887930e05ac44340d78bfe15bc3538eb109f2178c0ee8e5301ae0e2c863486f8a3a147c0268e7a849b093488d4493888a124a19fc00f10de089c5fc42cd88e20b32173c28d1bea0d0470a833f11e20b9c13a8f9c91e3141c08c8c9d1b6e01dc4fc48e38046238c87344c38522423a19bc0d700550b8e146833106220b8a025c4b301e2012c77342718cc635240eb84c304e1075e18e83371a21066614781d7199e39f40cc48eb8752265216ac1f105a9238e14880cb116123661468df4917b26ec6e548b7951a2c3c8858ab086830a341a08df4898712c422984c2916307747b348aba22e161c20d83589033084c2ad464f86623c02252c6dd0de612920fdc1fb0b010e3e011838e8ab712bc81581be871f193c1c7435586aa37aa1c7c38f21820e3c1b182730512164463c86150ef61cd42c586d50336144c2ad88188f8b0ba4670455b863a1f142ad44a599be2e2c857438f894a35943bd831d06c609cc379850b18f20a2436a819b01ce0e3c11848a5823a12bc4ef8e0c90d721ac66e48a181a6041c14a90b686c7142c15742cb86c60b2c67c4875978214c45f1486b843232ea327c5671ffd169e7b088e08997162c2c988ea871f08241c7430d842a42ec2d3830c868f0a0487741118cb60d2430282e90c9e0444265834690ab37d468d80e683773e840dd450f8dd21b742878f608fcb163c4734767814a272a377c0230d370a2434d46d7916222f41d288a4855722ac155469b936216344cd438f871e1292290c01b0a411a562f38fb08ce3141c58b4191804606422d7c023221909ae01a826a878f029c1e344518c0611420dfc1bf1fb5148601085208ae30264737455b895e) (ReplayFast.packedGroup 6 0x13f486341a5889a38620c4d05d0a3d06062f28b7482e318cc2e9830682df169485d415d9b16054e6ed8132829b362c066414582da0d8427340c38cba17942d182851f321804061411f89f613b40d781c1023e0fa401541418d9e0a244e689b08227132c4d840c386762a9c23f90fa815f1bbc053c58d0b1611946bb40a38bf61a9c875874b170a01346d1409f895e102a043c46900462c0c2ba848a80e305d4037c4c51ca20974735403f8cba3bf2017c4d91039004e04582531af500360068c3306e600ba006c02f002601c45fb803f18ba00340a3869318b210e426f86b501450036006802f805e028a006cc61001a104a01fc06f18be027c619803f18b201c45fb808708e611dc62d8c0f07fe0f446dd8cd51db1021e04f8c3300de317c053801318c2051c270816f0d6600fc62c87130d3a1a1c62d8473010e318204fc09f0147362c5dd409f805e103c1be406b844e090c2dc806a805f00fc0174039884e08f2017cc5f18b200bc1e8809e805f317c62c807117ee00bc01c809f813e316a01ccda90d0a1c3c1fa803907060eb201cc3ff0071027e0388bf7005e004c239847b18c2303c04380c10d3e1a0c34c8da901ca316422e80411b4500e61fa83d10071021e0388bf7002611ec76b8c0e80df103c006843a80db09fc6588cf68027004c62f808706e630ca009cd8b002500fe0068ee88027004c62c80871b2e30ca01cc0a31ad601b2009cbbb014600341fa801307a20f5c62d8c6303fa01541018c3f003a3154113806f1dda1a246328673048636e2009cbbb013e007401f803d187e2fdc0578c630a220fd401980c30d7a1c3c01c80130761030e3428da8815f0fd41018c5500de1a1434587170e6210146328eed0d0e316a04fc00d00a9004e00980e10349021e0068087181e04246ed8bf6810f02bc631808718be00347748c5908f607f41018c5b1b1630fc62a8bbb044e19aa043c0af18c6021c031800d03fa362c1018c3f1776315402c809f0ed61b1c62b868108f611dc6c98c5b18c210246328053028e3b7a057c08701a60574031800d0aaa1ed423d8ee908ee02bc62d8c590812317c1e98dbb0e36351c8108749187e0f0c2888c850ad902be053815d001a11ec774847718b63164630840907a61a1c27087170e5a10dc36c843118aa16dc1f68c650a963172043c07102ce02166c5813280e3376c006c53b001a31840598c33016e317c2708401039e027402c80c308621cac394872f0d061adc0b8806d000200c40e98c3f03ea31541308070801b02140068c5901562eec01980b718be0fd434387150d06021a006c0b718be00341ff808588e6316a006c0af08e611dc607811318b602142ec81cf013a023404580b5016631546198143001a090c632864d029a36ba089c0850166044c61940af815e315c04281cf013a051405a8c55048211cc23b8c5b181e0034089c10917ee008c06782c2818702dc1fb8c5e810f02ac0c48bba810b021c0c08c5b01562eec0428c59016e317c05a8c55039e030c63285bb0959030e02980b718be0ffc1fa811318ae073c04e80c31dee137c2188cc70d0d044e0598c33016a315402c81cf016e317c04e8241028a091c69586810b7e207c63140c3816e317c1fa83ff00a6073c24680c3184212741f08c5c818700cc05b8c5f07ea02cc61980b518aa1d8c120815318ad02160598c33016a31540558bbb00b202dc62f818118b60ffc0298087013a023402082ff07de31741c690f902260ee42468c2108d205045fb836901861abc63287df01090bfe05a8c5501562eec05b8c5f0302316c1ff81cf013a0bfc61f806f0d161cc4202843318ca16fc0a68c6285ff021c5a7804108ea11b41c885e10a320eea11ec42b0959062604e806c830311cc043c0b718be318404384e1015d021e630808718b602ac5dd80af0312016402980b718be10040e7809d028e08f41e381d30d1e1ca46a5843107de0fd405a8c5d18b2315402085bf0302318a11ec189016e317c20081cf016a315411e8c5305fe1cb438b838885ff073c05b8c5f013a10c41f786d28313319417f8188886b123410542ff80b2014c05b8c5f039e090c2dd83c7015f02cc619408798c20bfc0438c5d016a3154121823d0f923192043c0b718be1004057872b0d06021c0c4c0b518a9021e05b8c5f169e090c11e8c6518a602ac5dd83ef00de30fc0c48da918b2013405980870bee30ca043c08d010e0e2c01583cf19ae14fc81d40af839e02dc62f809d08620fbc1f68bbb18b202bc62a824308690bfe17f853b81562eea17fc0b718be318420081cf013a016423d8c0f009e054417f4435886e31942a08c6285ff1a3434b8729091a10c41f7853a839f02dc62f808d010e2d3c32781cf18c60f5c62c80b5015602cc020838b08e631545dd8c33079e11ec2378c610b7e13840a38c0f009e1c241208243047a315c6328c530a7e151417f89d508691c2605b8c5f0802016404e86770d2e0fbc246853b9982317221ac24118ae168c69341cf8c9e02dc62f84350a8214ec62c83bf016a02ac62e8c7b18aa2eec40f86810e12073a21ac64f18ca2064630843518b211ec607804f02a202dc62f8403013a02d405580b318aa2eec619824300b235143f944359032318405b8c5f0806027405a80ab016631545dd8c330b760fd440f84e108692066239864f816e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5402f805b0e660e943e843bb80be016c6f787430e6e3f5c3cd858d0f4d0dae3ec879f090a20d440b80e1104a017c02c836a871b0dbc42c88410206121416681b90f420384686436f8f720ab21b5c427074a118c39383fa84c320ac02c805d04c20dbc5dc8bbd0afa14a45e1426190560dac02c805d179a15f4130436f80b214ac2968be50afa2f221b5c05f00b2369c5df42f190c6162c43642ad90da16344184297863a1974700426f8b1e1f720c1c8230b1a20e209bc16b1c5103d62c88593071e03d4492891711ee24dc3cb85f10c221e043aa88771246381a07ac017015716442858a8901e602ac1c785930ace19ec1d486150b8a11143bd87830b161d6c37987070a2a066c4f48ac3127a027c1918d15146103ce2c8858b157502ae1c78d42808b0c8c257847d008a156a025c3e10d7500762f3848a802f12cc1918483090a05e42f386330cca00742598323002e179c09b836b1aa6007400b84b3064604ec2258ee700960ab4117858701e62f1200ec01709660c8c225804b1a9a01540558138802f121400b812b096605e419185e70c66120c332801d06de07e411c401d802e03ac03180f1193a179c19184b30c6604ac03280d302f2112c332801d046a161c07a911704de3bac0c18607199e0bc200ec1790bce0c8c25986330cca005c09180651abe3c4a00bc017064612cc2258ee7003a0a466cb8055015604f200bc44b1dce005c1dd81b70795005e00b8d1d08963b9c25983bb0522005c70789f882f3019419185e709060e341f984b321820a5c0bc80d308d205f400b822d055a444c228838a88d305e41918483096643047d485e700ca0e341f986030046112c07880eb025611fc605821301e905e619184832182179c032838d07e6008c225804b1dea05e407582d108fd05e625984830c06008c0bc42978646120c25990c11f52179c032838d07e6180c011844b052e012c77a8029005603ac0bcce2b1f4a287c7db908d02f2195a14bd0c10bce01941c683f30906008c191844b08d20a5c773446981e203ac095837b08fd0a5e1918483096643047d485e700ca0e341f986030046005c15690610d2a036414b899b042608c21f9c02320b10e3686082150646377c1c68e1506161774323438d9f9200a42418439090a3e8468e81d10aee0194176832309663ea4011821d022a11a42ee830107e613b43e2838d198201d484044698646120c2598fa90896179c4788f5886f735cc11c402980520b46284821307150a465298ee684030804168406586f63534139844b00ca132c147829100ce00ac1c983e9098a0c8c2598e4087970c8c236406586f611a42658273051e0a442ee858700ca00ac83783cb00460dec06e827d090a385c0e883190c2a1dec36e829d0d35132e078837a8717160c6f1858686f70e2c139828d002f005c1918ddf00ee0dec7bf833f12c22b521c5c323071611b2262c291051a1c2c6b68cf888db362c7598054871709cc2ee828f05220e2c191844b09663b9c09d86fb045e161a1c5c27305220a3c2258063005611b40b08d6d07163b9a236c273051e0a44241828d0bba0c8c67c84b31bbe156c242859f093a13442c3822f1c9204f40bb866484e712cc23682731556112c235804d055911b61398aab0a0e13ec23683bb0e9911b61398aab08963b9c1918e910bce119c023863313f2258407a857f06460cfc664837a84e72aac011860b01d611b424182730a0e142419180f108ff3074015446d8646112c2f38e9701e23f02204c8d307e900be2048603220600bc2d584da88cb2cc4319445582b6333221bc58d0b22281a1b2cfb306c910ce2c88abe88631644574442380460e72209c9670ec1103e2c58a668817163c4934409811a024c2d4802e85db008c17644058b8610063da861087ff1a9444a43f799de1df47b084550c210fd6256858d113d0fbe77f8a8887db108c6fb43eb865a3f121f0c31709661134706811d0f0a3f7a1e3cc1f19ed0ee62f88fd28603036418043b1829243fa1d6c0250a410e760a089b68723057c4b442f18c0e0bc21c4c60107390ab627d82ac86fb175432443698bea285a0f2c50103c90cde27f8ecc83b30d6454481d9066e42943cc84fb051a17947f290c71a3a12b401d892e866f076414685e50aea398c3158f8318d213ec43741d986d2035e2ba8f8305ca17fc2f284fb0f3235e46fb8dc90312035c0ec897b071a0cda1b9c7b50c290da6256812906e21ed44e6837306d2066c78f899d0ef232bc2c78931122a39dc49543738b1e241a1b8d02f09590da6819853886c303745bf43598e1a27621a5c58f11e90cee3da8d64860f197c55442ff84e62e240db90cc859b1b244d742a384fa1782061c2e501ad00fe2d18601007e030a12ec09907d505e630185e720b2240a058ca3f0b1a28aa038cb1f065229fa037c65b098a3e6417f807121320d241b8860500de3f5470f84c50cb609740bc82a3016218bc16642ff898a12ac719426190ea2fba12ec4c50956103c20a8e0282f301c489d9098824f220447680e1129101c6093860522120dc42d48070824f37340bc815904c20dc4262812706b2097420d8f0d0695049e72885d721c2049c32d90b11ca10a162ae8561095909862628bd1098a12ac7478e3284a70ba480f4247910a1634445423d81760e3a0e9c6931a8e14920e7c5250a3a) (q (ReplayFast.packedGroup 6 0x4a400287dd151a1fc20becf1f105505c66f787fc829f016c02f8182825f1dec3a086f3012a001402d805f02fa0e3c0c881a7004619740978d1d029e43040d48f07030504be32e80230636015c3ed8f070ffe0cd41aa8215103604bc0b841a7800a0e3c0d3858d1051069e0c88779195e008c0d3859703ca1f2c3f083eb1a3a1f320f2c1910ef61bcc7838d1d029d069e27d81910ef61bcc0f2877b0de63c1c0d341e58046016c02e87cb0fc2391c17d87cc834f37e40a741918b1e16343db41838fae37bc3ec417d812a162c3bd81290de6008c3ed8f0701761ffa0a9c0230fc1053e2c687f6824b066c7904005855a060c2438004824309942a6402980521eba077c0e1145d01fe07081b8800b001403f87b70b1a1f1a03fc58f00f7165441640298b1e1fc2004cdb50a561c8a002c5e300be016402e802901de04940028153179627f40048f111ec61bf41c880db07c500260be802902a627f402c805f00ba2f2c092800917be414c5ca400980be054c02c802900f62fb4077812513fa04845cd800517d20024041807f010218dc409880510660c9c080858d099901ee0be80ef024a00a40a989fd0242001402f805917d22b4c5ef85fd090a01ec240845719f241d421e8bb317ce13840d3885a80f7017c02c89fd02422e6c02e8bcb16f201ec041805f00b2149c2a4814f177d05f607781250052054c0028feb00b2017c02e8bcb013227f404b8cf901b6395c2f18f4f17be05f42bd8f7082fb017c02c8be917da384c31b824c82a7001409280ef02a6026404b8fbd08360d440c8817c82a7001409280ef0052054c0c88cfa82a717f4002812501de15f47b185e302a638240be8e57093e35520bec0051ec60494077802900b6017c02c8bad17622e9431b848510262014427883d064e37bc3fa87470df22e8c78382df0fc1054e2be8005024a03bc2f18f091982082c4ac8191000a3d8c092802900b601645d48ba700b6016424289391ada2e9412d8416800b00a4002808902c2056c0a9400581de17f409280290bc6016c02c805d000a106486b84dd004e29141f9870b173e2e8c2be82bb19e900162fe85e313fa395c00285e102fa137424280230cb2084427d8853101a1f6c41b89df0f4905f602c805f084210742808bed17c220ac6f28529177e2fac0f78bd6824b00a40928057042a39644788cfa824b015c6f5821519f6045484940ef813e0c8c2f180ef0cb23a32077c4af00520c8c02d805900ba02540778b9f20f22e94092858d071904964388329100103be09280ee812b02544074125893a00a425785e31972017c02c862117ad03be08d8485095e00a402b904907d2049456a820f01dd049682483e9095e00a42f18cb90236121402b80ef042604940918275008904966db833e81df0c8c11b823502fa35c415380ee80530c8c2f181250cb23a3401481250cb2008c0f28ddf042308b410885911049084602d805f042237ba116c5911045084610885910fa908463a386f91e0e16443fb41e58052049432c802300b6017c6bc87ff10861f6c78386f71bbe1d146f7883680530494014807500ee0c8c02b81cd9c2a085414a830b068a094a0d3c05b00be01744058841016206e479d8e22824b00a409281cd05a20794108805b00be01742c681a7100d07961918029024a073403a807703ca08462c6882683cb015c02d805d1c2a25f410a85dd052a340c88b8c23061622ac6e18c1b09c230920e6c05b00be215c4078871108e073424a84b70e8a1e4c70587f1051a3852092c029095e04940f2836f101e20b443884ad084e0844192832b06521fc43688800842312bc0f2807500ee016c02f805d185a308c615822f045a095c1cc82110832059489e436f80b6017404f809506de0e4c6118c2b045e08b412b8399a0fa11f21c9c42d085620521b7c36f08560e3641983290fed0dbe19185e300b6017c02e8c2d184608b42be8e8d184e30c42dc8c290c3e30ba0f2cd031b0902562c6880680530dbc32c8029012a045c08d807500ee07942c08587042639242ad409586de196402d805f00ba025409281cd0b1a201c41981a78fee069c41241cd80b6017c02e880f10e2200442381a78e7e388a092c8270b1a215a04ac02906de196403b811903ca13b2014c09506de19647758077034e04941b78659012a08bc70d802903990b46438858d1065073632c8eeb0323048466085e30bfa3b0c2408959012e127a014c029025604bc03a807700ae045408c816f203e07346cf8ea311b206444068591100d06460c8824d90e2162c43341918322070e2c8858b1059064602d87ed106e3414421412586de196404a822f1c36447a04ac36f0cb2015c04a80e780ea01dc04f811502320854073816f00520794126409586de196403b8125004e141c1f483e507320e4c67c8095045a15f457581910c2e17fc1c6419187d204841c983991dd6120204ac0950cb2178c88b913f0bf606442b98dae824b015c1b786591dd60494097807706460eec0e182d10ab600ac6608121071632dc76442d180ea0b44726811707ce0b4c66143bb824a04bc03b83230bc6084c116857f005632dc06c85e10c2e17fc2fd838d8c3234621b7c12f0bc632e21b5cd9b0f950bc63e1858f10bd09be13787aa8307060c8808183032a0bc20c1c38d06de0ab4011836b077612140c143bb8776) (ReplayFast.packedGroup 6 0x15e4648851000a17f401189ab109a3f642438a6d15f605ac2428ae301c2013435487010ea2042c39c8d07028a381c68781510482109425f404d81c2272a01fc03f0446089c5aa403f968208845a140298f7a1d5c1118c448017181c72940099bb202dc3484005800a00a43bd837300521dec0028cad007e002400587ed1a3a07ba01fc7f100521dec65680048013002401f8801000a002401f87e300521dec2f886110aaa20142b1855d0ffe20ac1c08e26807f00a43bd86e9000a00fc02685f1214e18440e3855500ae054c0118d2d0fba1574415405780ba001401f804d00b63c840cd80290ef617c430885550cfe097c37490a7038e0d5c30685ae809b00a43bd80050c2a008c3e5805d00b63c840cd84bd0fda002e2c887e6801300a43bd8005009a3594004805b00ba00fc00285ed05ee00a43808d6f0b721fc2004c05b00ba00fc00285ed05ee00a43bd86e90016020c04090a70cfe00246b2404d80521dec002803f0fc635943c78f410e02406c2dc88008053008c02c8029000a01340cd809500ae017c1a0833b051a09cc41e405f80b2015c0148005007e0d5c04f80790c25015e379803f00b6015c02f836b0f99017e02b80290de600147838cad0fc5015e026819b012a016401486f3000a0cec02b8f07100a05e43fc405780ca1f5a026c029000a015c36e804d00be01ec00b805880f71f5c7b087e880f31d0400285c10be2049202fc05900521b7400283410676100465387e080af01e437986dd007e016c03d404d809a02b402f805b0e8237bc22e80590dba05c40a783411ec21faa026c0ad012a016402685e509f607040d78323035212bc2ad86450c86430c709859f045e127481d813a809b015c056806f00521b74002804d00f301e42004057815a01bc04a80590dba015c1a0811f009902b602c803f06ae02b404f86f30176069c2c887d51e0e1fda05dc095036e0162056c05f00b61d046f7845d00521b74002814f109e3d8419d87ea812b017c02d87411bde0164379803f06ae04bc2c887d50322209202cc023012a00140cd8059097a00a430a4095815a02542c7859310bd02b601486dd000a00ec0cd8023012a163c65487dc812b00a436e80050f563d8414d84050f5d01ee03d8d9b1e0e02ea03dc7cd1ec21f8a03cc6f30dba016c02e85c305f20a6c3e6404d800a03d40f2402980460134014826e809b005c03d402980521bcc783800505321fdc2ca87b30b2227340d3402980f61d0436e805b00be05f4014804d03360a8414d80dd0b921aec03c8595092e209203cc05b00be070a026c02902fa001403d87410dba00ec2598d1700f2013404a4079862e015c35d811d19e203c40758faf1d7e00aa014c17d000a01ec014803b00b30bc4026c5930b221eda014c39f05321b7402b819b031a0134150829b1ec2037413e820b05e20ecc014805900f202b4259831716fe3f7c4358b970715016600287b50a36179c02f805903062fac5ed83fd155a09841628bc68417001436e829b0b8e3d843ad85930a2a1ed43d741c3892e1efa0bec03f06ae027c01f807b0f061c1c36e817d033621542ef827d0bba0a743048a2482fb1b7468e8741053617240e1809580b6017c24b884280f701ec411807b02fa02520c8cf07013e1fda0bec05f00b61d046f786f3007e0d5c412809f0fee3c1c01187d4812b1edc2c7882c80f71e0c38380050b2201ec04a817d007616543e1417d80be016c3a08def0de61b7401f819b0b2a1efc01187ab1ec23c1c15087af1f021eca04ac05f00b61d0403d8def0de604bc0cd8094825f00fc1ab80050076210c04f8023034d025637986dd012a008c0978f611e0e1fb468e87e2825f1d04379803f00ae01743ed87cb029e329408f87cc812b025401187410de600fc02b805b00ba1f6c0a785e509f607040d78d1d08b61f3471187e105f21814151409580f6017c02d87411bde1bcc01f835705323c1c2c680951086027c0d340959a3a200203dc6f3106e16543dd80230fae3c1c68e87f8807f00fc002812f012a01ec42f838f067621c402b906880f700fc09780050c2a12f40db807b0f8d00fe002812f0c26001404a85f10bda17bc415803f0176008c77d87e08177008c3e5403f800a17bc41585ed0be2025401f80bb0fea1f8c19a85a31b8d02ee01f8095000a17bc41585ed01763bec402403f80b6017478386f70e8a0644790819b02fa162c00285ed0b8200fc04a805b00be219c4218bd1096a12620bec0050bde05f20c8cf070dee1d1400285f10b8200fc092c05b00be125c3f5403f800a064401f87f10be204bc309403f800a04bc1058005007e02540c8838f025e015c2298607024a3c7c27c81bd19e23aaa092c1250009082e6ae882a807f001404a8191071e008c306803f0fb60e744e6858f0f5500fe002809503220e3c097803f024b32b43f6403f8322001404a838f025e04944e680290be200fc4008f0707ee1bd201fc12f012a0014308855d007e20aa0f7c58f0f5d04960028125105628341428610824b0014689805b00ba219c40281251e3d0646002812f06e5060e02f805900ba2fac2be8bcc825f02543bd86f3025e060c0c841e58fda3d843ed41a79e1e1f6a0b8c7410de6016c02f814f034e3c1c0b841a78e821bcc3fc8f07029d0646002860d10be08f44008f070845060e011877b0dba))) (q (ReplayFast.packedGroup 6 0x18bc2f385e9017a02e40ee801f01360f341018550817b04642f181dd017a00743168627030613ca05ec0bd035e024c21d41af8b9e17341e18552830704640ee85cf0b9a174c23b8473203222c208cc1190bc617942bb4137877e2dea08cc5e50bc607440ff8b6681c718bc748912e8107038c243808281c706bc54481830232008c0718083095a06d454e899115222a541fa8fd701c21cd4691858f0ea22884495834105c62abc09b8a4e836b020c08c81b500460ac404180c303b21f4a0dac4f90ade17fc2f1865919d206d48a382bf071106d62b78ce90bfe0aec15e8f1108e6394a0c1c11903062a244de80828307046404182e501062a2408c818314aa18a46c380c28307046401182b101c607644c84119810606d47c98119095a16345264119895a060c08c858d151d060e1ac81b50106060c25689290b1e43ac0cd81bb004623820ddc9510b6a36920daca8901c6020c256858f1af224aa08cc0e30106008c2fc8659023206d44c88a4f153a0fd44ef8485152106d60418e5f1511038e0c184ad0b1e24a425681b501c624c42cc89310106008c2ba88e103b228a44a841b5836a020c54485fd1fb106d60f9891481c7020c54486591cc6038c0d7c4850105038e25681830696060c0418a89095a15d41fa80e3035e102a071c4ad0046038a0d7c27f01c224246eb4183810635e4544411987de020a08ac1250599020e54481f301060ac427d8799022a07641b883730ef61b742f280490c0a00ec0cd829b04fa113a08ac3710046273447041119d8e060a071c58f11c1020e256858f06e20d642f8861300460d643bd86dd0106066c0db85a6810700ec1b8407595d2163455b4067837a00ea024c0491afd018e10a831700c208dc6f58275036a018c4be80670399018e10a831700c208dc0da8deb04ea018c0414061862e018403a8077039a020e08c811504a5020604089470b262ba2040c58b128901e67ba8d7680bf103c535404980460124191807900be0124258865b1bf6010c30681bb197202042bb82ed16cd020632d84b1008606ec6fd8b9280f312c400f405f86820d2403780810221012603781af00920754041807901c6082c02f805c841701bc0f2c0230fc9038e03780490426020a03cc06f00f1017e037822300861324308877b0dba017c28587830e0e1de437386f31d76038c2c7890d0416246a041c1af00920754021802300de13240a089fb010629ac4a986d5195a142c111819d0ef61de43c18a3d0de61b9c383820a83ab01bc02c85550ad20a142b38afd1602088c713404980463a3c11680490ad215744ed88a713221f3c0ea404980461b3c30a877b0e6a07942228f7b045a163c22281af122621cc27d804883cb08b46e68325035e3a3c02181e51f8e37fc308877b0ef208842c786dd0dce23e443c8cf702120ee2116cdcd064a06bc747804300460b240a0822d03ca27c4577827f050a347c45f8e851bfd08b60118141059208b41118f43122508b6021802302820b2430983470ef61e0c36e86f3009a1c1c14d83ff112221fc76e889c8447179481141afa0a20abc01183730ef61b7401d819b035d088601191048427163c4a1421180460952105ccf31dba091485341f38b1e12b20eaca93050a15a457741a98b1e23e209cc4b11971012636e873508be3cdc7b0402f8166444401740298f7a00a41c28bce808704e44e68042801713e40058da30a39010e1058139007606a402186030bca008c27d82a9009204a40ea41a98272180c32e833510c23e7c328834303e605dc22a414b84e2372209cc1390cba0cf48874139855e052c105865d035204e413382770b5219c4328837d0ca906a60d4831d02ee08441b282e91b8d084632e885c829706a419a814b02ee0d9c74c802e829704e40a5808d005e04e618e806300c23a2c09c414b863a197413b909b06fe07e40a541a986e61e043aa8bd1096a0ce418e865d1a620b844b183790d7e38f40d4420b89a20a5c1058211055e05dc04487b1063a09dc03a837b0089084610587b10cba426c88186550bae301c174420b87ce13c426a41b1886e279a0d7c1af0d9d062e30185e5004607542bc857d0b4606c418f818b215907be0bf814483073d04705840d065609fc38386e50cfa0d6c1ae8f6119ce02940a381828387297c6e78a5f038607946bc8a6083cb071c70889cd14b9071e52f81c38b1e24620e0cedd1ec106be6b0828683531eb43e0415382a63b8a0d3c5cf0bca44a2002c0050cdd067e002855883230014135418d800a1a5a0c1c0051ad105f60028ee0806f001401b40f9800a03e20b8c0050ced0586002866682bf00143364015800a00520a9c0050cd1053e002868c828b00143b2413b800a34a2097c9bb123a105487b8e66824b263c816411f87be1242085c3a711d502ee2d2816f219e445204ac635012902b60af81611e21027e24380570046231c4d486590bf22be404f8a6b13be2b846ef853c813f025457e8eff00ad02562c58057004626a402c848515c20ea404a88c71fe23fb40cf828112a60d0451e40958b16008c4d489fb04fe01642428ae107523fb4463405980b212b2041c9530b262bf2040c08b011a390a03dc58b129d01e62c788fa80bf358436a89c080bb162c2c7894e80b724245148ec480b3163454340579532015c584884515fe2734583858f12a9) (q (ReplayFast.packedGroup 6 0x2962c7805c813f163c4fd407b8b26017604a809f00f6017400b806d01be029457c807b00ba005c04f809500da162c06fc07313ed029602e8017201e02940b5809500f6017400b806d06ae0a641918c1d01c239142c58a3d05ce27ea06bc27f06561b7a02ec09f00b901ee06b895301ae027c03d40d78012016432f8138813f0164243809e81a3122402c409f8a1601cc04a8059013e1214068409f8a16025404f801700d9027e03989fb0b1a278a04ac00900b2015c32c85f9012a029404f80d7129e04e46ef807513be2bd206bc09f014a016402b86590bf2121c24280d7129a277c4a140a5824e22b2036c27f065601b405288bb01be1ba4380878f1496339c1ad835d1c1608fc25c817d08c2030478e40df86561b743798f6119ee038c0cd80df026a0d6c12f822910f60c8c1188d15042a0ffa09ac16d02d209fc38186ff0e0a1bac65787551496339c7a090e30492057a071ccf701be3d8401a819b0f3a0cac2fa827f00b23a542a3835d0976061438186eb14960014223900b0a1a13dc07140a5865628bc68380e10dfe32bc7a08a770b662b82036c32b107e06e4460900301c21b6c36e806d195e1c047a08e0b06b60d741248147081a02940c6409f813e0162068c8fb128621ec077894c80e701cc57e807300b203446bc895280e7034416b807301af35e402c40d18b1e016457e857515fa06bc09a835700b2398c3148f8301ae002457e884900b217fc14684fb1b9237dc7be856b01b603447dc41af890e016209ac0590c6a027e2c7809e82333584140813480b3046402c86ca82330b5c02cc1190076046402c81af13f60dcc3bd86dd139a008c4d480670f32066c6b082a1147a03740da8ae101c2231a0dac317035612cc8338ea3061e431a0d7c00900b2046427d80670f3227340d781b5033606ac0e580491956163c47d83730c0a1dec76985e0839706d40d5819b023201640d780570b1e002408c84fb00ce1e644e688fb0f6a40cc486828d1cf506d601d8118835f27340f240598232273401180590076066c0d785690b1e1b5447341af823226a45408bae834f13ec1c58e6d04ba25ea0c8c22505e5060e214808280bb01744a941758752020a09dc7790f0632bc3838f570c7504d63c187070ef61bcc82d8d6f07462862093c58d118d0466562858d16090436052813a81c7230c87588c4817b163c48d40b98b1a265a05ac04d0ea102a62c78072812315a4041408fa1be12f2016c023130d007e01189b2803b008c4b94013814a051c09d40098bca178c0548009005a18b42f2862f0bc6362c23d8f6f03a22dbc00e913b011e04f2004c009003e02447258012807f00fc0864013805a3dbc00986270c5a179431785e30bce17a404181d116e62cec5ad8b7116de090c20183d116da0ef46cb82c3167e168408480c102f9024600f8090812f05945ca8d7c803f11cc004c02d0b9e025c05a80b9003e07b481480088173189c05a80970c5a179431785e316ce2ce489d808f081211940848b3c816b17942f180a98aee149c0fe820503e202d204bc5e50bc6025c2bb820503e207f4293802d00262d145b48b3916ca2d8c5ab800d048610340a880a903dd02d60098d8b168a2d5c00685051651025e016862d0b9e173431385e30bce174404b854f079a444424584f303b605d204bc097010600b400985e50bc6179c0e88b7316b62dc45b685bb1941024601685cd0bc607c40d3403f809a1aa2016c0b5010600b404880130c5a17942e7862f0bc6179c2f480b303f2353402a91111b16010410282390172049c01f8d4104b215f40aa8c1105a642744e781d1003a2daa05cc0130c5e08e431685e50c4e178c2d08b2d165e2ccc0078511044e257a016c091002618b431786270bce17a402480b502ce07e401680b91a9a362c102823916562d6c5a585a1044e02f205cc5e7009217942f487b503ae2bb446a89b31412038408686ab1ab500b62cb8091196602d40fc80b30106353402a8d8b003200b4020820503da038c6c08135071e04642b485610172060c5a3808f07ae2d220c1c01303062d6459b8b2f169a0e840c841838482060c5a88b23074a34ea0c1c17f22421b0433a8ed48233004c5958b5b16962d4c0e58b3a81c7004c15887b5224902f6441894b01c223ba05cc5e50bce446205ac62d0c5e179c2f4814c815702dc21f40978bca179c3c340918bca179c0488b630106025c1eb83d516be1e1c5b0409780262d5c2f285e3012e2d9a048c01316ae17942f18091012f07f42bb8b4503e2149c00685051b162ca2048c0910d262d7a048c5e30bca2d9c0e880b70106004c1e98b610a92408201fc013007e2c9c590821f1649023e2f185e709dd007e2f185e7091613a42e8401d810617942f38b7107a20edc5b64013802609e42f18ddb003a362c83f40138406007c08c912f1bc2004c05a827a8027173c2e680990025007e00f81190c5a189c2f1808f1a6e025c0ac81650122007204bc26d212616b41a9408f811e007c6c0408f84da09d408c8627011e2a0c26d855701c607dc5b3408f8232007c5ae85d30c5e178c0478b5d0bca174c2f38df5015623ca047c30d138d007e00f8105012e023c08c862d0ba6189c2f185e703ba0b6473a81650916024617a84f2803f04642e785cd0ba6007c048809904a2093c1008012803f046431685cf0b9a) (ReplayFast.packedGroup 6 0x3ada054c01d09f6019c3cc819b03560a6c13e80d08123020404884b501e50246024808f1aca1dec36e8081003e04843c5803b033640cc14d82a104fa038419290b907fd023e0408049003e0484048808f097a066c2f68f790f6a2242024c0490242007c7ba8f1511b5007e0248a6301022a0400f8d130ef61b7404084fb00ce1e6409082c7053609f409380a91471049e04084fb00ce1e642c7890b0153049c068401f8242007c0cd8baf035202a2040c081025e04840708912826b01e448741198ef61b7408c412f988e0482093c2192105048637789cd112503ce033855b035600ea03cc079002e0d8a03cc0f30046142c03c828881c7038c02b40eb8942015a025c28d009603ac078860b0ea504461d2808282173a4c02b406180c227e2081c0e10cc501be0378056801300241ca40f5801232e2074c0090331038e00490b281bf002418240d1801239ea061c00908f102f60048f2a817300247cb40a5801240ea04ac00919b501ee004853680e7002431940438012178200ec02d0092007c0cd80230c1a020c00e856900860e7200ec02d003e0074041807b00e5010e813804280f701240cd807b204e183c5db81bd036e1dec39a8095014a02a65d789f0814b0e943b78ea508c6015c1b083fe812b2aec7bc88b480f701240cd86150ef61b742c6807b0bda02547bc8baf13c102560cd8baf111901ee4f58abf1e9222e2039c01f003a06dc4494045873e3b02021cbaf1d5e27c40708890805b007400f8023005a0114021831d00e6146c7c183b507661e6425981c501d606d4189811b034d01ce00e8073003d0116016801d003e1834241804500e707f46e440458a363e0c28d83b507660bb427d87990966415465580451b62430c1c580730316016445e89bb204101161158e6d031e022c810402d939a007200fc03b003b008c00e80f50106159c02f860d003e0edc03d8d650ef61cd401683a90b223fe40228056805b007400f8dfd0c1a020c00e856700f635943bc86e70ef61b7400f83b700be0bb4024802d01ea137c19580950216265463a836d204a050421d842918f9025619585ed1ec233dc0d08a4b0cf21d9c6ff407b803e007402480830ace18543bd84330dba16444f588b920062682016c01d01ea120c041801d00be070c1d480f5005a01bc30683b70b22296c022c06f05da1b341a6820718e900b6041801d0ace017c02b801f0092070c7fc873b0f02359473489d6803f007424180f4803b017c00e801f002e1fba00fc1b1005a007c02f801d0106005c4ab895d12221102016c21d122617c400f861301063ae43c187070f021d5481c8ffd159d007e241801d8092017c04a801f00be025400e805f012a0124306807b0f061c1c022802d2036008c4748265073900b602f80950059011602f8095005a017c0418095009201ec3c187070ef232bc3bd873520363d047328e0b0656097c2cb8167096a393402280570a463b9409d90da812b012403d87790dce1dec36e80950152087405c80a513da43440e140b980f61e0c38387790dce32bc44787a321d2226c70581111f86406c11f819e8153012404a807b0ef61b743c187070152223c874887d1ed2226a054c04900f61e0c38387790dce1dec36e80a5038e27b4525884b021233da052c04900f601343bd40958092282446a87cf15d9017e02f82ae80f7344c606405f80ba183400b848a80bb00246284059830e241202ac5ff0c49009e02b805d1f06069401380550c5213ec0c48dc90df607ea02ac62909f6062402a82dd037d01560048df7032e333c32090c2804f40ac02f805909d6002427d87991bee062401380250cca04a489581f500aa0dd469384751e55017e00490c51b9218ac27d81a50c5237dc32286430b0240ec4cc8fde80bb015c1c084fb00ba42240c481a50c5237246fb87991f06017c36180738012181c794899901d211cc77c405f80121e6427d85da80bb002431484fb034a2e745c085711b621284253847506090166314879909f606247c1845b19d201640fd84851739016627d81891bee1214005c1e30015015e02c805d010601cc02f8a6b035e2994216807b14d2157c04a86590c42187402b85991912323427d812e812b017c02c8575012a3a9c02c409580ba01cc44b805900be12140e186230046261402dc0e100b501ee039805d00be29ac1c080bc80bf01cc02e805e80e706bc03d80590106121403984270872025428583a7198a0edc64c409580b212142fe807b010602541d28fd915bd025602c84850bfa0292039c1af00b2121404a807b020601cc04189f5059a06e413f80e1074a375a052c2eb1fb20edc0d7807b010610e463e842708522be204ac12700f70164561858b15820bfc054407380b201cc3fd86cb00e601643fd82d680e7020c02e805905ca29ac2438a65085a01cc534855f004626142428897038603842c58a670aea300c89d8c8880e70174404805900e6030c533407380ba29ac02e805900e60c1c5324073810610b426f856500b20b942b9843919110176011805d017226a2036c3b3076a411a02ec05d0b2601ec26f809500b201cc242806c80e701cc052409f8abe020a03dc05d00f601cc04f80df00ba025402c80d109122bdc0908af881a3025402e80df00f601640688af50ade0fb457c40a5814a27ea06fc1af00f601cc04a806d13e9)))) (q (q (ReplayFast.packedGroup 6 0x2567e683ac8123052c63e408f803a19840714073803a008c24382cd024a01ca03fc01d0cc23b940714073803a0bac2fe8ba106ae362c0fe81f1040600340398bd900ef31343b88c7280e70074243843880e312dc0b7406f835618e2036c01d0bfa12d425b8481030a0efc075406780fe0b32030cd350039017669180e28097047485b4049862e3ecc030821513f2434c073830a807f038401f4047803a405421c40458ae6007200fc1f91301007600b80ed003a007c02e804500ce046402481f30152012c194806d008e17d41b4828302ce01bc26f81790046050429a83231c36129410486e90f1e064c15b8f4101c2103420f406d803e01240f9804b00ba019c0548329023213ec093801d064605bc8528c41028201bc0bc818b00e6015c075810f022e06640cf8e1b1426266c10780dd067e026a024c1b3023100760ee801d03e6012c02e80910232007c0338045032a01b425b80490252011c196833080930e7c1f88eb70922066c793401d80ba07cc024801d00ba011200ec1dd003e017403881191c36082400e819280df0c8c00f8665011e01ca02fc1650351017602e84df0915017607681f50232163400f806d00be012c02e80a71c360ca4104806f1b560772037c0a70df21e54097402b82223b9200fc11901da007c68e804a803f03a4076801f030a025200fc0d10b1a008c0a0828100ee0a74371873b003e076c022401f81a21634177802302820a0403b829d0dba1c04054802b02ce0d74078808f01d2046427d80ed024e007c78d806f015e048c0c3402b804605041408077053a1b6c6a7808f01d20464076812700560c8c27d8603014a05bc09d81cd01d6043c09581991be6266c7b94077811e03a40768119024e037403b802b864600aa03bc0dd01a21634011814102ce01bc022801d81c20072037c08f01a2163417780e900de046427d80ed024e007c78d80d5066d00ae2f589c3027a046c08b832100ee384c72681990055034606880e900de3ab2074c0f30b1a03a4068c01701a103a601180ed028207cc025828101d103ce011814103ea012c1408017008a03a674f801c81ab02a4036811909f6049c1d98121015e03c46854081861203540834079823a015a032c27f0bea151a00bc48501e603a400b807903f21494242806505da0ed4233831d052101e600b8079225637da03ccd8b090a00740748483024210e46008065186e042460a80d30265005e24280e90906048421c8065089612cc235851b003a047c17680171b16365c10181d7186e02040b58078823f03a4259844b08d60ed400b831d0a0503a624280ed036e06b2032c48500ca03b2057c605208e010a047c08f0153029c2c680e8811f02a401181410966180c2588629011e07ec022408f815218a425986030962008c0a0858d01a207dc047404b83ca012a054c023015e046427d858d015207d42598185028203b4033804501d2012470d8329050208246d5863f0dee165c3a2811f0b0102be05481f50096008c0a0828100be029c194811901da024470d82091b5618fc3798134815312c40c280a9034a12dc036c08f0b1a01b2054c4b5030a07d425986310c52008c3018653064a0804054804b01a202442c780af0232081467787371ac2066c6f64205814e1bd43818dab06b6082412f8f16840318a42598603004612c42c68141008a03a40fdc06d03ef277c00e41a580be16340334187830e06640d241f581da07ce68e8118832f05bc02b818f032e44f20f7c47100ad07962c6804883bb008c0a041db8222118a0a5c14b0dad0766454864a83af2f6463982271899075660a8109186d03ce00b80f283a7008c4c441b198f206c20e8c58f11fd07360b7813b00ad020e1ec808283970f6c04141c787ba020a0e2c3c1010506fe1e88082836b10bc04141af87a6020a0d5c42d010506a624684dc834f123467c40578946015a0d2c4a700ad06862548056833f0f9c02b4117822e015a0ccc3e900ad065e2678056831f134c02b418b8982015a08ec11d00ad061e22c8056830b12bc02b41798956015a0b7c45300ad05b6243841280d700c40354169907605ba002c04f0009052e28582aa825f39dc0974141873a163405440b7816e074a004c0090b1104ee2688056827312dc7ad411b8236015a097c381025d04d63808dd2803b00743924071803a01c2097c01d0621049e00e88648243007445b40ed803a03b208cc01d063103ce00e8e2481e3007473840e9803a29fa068c01d157902be00e893e815300744cf40a7803a2962048c01d15b1023e00e8aca810300744ad4079803a2482036c01d161d019e00e8b1e80bf007456e404b803a28ca024c01d148d011e00e8a0e808b0074578403b86063d42016d02b00ad007e2268056803b007c016801d0c0a011401d879909f6019c0d58cab008601b40a54045803e00740bc82ae803b007c0168373008e005c00e801f005a1e6485284fb0756052a00ec2db00f2007402281350f5204648094047803e112c00e8c6b0092015c00f802d05ce0c5c1b987810eaa12cc3058f8701d213ec283848320aa03c423582a50f52011c7dd8e288093007c016801d0095011603c8210803b017c094801c803f01144e6801e808b01e402280af11a101160908f75024201e40538ae8803f01240478d650ef61b7400f80810242024402b80a9008a) (q (ReplayFast.packedGroup 6 0x18d41608163069a0c5c040403b803a0244011802d007a00ec00182e5005e0c9431a834d12e2028408e403b805e091c31a803b0006017c0b58d8b03f207fc11988df041a0424034405f803a00bc08786350006139c3a887411d06047402f403d805e007401680230122137c31a8003048e025c01e818502de015c50f831700bf0b941a6403d89be18d425b805f0079025e017801d00060b941b6403d805e302460c8109163230ea016c01d005e00f406e80230122137c31a80031e9a0b94052834d204a0db40c2811d062e31ac04e8a7b1fe6422c04b802c807b007400182e50046037404880a5030a00f4091812d0256033201ec023007a021c001809101ba02940c28033182e30ac0a480c707621ab435081010bea1dd425a816f00ad00f601780231fea3d3431a8c6b007a3372052c66312e20104050c5f5171d02760178c9e8123008c03f82cc810f00bc4b5896c808300bc0e1832b12e100ce00e82e501a611dc0f74031803a000c3118c95035e365c6474019805e1b12001c01d006600642ba80330006005c048401998fa00c400b80031912155c6658019039e052a019cd970063007461b80310046000c1238033073e362c0208bd9047604cc6e08ea7021e31cc2aa81fd0aea071c62681d90e3a1dac85a83fe80f7005c1db4033802e00c463e801d0006362c11d8ea70aea052a018c017003a00c40018023006611bc03d8c7d0d4e052a03dc2c316ee033c0c040338062008c019808d1bb501de00e8ddb0ae60234019c3cf002e3d32018c0231902014c03b803118fa362c6a6806b1bb607f41018bd903e230dc60a809d189a075c6398033001a050c11f8505038a0fe43b44031858600c45bb4077804632240d780f718f900c600e861b0a2e0292001c01d0046000c00b80311d4e18a4315814c80630074011800300ee0754600803d1b8231cc6c58bd91bb60274046801721ce033c22b80bf1e9a121c60a804f03e207f4043807b001a313463e8c8102fe141411f80310706071407c815280ef00740118003186e01ac60080170bfa121c0338d8b02d62f6411d862503e207f41018077001901ae065801721cd000e00e84871b1600740178bd921da3054027876102b231dc0ad8c87065e02cc83b8ea9185204fc0b680b1001a07c40f181e91912313463980a10d8e01ac12080030d02322c636814f0b6215242be8406816300bc8768c150ec2056463b832f016641dc7548c29018e04fc0588d47189902c615986a30e3102a60d5903e814f06e40ba81b901520b3204dcb110b1a2b32047c1ab14ed01fe243801c80eb0b9400e402f803a0bac01740739b920aba030c58b00e901760df8bfe805f026c017801d00c2026c0bb817302ce01cc02e808f00fe02c405381ab1c5212dc3a8806f0e6a163c07180d1020600ac0a588031165034604d817302ee018402e808f00fe02c405384b700de163c06840e380c23b94068c58d126605a455c40a7803a023c04d805d02f6018403f82e300e6008c0dc80d11dca029c39e88a303061b942c7806713ca0a7c50a893681a3007404d817b00c206e43308ea702ea04442ba8ac6814f026c0bd808f01a2026c0bd80a70046018407140b1811e026c0bd80a70046018405881b91f96233c2c280e380ce31f407b8c008163026c02e806100fe023c0b380730356139c3a8873509363f5c01588b8815f12d425b8079830a01e2047c01d00c2023c579805d05c627c42fa809b0cc205ec55d81b9014e0c74753803900fe12dc5c78c87064a11dc1bb81eb1a7d01fe0bb817b00fd023e04d805d003a05ec171817702ce01cc03f80af011e28447f788da815f0184039802314022b24466827f01d902a60338dd6811f01cc71484c30ea2038439a802b116901fe18e8185023a065c19982170615017604d816700ba02a4057807f01d2023c2c6801d00c2162c3fd8ab6811f026c0b3806101d22aec094843080ff02a402e809b02f6059c04788b500c222fc451811109ce1d4439a807e811f007404d817b0b1a35dc0478803096e228c31c88b280bb03ac05480610136059c039805d147629240268751226a28d202ec061098e017400e40a9813605ec058809b02f602a404d817b119a03462c688ae8153007433080a8815f02bc2c680d1013605ec0b3801d0cc2038c05880a9115d038e00e866101e203a41ff80e3111903c600e80610cc2289c4f080e38272038a074c01d00e6198407084c301c502be057859701a2018403980e9116a28c455d89e9009a17d4196834e81d301cc1a38061013605ec01180e903722334076c0670222375a074c0af0b2e034404d816700c200e42738751011e1cd43a7802b0bea27c202ec0730cc2038402e40a98152038a068c0eb00e603a4030808f1d3e131a057c0d1015e03ae46d858d117102be0688061015e131c03980e901c205d46eb40e9850209fc4e440af803a03440578575003a01840398661141201d47f780e281a3007405780a7013605ec0b3806101a2039c7c980e901d606e45738ae90b3206ac64540eb80e601343a8911f09ca12dc04740e981a2018404d817b02ce01cc2c5808f068e03a40548e9f027227c2074c5911461039e2ba801c81ab3f8454240d1803a02bc2ba8d76815f3a8400e40a980e6008c03080671a4606e2053c09b02f610e204dc01d0cc20c741bf82031d4d) (ReplayFast.packedGroup 6 0x1c0c36e87730e3e0a747b080c5006a068c35c8161070e020a01dc35d06b6050c08640138cfa1bac3ca87030c7a0d74009835a805313d413f832b0be6019415a8a43028e1bb4375875d0e0614cc1ad80530219009e13f878f0f221e5436e86eb0e0e0a748558a4a800707fc001401f83f2000a00ec0890005006600180190076000c15780f50262007a00cc0030076005c051400f821e124c08e400d92ee02c419589b8801701d400140098006142c03a81b08007002c08080e700f6005c004800b00fe03a4001801911450026005807f0202002401180e90006003400790e703e20b2a007c05d17f90036005810103fa080c6c5802300ee07c4007800c801701fc0058017008a362c004801d11c604e2005c0090046005c0058d8b03fa44ac00e86290c56033200cc02300ce10e406d800301c20352005c0270bba00a402a82031b16002c00481f101ce003485483c5020a047c099803d062e049c0658ee91aea006201ecd8b0406005c011811f029a1ac44548047003300f400c800280ab0024079802300d60b52014cd8b002e0024011801d0c5218ac49d8138804f362c00b8009004600a416590e7004e005c07383b700520034101800b007a31c402a8c6e807b00f46258c4900ab06fc076403d847e362c00482b11d961b0434186c717aa2f4c0df83c9000602ac5ee400f80120ac45fd800f0eda2fd2014c1f11b16005c0048023003a02e487381388017002c23d8009072e42a41e7808d1b16376c0f8802782720072005c46f001202e408380c3051e04dc23d80170012024c04c808d01f2052c1678d8b1bb607a40f88011043600a477481cf0015006663781bf18e1002e1db84390016000c04e80d8801700241588c1317fa2f4c07e8c34801301fc00480d30046047c0358084801300240058f1f00a9002e00480e7001602dc001400b801600240738027020201fc050805f003201640d5803c80330024073802701e2020400b80e30046024400c80b0801700240de80e70015017e05981ab017d002e00b800a804f005c00480271e3e039c27c81890015009e004807f0046009c00b8055033606dc02f808711ae2bbc50589b501de2c32043c05f00fe0744011832b03760b3409f80871a15017e00480e702022592013c02700bd027e0268701012b1d44045c7390b7a381a02fc00901ce040405440558012039c00b80550a4a415c0ef808b1dd1009e2f9802700b3002407381010b32027c64689bb025613ec02c812d2041009e0118009002e01fc013889113e225dc500804d00da1d4468740278656009c01182cd00be091a013c0e701e2020400b80bb00da06e4466801981c20f1c01340099aee01fc0538543014e00640048017012a008c0b5806d09ca1d4439a80c100de27bc50280b512e9030601189f112ee281c05ac1751d49029e00c8009012a17d419580b500bf05ac0368e3a803301fc02f8009012a01b400c8039819e031a00cc06f0031002600b80a901ee03ac060807f00460024076810311460454053803913be2aea081c02303560b340dc858b0a86232c03383c6801302a404a80f701d6008c0b7813b0206045c24083bf171a030c00481a105260c02053c023059a2804585827f014e2332074ce4b0156045a072c69901c902a603f809b087202a400140c180fe03a406080c7035603b621c800281d3162c067c591019d02ee13f832b1ff63a7426b8a42812b02d40768045010218ac314807f020210e406d8003007206ac04a8acf019e20bc4f4832b04fe005c1db8789157631d46eb8073023203747db80ba81b7008c21c8125000502d603f911e80e302d4687406d80e201b206cc937035624f2050c0a1035603a204ec111007206e202fc05f0b160302043c2cd035626d2021c1190139009606d80d9008500860438dad0149006e01280210036327410c8582812b02a404d405581ce0252017c02f03a5007602a801c829f405400e40ad815a00720a5c02f08210526017816d0039028e051801c828300bc4a0413f805e092a09ec02f0b6104e60178934826b00bc443412f805e079a096c02f051504ae6bc801c825300bc3c64127805e0bf2091c02f137d0486851801c823f00bc876411b805e1d8208cc02f2049045e7b1801c820f3df400e41039e220072080cce9003903e6017832e81ef196400e40f38bfe0072078c5fd003903b62fd801c81d717e400e40e9805e29c2071c02f038503460178810819f00bc52b40cb805e0d42063c02f14f103060178a6e817f00bc44e40b3805e2262058c02f13150296017898c814300bc53e4097805e2742048c02f13a50226311801c8103189400e4069805e247a02fc02f14e5015e01789d6807b00bc53a403b8c42007201bc02f143900ce2c689e08063007400182e5005b00b401180910062010404380330ea21cd401d832b005e137c18b896f005605bc01b403b810e00bc26f8983005605bc0178317006f061408e8a1f00ad00ce0488023005a00c404384e709c6059c25b810a806300c401d802d004602446028c17048e00bc02780c109be000c0848c391b2e07e40f68761191e313c633815b02aa05fc01b8c9318561ab425b83b0806300ec011803302ae2284043847b00623242019c03b00460244019803d010e034c450808902b900f623b8c928067000c25b8185006500ee01780030076))) (q (q (ReplayFast.packedGroup 5 0x24052807f059a06ac21c80308013008c3bf8005802e004407180050016002402d80968023005c008801b02d6391400a8005001627c44e28071098605bc057401b802a01fc002800b1401005603f8015000a163c2c5800b13fe04ac47e4015800a004e00b800b00261c0402680328027005c2c6800b13c2013404a4011802e0014001807f0022002c4f98a11013e280a008c0050006002c02b4005802e0014071827f1bae0e7c0398e17025e00e2002c017000a0044517807f0371004600b8003000a33dc36e87010dc61d54579807f011606e2002ccf70dba1c0436d8caf04fe000c03f80050026026c7a0832b1eae0042009c16b007d00460778ac88007005c0018011029242541db801f2109004600880ad001603dc075813b023a04a2008c017015a000c07b80eb143600440d383b7086a0d0c0318db109f6386406f4011802e03ac1de84fb0049000e00f8d8b00060044039400782d60d7c703400582223fb2000c0050002002c09581e0800b000400585990012281a000c023000a00042cc80b0800b00040118247065601fc166812514ed000600380150a6214ac02880050002166c2cc859d0be60cac0098a4b00761c0438186dd0e3e3d842898082802b0014000827f0b3616642ce800719ce143c01440078002166406740058b2600062cc8001018e039c00085990b2e430c10480050db6353c1798037003613ec70980d10736062407880bc800b3d840cd80e71bed000600080e7000a09fc36d8cef0dce0114673400594523d82000c00104fe17cc003803d00a214bc0e4852b0a6200d4525804519de1c7c3af8f6119ee06740238e9d002a054406480ff000a1a7c22380e4802b3a7425a8f61033a0324221900300f2112400a85950e220ebc0414047800200f40228cef1f1501162f9859d0b360004028852f006a292c298852b065609fc2cc87030f220d741ad8e0b028e098c2ca822905361b8436d87210b9603240af8d0702e2072a01ac32b006900f6195827f19ce00d637486eb0dba1c0c7b44007800209fc2cc803519ce001c5204035865609fc2cd859d0be614bc01e86f50de633bc375870114960d746b18034807b17cc2ce859b00020144297803d0b320644520403d84fe0a6c06b87771ff6369436d814704c6353c2e580c902be05ac0c6848f088a355c00b8a36806b0cac13f86f50de633bc3af870119ee03141ae817d06b5001e37486eb0dba1bcc38181c08003166400080c7025601a2000c27f0b3216742f9832b006a013c000800700fa0ae43bb86eb03461c0c35e826906b500d62cc832b04fe166c2ce85f30026339c525852f039214ac298803b0e02) (ReplayFast.packedGroup 4 0x92406b807f02fe019c0a281b51a15003e00b8005000e038407186eb0e06341c03f8066801b005c0048007000a0384071807f002e023c0334009802e001c00280e101c6000c091832b13e2053c00b80e101c6004c03340078006001c005800d002e003c03f82cd0006001c00581ab09ce1d443ac8707003e1cd41928021002a029476888ef001200ac008400f80fe0b34001800700160054002802101ba059c0b5810b014a0b3425b80b1035601bc7f1802f073e05d47998134800f01fc00d82b100060b3400781670032010c09e8141000e26e405889b50bea0004480901700da25fc0ab88a0800f005c0d5802d192e325400380a4801f005c166801b0562000c007816b01620094052400f802e0b3400d8003000a03746c58133021e00a44dc89a50162003c378897e8053006c00182cd035600a468580a48053005c16681ab0562007a00dc0030036002c4bb8979002e0b34012c1ab003f10e4016401b8242002c46e858f12ed005600b8041134d004681a89a08013005c18a8185009604742ef829500f23fcc0c7811a800f16e42db8006800b0014011800902561a6a004c0050022008c00481128023002401180050b163bc2004c023000a0024008807f002e0b340d5816b1c0e1d443ac87350e0e3b44472890908c5004600b80050006)) (q (ReplayFast.packedGroup 2 0xc94091800d1ec21b8c36e87550e02022a006c017000a0384071816b00062bcc0cd81ab09ce1d6438380491da2252a004c017000a001c07080e300fe019c0b58003000227cc13f8af30dbe066c6fb80608003005c003800501c2038c004800d13e209fc0138f410bea3424000840d001e292c15a810901f6) (ReplayFast.packedGroup 1 0x1d0006000463f4003825635dc000c0230016005c002800701c2000c00089f315e6038c03f80670012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22615 : (runProg 6 (evenMask 217) (s22615,get4 s22615 0) p22615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h68 h76 h78 h84 h100 h102 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4411 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1014 84),(R Z5491 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1986 7),(R Z7132 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z309 7),(R Z4782 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1242 57),(R Z5651 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2241 107),(R Z7749 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3372⟩,⟨⟨(R Z519 u43 43),(R Z5219 u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1485,(R Z5829 u120 120),Z1485,Z1485⟩,(R u121 (R u117 Z2544 117) 121),Z3615⟩,⟨⟨(R u1 Z817 1),Z5339,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z6890,Z1659,Z1659⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3863⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4504 u100 100) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R Z5527 u100 100),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z7322 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u7 Z337 7),(R (R Z4839 u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5691 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2342 u125 125),Z3425⟩,⟨⟨Z651,Z5245,Z651,Z651⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6046,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2610,Z3656⟩,⟨⟨Z884,(R Z5372 u102 102),Z884,Z884⟩,⟨Z1714,Z6921,Z1714,Z1714⟩,(R Z2849 u53 53),(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4623,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1137 7),(R Z5574 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z7502 u28 28),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,Z3242⟩,⟨⟨(R u1 Z389 1),(R Z4876 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R Z5726 u102 102),Z1373,Z1373⟩,(R u107 Z2428 107),Z3500⟩,⟨⟨(R u7 Z707 7),(R Z5267 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1592,Z6354,Z1592,Z1592⟩,Z2652,Z3735⟩,⟨⟨Z909,Z5423,Z909,Z909⟩,⟨Z1771,Z6969,Z1771,Z1771⟩,(R u57 Z2940 57),Z4228⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4684 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1184,Z5615,Z1184,Z1184⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7594 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u126 Z3303 126)⟩,⟨⟨Z456,(R Z5196 u100 100),Z456,Z456⟩,⟨(R u84 Z1425 84),(R Z5765 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2463,Z3568⟩,⟨⟨(R u71 Z746 71),Z5302,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6542 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2674,Z3799⟩,⟨⟨(R u84 Z998 84),(R Z5454 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1893,Z7016,Z1893,Z1893⟩,(R (R u121 Z2964 121) u125 125),Z4311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4440,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z5498,Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z7164,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z320 71),(R Z4794 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R (R Z5657 u100 100) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2280 108),(R Z7761 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3378⟩,⟨⟨Z547,(R Z5224 u102 102),Z547,Z547⟩,⟨(R Z1496 u125 125),Z5837,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u121 (R u117 Z2551 117) 121),Z3620⟩,⟨⟨(R u65 Z843 65),Z5347,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z6894,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u117 Z2771 117) u125 125),Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4531 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u54 Z1089 54),(R Z5534 u102 102),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2042,(R Z7357 u28 28),Z2042,Z2042⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1336,(R Z5696 u100 100),Z1336,Z1336⟩,(R Z2347 u125 125),Z3433⟩,⟨⟨(R u78 Z682 78),(R Z5252 u100 100),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1557,(R Z6062 u28 28),Z1557,Z1557⟩,Z2619,Z3689⟩,⟨⟨(R u84 Z892 84),(R Z5394 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1726,Z6925,Z1726,Z1726⟩,(R u117 Z2865 117),(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4640 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5585 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),(R Z7523 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3254⟩,⟨⟨(R u1 Z402 1),(R Z4882 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1379,(R (R Z5735 u102 102) u120 120),Z1379,Z1379⟩,(R u107 Z2433 107),Z3506⟩,⟨⟨(R u7 Z716 7),Z5275,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1598,Z6382,Z1598,Z1598⟩,Z2658,Z3754⟩,⟨⟨Z932,Z5430,Z932,Z932⟩,⟨(R Z1791 u43 43),Z6975,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2947 57),Z4248⟩⟩,⟨⟨⟨Z247,(R Z4699 u120 120),Z247,Z247⟩,⟨(R Z1205 u20 20),Z5627,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2177 108),(R Z7633 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3319⟩,⟨⟨(R u78 Z472 78),Z5202,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1435 84),(R Z5776 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u108 Z2485 108),Z3574⟩,⟨⟨Z768,(R Z5311 u120 120),Z768,Z768⟩,⟨Z1642,(R Z6566 u28 28),Z1642,Z1642⟩,Z2683,Z3823⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),(R (R Z5461 u102 102) u120 120),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R u117 Z1914 117),Z7024,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 (R u121 Z2998 121) 126),Z4331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4460 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,(R Z5507 u120 120),Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z7227,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z325 71),(R (R Z4810 u76 76) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z5667 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7777,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3385⟩,⟨⟨(R Z620 u14 14),(R Z5232 u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1530 126),(R Z5851 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2576,Z3641⟩,⟨⟨(R u65 Z851 65),(R Z5358 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z6899,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 (R u54 Z2789 54) 62),Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4547 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u118 118),(R (R Z5539 u102 102) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2052,Z7391,Z2052,Z2052⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z4853 u76 76) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R Z5705 u100 100) u120 120),Z1341,Z1341⟩,(R u126 (R u78 Z2390 78) 126),Z3447⟩,⟨⟨(R u78 Z693 78),(R Z5257 u100 100),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1580,(R Z6130 u28 28),Z1580,Z1580⟩,Z2632,Z3696⟩,⟨⟨Z899,(R Z5405 u120 120),Z899,Z899⟩,⟨Z1738,Z6931,Z1738,Z1738⟩,(R Z2876 u120 120),Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4648,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5595 u100 100) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z7567,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u65 Z422 65),(R (R Z4891 u76 76) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z5741 u102 102),Z1389,Z1389⟩,(R u107 Z2439 107),Z3524⟩,⟨⟨(R u7 Z723 7),Z5287,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1603,Z6418,Z1603,Z1603⟩,Z2663,Z3759⟩,⟨⟨(R Z942 u20 20),Z5437,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1819,Z6983,Z1819,Z1819⟩,(R u121 Z2952 121),(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z4727 u120 120),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1213 84),Z5633,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7690 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3325⟩,⟨⟨(R u78 Z484 78),Z5208,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1461,(R Z5786 u120 120),Z1461,Z1461⟩,(R u108 Z2499 108),Z3589⟩,⟨⟨(R Z782 u14 14),Z5317,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1651,Z6682,Z1651,Z1651⟩,(R u84 Z2696 84),Z3833⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),(R Z5470 u120 120),(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R u54 Z1930 54),Z7083,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u57 Z3022 57),(R Z4359 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4492 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),Z5511,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2018 71),Z7284,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3104⟩,⟨⟨(R u71 Z332 71),(R Z4831 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,(R Z5686 u100 100),Z1288,Z1288⟩,⟨(R Z2321 u61 61),Z7810,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3413⟩,⟨⟨(R u78 Z631 78),Z5237,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 Z1539 126),(R Z5861 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2596,Z3647⟩,⟨⟨Z859,(R Z5366 u102 102),Z859,Z859⟩,⟨(R u65 Z1703 65),Z6906,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2830,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4579 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1128 u118 118),(R Z5548 u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z7456,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z4858 u76 76) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R Z5712 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2409,Z3488⟩,⟨⟨(R u78 Z702 78),(R Z5262 u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1586,(R Z6194 u28 28),Z1586,Z1586⟩,Z2644,Z3712⟩,⟨⟨(R u84 Z904 84),(R Z5416 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6959,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2885,(R Z4212 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4667,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5606 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z7589 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z4901 u76 76) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R (R Z5750 u102 102) u120 120),Z1393,Z1393⟩,(R u107 Z2444 107),Z3550⟩,⟨⟨(R u71 Z739 71),(R Z5295 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,Z6502,Z1614,Z1614⟩,Z2668,Z3764⟩,⟨⟨(R u84 Z948 84),(R (R Z5443 u100 100) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z6996 u28 28),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,(R u121 Z2957 121),Z4283⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4774 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1225 84),(R Z5640 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7739 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3333⟩,⟨⟨Z496,Z5212,Z496,Z496⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5820 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2535 121),Z3596⟩,⟨⟨(R u78 Z799 78),Z5326,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1655,Z6886,Z1655,Z1655⟩,(R u117 Z2757 117),Z3858⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),Z5483,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R u54 Z1943 54),Z7107,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u121 Z3045 121),Z4383⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4416,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R u68 Z1015 68) 84),Z5493,(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨(R u7 Z1987 7),(R Z7135 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u7 Z310 7),(R Z4783 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1248 57),Z5652,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7752 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3373⟩,⟨⟨(R u107 Z535 107),Z5221,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1487,Z5831,Z1487,Z1487⟩,(R u121 Z2547 121),Z3616⟩,⟨⟨(R u1 Z823 1),(R Z5341 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z6891 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3864⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4515 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R (R Z5529 u100 100) u120 120),Z1082,Z1082⟩,⟨Z2024,Z7338,Z2024,Z2024⟩,(R u108 Z3117 108)⟩,⟨⟨(R u7 Z338 7),(R (R Z4842 u76 76) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1317,(R Z5692 u100 100),Z1317,Z1317⟩,(R Z2344 u125 125),Z3427⟩,⟨⟨(R u78 Z679 78),Z5246,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6050,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R Z2611 u118 118),Z3661⟩,⟨⟨(R Z887 u20 20),Z5376,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1720,(R Z6922 u28 28),Z1720,Z1720⟩,(R u117 Z2862 117),(R Z4025 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4627,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),Z5576,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z7503,Z2083,Z2083⟩,Z3243⟩,⟨⟨(R u1 Z392 1),(R Z4877 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R (R Z5729 u102 102) u120 120),Z1375,Z1375⟩,Z2429,Z3501⟩,⟨⟨(R u7 Z710 7),Z5269,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1594,Z6358,Z1594,Z1594⟩,Z2655,Z3737⟩,⟨⟨Z910,Z5425,Z910,Z910⟩,⟨(R Z1787 u43 43),Z6970,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z2941 57),Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4687,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1196,Z5616,Z1196,Z1196⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7595 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u126 Z3306 126)⟩,⟨⟨Z460,(R Z5197 u102 102),Z460,Z460⟩,⟨Z1427,Z5767,Z1427,Z1427⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3569⟩,⟨⟨(R u71 Z748 71),(R Z5304 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1635,(R Z6550 u28 28),Z1635,Z1635⟩,Z2677,Z3800⟩,⟨⟨(R u84 (R u68 Z999 68) 84),(R Z5456 u102 102),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R Z1894 u53 53),Z7020,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 (R u121 Z2992 121) 126),Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4443,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R Z5500 u120 120),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z7203,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4796 u76 76) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5660 u100 100) u102 102) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7762 u28 28),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3380⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5225,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1497 u125 125),(R Z5840 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2560,Z3632⟩,⟨⟨(R u65 Z845 65),(R Z5349 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z6895,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u54 Z2783 54) 62),Z3880⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4535 u102 102),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1103,(R Z5535 u102 102),Z1103,Z1103⟩,⟨Z2044,Z7365,Z2044,Z2044⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4849 u76 76) u102 102),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1337,(R (R Z5699 u100 100) u120 120),Z1337,Z1337⟩,(R u126 Z2377 126),Z3439⟩,⟨⟨(R u78 Z683 78),(R Z5253 u100 100),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1560,Z6094,Z1560,Z1560⟩,Z2620,Z3690⟩,⟨⟨(R u84 Z894 84),Z5396,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1729,Z6926,Z1729,Z1729⟩,(R u117 Z2866 117),Z4191⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z5586,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7524 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3255⟩,⟨⟨(R u65 Z415 65),(R Z4883 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R Z5736 u102 102),Z1384,Z1384⟩,Z2435,Z3517⟩,⟨⟨(R u7 Z719 7),Z5276,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,Z6394,Z1600,Z1600⟩,Z2659,Z3756⟩,⟨⟨(R Z938 u20 20),(R Z5431 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1805 107),Z6976,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4255⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4700 u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1207 u20 20),(R Z5629 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2187,Z7634,Z2187,Z2187⟩,Z3321⟩,⟨⟨(R u78 Z473 78),(R Z5205 u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1438 84),Z5777,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u108 Z2486 108),Z3575⟩,⟨⟨Z777,Z5313,Z777,Z777⟩,⟨Z1646,Z6602,Z1646,Z1646⟩,(R Z2689 u20 20),Z3824⟩,⟨⟨(R u84 Z1003 84),(R Z5463 u102 102),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1919 u102 102),Z7025,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3018,Z4339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4467,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1056 117),Z5508,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),(R Z7249 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4815 u76 76) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R (R Z5669 u100 100) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7788,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3386⟩,⟨⟨(R Z621 u14 14),Z5234,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 Z1533 126),(R Z5854 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u54 Z2579 54),Z3642⟩,⟨⟨(R u65 Z853 65),(R (R Z5360 u100 100) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z6900,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u54 Z2790 54) 62),Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4551 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1125 u118 118),(R Z5540 u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2053,(R Z7413 u28 28),Z2053,Z2053⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4854 u76 76) u102 102),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1358,(R (R Z5706 u100 100) u120 120),Z1358,Z1358⟩,(R u126 (R u78 Z2393 78) 126),Z3469⟩,⟨⟨(R u78 Z699 78),(R Z5258 u102 102),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1581,Z6138,Z1581,Z1581⟩,Z2637,Z3707⟩,⟨⟨(R u84 Z901 84),Z5407,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1746,Z6940,Z1746,Z1746⟩,(R u54 Z2881 54),Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5597 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7568 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u65 Z424 65),(R Z4892 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5742 u102 102),Z1390,Z1390⟩,(R u107 Z2440 107),Z3545⟩,⟨⟨(R u7 Z725 7),(R Z5289 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1604,Z6442,Z1604,Z1604⟩,Z2665,Z3760⟩,⟨⟨Z943,(R Z5440 u120 120),Z943,Z943⟩,⟨Z1821,(R Z6993 u28 28),Z1821,Z1821⟩,(R u121 Z2953 121),(R Z4268 u100 100)⟩⟩,⟨⟨⟨Z285,(R Z4769 u76 76),Z285,Z285⟩,⟨(R u84 Z1219 84),(R Z5635 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7692 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3326⟩,⟨⟨(R u78 Z485 78),Z5209,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5787 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2504,Z3591⟩,⟨⟨(R u78 Z787 78),Z5321,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1652,Z6710,Z1652,Z1652⟩,(R u84 Z2701 84),Z3835⟩,⟨⟨(R u84 Z1007 84),Z5472,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,Z7084,Z1931,Z1931⟩,(R u57 Z3029 57),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4496 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,Z5515,Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z7295,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4832 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5687 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z7818,Z2334,Z2334⟩,Z3415⟩,⟨⟨(R u78 Z632 78),Z5239,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 Z1541 126),(R Z5866 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2602,Z3649⟩,⟨⟨Z864,(R Z5367 u102 102),Z864,Z864⟩,⟨(R u65 Z1704 65),Z6911,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2842,(R (R Z4007 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4584,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,Z5550,Z1129,Z1129⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z7480,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4860 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1368,(R (R Z5714 u102 102) u120 120),Z1368,Z1368⟩,Z2411,Z3489⟩,⟨⟨(R u78 Z703 78),(R Z5263 u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1588,Z6226,Z1588,Z1588⟩,Z2645,Z3713⟩,⟨⟨(R u84 Z905 84),(R Z5419 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6961 u28 28),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2888,Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4671,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5607 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z7590 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z4902 u76 76) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1421,(R (R Z5751 u102 102) u120 120),Z1421,Z1421⟩,(R u107 Z2446 107),Z3563⟩,⟨⟨(R u71 Z740 71),Z5296,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6526,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2669,Z3776⟩,⟨⟨(R u84 Z950 84),(R Z5449 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z6999 u28 28),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,(R u121 Z2961 121),Z4291⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4776 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1232 u120 120),Z5642,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7742 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3337⟩,⟨⟨Z499,Z5214,Z499,Z499⟩,⟨(R Z1473 u61 61),Z5822,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u121 (R u117 Z2538 117) 121),Z3612⟩,⟨⟨(R u78 Z800 78),Z5327,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1656,Z6887,Z1656,Z1656⟩,(R u117 Z2758 117),Z3859⟩,⟨⟨(R u84 Z1011 84),(R Z5485 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1946 u46 46),(R Z7118 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z3046 121),Z4384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4419,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 (R u68 Z1016 68) 84),Z5494,(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨(R u7 Z1990 7),Z7140,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4788 u76 76) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1265 121),(R (R Z5653 u100 100) u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7753 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3375⟩,⟨⟨(R u107 Z538 107),Z5222,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1490,(R Z5835 u120 120),Z1490,Z1490⟩,(R u121 Z2548 121),Z3618⟩,⟨⟨(R u1 Z825 1),Z5344,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),Z6892,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4523 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u54 Z1083 54),(R Z5531 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2035,Z7340,Z2035,Z2035⟩,Z3119⟩,⟨⟨(R u7 Z342 7),(R (R Z4843 u76 76) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1322,(R Z5693 u100 100),Z1322,Z1322⟩,(R Z2345 u125 125),Z3428⟩,⟨⟨(R u78 Z680 78),(R (R Z5247 u100 100) u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,(R Z2612 u118 118),Z3663⟩,⟨⟨(R Z888 u20 20),(R Z5379 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1723,Z6923,Z1723,Z1723⟩,(R u117 Z2863 117),(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z5578 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z7512 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3245⟩,⟨⟨(R u1 Z396 1),(R Z4878 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1376,(R Z5730 u102 102),Z1376,Z1376⟩,Z2430,Z3503⟩,⟨⟨(R u7 Z713 7),Z5271,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,(R Z6362 u28 28),Z1595,Z1595⟩,Z2656,Z3739⟩,⟨⟨Z915,(R Z5428 u120 120),Z915,Z915⟩,⟨Z1788,(R Z6972 u28 28),Z1788,Z1788⟩,(R u57 Z2945 57),Z4232⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4688,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,Z5625,Z1197,Z1197⟩,⟨(R u108 Z2164 108),(R Z7596 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z462 u14 14),Z5198,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1429 84),(R Z5771 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3570⟩,⟨⟨(R u71 Z751 71),Z5306,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1638,(R Z6558 u28 28),Z1638,Z1638⟩,Z2678,Z3818⟩,⟨⟨(R u84 Z1000 84),(R Z5457 u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u117 Z1909 117),Z7021,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 (R u121 Z2996 121) 126),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4447,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1046 u53 53),Z5502,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),Z7204,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071⟩,⟨⟨(R u71 Z322 71),(R (R Z4802 u76 76) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),(R (R Z5661 u100 100) u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,(R Z7768 u28 28),Z2295,Z2295⟩,Z3382⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z5227,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R Z1498 u125 125),(R Z5844 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u54 Z2567 54),Z3633⟩,⟨⟨(R u65 Z847 65),Z5351,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z6896,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u54 Z2786 54) 62),Z3881⟩⟩,⟨⟨⟨Z35,(R (R Z4543 u102 102) u120 120),Z35,Z35⟩,⟨Z1105,(R Z5536 u102 102),Z1105,Z1105⟩,⟨Z2047,Z7383,Z2047,Z2047⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z4851 u76 76) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1339,(R Z5700 u100 100),Z1339,Z1339⟩,(R u126 Z2380 126),Z3445⟩,⟨⟨(R u78 Z684 78),(R (R Z5255 u100 100) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1566,Z6114,Z1566,Z1566⟩,Z2623,Z3691⟩,⟨⟨Z895,Z5398,Z895,Z895⟩,⟨Z1735,Z6929,Z1735,Z1735⟩,Z2868,Z4192⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R (R Z5587 u100 100) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z7526 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3257⟩,⟨⟨(R u65 Z418 65),(R (R Z4886 u76 76) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z5737 u102 102),Z1386,Z1386⟩,Z2437,Z3519⟩,⟨⟨(R u7 Z720 7),Z5285,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1601,Z6406,Z1601,Z1601⟩,Z2660,Z3757⟩,⟨⟨(R Z940 u20 20),(R Z5432 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z1808 107),Z6980,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z2949 121),Z4259⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4723 u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1209 84),Z5631,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7647 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3322⟩,⟨⟨Z476,Z5206,Z476,Z476⟩,⟨(R Z1443 u76 76),Z5778,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u108 Z2487 108),Z3577⟩,⟨⟨Z778,Z5314,Z778,Z778⟩,⟨Z1649,Z6622,Z1649,Z1649⟩,(R Z2690 u20 20),Z3825⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),Z5467,(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨Z1925,Z7026,Z1925,Z1925⟩,(R u57 Z3019 57),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4471 u100 100) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R Z5509 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2013 71),(R Z7252 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z4823 u76 76) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R Z5682 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7789,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3388⟩,⟨⟨(R u78 Z628 78),(R Z5235 u100 100),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u126 Z1535 126),Z5855,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2584 u58 58),Z3644⟩,⟨⟨(R u65 Z854 65),(R Z5363 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z6903,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u54 Z2792 54) 62),Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4559,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1126 u118 118),(R Z5541 u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2054,(R Z7445 u28 28),Z2054,Z2054⟩,Z3211⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R Z4856 u76 76) u102 102) u120 120),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1363 u28 28),(R Z5710 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2401,Z3470⟩,⟨⟨(R u78 Z700 78),(R Z5260 u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1583,Z6162,Z1583,Z1583⟩,Z2640,Z3708⟩,⟨⟨(R u84 Z902 84),(R Z5409 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1758,(R Z6949 u28 28),Z1758,Z1758⟩,(R u54 Z2882 54),Z4200⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),Z4652,(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100)⟩,⟨(R u71 Z1167 71),(R Z5602 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7578 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u65 Z427 65),(R Z4893 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R (R Z5744 u102 102) u120 120),Z1391,Z1391⟩,Z2441,Z3546⟩,⟨⟨(R u71 Z733 71),Z5291,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1605,Z6450,Z1605,Z1605⟩,Z2666,Z3762⟩,⟨⟨(R u84 Z944 84),Z5441,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1824,(R Z6994 u28 28),Z1824,Z1824⟩,(R u121 Z2955 121),(R Z4271 u102 102)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4771 u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1220 84),Z5637,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7733 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3327⟩,⟨⟨Z486,(R Z5210 u100 100),Z486,Z486⟩,⟨(R (R Z1470 u30 30) u61 61),Z5817,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z2509 57),Z3593⟩,⟨⟨(R u78 Z788 78),Z5322,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1653,Z6884,Z1653,Z1653⟩,(R u84 Z2707 84),Z3837⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),Z5481,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨Z1937,(R Z7085 u28 28),Z1937,Z1937⟩,(R u57 Z3031 57),Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4501 u100 100) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R Z5518 u120 120),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z7308,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u108 Z3114 108)⟩,⟨⟨Z334,(R (R Z4835 u76 76) u120 120),Z334,Z334⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5688 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z7820,Z2336,Z2336⟩,Z3422⟩,⟨⟨(R u78 Z635 78),Z5241,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5867 u120 120),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R Z2607 u118 118),Z3653⟩,⟨⟨Z881,(R (R Z5370 u102 102) u120 120),Z881,Z881⟩,⟨Z1706,Z6918,Z1706,Z1706⟩,Z2843,(R Z4017 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4587,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1132 7),(R Z5563 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2080 u102 102) u120 120),Z7489,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4862 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,(R Z5715 u102 102),Z1369,Z1369⟩,(R Z2423 u43 43),Z3491⟩,⟨⟨(R u78 Z704 78),(R (R Z5265 u102 102) u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1589,(R Z6310 u28 28),Z1589,Z1589⟩,Z2647,Z3715⟩,⟨⟨(R u84 Z906 84),(R Z5420 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1762 u100 100),Z6964,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u54 Z2894 54),Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4676,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z5611,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z7591 u28 28),Z2136,Z2136⟩,(R u126 Z3294 126)⟩,⟨⟨Z440,Z5193,Z440,Z440⟩,⟨(R u84 Z1422 84),(R Z5752 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2451,Z3564⟩,⟨⟨(R u71 Z742 71),(R Z5300 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6534 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2671,Z3789⟩,⟨⟨(R u84 Z952 84),(R (R Z5451 u100 100) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z7000 u28 28),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,(R u121 Z2962 121),(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4778 u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1235,(R Z5644 u120 120),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7743 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3339⟩,⟨⟨Z514,Z5215,Z514,Z514⟩,⟨Z1476,(R Z5825 u120 120),Z1476,Z1476⟩,(R u121 Z2541 121),Z3613⟩,⟨⟨(R Z809 u76 76),Z5335,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1657,Z6888,Z1657,Z1657⟩,(R u117 Z2761 117),Z3860⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),Z5487,(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨(R u7 Z1981 7),(R Z7129 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 (R u107 Z3047 107) 121),Z4391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4427 u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1018 84),(R Z5496 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1992 7),Z7158,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z318 71),(R Z4793 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1268 121),(R (R Z5655 u100 100) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7760 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3376⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5223 u100 100),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1495 u125 125),(R Z5836 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u121 (R u117 Z2550 117) 121),Z3619⟩,⟨⟨(R u65 Z840 65),Z5346,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1668 1),Z6893,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4527 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z5532 u102 102),Z1088,Z1088⟩,⟨Z2041,Z7348,Z2041,Z2041⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z343 7),(R (R Z4844 u76 76) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1328,(R (R Z5695 u100 100) u120 120),Z1328,Z1328⟩,(R Z2346 u125 125),Z3430⟩,⟨⟨(R u78 Z681 78),(R Z5248 u100 100),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1554,Z6058,Z1554,Z1554⟩,Z2613,Z3675⟩,⟨⟨(R u84 Z891 84),Z5381,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1724,Z6924,Z1724,Z1724⟩,(R u117 Z2864 117),(R (R Z4039 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4639 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5584 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),Z7513,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3246⟩,⟨⟨(R u1 Z398 1),(R (R Z4880 u76 76) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R Z5732 u102 102),Z1378,Z1378⟩,Z2431,Z3505⟩,⟨⟨(R u7 Z714 7),(R Z5274 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1597,Z6370,Z1597,Z1597⟩,Z2657,Z3741⟩,⟨⟨Z917,Z5429,Z917,Z917⟩,⟨(R Z1790 u43 43),Z6973,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2946 57),(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4691,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),Z5626,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2173 108),Z7600,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3317⟩,⟨⟨(R Z465 u14 14),Z5200,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u84 Z1431 84),Z5774,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3572⟩,⟨⟨Z758,(R Z5310 u120 120),Z758,Z758⟩,⟨Z1640,(R Z6562 u28 28),Z1640,Z1640⟩,Z2680,Z3821⟩,⟨⟨(R u84 Z1001 84),(R Z5458 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1911 117),Z7022,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4327 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4459 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1053 117),(R Z5506 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2007 71),(R Z7217 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z4807 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R Z5662 u100 100) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2308,Z7771,Z2308,Z2308⟩,Z3384⟩,⟨⟨Z599,Z5229,Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z5850 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u54 Z2573 54),Z3635⟩,⟨⟨(R u65 Z849 65),(R (R Z5352 u100 100) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z6898,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 (R u54 Z2787 54) 62),Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4544 u102 102) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R Z5537 u102 102),Z1108,Z1108⟩,⟨Z2048,Z7390,Z2048,Z2048⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4852 u76 76) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1340,(R Z5701 u100 100),Z1340,Z1340⟩,(R u126 (R u78 Z2384 78) 126),Z3446⟩,⟨⟨(R u78 Z687 78),(R Z5256 u100 100),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1579,Z6126,Z1579,Z1579⟩,Z2626,Z3692⟩,⟨⟨Z897,(R Z5400 u120 120),Z897,Z897⟩,⟨Z1737,Z6930,Z1737,Z1737⟩,Z2869,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4647,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5593 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z7534,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u65 Z421 65),(R Z4888 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R (R Z5740 u102 102) u120 120),Z1388,Z1388⟩,(R u107 Z2438 107),Z3521⟩,⟨⟨(R u7 Z722 7),Z5286,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1602,(R Z6410 u28 28),Z1602,Z1602⟩,Z2661,Z3758⟩,⟨⟨(R Z941 u20 20),Z5433,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z6982 u28 28),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u121 Z2951 121),Z4260⟩⟩,⟨⟨⟨Z270,(R Z4724 u120 120),Z270,Z270⟩,⟨Z1210,Z5632,Z1210,Z1210⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7689 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3323⟩,⟨⟨(R u78 Z483 78),Z5207,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1447,(R Z5780 u120 120),Z1447,Z1447⟩,(R u108 Z2498 108),Z3579⟩,⟨⟨(R Z780 u14 14),(R Z5316 u102 102),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1650,Z6646,Z1650,Z1650⟩,Z2694,Z3830⟩,⟨⟨(R u84 Z1005 84),Z5468,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1928,Z7036,Z1928,Z1928⟩,(R u57 Z3020 57),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4483 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R Z5510 u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2016 71),Z7260,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3102⟩,⟨⟨(R u71 Z331 71),(R Z4830 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1282,(R (R Z5684 u100 100) u120 120),Z1282,Z1282⟩,⟨(R (R Z2320 u46 46) u61 61),Z7790,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3390⟩,⟨⟨(R u78 Z629 78),(R Z5236 u102 102),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5860 u120 120),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,Z2589,Z3645⟩,⟨⟨(R u65 Z856 65),(R Z5365 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z6905,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2825,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4567,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u118 118),Z5545,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2055,(R Z7448 u28 28),Z2055,Z2055⟩,Z3231⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4857 u76 76) u102 102),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1364 u28 28),(R Z5711 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2404,Z3472⟩,⟨⟨(R u78 Z701 78),(R Z5261 u102 102),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1585,Z6190,Z1585,Z1585⟩,Z2642,Z3710⟩,⟨⟨(R u84 Z903 84),(R Z5415 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6950,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2884,(R Z4211 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z4663 u120 120),Z194,Z194⟩,⟨(R u71 Z1169 71),(R (R Z5605 u102 102) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7588 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z428 65),(R (R Z4895 u76 76) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5745 u102 102),Z1392,Z1392⟩,Z2443,Z3547⟩,⟨⟨(R u71 Z736 71),Z5292,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R Z6494 u28 28),Z1606,Z1606⟩,Z2667,Z3763⟩,⟨⟨(R u84 Z945 84),Z5442,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1830,(R Z6995 u28 28),Z1830,Z1830⟩,(R u121 Z2956 121),Z4275⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z4773 u76 76) u102 102),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1222,Z5638,Z1222,Z1222⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7736 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3328⟩,⟨⟨(R Z490 u76 76),(R Z5211 u102 102),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5818,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u57 Z2521 57),Z3595⟩,⟨⟨(R u78 Z798 78),(R Z5324 u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1654,Z6885,Z1654,Z1654⟩,(R (R Z2713 u100 100) u120 120),Z3854⟩,⟨⟨(R u84 Z1009 84),Z5482,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u54 Z1940 54),(R Z7097 u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u57 Z3033 57),(R Z4379 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4503 u100 100) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,Z5519,Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z7309,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3115⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5690 u100 100) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2339,Z7834,Z2339,Z2339⟩,Z3424⟩,⟨⟨Z644,(R Z5244 u120 120),Z644,Z644⟩,⟨(R u126 Z1544 126),(R Z5872 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2608 u118 118),Z3654⟩,⟨⟨Z882,(R Z5371 u102 102),Z882,Z882⟩,⟨Z1712,Z6920,Z1712,Z1712⟩,(R Z2848 u53 53),(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4621,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1135 7),(R Z5569 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7491 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z387,(R (R Z4865 u76 76) u120 120),Z387,Z387⟩,⟨Z1372,(R Z5716 u102 102),Z1372,Z1372⟩,(R Z2427 u43 43),Z3498⟩,⟨⟨Z705,(R Z5266 u102 102),Z705,Z705⟩,⟨Z1590,Z6342,Z1590,Z1590⟩,Z2651,Z3733⟩,⟨⟨Z907,Z5421,Z907,Z907⟩,⟨(R (R Z1764 u100 100) u102 102),Z6965,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,Z2897,Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4683 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5614 u120 120),Z1182,Z1182⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7592 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 Z3302 126)⟩,⟨⟨Z450,Z5195,Z450,Z450⟩,⟨Z1424,Z5762,Z1424,Z1424⟩,Z2454,Z3566⟩,⟨⟨(R u71 Z745 71),Z5301,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6538 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2672,Z3795⟩,⟨⟨(R Z969 u67 67),(R Z5453 u100 100),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1871,Z7003,Z1871,Z1871⟩,(R u121 Z2963 121),Z4308⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4781 u76 76) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1239 57),(R Z5650 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2226 107),(R Z7746 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3341⟩,⟨⟨(R Z515 u43 43),Z5217,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1484,Z5827,Z1484,Z1484⟩,(R u121 Z2542 121),Z3614⟩,⟨⟨(R u1 Z814 1),(R Z5337 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,Z6889,Z1658,Z1658⟩,(R u117 Z2764 117),Z3861⟩,⟨⟨(R u84 (R u68 Z1013 68) 84),Z5488,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R u7 Z1984 7),(R Z7130 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3048 121),Z4399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22615 ok22615)
