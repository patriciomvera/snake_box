import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s40506 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 1053928082765594652) (lf 11611185315) (lf 11611185315)) (node (lf 5704818693) (lf 5460866824533992112136) (lf 5704818693) (lf 5704818693)) (node (lf 1585320401054597152) (lf 7453376409769309945894) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 385035) (lf 3506539) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 819749698234925100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12248998395249496195084) (lf 7969660049559096819724) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 131407411962059)) (node (node (lf 810733705035423890) (lf 1053941277911760948) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 97318524526761) (lf 1035926878395613236) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 7674638249566820237332) (lf 14698602707) (lf 14698602707)) (lf 1007699)) (node (node (lf 88521223397525) (lf 7527082313574408159256) (lf 88521223397525) (lf 88521223397525)) (node (lf 335897) (lf 1080981566367072342) (lf 335897) (lf 335897)) (node (lf 123709622509781) (lf 7453376403172240179226) (lf 123709622509781) (lf 123709622509781)) (lf 3178761))) (node (node (node (lf 872488965) (lf 3309887) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 8855247895680004816936) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 6493974564656153624584) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859779) (lf 7674755355251759988778) (lf 1859779) (lf 1859779))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 6863008549512073887796) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 7453205258689818394636) (lf 6376005711) (lf 6376005711)) (lf 69826438324303)) (node (node (lf 2214797335) (lf 963886877550231636) (lf 2214797335) (lf 2214797335)) (node (lf 12282405043) (lf 981884782378696758) (lf 12282405043) (lf 12282405043)) (node (lf 118761551708356) (lf 792718200033984534) (lf 118761551708356) (lf 118761551708356)) (lf 2023543)) (node (node (lf 6375596059) (lf 7896161310237346398232) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 1144042956669255786) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 7453250305681208459296) (lf 122610245066955) (lf 122610245066955)) (lf 3178773))) (node (node (node (lf 1122313) (lf 3490125) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 8855274917277769089064) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973254153) (lf 8781442887394336833544) (lf 5973254153) (lf 5973254153)) (node (lf 7449927719) (lf 7453376422963449479230) (lf 7449927719) (lf 7449927719))) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 837768494790950964) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 7453340366678639755276) (lf 16040714439) (lf 16040714439)) (lf 131407411994831)) (node (node (lf 972865490711117960) (lf 123153356161035) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 99517816152213) (lf 9371927876426256826426) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 909823886718533654) (lf 122610110881991) (lf 122610110881991)) (lf 1144050110474928310)) (node (node (lf 88521223381137) (lf 8855473066865280729112) (lf 88521223381137) (lf 88521223381137)) (node (lf 96114251522628260181950494) (lf 720660610626617370) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451415) (lf 8781541979780278698016) (lf 69825364451415) (lf 69825364451415)) (lf 3375389))) (node (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 981877085797302312) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410282221763) (lf 8781559980984648679432) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870067985174806694) (lf 8191291226307494019142) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004497941) (lf 85770967646236) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 8486466143189543338036) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 7674539170375017906196) (lf 132506252353681) (lf 132506252353681)) (lf 7583965233)) (node (node (lf 120409073885339) (lf 8486204919017992585240) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107989974220161190) (lf 8634040113371674230868) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288983) (lf 6493974574551758274586) (lf 6510288983) (lf 6510288983)) (lf 140203773386943)) (node (node (lf 11476967587) (lf 8633886960198017777692) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 909823889604427824) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 7453340379872779288612) (lf 140202699612375) (lf 140202699612375)) (lf 3260711)))) (node (node (node (node (lf 286731) (lf 3506485) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 7527046293573482151976) (lf 12148121765) (lf 12148121765)) (node (lf 14295867589) (lf 5903624711100845686792) (lf 14295867589) (lf 14295867589)) (node (lf 123709622460577) (lf 7969903258232626429990) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 8486457131592242069548) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920055308) (lf 909804095509020684) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 130857656139978)) (node (node (lf 954862087519273109) (lf 1144013270459334708) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 132503030833321) (lf 9371999930721760002100) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569875) (lf 8781505944386189901844) (lf 14698569875) (lf 14698569875)) (lf 679987)) (node (node (lf 10537361549) (lf 8486313005409049673752) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 1053962167626055770) (lf 1531963) (lf 1531963)) (node (lf 123159866687700) (lf 8191264180520473935898) (lf 123159866687700) (lf 123159866687700)) (lf 3293449))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 7527091329569755938856) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973270597) (lf 6493992579054663139336) (lf 5973270597) (lf 5973270597)) (node (lf 15504007331) (lf 7453340386469849055280) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (node (lf 1351104630041640972) (lf 8043600170231632674868) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 7969732107153134878732) (lf 7449731147) (lf 7449731147)) (lf 110621361578709332299202606)) (node (node (lf 5972893719) (lf 981902375571374166) (lf 5972893719) (lf 5972893719)) (node (lf 12550856883) (lf 1035927977907241014) (lf 12550856883) (lf 12550856883)) (node (lf 118761551593620) (lf 999883785980035094) (lf 118761551593620) (lf 118761551593620)) (lf 8523800679)) (node (node (lf 1318945) (lf 954846691940007960) (lf 1318945) (lf 1318945)) (node (lf 1532061) (lf 936823497136144392) (lf 1532061) (lf 1532061)) (node (lf 122060489244874) (lf 7674638256163890004000) (lf 122060489244874) (lf 122060489244874)) (lf 3162391))) (node (node (node (lf 756688309946753158) (lf 3424597) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2751782921) (lf 918826691014000680) (lf 2751782921) (lf 2751782921)) (node (lf 663561) (lf 7305793433487435923464) (lf 663561) (lf 663561)) (node (lf 131407143526599) (lf 8781560010671462629438) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1543675923) (lf 819738704125280280) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 8855355988668131672116) (lf 7449485359) (lf 7449485359)) (node (lf 6510223437) (lf 8191246158425383026700) (lf 6510223437) (lf 6510223437)) (lf 140203773452495)) (node (node (lf 972865490711117960) (lf 126451891093511) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228309043) (lf 9371999934020294885434) (lf 4228309043) (lf 4228309043)) (node (lf 135804653068487) (lf 909831583300042774) (lf 135804653068487) (lf 135804653068487)) (lf 1007707)) (node (node (lf 88521156264080) (lf 1143997876692516888) (lf 88521156264080) (lf 88521156264080)) (node (lf 140200551833775) (lf 792721503199559712) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364418591) (lf 8781559994178788212768) (lf 69825364418591) (lf 69825364418591)) (lf 3490077))) (node (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 792726454291169416) (lf 8855473075661373751336) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129207314768067) (lf 666609712141336588) (lf 129207314768067) (lf 129207314768067)) (node (lf 991335) (lf 8191327257303536304202) (lf 991335) (lf 991335))) (node (node (lf 46732801122309) (lf 92368037412904) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040583343) (lf 9371909858729212428340) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609906966672) (lf 7305631310497920057364) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175186096)) (node (node (lf 119859250954395) (lf 6641584554839210524696) (lf 119859250954395) (lf 119859250954395)) (node (lf 1107989974220161190) (lf 8634085149367948017748) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401625) (lf 7969714100451206758426) (lf 5973401625) (lf 5973401625)) (lf 140203706269886)) (node (node (lf 12013854883) (lf 7822257242551085383708) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 891817187676307518) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479638) (lf 7674755351953225105444) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 6862999535715749363752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6912925767) (lf 855758700152012808) (lf 6912925767) (lf 6912925767)) (node (lf 1013431976446263456) (lf 7305703380186586021930) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1695889) (lf 3457393) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 981879284820557868) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912724033677) (lf 7010456379322219577356) (lf 114912724033677) (lf 114912724033677)) (lf 1071985919098699946)) (node (node (lf 84023517546404981246148614) (lf 1035927976698888203) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1080961229026328744) (lf 8264979114614571089974) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308436063486623764) (lf 8191246162823429537812) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2023603)) (node (node (lf 10537312397) (lf 6863008534118911098904) (lf 10537312397) (lf 10537312397)) (node (lf 11585104751532957843482) (lf 1035951067651424352) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123159866671256) (lf 8191327230915257237530) (lf 123159866671256) (lf 123159866671256)) (lf 3260685))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707362447494) (lf 8264961092519480180776) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 663623) (lf 7010510420318724866056) (lf 663623) (lf 663623)) (node (lf 1851588) (lf 8781541988576371720240) (lf 1851588) (lf 1851588))) (node (node (lf 9731940489) (lf 3506557) (lf 9731940489) (lf 9731940489)) (node (lf 11611234469) (lf 8855256909476329340980) (lf 11611234469) (lf 11611234469)) (node (lf 14027448523) (lf 7453250294686092181516) (lf 14027448523) (lf 14027448523)) (lf 132507192090831)) (node (node (lf 2214797321) (lf 1144031962157006934) (lf 2214797321) (lf 2214797321)) (node (lf 12550824083) (lf 1144014369366933558) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 909817289648668694) (lf 48934106488855) (lf 48934106488855)) (lf 7986798647)) (node (node (lf 53328528777241) (lf 963853891194765336) (lf 53328528777241) (lf 53328528777241)) (node (lf 102266662387868) (lf 792710508485935116) (lf 102266662387868) (lf 102266662387868)) (node (lf 999919527894007962) (lf 7674701306558673305632) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293463))) (node (node (node (lf 106507) (lf 3359063) (lf 106507) (lf 106507)) (node (lf 335909) (lf 8855392010868080934952) (lf 335909) (lf 335909)) (node (lf 58829979623499) (lf 8191237149027105013768) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941351) (lf 8781623061066245931070) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10403094675) (lf 83570936971271) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 8265096207105371308084) (lf 4228243495) (lf 4228243495)) (node (lf 6510223377) (lf 720657306387398676) (lf 6510223377) (lf 6510223377)) (lf 8855513644349823500462)) (node (node (lf 50031738724379) (lf 128651921129578) (lf 50031738724379) (lf 50031738724379)) (node (lf 7986470967) (lf 963882478497087564) (lf 7986470967) (lf 7986470967)) (node (lf 1108004270019068102) (lf 972886377069330454) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 69826438225983)) (node (node (lf 123156108083344) (lf 8486258964412544385052) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796011694) (lf 855775196517744678) (lf 139650796011694) (lf 139650796011694)) (node (lf 105785658223678075989245982) (lf 6494001601647080685604) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244321))) (node (node (node (lf 112161729937549) (lf 3440993) (lf 112161729937549) (lf 112161729937549)) (node (lf 1400875) (lf 1080956277599633448) (lf 1400875) (lf 1400875)) (node (lf 1053962173263995074) (lf 6124985642184786214924) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 991273) (lf 8781650096957661364312) (lf 991273) (lf 991273))) (node (node (lf 99516071190675) (lf 94567060668460) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703017) (lf 981883682867068980) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 7453223277486374420500) (lf 5839167571) (lf 5839167571)) (lf 974965)) (node (node (lf 18143888236565) (lf 8486258962213521129496) (lf 18143888236565) (lf 18143888236565)) (node (lf 450601) (lf 1053958869091172436) (lf 450601) (lf 450601)) (node (lf 53332287332377) (lf 7969741122048971030554) (lf 53332287332377) (lf 53332287332377)) (lf 3195139)) (node (node (lf 8338730055520019054755) (lf 8043735265026314502172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 972886379418288198) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 7453250308979743342630) (lf 1843297) (lf 1843297)) (lf 3326251)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8043591156435308150824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 6493947543058389352456) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913024067) (lf 8781505956480817807402) (lf 6913024067) (lf 6913024067))) (node (node (lf 113261375783046) (lf 3424627) (lf 113261375783046) (lf 113261375783046)) (node (lf 1053944579064422562) (lf 9371981911925203976236) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114362968211596) (lf 8191048000041778364428) (lf 114362968211596) (lf 114362968211596)) (lf 69826572574823)) (node (node (lf 18143619768341) (lf 1035930175722176523) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 8486457137089800208438) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 8191291198819703324692) (lf 119311307530437) (lf 119311307530437)) (lf 135255098540210)) (node (node (lf 4228128799) (lf 8633913979596758794264) (lf 4228128799) (lf 4228128799)) (node (lf 12550824107) (lf 1053968764695822438) (lf 12550824107) (lf 12550824107)) (node (lf 12765696389844703002650) (lf 6494001599448057430048) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244303))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 819747499211669544) (lf 2751782949) (lf 2751782949)) (node (lf 581641) (lf 7010555456314998652936) (lf 581641) (lf 581641)) (node (lf 1605796) (lf 8191327243009885143088) (lf 1605796) (lf 1605796))) (node (node (lf 10805715081) (lf 3408255) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 8043618184630142189620) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 7453277316283856453644) (lf 13893198023) (lf 13893198023)) (lf 132507192058031)) (node (node (lf 119307817394325) (lf 1144034161180262490) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187605) (lf 963872582892437562) (lf 3557187605) (lf 3557187605)) (node (lf 103367511405016791359471638) (lf 999890383049900054) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17114783927)) (node (node (lf 2214797329) (lf 981868289704280088) (lf 2214797329) (lf 2214797329)) (node (lf 8523341883) (lf 936825696159399948) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701915) (lf 7969876233336327274528) (lf 69825498701915) (lf 69825498701915)) (lf 3244315))) (node (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 3288670217) (lf 8855401018067335692328) (lf 3288670217) (lf 3288670217)) (node (lf 99740291233317385788735498) (lf 8191246156226359771144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720846502) (lf 7969885260326791331908) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161240211) (lf 819740903148535836) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 954862085102796852) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 6125012668180596998164) (lf 132506252353743) (lf 132506252353743)) (lf 1974385)) (node (node (lf 85232590957989897477251082) (lf 139647037456504) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638307581975) (lf 1053954471044661324) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 972891874627551254) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544365527102)) (node (node (lf 2886000675) (lf 6862999529118679597084) (lf 2886000675) (lf 2886000675)) (node (lf 4228259873) (lf 909820591069544490) (lf 4228259873) (lf 4228259873)) (node (lf 123710025162959) (lf 7969759141945038684196) (lf 123710025162959) (lf 123710025162959)) (lf 3309861))) (node (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 7527082324569524437036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 7231790286609372577804) (lf 44535388921869) (lf 44535388921869)) (lf 13355992209000575549514)) (node (node (lf 99516339658901) (lf 963869285364187188) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695672337) (lf 1008905280631341108) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 7305676346494193844244) (lf 14430150867) (lf 14430150867)) (lf 974947)) (node (node (lf 1279039888305635348) (lf 8486276976612030644248) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 434201) (lf 1008923972329013334) (lf 434201) (lf 434201)) (node (lf 8120967257) (lf 7969786158045244817434) (lf 8120967257) (lf 8120967257)) (lf 3318163)) (node (node (lf 10773132748219717271556) (lf 963856090218020892) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8338874188302428700867) (lf 972891876976427088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 7305766428382346068006) (lf 53332287299617) (lf 53332287299617)) (lf 3522861))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 1080949680529866780) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289283) (lf 7453115184498247565320) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179345) (lf 7969885243834116915238) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 385031) (lf 3539307) (lf 385031) (lf 385031)) (node (lf 129204361732267) (lf 837764096744439852) (lf 129204361732267) (lf 129204361732267)) (node (lf 12248998395249496195084) (lf 8191020978444014092300) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 131407411962027)) (node (node (lf 954848893111279762) (lf 98964099989511) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 132503030849709) (lf 9371981916323250487348) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 7969786154746709934100) (lf 14430134467) (lf 14430134467)) (lf 1007667)) (node (node (lf 88521223397517) (lf 7822230218754297856024) (lf 88521223397517) (lf 88521223397517)) (node (lf 991273) (lf 1144031961552978006) (lf 991273) (lf 991273)) (node (lf 119311441764505) (lf 7969885237237047148570) (lf 119311441764505) (lf 119311441764505)) (lf 3211529))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 810740299956912168) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575865442438) (lf 7453205256490795139080) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1859747) (lf 7969903260431649685546) (lf 1859747) (lf 1859747))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 7527091336166825705524) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 7674566187574735667212) (lf 7449747535) (lf 7449747535)) (lf 110621361578709332567834670)) (node (node (lf 48930482233367) (lf 1008922873824018516) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550840499) (lf 1008906380142968886) (lf 12550840499) (lf 12550840499)) (node (lf 118761551708308) (lf 855768595756695574) (lf 118761551708308) (lf 118761551708308)) (lf 8523817079)) (node (node (lf 4228112407) (lf 8043735262827291246616) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 1144046255204139120) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 7969759139746015428640) (lf 122610245066907) (lf 122610245066907)) (lf 3195157))) (node (node (node (lf 2751668233) (lf 3342673) (lf 2751668233) (lf 2751668233)) (node (lf 3288670247) (lf 837761897721184296) (lf 3288670247) (lf 3288670247)) (node (lf 565257) (lf 7305766411889671651336) (lf 565257) (lf 565257)) (node (lf 7986798631) (lf 8781541996272953114686) (lf 7986798631) (lf 7986798631))) (node (node (lf 14027202705) (lf 126452897726475) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 9371783757939645825076) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 7969849200743446724620) (lf 16040845519) (lf 16040845519)) (lf 131407411994799)) (node (node (lf 118757994471572) (lf 1144037459715145824) (lf 118757994471572) (lf 118757994471572)) (node (lf 12148056213) (lf 1008908579166224442) (lf 12148056213) (lf 12148056213)) (node (lf 135804653084887) (lf 936845484885409814) (lf 135804653084887) (lf 135804653084887)) (lf 991321)) (node (node (lf 123705863938201) (lf 1035911485232824344) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911309487) (lf 909811794976522266) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909938719) (lf 7674755349754201849888) (lf 52232909938719) (lf 52232909938719)) (lf 3391773))) (node (node (node (lf 81000833945388945089052676) (lf 3539291) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121808009) (lf 8486511172588747358248) (lf 97318121808009) (lf 97318121808009)) (node (lf 129206375243971) (lf 7969930263337716285448) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121098343) (lf 8191327255104513048646) (lf 8121098343) (lf 8121098343))) (node (node (lf 46731190542357) (lf 819747500218302504) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 8634040095779488186420) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670284) (lf 7969687075554907602964) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1657386792661942320)) (node (node (lf 120409073868947) (lf 8855139800492854706200) (lf 120409073868947) (lf 120409073868947)) (node (lf 135252682399922) (lf 963886876543598676) (lf 135252682399922) (lf 135252682399922)) (node (lf 66526963769431) (lf 7010483408616565243930) (lf 66526963769431) (lf 66526963769431)) (lf 140204243271902)) (node (node (lf 12013838499) (lf 810733702887145500) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 936845487368699952) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 8781505953182282924068) (lf 140202699612367) (lf 140202699612367)) (lf 3309863)))) (node (node (node (node (lf 548875) (lf 3522869) (lf 548875) (lf 548875)) (node (lf 810742502202319010) (lf 8486276985408123666472) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 116561924366530) (lf 7453151213295266594824) (lf 116561924366530) (lf 116561924366530)) (node (lf 123709958062288) (lf 8191264187117543702566) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361715875) (lf 954857687056285740) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724082885) (lf 972854491231731724) (lf 114912724082885) (lf 114912724082885)) (lf 130857656139946)) (node (node (lf 30238650343447) (lf 1144013269854748683) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833297) (lf 1080962874669400116) (lf 132503030833297) (lf 132503030833297)) (node (lf 8043744303020015894674) (lf 7453367392674450538516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 111830139851395718072385586)) (node (node (lf 88521223348365) (lf 8633886957998994522136) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 9371999951612480929882) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008925627905638552) (lf 8781559990880253329434) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 7822239234749645635624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581701) (lf 7453223270889304653832) (lf 581701) (lf 581701)) (node (lf 15772442819) (lf 7969849220534656024624) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510409228) (lf 8264961099116549947444) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989319) (lf 7453232280287582666764) (lf 6375989319) (lf 6375989319)) (lf 110621361574202983892762670)) (node (node (lf 2214797333) (lf 1008923973335646294) (lf 2214797333) (lf 2214797333)) (node (lf 12282388643) (lf 9371981917422762115126) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 909815090625380374) (lf 1761367) (lf 1761367)) (lf 8523800663)) (node (node (lf 53328528793629) (lf 9371900836136794882072) (lf 53328528793629) (lf 53328528793629)) (node (lf 1482925) (lf 720652914045222924) (lf 1482925) (lf 1482925)) (node (lf 122060489244826) (lf 7969786161343779700768) (lf 122060489244826) (lf 122060489244826)) (lf 3211543))) (node (node (node (lf 83572548509830) (lf 3473749) (lf 83572548509830) (lf 83572548509830)) (node (lf 26940786647049) (lf 7896161319033439420456) (lf 26940786647049) (lf 26940786647049)) (node (lf 729097) (lf 7453367386077380771848) (lf 729097) (lf 729097)) (node (lf 131407143526567) (lf 7969930293024530235454) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812111379) (lf 954846692946640920) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 918833288083767348) (lf 3154468903) (lf 3154468903)) (node (lf 7583965261) (lf 7674755338759085572108) (lf 7583965261) (lf 7583965261)) (lf 140203773452463)) (node (node (lf 1269787) (lf 126452897874022) (lf 1269787) (lf 1269787)) (node (lf 3691405335) (lf 1080966173204283450) (lf 3691405335) (lf 3691405335)) (node (lf 9076798002144061571270) (lf 972881979022753814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007675)) (node (node (lf 1008894837687255184) (lf 6641584557038233780252) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 105015844192430) (lf 855771897982861344) (lf 105015844192430) (lf 105015844192430)) (node (lf 105784551419033653416149022) (lf 7969930276531855818784) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522845))) (node (node (node (lf 112711552966797) (lf 3342687) (lf 112711552966797) (lf 112711552966797)) (node (lf 92919873962120) (lf 1035920281325846568) (lf 92919873962120) (lf 92919873962120)) (node (lf 981897982156300482) (lf 5682263784414951669772) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 843817) (lf 8781623067663315697738) (lf 843817) (lf 843817))) (node (node (lf 83417800140907063963435012) (lf 92367030124555) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 8265123228703135580212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670224) (lf 7453205263087864905748) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132507124760752)) (node (node (lf 981886983818403986) (lf 6715371531134182948888) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 450613) (lf 1008922872817385556) (lf 450613) (lf 450613)) (node (lf 66526426882073) (lf 7453223280784909303834) (lf 66526426882073) (lf 66526426882073)) (lf 1148553160883421374)) (node (node (lf 15235080355) (lf 8264979100320919928860) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 999903578733396030) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621479630) (lf 7969903257133114802212) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 7527082322370501181480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151012419) (lf 909801896485765128) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709555343520) (lf 7453277332776530870314) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 8486511174787770613804) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114362968260804) (lf 7305604284502109274124) (lf 114362968260804) (lf 114362968260804)) (lf 1957999)) (node (node (lf 84023517546408279848181766) (lf 100063611633671) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1080961229026328720) (lf 837769594302578742) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974708232082422267924) (lf 7674755343157132083220) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1859795)) (node (node (lf 720662262378037388) (lf 819738703118647320) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11585104749883086422042) (lf 1053965466160939104) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 8781623041275036631066) (lf 1794139) (lf 1794139)) (lf 3293453))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 8486322021404397453352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436399625) (lf 7453232278088559411208) (lf 5436399625) (lf 5436399625)) (node (lf 1851556) (lf 7969903263730184568880) (lf 1851556) (lf 1851556))) (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 819754096281436212) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 7969759128750899150860) (lf 14027448519) (lf 14027448519)) (lf 132507192090799)) (node (node (lf 5972959257) (lf 1144031961552699403) (lf 5972959257) (lf 5972959257)) (node (lf 6863008549520194945170) (lf 918836586618650682) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 972867685371379734) (lf 52232641372183) (lf 52232641372183)) (lf 7986667575)) (node (node (lf 2214830097) (lf 9371909843336049639448) (lf 2214830097) (lf 2214830097)) (node (lf 1564735) (lf 855760902866583564) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7969849211738563002400) (lf 1826911) (lf 1826911)) (lf 3326231))) (node (node (node (lf 221195) (lf 3408215) (lf 221195) (lf 221195)) (node (lf 2751766537) (lf 954855488033030184) (lf 2751766537) (lf 2751766537)) (node (lf 58829979639883) (lf 7453376393276635529224) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143297191) (lf 8781650082664010203198) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013707411) (lf 83571944390680) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 8486457135990288580660) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 909808493555531796) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 9372026984762365821102)) (node (node (lf 50031738740763) (lf 131949449314311) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691307031) (lf 981896877006602316) (lf 3691307031) (lf 3691307031)) (node (lf 1108007568621101254) (lf 999907975236206614) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 14093884496544902529118)) (node (node (lf 1335331) (lf 756690507358601244) (lf 1335331) (lf 1335331)) (node (lf 1144019321196298414) (lf 909818392046288934) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025195735) (lf 7453232293481722200100) (lf 123710025195735) (lf 123710025195735)) (lf 3277089))) (node (node (node (lf 918828892453732493) (lf 3490145) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 32438747504683) (lf 9372026945722454507560) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173398212802) (lf 6272559594774731063308) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1925227)) (node (node (lf 117108257235091) (lf 819754097288069172) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941055115281) (lf 9371927873127721943092) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107603027) (lf 7969732111551181389844) (lf 6107603027) (lf 6107603027)) (lf 958563)) (node (node (lf 18143888236557) (lf 8855193843688383250456) (lf 18143888236557) (lf 18143888236557)) (node (lf 450585) (lf 1080980466855444564) (lf 450585) (lf 450585)) (node (lf 8120901717) (lf 7453250302382673575962) (lf 8120901717) (lf 8120901717)) (lf 3227907)) (node (node (lf 1351717) (lf 8486457122796149047324) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 936859781019861066) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 7305703377987562766374) (lf 53332690018385) (lf 53332690018385)) (lf 3375405)))) (node (node (node (node (lf 1597587) (lf 3211583) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 8264952085320225423400) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023109831) (lf 7453178234893030866952) (lf 127008023109831) (lf 127008023109831)) (node (lf 6913024035) (lf 7453376411968333201450) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 1053936878858616876) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 6125039685380314759180) (lf 1695823) (lf 1695823)) (lf 69826572574799)) (node (node (lf 13745439023113) (lf 102263642062906) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 954863184614424630) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 8191327227616722354196) (lf 119311307530389) (lf 119311307530389)) (lf 991349)) (node (node (lf 6375612447) (lf 837753101628162072) (lf 6375612447) (lf 6375612447)) (node (lf 12550824091) (lf 1080990362460094566) (lf 12550824091) (lf 12550824091)) (node (lf 12765696389844702937114) (lf 7453232291282698944544) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260687))) (node (node (node (lf 1122439) (lf 3391821) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 9371765736944066543656) (lf 22542605918217) (lf 22542605918217)) (node (lf 663621) (lf 7305703361494888349704) (lf 663621) (lf 663621)) (node (lf 1892455) (lf 8781623053369664536624) (lf 1892455) (lf 1892455))) (node (node (lf 11879456905) (lf 3441023) (lf 11879456905) (lf 11879456905)) (node (lf 11879686285) (lf 8264979113515059462196) (lf 11879686285) (lf 11879686285)) (node (lf 14966972619) (lf 7674638245168773726220) (lf 14966972619) (lf 14966972619)) (lf 140203907735759)) (node (node (lf 119307280490633) (lf 1035951066443415563) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557072917) (lf 9371909862027747311674) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215052822) (lf 909820588183601174) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577781975)) (node (node (lf 6509830169) (lf 9371927857734559154200) (lf 6509830169) (lf 6509830169)) (node (lf 8523341879) (lf 972854493581082636) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034719) (lf 7453376406470775062560) (lf 53332690034719) (lf 53332690034719)) (lf 3277083))) (node (node (node (lf 24740957921293) (lf 3391835) (lf 24740957921293) (lf 24740957921293)) (node (lf 335881) (lf 963862687287787560) (lf 335881) (lf 335881)) (node (lf 113813212455107) (lf 7674755336560062316552) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071983720075411622) (lf 7969930296323065118788) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 945853788618653843) (lf 954848891969896476) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12819243183) (lf 9371900851529957670964) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353741) (lf 7010456383720266088468) (lf 132506252353741) (lf 132506252353741)) (lf 7584211025)) (node (node (lf 85232590957989897410068490) (lf 6198808653873847435288) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 1080976068808933452) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401685) (lf 999917870841004054) (lf 5973401685) (lf 5973401685)) (lf 140204310388959)) (node (node (lf 6644097059) (lf 7822230220953321111580) (lf 6644097059) (lf 6644097059)) (node (lf 401441) (lf 909820591472197674) (lf 401441) (lf 401441)) (node (lf 140202833862871) (lf 7305703376888051138596) (lf 140202833862871) (lf 140202833862871)) (lf 3162407))) (node (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 8633886968994110799916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 7305577262904345001996) (lf 42336231399437) (lf 42336231399437)) (lf 13355992209000575549482)) (node (node (lf 117108525703317) (lf 1008905281637974068) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703081) (lf 9371954894725486215220) (lf 7583703081) (lf 7583703081)) (node (lf 14698586323) (lf 7453250299084138692628) (lf 14698586323) (lf 14698586323)) (lf 974931)) (node (node (lf 1279039888305635340) (lf 774702706844860440) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 991285) (lf 1035945570093285462) (lf 991285) (lf 991285)) (node (lf 6510288921) (lf 7453340374375221149722) (lf 6510288921) (lf 6510288921)) (lf 3350935)) (node (node (lf 10773132750418941878276) (lf 981870488727535644) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1613893) (lf 999913474338046032) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 7453340380972290916390) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (node (lf 11611218085) (lf 1144000075715772444) (lf 11611218085) (lf 11611218085)) (node (lf 13758931139) (lf 7969624018563054534664) (lf 13758931139) (lf 13758931139)) (node (lf 123710025179297) (lf 8191246172719034187814) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 385055) (lf 3162479) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 8486421102795223040044) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104460) (lf 8781316788803793485836) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 131407411765419)) (node (node (lf 954862087250813074) (lf 98965107179572) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 132503030849705) (lf 8855491096656953032756) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 7453340371076686266388) (lf 14430134419) (lf 14430134419)) (lf 811091)) (node (node (lf 10805813403) (lf 8043591147639215128600) (lf 10805813403) (lf 10805813403)) (node (lf 991257) (lf 1008926171352268890) (lf 991257) (lf 991257)) (node (lf 123709622509721) (lf 7674755346455666966554) (lf 123709622509721) (lf 123709622509721)) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360931) (lf 9371756729744811786280) (lf 100617059360931) (lf 100617059360931)) (node (lf 8486466157489704943750) (lf 7969714090555602108424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772475619) (lf 8781559999676346351658) (lf 15772475619) (lf 15772475619))) (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510458404) (lf 7822239241346715402292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 7969714092754625363980) (lf 5302214727) (lf 5302214727)) (lf 110620845065368920025317422)) (node (node (lf 1677910025) (lf 1035944469373550603) (lf 1677910025) (lf 1677910025)) (node (lf 12148170915) (lf 8634112154473037873206) (lf 12148170915) (lf 12148170915)) (node (lf 972894631594852500) (lf 909811792090447894) (lf 972894631594852500) (lf 972894631594852500)) (lf 8121147495)) (node (node (lf 6375596055) (lf 8265096191712208519192) (lf 6375596055) (lf 6375596055)) (node (lf 1532085) (lf 909801899371872264) (lf 1532085) (lf 1532085)) (node (lf 122610245001371) (lf 7305703374689027883040) (lf 122610245001371) (lf 122610245001371)) (lf 3227925))) (node (node (node (lf 79790579942186610048679940) (lf 3375445) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 9371783751342576058408) (lf 2751782921) (lf 2751782921)) (node (lf 729169) (lf 7453340364479616499720) (lf 729169) (lf 729169)) (node (lf 6912794663) (lf 7674755366246876266558) (lf 6912794663) (lf 6912794663))) (node (node (lf 7674638256168252833928) (lf 702645113813434392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 8486421107193269551156) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 8781505939988143390732) (lf 1712209) (lf 1712209)) (lf 140203773485263)) (node (node (lf 118757524668552) (lf 1053968763756265483) (lf 118757524668552) (lf 118757524668552)) (node (lf 99517749035156) (lf 1035930176930496570) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804250415303) (lf 972874282441244694) (lf 135804250415303) (lf 135804250415303)) (lf 1040507)) (node (node (lf 123705863938193) (lf 1053925883742339096) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866551) (lf 909811795379175450) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451407) (lf 7969903254934091546656) (lf 69825364451407) (lf 69825364451407)) (lf 3440925))) (node (node (node (lf 81000834017446539126980612) (lf 3211615) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 1008898683561574440) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129207314784459) (lf 8191291192222633558024) (lf 129207314784459) (lf 129207314784459)) (node (lf 925799) (lf 8781623065464292442182) (lf 925799) (lf 925799))) (node (node (lf 46732801155093) (lf 819747494782369803) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 8855401024664405458996) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 6125039689778361270292) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507191877809)) (node (node (lf 102265051635858) (lf 702645112806801432) (lf 102265051635858) (lf 102265051635858)) (node (lf 135252212596902) (lf 9371909876321398472788) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332287348761) (lf 7305631313796454940698) (lf 53332287348761) (lf 53332287348761)) (lf 140204243271870)) (node (node (lf 15235063971) (lf 9371756723147742019612) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 936845487771353136) (lf 5033746499) (lf 5033746499)) (node (lf 140202699579599) (lf 7969885242734605287460) (lf 140202699579599) (lf 140202699579599)) (lf 3326247)))) (node (node (node (node (lf 286739) (lf 3309881) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 774711502937882664) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 7969660047360073564168) (lf 1630279) (lf 1630279)) (node (lf 123709958062240) (lf 8781559997477323096102) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1187975) (lf 3342703) (lf 1187975) (lf 1187975)) (node (lf 129205167055019) (lf 8486466138791496826924) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724082829) (lf 6125012663782550487052) (lf 114912724082829) (lf 114912724082829)) (lf 130857655943338)) (node (node (lf 84022336846697872777953286) (lf 954863185621057590) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030800529) (lf 1144013269855305780) (lf 132503030800529) (lf 132503030800529)) (node (lf 1744981) (lf 7969876226739257507860) (lf 1744981) (lf 1744981)) (lf 2023651)) (node (node (lf 10805813397) (lf 810731503863889944) (lf 10805813397) (lf 10805813397)) (node (lf 11585104751532957909034) (lf 1080983765390327898) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 119311374647448) (lf 7969930273233320935450) (lf 119311374647448) (lf 119311374647448)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 7896026211044618059816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4765294601) (lf 8781388844198808289288) (lf 4765294601) (lf 4765294601)) (node (lf 15772442787) (lf 8191210149419573297200) (lf 15772442787) (lf 15772442787))) (node (node (lf 5436088337) (lf 3441021) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 8486322028001467220020) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 7969741114352389636108) (lf 7449731143) (lf 7449731143)) (lf 132507192090855)) (node (node (lf 1677893641) (lf 1035945568885194763) (lf 1677893641) (lf 1677893641)) (node (lf 12282388627) (lf 1053942376416755766) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587159) (lf 972865486348091414) (lf 48934106587159) (lf 48934106587159)) (lf 8523800631)) (node (node (lf 6509830175) (lf 8043744270026546003992) (lf 6509830175) (lf 6509830175)) (node (lf 1482909) (lf 720652914447876108) (lf 1482909) (lf 1482909)) (node (lf 122060489179290) (lf 8191147090228696973344) (lf 122060489179290) (lf 122060489179290)) (lf 3227927))) (node (node (node (lf 92368641532038) (lf 3490133) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288670245) (lf 8265096200508301541416) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 8781587032269226901566) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 963853892201398296) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 7896161325630509187124) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 7969930265536739541004) (lf 62128917192781) (lf 62128917192781)) (lf 9372026984762366017742)) (node (node (lf 32437673631771) (lf 126451891093515) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309031) (lf 1144016568390189114) (lf 4228309031) (lf 4228309031)) (node (lf 999917878962176198) (lf 999903577189629974) (lf 999917878962176198) (lf 999917878962176198)) (lf 25502367860)) (node (node (lf 123156108116120) (lf 6715371533333206204444) (lf 123156108116120) (lf 123156108116120)) (node (lf 139650796044470) (lf 936836691275677728) (lf 139650796044470) (lf 139650796044470)) (node (lf 105785658228184424664121374) (lf 8191327234213792120864) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178785))) (node (node (node (lf 94568470151309) (lf 3375457) (lf 94568470151309) (lf 94568470151309)) (node (lf 96768366002312) (lf 9371981909726180720680) (lf 96768366002312) (lf 96768366002312)) (node (lf 1053955576194228418) (lf 5903624713299868942348) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 991345) (lf 8191327260602071187536) (lf 991345) (lf 991345))) (node (node (lf 83418980732527781374738436) (lf 918828891043889196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 8486484157588052852788) (lf 1450033) (lf 1450033)) (node (lf 1080987069898653840) (lf 7674566191972782178324) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 132507124760752)) (node (node (lf 119859250946194) (lf 7895963151853741735960) (lf 119859250946194) (lf 119859250946194)) (node (lf 3691421737) (lf 9371954912317672259668) (lf 3691421737) (lf 3691421737)) (node (lf 6510288981) (lf 7969732114849716273178) (lf 6510288981) (lf 6510288981)) (lf 3162371)) (node (node (lf 12013887651) (lf 837755300651417628) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 1071961172771455038) (lf 15235326147) (lf 15235326147)) (node (lf 1144037465621446862) (lf 8191291207615796346916) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 7822230227550390878248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 972852292208476168) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859683) (lf 7969786166841337839658) (lf 1859683) (lf 1859683))) (node (node (lf 1695879) (lf 3359091) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 1008900882584829996) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114362968260748) (lf 7453178237092054122508) (lf 114362968260748) (lf 114362968260748)) (lf 62129856929895)) (node (node (lf 84023517546408279781031942) (lf 100064618807350) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080961229026295952) (lf 918834387595395126) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308434414017740820) (lf 7969903248337021779988) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1859763)) (node (node (lf 2214846491) (lf 9371765728147973521432) (lf 2214846491) (lf 2214846491)) (node (lf 12819325099) (lf 1080987063925211232) (lf 12819325099) (lf 12819325099)) (node (lf 52232909840411) (lf 7453223284083444187168) (lf 52232909840411) (lf 52232909840411)) (lf 3162383))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 8633895973994342301736) (lf 1384489) (lf 1384489)) (node (lf 729159) (lf 7969741112153366380552) (lf 729159) (lf 729159)) (node (lf 15168209060) (lf 7969930285327948841008) (lf 15168209060) (lf 15168209060))) (node (node (lf 11879456909) (lf 3359103) (lf 11879456909) (lf 11879456909)) (node (lf 11611234445) (lf 9371765743541136310324) (lf 11611234445) (lf 11611234445)) (node (lf 14966989007) (lf 7010555458514021908492) (lf 14966989007) (lf 14966989007)) (lf 140203907735783)) (node (node (lf 5972893705) (lf 1035947767908483083) (lf 5972893705) (lf 5972893705)) (node (lf 1482805) (lf 954865383637680186) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 891803990382395414) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17114783975)) (node (node (lf 53328528777233) (lf 8265123213309972791320) (lf 53328528777233) (lf 53328528777233)) (node (lf 4228341815) (lf 891789699885613068) (lf 4228341815) (lf 4228341815)) (node (lf 53332690034775) (lf 8191210140623480274976) (lf 53332690034775) (lf 53332690034775)) (lf 3162395))) (node (node (node (lf 352267) (lf 3424599) (lf 352267) (lf 352267)) (node (lf 3288670217) (lf 8265105207707556298792) (lf 3288670217) (lf 3288670217)) (node (lf 99740291179273090748661770) (lf 7674737322161552801800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805189808295) (lf 7453376426261984362564) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161191059) (lf 1143997877296545816) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 8634031088580233429044) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 972858889278242836) (lf 123709085573325) (lf 123709085573325)) (lf 9372026984762097385646)) (node (node (lf 85231410240267290920763402) (lf 131950456012912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7986405415) (lf 1008918474770874444) (lf 7986405415) (lf 7986405415)) (node (lf 1108007568553951430) (lf 936859778536783894) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 14093884496544902529086)) (node (node (lf 2617548835) (lf 774704905868115996) (lf 2617548835) (lf 2617548835)) (node (lf 516145) (lf 909818392448942118) (lf 516145) (lf 516145)) (node (lf 123710025195727) (lf 7305676355290286866468) (lf 123710025195727) (lf 123710025195727)) (lf 3195173))) (node (node (node (lf 112161730035853) (lf 3514795) (lf 112161730035853) (lf 112161730035853)) (node (lf 58826892337187) (lf 1144006672785539112) (lf 58826892337187) (lf 58826892337187)) (node (lf 1679437) (lf 6493920523659648335884) (lf 1679437) (lf 1679437)) (lf 61030076801099)) (node (node (lf 117108525670547) (lf 819754091852234763) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672361) (lf 8486511179185817124916) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 7453232284685629177876) (lf 6107619411) (lf 6107619411)) (lf 958547)) (node (node (lf 15944730714125) (lf 756688308335345688) (lf 15944730714125) (lf 15944730714125)) (node (lf 991287) (lf 1144030862041350228) (lf 991287) (lf 991287)) (node (lf 5973385241) (lf 7969759136447480545306) (lf 5973385241) (lf 5973385241)) (lf 3252619)) (node (node (lf 29140078370853) (lf 954848890963263516) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 1071967769841221706) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 7453277330577507614758) (lf 53332690018337) (lf 53332690018337)) (lf 3391789)))) (node (node (node (node (lf 1597603) (lf 3244351) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 8486313014205142695976) (lf 127004935774371) (lf 127004935774371)) (node (lf 963883583311200390) (lf 7969687068957837836296) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892579) (lf 7969885246033140170794) (lf 1892579) (lf 1892579))) (node (node (lf 1140957193) (lf 3539315) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 1080958476622889004) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 7010483400919983849484) (lf 5436465227) (lf 5436465227)) (lf 69826572574767)) (node (node (lf 1677910037) (lf 1035940071326973963) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 8486466144289054965814) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 8781623037976501747732) (lf 117112149942421) (lf 117112149942421)) (lf 958549)) (node (node (lf 2080595991) (lf 9371783742546483036184) (lf 2080595991) (lf 2080595991)) (node (lf 12550758555) (lf 1144040757646000230) (lf 12550758555) (lf 12550758555)) (node (lf 12765696388194831515674) (lf 7969741125347505913888) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293455))) (node (node (node (lf 1368199) (lf 3440973) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 8264979106917989695528) (lf 2751782949) (lf 2751782949)) (node (lf 5436383241) (lf 7453277314084833198088) (lf 5436383241) (lf 5436383241)) (node (lf 6913024039) (lf 7453367415764194721854) (lf 6913024039) (lf 6913024039))) (node (node (lf 14026940553) (lf 3473791) (lf 14026940553) (lf 14026940553)) (node (lf 11611185293) (lf 8486340042399976734772) (lf 11611185293) (lf 11611185293)) (node (lf 16040714443) (lf 7969786150348663422988) (lf 16040714443) (lf 16040714443)) (lf 140203907735727)) (node (node (lf 119307817394313) (lf 123153356161031) (lf 119307817394313) (lf 119307817394313)) (node (lf 11363716796102272647188) (lf 8634058113476532584506) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610110882003) (lf 972870983906312214) (lf 122610110882003) (lf 122610110882003)) (lf 16577781943)) (node (node (lf 6509830161) (lf 1008889887468552216) (lf 6509830161) (lf 6509830161)) (node (lf 69823216705591) (lf 999876090942701580) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 7969885240535582031904) (lf 69825498701911) (lf 69825498701911)) (lf 3293467))) (node (node (node (lf 42333143965709) (lf 3440987) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318121824421) (lf 8486484150990983086120) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 7969903241739952013320) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108012517094375590) (lf 8781560015069509140550) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1220629) (lf 1035913683047514123) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 8043744285419708792884) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 7305604288900155785236) (lf 123709085556881) (lf 123709085556881)) (lf 7584210993)) (node (node (lf 102814874558611) (lf 6641530511643681980440) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322663) (lf 1144026463994839116) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 6051252716781923729434) (lf 66526426882133) (lf 66526426882133)) (lf 140204310388927)) (node (node (lf 6644129827) (lf 8043591149838238384156) (lf 6644129827) (lf 6644129827)) (node (lf 175926021586976) (lf 999892583617118250) (lf 175926021586976) (lf 175926021586976)) (node (lf 140202833862863) (lf 7969786163542802956324) (lf 140202833862863) (lf 140202833862863)) (lf 3211559))) (node (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (node (lf 90068884532267570048622602) (lf 810742498980167724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 7453151215494289850380) (lf 44535388872717) (lf 44535388872717)) (lf 13355992209000575352874)) (node (node (lf 117110136316053) (lf 1035926879402246196) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695639569) (lf 8634112153373526245428) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295916739) (lf 7969759133148945661972) (lf 14295916739) (lf 14295916739)) (lf 974899)) (node (node (lf 1279038238836817932) (lf 6715425574329711493144) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8120606761) (lf 9371981935014948159574) (lf 8120606761) (lf 8120606761)) (node (lf 66526963769369) (lf 7969849208440028119066) (lf 66526963769369) (lf 66526963769369)) (lf 3482023)) (node (node (lf 95119098552483) (lf 1008892086491807772) (lf 95119098552483) (lf 95119098552483)) (node (lf 5704818755) (lf 1071971068376105040) (lf 5704818755) (lf 5704818755)) (node (lf 1585320401457315872) (lf 8781505954281794551846) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211569))))) (node (node (node (node (node (lf 155659) (lf 3473717) (lf 155659) (lf 155659)) (node (lf 12148088997) (lf 6715389554328785485864) (lf 12148088997) (lf 12148088997)) (node (lf 14295802051) (lf 666607513118081032) (lf 14295802051) (lf 14295802051)) (node (lf 123710025113761) (lf 7674755353052736733222) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647199) (lf 3244399) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 918828890037256236) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495237412451287052) (lf 693631310174011404) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 129207851638955)) (node (node (lf 954862087519248530) (lf 98964099989515) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 97318390276241) (lf 1053941276905127988) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698569923) (lf 7969849205141493235732) (lf 14698569923) (lf 14698569923)) (lf 811059)) (node (node (lf 10537361557) (lf 8264952076524132401176) (lf 10537361557) (lf 10537361557)) (node (lf 11511308763640348606488) (lf 1035947769116541018) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 123709622493337) (lf 7969903251635556663322) (lf 123709622493337) (lf 123709622493337)) (lf 3260681))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 6863008542915004121128) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436399685) (lf 6125057697579801018376) (lf 5436399685) (lf 5436399685)) (node (lf 15504007363) (lf 8191327239711350259754) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473609) (lf 3375485) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458380) (lf 7896026217641687826484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 7453223273088327909388) (lf 6375989323) (lf 6375989323)) (lf 110621361578709332567638062)) (node (node (lf 48929945346057) (lf 116557293224020) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170899) (lf 8855473083357955145782) (lf 12148170899) (lf 12148170899)) (node (lf 117112082825364) (lf 972862187813158934) (lf 117112082825364) (lf 117112082825364)) (lf 8121147479)) (node (node (lf 6375858207) (lf 8486457120597125791768) (lf 6375858207) (lf 6375858207)) (node (lf 1532077) (lf 909801899774525448) (lf 1532077) (lf 1532077)) (node (lf 120410684874907) (lf 7453277327278972731424) (lf 120410684874907) (lf 120410684874907)) (lf 3293461))) (node (node (node (lf 92919001391241) (lf 3391829) (lf 92919001391241) (lf 92919001391241)) (node (lf 335911) (lf 8486421100596199784488) (lf 335911) (lf 335911)) (node (lf 5973352457) (lf 8781505937789120135176) (lf 5973352457) (lf 5973352457)) (node (lf 61029808136231) (lf 7969903271426765963326) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1204243) (lf 810731504870522904) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 8633995059783214399540) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 7969885229540465754124) (lf 53331750412365) (lf 53331750412365)) (lf 140203773485231)) (node (node (lf 118757994471560) (lf 1080990361923141643) (lf 118757994471560) (lf 118757994471560)) (node (lf 1499191) (lf 1053944575440011322) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 891817184522125334) (lf 122609976631495) (lf 122609976631495)) (lf 1007723)) (node (node (lf 123705863905425) (lf 1080947481506611224) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551866543) (lf 972862189759823898) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418639) (lf 8191264183819008819232) (lf 69825364418639) (lf 69825364418639)) (lf 3473693))) (node (node (node (lf 112710479126669) (lf 3277151) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768366002340) (lf 8634112146776456478760) (lf 96768366002340) (lf 96768366002340)) (node (lf 129207314800843) (lf 8191327221019652587528) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584145449) (lf 7969930299621600002122) (lf 7584145449) (lf 7584145449))) (node (node (lf 46732801187861) (lf 1035920280117379083) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 963869284357554228) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360118928) (lf 7010483405318030360596) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16175186128)) (node (node (lf 119857237680274) (lf 9371648634557661675544) (lf 119857237680274) (lf 119857237680274)) (node (lf 135252682399910) (lf 981901275053113428) (lf 135252682399910) (lf 135252682399910)) (node (lf 8120901719) (lf 7453205266386399789082) (lf 8120901719) (lf 8120901719)) (lf 140204243140798)) (node (node (lf 11476983971) (lf 819740902141902876) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 972874284790382640) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973774) (lf 8781541981979301953572) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162411)))) (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 6715425583125804515368) (lf 56628540153895) (lf 56628540153895)) (node (lf 6912794691) (lf 720650709317632008) (lf 6912794691) (lf 6912794691)) (node (lf 123709957996704) (lf 8191327237512327004198) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 963864886311043116) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 6493947545257412608012) (lf 112713566560397) (lf 112713566560397)) (lf 129207784521898)) (node (node (lf 84023517438318590189256710) (lf 1008906381149601846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 797232803100295312) (lf 8043618185729653817398) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623812) (lf 7969885233938512265236) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2023635)) (node (node (lf 10805813389) (lf 9371756720948718764056) (lf 10805813389) (lf 10805813389)) (node (lf 11585104751532957909018) (lf 1144034160576233562) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123159866687640) (lf 8191291202118238208026) (lf 123159866687640) (lf 123159866687640)) (lf 3244301))) (node (node (node (lf 2483200005) (lf 3260743) (lf 2483200005) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 8043600163634562908200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352519) (lf 6494001586253917896712) (lf 5973352519) (lf 5973352519)) (node (lf 15235326117) (lf 7969885249331675054128) (lf 15235326117) (lf 15235326117))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 11879686315) (lf 8633895980591412068404) (lf 11879686315) (lf 11879686315)) (node (lf 7449862223) (lf 7305676342096147333132) (lf 7449862223) (lf 7449862223)) (lf 140203907735787)) (node (node (lf 5972893717) (lf 117656804851798) (lf 5972893717) (lf 5972893717)) (node (lf 12550824099) (lf 1080963974181027894) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 999887084514967574) (lf 52232775720983) (lf 52232775720983)) (lf 7986798679)) (node (node (lf 2214830105) (lf 8265105198911463276568) (lf 2214830105) (lf 2214830105)) (node (lf 1417373) (lf 792710508083281932) (lf 1417373) (lf 1417373)) (node (lf 120410617757850) (lf 7453340377673756033056) (lf 120410617757850) (lf 120410617757850)) (lf 3277079))) (node (node (node (lf 92369178402950) (lf 3539285) (lf 92369178402950) (lf 92369178402950)) (node (lf 2751766537) (lf 8486457129393218813992) (lf 2751766537) (lf 2751766537)) (node (lf 58829174317131) (lf 7969876220142187741192) (lf 58829174317131) (lf 58829174317131)) (node (lf 135805726941383) (lf 8191327250706466537534) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5570256915) (lf 1035911484024225803) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 8043735278220454035508) (lf 7449468971) (lf 7449468971)) (node (lf 7584096337) (lf 8191327223218675843084) (lf 7584096337) (lf 7584096337)) (lf 9372026984762366017710)) (node (node (lf 50029859676187) (lf 1144040757645852683) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309015) (lf 954875279242330188) (lf 4228309015) (lf 4228309015)) (node (lf 1108007568621101266) (lf 909835981346619414) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2089087)) (node (node (lf 123156108116112) (lf 8264898035527627112476) (lf 123156108116112) (lf 123156108116112)) (node (lf 139650796044462) (lf 972865488294707232) (lf 139650796044462) (lf 139650796044462)) (node (lf 105785658228184424395685918) (lf 8781623044573571514400) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211553))) (node (node (node (lf 112160656195725) (lf 3408225) (lf 112160656195725) (lf 112160656195725)) (node (lf 96768365985928) (lf 1053934679835361320) (lf 96768365985928) (lf 96768365985928)) (node (lf 1053962173398221003) (lf 6051198665889813790732) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 925737) (lf 8781623070961850581072) (lf 925737) (lf 925737))) (node (node (lf 86321931657363) (lf 1035922479140667403) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688749) (lf 8634058110177997701172) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 7969714097152671875092) (lf 1728595) (lf 1728595)) (lf 16174940336)) (node (node (lf 1286173) (lf 8264898033328603856920) (lf 1286173) (lf 1286173)) (node (lf 8120623157) (lf 1035944470581657684) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769429) (lf 7453232287984164061210) (lf 66526963769429) (lf 66526963769429)) (lf 3187075)) (node (node (lf 15235113123) (lf 918820093944234012) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 936857581996605510) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915530088654) (lf 8191327236412815376420) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 7896017203845363302440) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768159698950) (lf 999873890375352328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 7453340383171314171946) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695919) (lf 3391859) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 1035922480349102124) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713499443340) (lf 7969687071156861091852) (lf 112713499443340) (lf 112713499443340)) (lf 69826572574827)) (node (node (lf 1253401) (lf 100063611633675) (lf 1253401) (lf 1253401)) (node (lf 1080961228892078224) (lf 8265096208204882935862) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308436063486509076) (lf 7969930269934786052116) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1728691)) (node (node (lf 2214846487) (lf 7822257240352062128152) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 1144037459111116896) (lf 12819325083) (lf 12819325083)) (node (lf 12765696389844703002698) (lf 7969732118148251156512) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211535))) (node (node (node (lf 319495) (lf 3244363) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 8855256902879259574312) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973270537) (lf 7453250292487068925960) (lf 5973270537) (lf 5973270537)) (node (lf 15168209060) (lf 8781587024572645507120) (lf 15168209060) (lf 15168209060))) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (node (lf 11879686309) (lf 7822257255745224917044) (lf 11879686309) (lf 11879686309)) (node (lf 16040730831) (lf 7305703363693911605260) (lf 16040730831) (lf 16040730831)) (lf 132507192058063)) (node (node (lf 88520954912905) (lf 119855828107354) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187621) (lf 9371900854828492554298) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038939215151126) (lf 909818389160312854) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114783959)) (node (node (lf 6509830173) (lf 8634058094784834912280) (lf 6509830173) (lf 6509830173)) (node (lf 4228341791) (lf 891789700288266252) (lf 4228341791) (lf 4228341791)) (node (lf 53332690034767) (lf 8781505950983259668512) (lf 53332690034767) (lf 53332690034767)) (lf 3195163))) (node (node (node (lf 614411) (lf 3490135) (lf 614411) (lf 614411)) (node (lf 401449) (lf 8486466136592473571368) (lf 401449) (lf 401449)) (node (lf 99740291233317385855918090) (lf 7969885227341442498568) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108016365720846534) (lf 7674737355146901635140) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013756563) (lf 810733703893778460) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 8855392017465150701620) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 999880487445118996) (lf 132505178595533) (lf 132505178595533)) (lf 9372022478413690945710)) (node (node (lf 85232590831888008332066826) (lf 131949449314315) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7986405399) (lf 1035940072535146572) (lf 7986405399) (lf 7986405399)) (node (lf 1777753) (lf 972888576092618774) (lf 1777753) (lf 1777753)) (lf 14093884496544902398014)) (node (node (lf 2885984291) (lf 6715425576528734748700) (lf 2885984291) (lf 2885984291)) (node (lf 516129) (lf 855777395541000234) (lf 516129) (lf 516129)) (node (lf 140202833862875) (lf 7453250307880231714852) (lf 140202833862875) (lf 140202833862875)) (lf 3227941))) (node (node (node (lf 139275) (lf 3539297) (lf 139275) (lf 139275)) (node (lf 58827831877675) (lf 6715425585324827770924) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 7010429357724455305228) (lf 44535388921925) (lf 44535388921925)) (lf 61030076604459)) (node (node (lf 117110136283283) (lf 954862086109429812) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703085) (lf 8634085131775761973300) (lf 7583703085) (lf 7583703085)) (node (lf 6107586627) (lf 7969741118750436147220) (lf 6107586627) (lf 6107586627)) (lf 958515)) (node (node (lf 18143888187405) (lf 7527046284777389129752) (lf 18143888187405) (lf 18143888187405)) (node (lf 434217) (lf 981902374564741206) (lf 434217) (lf 434217)) (node (lf 66526426865689) (lf 7453277323980437848090) (lf 66526426865689) (lf 66526426865689)) (lf 3293443)) (node (node (lf 88253503491431971867082756) (lf 8043744272225569259548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235375299) (lf 972891876573773904) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 7969786164642314584102) (lf 53332689952801) (lf 53332689952801)) (lf 3457325)))) (node (node (node (node (lf 106663500726406) (lf 3277119) (lf 106663500726406) (lf 106663500726406)) (node (lf 100617059377319) (lf 8633886966795087544360) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035941177349128326) (lf 6125039683181291503624) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925347) (lf 8781541985277836836906) (lf 1925347) (lf 1925347))) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 1144008871808794668) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 7305631306099873546252) (lf 5436465223) (lf 5436465223)) (lf 69826438324327)) (node (node (lf 18143619768329) (lf 112159246712908) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 963870383869182006) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 720660604922314774) (lf 119311307415701) (lf 119311307415701)) (lf 958517)) (node (node (lf 4228112411) (lf 918817894920978456) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 1080992561483350122) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 7010528447911373914144) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326223))) (node (node (node (lf 1630343) (lf 3457357) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 8633913988392851816488) (lf 3288670247) (lf 3288670247)) (node (lf 729157) (lf 7969786148149640167432) (lf 729157) (lf 729157)) (node (lf 7449927751) (lf 8781532989073698357310) (lf 7449927751) (lf 7449927751))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 8633913994989921583156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 7305766414088694906892) (lf 14966972615) (lf 14966972615)) (lf 140203773485287)) (node (node (lf 87971199090824) (lf 123154362990688) (lf 87971199090824) (lf 87971199090824)) (node (lf 12148170917) (lf 981886981401952314) (lf 12148170917) (lf 12148170917)) (node (lf 119311441748167) (lf 891809487940616214) (lf 119311441748167) (lf 119311441748167)) (lf 16577650871)) (node (node (lf 87046200935750735069642768) (lf 9371954879332323426328) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216705567) (lf 114357061681174) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909938767) (lf 8191246169420499304480) (lf 52232909938767) (lf 52232909938767)) (lf 3326235))) (node (node (node (lf 42334217805837) (lf 3473755) (lf 42334217805837) (lf 42334217805837)) (node (lf 92919941079177) (lf 8855419032465845207080) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206509478091) (lf 8191264170624869285896) (lf 129206509478091) (lf 129206509478091)) (node (lf 1108016365720617126) (lf 7969930297422576746566) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 46732801122323) (lf 85769960259591) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 8265105214304626065460) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 7453178241490100633620) (lf 132505178579089) (lf 132505178579089)) (lf 62129856716849)) (node (node (lf 120407060603027) (lf 6862891440528599253016) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465887019174) (lf 8265105231896812109908) (lf 104465887019174) (lf 104465887019174)) (node (lf 48934106603545) (lf 6125039693076896153626) (lf 48934106603545) (lf 48934106603545)) (lf 140204310257855)) (node (node (lf 11208532131) (lf 8486313007608072929308) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 855780694075883568) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 8781442902787499622436) (lf 122610245099727) (lf 122610245099727)) (lf 3227943))) (node (node (node (lf 253963) (lf 3457387) (lf 253963) (lf 253963)) (node (lf 90068884532266470469812234) (lf 7527091331768779194412) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1495239061920104516) (lf 7674512144379207122956) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 13355992207350703931434)) (node (node (lf 117110136348821) (lf 1035926877187244043) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494582086001678942224) (lf 8855473082258443518004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916691) (lf 7305703368091958116372) (lf 14295916691) (lf 14295916691)) (lf 1007715)) (node (node (lf 1279039888305586188) (lf 6862999526919656341528) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8120606745) (lf 1053959968602800214) (lf 8120606745) (lf 8120606745)) (node (lf 8120901657) (lf 8191210137324945391642) (lf 8120901657) (lf 8120901657)) (lf 3383707)) (node (node (lf 11342749859) (lf 1035913684256079900) (lf 11342749859) (lf 11342749859)) (node (lf 5704884293) (lf 1071978764957499486) (lf 5704884293) (lf 5704884293)) (node (lf 1585320401457250336) (lf 7453367402570055188518) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p40506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb441208359014e04940d18f4e8fc7208c41c47b591461ed23e6c4b709291e560088fa30fc517e605580571f0a17e43e68794a02f032408c810c809b00ec026501581a2007a809c31d1d353d4e7a98280a0230b8c36b500f81723d623cdc79b01153e1624e8f849f8f00dc7e3500d8186402e2598098a013030c7bcc4b5013101967bc8064a00f08d402650058c0a1542801c0551f0d20ae7aa882aa00305bc0e44fff87ca3f627fec00500893d867b0808a9ff70b2c79e4ff981863fd27fbc82b106b229441a4ff585ae02627f9c30b01313d8e0458f63021d3fc601e82d901313fae0cf80531fd53fbe25a85ee9fdb0d647a74feb819a3fa61ac8f869fcf0a0400681549fcb024418a4fe3804201927f0c7850fd53f7e26f80988f3f1e7c0454fdd8ea20f027edc033023e043a7ecc67708b13f5e3ca808a9fab3d041094fd3824a3d3a7e5cfcb0115225e45588970e153f461dc8a269f9f00cc11d802500893f3608f80a504820b147a7c0331ed621a43f18211001a00147a74f6b80661e243d88f6a9ec33d8410b4fcb8f36207e444881e9f930a6c1874fc7819a067402a838b06b205547db8fc59eca1ee27e1c8690fdd3f0616e86d69067208c4194f799ef2022a7dfc1e104153ef63cb808a9f770b743734fb983be082a7dbc0cd021909e61c582789f6b13d42da85989e6b00f479a4fb385b60f3a7d8c05504f13ebe16c830e9f5b22e4408c8ab10213eae7b287d09f5322243f64fa78fde21a43c94fa5816a0ae41874843816a0ae4036477b8ef6210a7d1c8690eed3e8616c822a9e6b0b6479a4f9f9172216e455885a9f3b3d943f5479d8f3a022a423c8ab108d3e6e10f83608eaf1cac2de8756809700ec0254f99863e0ef41c74f5f81663d7a7cbc4b701313e5626185ea9f2702c40364f91817207227c7c27b1ea7022c7a987e88fcf228c3f34f8d8c0615427c5c1d90c8e08627c4c89f0fbd1e1644f87849f0f00d40458f6302293e16057808a901f22dc4074f83818218240e84f698fd23da417f478d914a1e3279dcf3b05fd3a6e385874d1d3622527c0c8b50ead3dfe38d8f27116b1d3474d88b48eff1dfc45a8eda9ee7015401b81d91ee609ec3ee8f7d914a1fa27b0cf610fbd3dee01b8f729ef31e54451878a8ef7022c3bd879e9eef1e64045482d913e20b27bac4bb0bdd3dce0ec82129ee3062c0e4404b822e012a7b7c3e50a66105a7b6c035004202743bac1251e711dbe01a80a704aa049404587950f321dbc3ba87810f5a3dae022800302193da645287fc9ecf12c404c48019002022a7b2c89f0f593d8e3d68f61913e1e62400c79b1dc204323bcc77910013d7e0c5806c9ebb228c3d44f39808a022c79c87809e9722243dd47db9e961f6a7adc19d02193d6601d804a9eaf228c3ed4049807601227aac8a50f6d3d4e45287968f9b1dbc3e681be9ea31ebc44487e09e9f04340228f4d8f523d2e45187808f4722943d14f4983ae0cec01781f69e8f1de43f14f4585ca0d927a1c8b910f722ac43d4f418fc6022c3bc879c9e7f0b8414a4f3d83b2084279dc08b0ff63ce645187949e6f00f41728f3583be08aa027c03b009d224601e82e503be08b23bec77d11213cce00e820a9e6313142494f2f8d6a1d920f4c1e903d61c62796c4cf0bf53cae03384989e5305440bc4f278e463b6a401c8ab10053c9606081ce9e471cbc790c4110a693c563a685ff1e2a22a278fced9003d3c762fe871d09e221c442485109e371cb43ab4f198bf63c5e4238f15915621ba789c4f90b063c4607d85229db71d143ab48058e9a3b6c4024e658822399244cc8990e153c3e26f86ec9e1b1f14424c8a110913c2e06b87189e13218443a88169e0f211442cc8b710b13c1605f830e9e0714d44228851916e2142780c8a110093bfe17082909dfb0b7c1494efb8812124a276c4650925138e271809109d93be638e855b09e2143a77bc01b08153bd60f082b105213bbe25f8eee9de7151c06d4ef1807602ec131804886830d0406981009ddf15042f34eed89720fbc2394eeb9dd6318c2188c569dd7111421a8c549dd30bfc3ed88a30ff53b9e04881ca9dcb00fc20f873b08393b8e01d80b9026e012a417c82f1dc322243d74edf8bce1cdc2f54edd812a007a76dc8a111593b660f181e50e313b5e01f84b908393b5625d84729da72a74768c3a716953b0601d80c11d813b3e37386ef05ba3b3626180989d9703542854ec98e1a1c4c2a74ec7896a179a66bcd1b19ae14c46884ec580360fac1f6810706821c62761c0b900763b0609e804a9d7f02340e74ebd8c0e12d42754ebb807602ec131804c8aa702fc189454d8aa61c3c2a64eb9840e18e275bc54f0a9a1cec75a4ea787d23a9a75ac4b31d6700fc1f3841e9d6300ec05e804c9d5f181c756c4b50bd53aae01d84b3083d3aa601d80bd00953a9e24584b108d53a96259841c9d47080c00f4ea18e92114474fc5971d3b1d3442c8e9b916e229a74cc2e305293a5e0f382909d2b1d24228867c9d270a94748c74d0fee224c4574e8f8e2e1c3c746c22306c93a2e3a484510b393a263298e7c9d0f22dc45a4e8581b2059a741c4fd09fe007a740c2050412288273fc74b063e0ed41c64e7d83ce0b7c1194e7b8e9216d427a85969cf30dd41c18a310ac628b273bc375070628da73ac2f7054939ce26584cf16a9) (ReplayFast.packedGroup 6 0xb0c018816f1a6e067408e87e900fa02bc7038ec11c1240647ff810f0a5614bc2988e0b1c0220e475285070b5d3ffe3d587b11eaa21a40aa838907960f34174874f0d4e38323d6c2c3053a022e0178ffa80631ffc67a80b305863e4c79e806f053634dc04580af1c0e12446ff80310f5a3fee0eb833b04f607dc3eb87ea9fd722d43a94fe3817204dc0244fdb82ea0d9a7ecc8ad1faf21cc2fd4fd5818213927e6c84111593e667c48fca9f17047c7ad4f819bae38a60c78e289eff062c79e436781961eda1afc35f0e220d9a2dfc1a70b7d019602880649ee700dc7ea4f61806e3d827b7c7451f013db60288f6c8f6f0b343db427980aa09e278dc0571fb122de02b8ffe91670b447f548b180723e2a457c4a71edd22ae3a28f7e9153065c80b48a5807e4032451c1971fb522860cb8fcc913f01447f1489985963dca449c74b1f3122363a28f1a808b00cc022467d8e8e19f233fc7470cfd19ee3a3867a8cf31d1c33c459f8e92167a2cdc7490b35165e3a4859682ab014c0aa4211806e084213fc05504fd09ee02a827a82af014c0ab415b80a6056a030c05100c1115602b8454882f00e420b415980a6056210ac0370429086601b8218842700dc1094217806e085a08ac0350229043e01a810e822300d40884113806a044a086c0350219115e02b845680c70144031488b899a11fa19ec71f0679144e38e85128a2f1c7428b45158e3a1452288c71d0a210a0602a828088b3015c22c47538e8a1d4a1c6c74b071916763a4859c8b331d242cc43938e960e4a1c8c74b07210e3e3a5838e8a1f1c7428747558e8a1d523acc7450eb109f602a827c9113228444c485591422152442c8ab115120ee455883a8feb22ac3fa47c391561f0a3b9c89f0ee51f5e44f87d68f4b227c3d2487591463f5a3b6c8a30ed920a64518884904f20a4413481990522062405c82910151fe641487f88f9720a43e5487390ea21ca430c87510c1215e43a8856909b21d4426484190ea21023e4c8750f9121fe449887e907f224c41f4777916e1dda43cc8b710f1208e411888c90d7208c435486990d2222a406c86910191f6643487d890cf222443347d391121f4a3b8c8a50ee11f5645287d48e9b22cc3a648ad91621d32454c8a90e99229e453874c913b22bc3a6489b915a1d32385c89d0e15225644d870a8eef225438540118eee00423b9c77300211dc63b880108edb1db40084fcb806e3fea7adc0cd006a3d6a7dbc1951f953e8601e8fa09f6b1d247da47578e8a1d5a777c6051ddd3a9601f8ea49d7b030475e4e89807a3a22115c03d045508ce01e8232845f00f4117422d807a08b2118c03d0461107e01f841e884300fc2104423807e108a20ec03f08393b5e1f78ed69cfb00f473e47ff831604dc79e47e9816200ec803811b1ade407c0588df101161e6614d8797831e01b2045c0b1019a067401a8df5058601543cb816f03861fa413d827d000a0e247db83cb113e025c17487990ffe383404582ff09461b642758e068fd300ec3f488a50ffa406417f479781620b0c02a806d00de1e5c13d81d70f5b0af46e94797827a382408b803b006a1fac3f4889f114a1eb43cb87fd021e022c17f852b0a5e14c424d86d91c16380475e841d07ce124a80fc0b11eb1406636e86e11c1a381c800c2e91f2d3ede08e80cd033a00d43d287ad01d60dac7db4fe7981605d46014fcb80a6032c0b881549f2318ac00f47f791261fda79ec0b3039138a605982bd00d91fbe3f7817302e231f23f7cca102ea33aa3efc27b0fde21a43c9900100c11ede02a819f0716408c0aa47af80aa1f4c3e78889114a1fb43db8fe68237046c7c88dfb1c5235ec70b8d490f5e0f6c6d747af83b203340ce8053058a00dc3d78cc1053e09ec3f5889f0fbe0d4c7e547af83b20b1401b8353047e3cf43f088890fbe1ebc44f810d0fd6047413d8d0505363d7a7c8c3d51aee37d47098d4100a6067c1c580cd05a2076414087eb0fde227c43487ad0f7a3b1c0aa8117035e05bc7c88da69ffb3b8c67a4fcb847e3cf2763c19f006e0d647db48398c0e3b1a08dc11b203e35ea3ddc0130036107a08dc839203237d46f88c331ade34dc7c2811a8f53015413e85c5853601b208dc0cd033e029c019838b00aa0b1c08d815b02aa05bc2df8e0b0f52047c6cd80b30b891ea60cf80a700660e2c02a82c71f6e1ea43d788a311121e043dd87ed05e209f23ddc03300aa3dac43487ef1ffa0a022e2c117024e072c70445bf8b7e3e1c08a85c50f6220841e045bf8b8216fc7e583c0823700cc02a87b90f76227c44487ad0fda3edc13e811f02360a6c6cd8f5f19e9406641c8f852031409630484eaa0330b4401b9019183635dc6b98d25014e090402a81d903463f3479e8f4f1ace1f7c08d889f19be1fac7af829b04f54066168803700a640941c581d905021fac44f87df20323cf2812d0251c25072e30281caa04f18140e64425807e1092812c2d1033e34ec61b8fd384823f4a811ccb9050140862f585ed1f5314042d74fa38d5e1da265ccfa90f7520e641c901f1f0a32e41ea8df4904321a44104cb9833e0b447d183d5187a350465c8125013a3d3a7e9c0a71fa53e8e11f8fa2a03f37ec7148c451a920b140538241024a40760ce901b86a63d3a80cc3d51f47091461e4f85869a0d3c69b48399ade35ec60d8d771a4a)) (q (ReplayFast.packedGroup 6 0x35bc6fd80111de2374c1a58d4199ea30f615d8f5e8697075c16680cb005e1edc1a58ffa802300446bb8da7187a04946a04da7a0a6369c0908d409aef00446fa82471aed1f3e0df80630f1a1f3a821c2350099384e1508ffa9aef00447098df51aee40cc6a041db805e00c619d80ea8023004401881db186e049469d4f7f8872386a0edd0531b42048469d4031802200c41ed8da0823741941c640318062004411f8d73058a046c0ed809b014e30dc69d803b0fbe19043228e252086386a0edc031002208fc6b982c503b630dc80e8d3a98c3130c6304ecd87ce10723ffc2e91d99076e0088d730ffe076a3d6c33b0f4b018407587a50f1d076e00887ad196200c46b9811b0766403c09b8d3b03b633ea3efc3531eb6190e7a8821683b700a40ba80cb047e2f645ed82c506a63d6c3d587b10f463d547a380eb01da055c0aa8211042e0ce4279838d03b6190c38547ad823600c4008823f1ae60b143d687df0fff067469d47df8ffe33ec06580b900a600dc7bf821720e63ddc7b287dea0e700ec24d809905d219047124f7f8fc23b843efc10d1a751eb61a98d3a802300c40ec82c500220a7c13d87eb1f121f7c11f8fcb082b0d4c692401180621f7c64a823f082a045c3d680110262407c60d47ad822e02cc7bf8cdf025a3d6460d441587b61f7c64a8d67006208fc3d68c1b082a41ca3d6c7ff19be08fc3d690739c5235aa838c4bf083941be73584af1cd131863b08c60a0db0d4c7ad436d85420db2835c31d071941a623e8062806335bc0188df0a0cf12cc2725065901e229a831c3e70a821072830c3e7081500460088d669f5717d429781bf1f56043a774c2c50c821b747748212a0bb14cc08a470b90321c2a630c2e90da91f7e1ed87de98bf1284630876118bd41361a383ca9ed741341e54f698c3e1a3a3efc031047e00421abc3e70849004601881d9058600440538f6b06ae328414f802104f61fac3c2905f00890d5e7b5801100621f7c06083569997416c3c0905c86af029c0ec82c306ae332c830829f04f63da47e187930996227a1abc0a703b20b0c1ab505d808a0084824505b83b2416a3efcf6b0022029c01881d905861f7c08b8357a0920a7c01083568fbf07643ef905d20c30494644505d83b241243efc0a70586015414f80210fbd3dae0088f6b20ba417e0928d2aa0bb3dac81d8030a0b73d5c3f390598422408c1405057832201b2828c52b0c7610927b8c7610bdd32e60aa8cb905013dae008803101663dac08b8f71025a41447148cf0a0ab13047594f6b9c523daa689c4911a253dae20a8c2ba06634c220ac0a705860a747b540118062076416180111856415420a8ca0a0ab07641619053082a300a829c117201d332e0ec82c31996105614f84149857004408b8c2b203e308a828c1d905860a7420a4f999f321faa827c3cd07961cdc826c2e90ec530ae0088117209a3dfc615504d8166012a20ac27b0fd63e241b98210802300c400880a120920044057807d013600c4161811b082a308c6e1803b209a22647bd82f90fca208c35290011b91413601d86450c8236ec6e484b3208f0ba404c44158062105481e4c538d4e318220acee3006238a420a4c4ba06635523fec7370ec510568198d310f5a334a008c0310ffa40ec0ec8037058601548238c03053e226413d863b0fd63f0c7b28c13033a0334087879d0a56105424d8c53084a0f7c1f38011005a312a825c8270e99411e7719049053e411a824d0331911411e0ec82c304f63f0c3c9903319a63224822c02902ea0182821c2e92083130404c503f805201823fec0310ffa40ec059818b039204dc81ed03318251ff601887fd20753da61618f6904f540ee8198d2a8ffb1ff4615cc0b0f5a38a461550398ec20ba41e847fd8ffa40de14d818f1f25353e7558d4ea06b334c819c35320633f2c7a88f5a8ffb00c40ec82c3113209ec7be87fd0cca0bfa817c857112940b6058804ca05703340ca878f0f163d943da810d20530554811c3471fc30e241e545b790b216dc2cb4f6d816e12440384f6b83ae00941abc27b1fc20112018c03106ad0db601581d700c23e9c13d435787b6366a1a5c29b02de3e4a018c11b006232ac14f80a106963dac11a80b91fc633d40ba80cb005201843c787a51eca012469b81171eb60db4075434b9956028414f834b19ea05d401480610f1e1e141ab8c330a5b04b40224357995633d401480a102ea01843c78f650f4a032c8078117202e03aa1a5ccab01420a7c5ea8bd305863b8c61980211eda045c09c80451a6e38243c0819d019a20e47ae87e706960d5c087827b0a5a077474d4f6d81420a7c1619023011e03047038d37004206740928f6d1072128425183471c1638343b083d0a04700840e4816f00c21e3c3c28045024a34da80ccf4d0089405e1b5900d9eb634da018c25700613dae12a8c3280633dac018500787da0fac38c4fff822e0d1c01d8d37006a06747ad8ee10f36126c04c83c905d2383425784a31c16381c30390209ed70d1c7b58cf50f5a3ffa7b5c2c31ebe1ffc7bf829b1866045c0538d37033a3dac7ad8fc31dc209ec3c38005008920e60228f4d1eb500c60188c3304aa00c461988391fff38a46e94839814e0b0c012829d03ae1eb413d8cf50fd63dfc3c2811700891fa639b85db0ec500c612b811b0ffe33d4065803b0166) (q (ReplayFast.packedGroup 6 0x1b2018c0111ade37c413f8c33006232ac13e82db1dbe33d46cd8d371ba60b3c7068195013a00845ea8bd31dde1e043c187870f6a1e343e98061037e0a6c139831302aa056445386e5019e216470385f70b2d34de008827f186634dc6e9c0c31c1534de6f880111ade09fc6198031195609f476f809d19ea366c0ca80210066014c69b87810f061e1c43a878d0fa6126c03181bf08ea17c426384e51c0d34de76f82db013a00840228235061e0a6c030902b1a6d33d60088df104fe00c4655827d19ea30cc0c6902899eb02fc6b78c331dbe0b6c04e802119ea032c6e98085059e38348268eef808a08d418a86e51c1711247034dd39ade30cc05f8edf05b602740108dd30f021e0c414878d00c20a6c18986d90892381c3728e0d1dde021c0d086a71c161d3c30384b520413bbe3da8cf5019630cc019805310ea055c25784ad0b26382c70086071dde05140e84dd39dbe02741b68dd305b6008480b504d8f021e0c3da878d02aa09cc0305029817e073c2248e070c12112c7045017817e011411a8ffe9dbf0b6c04e80210066014c0b7817302ea366c67a80bf039e072409c8e091a6e06740668edf0f021e147ae8f5b021e0d1c29783d11c161d843038e0d1c0e128c1678f769dbf096c022427d84fe30cc0188cab013a00846f88d6f002237ec166838b033e09f43eb8dff0f5e1e2c11a806100c60a6c23a84491c0e3b7c0618d9b037e17c4187900d812e139276fc27f186637c46fd82cd006232ac04e827d06da374c0108d6f0fae37fc11a878b00c20a6c8068cf5031a004405f8d6f1be200c4655827f186600846fd827d059a02741b68dd31bfe08d43eb878b00c20a6c8068cf51dbe0c3a806c7d70f42032c7ed80eb03a60cd4105427d9ade37c413f8c33006232ac04e8021002205bc0b981751b3633d405f827d008a08d41278dd31dbe3ffe15b830e9dbf02fc6fd819f07160b3401982dd1c1a3b7c0e481cf027238247c284470782381c3a886071c153b7e6fd819f07160b34029881b103e3d547be879b05023b7c006859302b509f60b98d9b017e05bc6fd819f07160b3404e803300a61e043da87e710ea0a0413e800d0536056c2c98edf0626112470386e51c1a12bc7058f8b8c0e073a76fc49b05ba383425184af1c0e382c30385f59d5e3b7c3b2403184fe30cc0088031046a17d416d824f1f4a374a2fac5f51b360f5c6fd45f5831e09fc61980310022210c1278dd28063004413f8c331ade37c40188d9b014a17d46ff8dfb05b63e2c01280231ba633d40c888429f1702940ca80450f023d743da8d37019a40a47c54dff8fae1e040228003000a1eda3ebc38b059a1ed43f38d41001a0a022fac0b502de0d2e15d806c8063004405a827f186637c46b787d7069637ec16d8e291ba60094018807b0152381c4528e010bea062c67a8ffb05361ea6135830e8beb073c30487a8806301143c187a30bea062c67a80cb00610d2e05a8c330696062c67a80cb00461edc6a081d70f72374c3c282b9008a01c40548e070922110c6ff4d418716067c0aa47d7802202d413f8c331be235bc0b788431ba60d2c6fd82db039e17d40548e07114a182470087a9886e38222fac1c9004a075c02287a919ea04e470485f51a6d1ea63c187d5067617140fb45f5819a067402288390f020d1c7ae87e707a20f2c08783890a5e0a0470582cf0ec238321a5cc331086374c05a82cd1a8200942e28ffa84ff004413f8251201909fe6b78df10696366c13f8cab0022403404f817303ae00ac15080610f1e3d943eb901703ed09fe0088d6f1be20d2c6cd83d71bf6065401d8d771ffa374c0eb85f500f601f40568e070f4e382c13f87a9027634dc70480cd0a5e043c3d58f7d04f60a6c7d5c1911f251ea67fe8dd303ae35bc8298cf484ff05bc0b88f9319ea0a6c09d8d3704fe38223d3c2db201117d67fe8dd3032a02ec01d904d0f520b3c70687a719ea04ec69b8e09019a3eac2fa47a783ae032c017833b03b61e843d387b50fb23edc13981f69ffb0b6c7ff47a9a09a0b6c05d803b03ae34dc7fe87a8a0a7032c017833b03b61e9c3ec81f8a09b0b6c0ca80bb0076014c0b781711f26210c67a829b1ba604ec0eb8d371c12413404482cf1c1a09fc2fac7ff1c1509fe06681950a5e17d408787ab0f663df4435827f02a2172a826c03504f63df47de8ffd893602623d6c6d50da6189434747a9832a014c01a80cd0f3632e47708389209a3d6a1a5c0111be235bc1a587a919563ff409e81371a6e33d43d6807b201a384e0148e128f5b05d40668e0905b602ec01d9053059e38343d68dd304c60c543a18a6f20e71ac404c47ad80520a843d6505386da403675d8dd29ffb0b6c05d8ef10392374c0b78ffd01463aa47034ffd854200ac0eb80610f1e1e2c7b287e704fe0e241e5834720191ea616d80bb1aee04dc67a87a900f63ff46e98fff84c63e927fec02f1b4f40dc7fd47a9827a382401d80990f520b3c70684b70982381c2178e008f5335bc69b80cd033a00d401d80990936014c3cd8fff0f3a3d2c1e58fc30712369c3d44d7781763d621a5cdf11ade00446fd838b069632ac6bb8dd304c63f8c67a835f1f0a05d451383a9139935de0eb8fdb1ff90d2e6b78dfb033e37c41c580111aee04dc69b8f8519ea0334086834b0f56374c7aa88431b4f05bc0aa4d779be2) (ReplayFast.packedGroup 6 0x414c13fc1d917aa09fc0ec88431f260a6c13d87eb1eca1f4c76387ae97ab07645ea4bc59f3a0a021a5c16f178a414c1a5884320912f160ec8e0b1a250d2e0b79053178a0d2a705c38b069a381e7cc8280978b30ac5e29049005e3e4c6ffc29b1ff534ae695817119a5344e68281711b5d2f166228c1306b240c21a5d04d1815085635d87628117022c0088031042a35cc1228bc51a2633ec0c8834a978b32c40108bc4869702d41a54de989e6165a689cd73048a008c5e2c0450f023d747034bc383aa3f3c3ed8210842b022c0188011186e2f0c5e282db186e02ec6b98d13196208541878de91bfd381e8368d3a9bff0ebc1d589cb06f6274a6f4c17502e633ec7f18da0842b34ec1318dd7005607540298037019a0d4c83687ab0f621dc47a383df04220854169863b0c8a389470d8dc98982107a689cd131ae5362e15d8f929a2730dc7fe8dd703aa0b6c05d803b1a760d4c83687b11e8e084410a82d30c8a38948208e1a978700440458c3700622f0c5e2c23919952f0e0458e17002230dc05d8d7300622f0c5e28dd704c63ffa5e1c08b1c2e00c4008834d1ae60b745e18dd7146b098c1af868d1469332e75d8dd6978b0d345e1c2d103aa08443f08ee11d8e34ea067c0cb03b5022e01880110116033c6658d13192a09140108bc517860ecc16581d9008a1e047ab87e71f960a0418f8d89a0ca0e3a689c2451996344c3c08fcf008a35ac01188430322337a689c2db0596416a685ce291bd1332e1228d0b19952016402833c99970b6c1658cca9a1709141658d0b0f0207643f3828107123d5c7e5834705b60f2a685c2451f9e01140138023016a30ac42182b900e2064468584491a2533d67148c2a819f022c06780311b1235ec1228c95004201143c08f5719e936266bd85b71af60b2c0ec8245069a3f2c3ee8f471efa1e2413d80450536008c7af8cde98bf1cdc2ed8766819f022c0188245019d131e6448fdb19a5033e045803100220b2c0ec84c71a920e2c6ff828102de1fac3c28fcf008a34c401080ce898f0b2c80e40cf90863222045c0310022033c0458c1b098e34925e9c6c50ec5131e26382391d7635aa263c0bb059607642638087034a36245e982db0fba1f947be8823050209ec1c4829b079e0c4c3a787610db21a9c6c544c78176131a5e9c3531f95022e04580bb016a02fc0618c031846316c0b98c13032a0b6c16581d900aa00dc0668cb907120f2c1e783471eb63b843cd84a318bd022e045879386da304a0c6c18d03910db612390328117022c3c982cb17a60db41238dc89be3187c3184dc99d7630aa5e9c1731be234aa3c9c2db059607645e982351fc60c3c14d827b0fd63f0c7b28793208a371e8368cd297a70b6c165905b0f162e9c1b6827d1a62098c7f1830f19a60a6c81f4ba782de05d40e481372069022e0458ba717a6022c5d38ca1032a131a653c6af0d192e9e01d82db0596076402a80370132126c6538235174e06543ce8fc31f9209ea653c03b05b6026424d82cb098e06540d08dc70ffe1e9c25f8dc91b8636ec3238f7b0fca208c36d86a497a708e475d8ca6974f3ff43ebc2391b291ebe11c8d30898f00ec16d80990936104e16581d900aa00dc7bb879d1f123f0c82c408b85b60b2c045816f04fa32240c58e2919a634c4065823903b6416c3d0427d85b60b2c0ec819d019a32e41c483cb068e40c42098f5a81170b6c16581c9026e09f46448cd310863e4c698829b0472022a13ec2cb03b200dc0ce827d209241b4209c2350f560c3c7be829b04f509f601d80551f26026414d849b1f1d033e01882cb03b2015401b8011019e02ec05a80bf0186306c6228c23180609f462d838b02e61ebc65c82810fae06fc0018f7d0f163ef42638062819f00c400880cf1af6306c20985b787ae359a0fac2cb03b200dc454802f01921eac3d887a31efa3d1c075827b03ea3f2a209c5b708262e96692834d0316337c0d180c9021a1ec47a387ed848e3f2a2dbc1590827325469282cb03b20d640d1841319be3f8c11a82631f9635ac3ee82a11efa09ea209c2cb03b2015401b8029019204343d587b11dc21dc47a3879b07be086424d84130c76107c6c04159859607644218f931ad60a6c11c827b069a3e62067c0310596076402a803700222f4c703827d202e382c5d28ba7188a308c1c587b70f5e0a0406781bf0fda3df47a58fbd114e16dc0ac4e0b85960db47058ebb1bc1405e16581d902e636bc1c582810fd63d947638d2a9c0f414c80b8e06a0570b741875017a02e0b2c0ec838b1fb63f1c14087eb1f1240aa829c2cb03b205d45ea904da09a34147f1823520663522826c2cb03b20e2c14087eb1eca3e24763902b99a63f8c11a8c339f0a3f2a5e9c03118662f4c70380312053382c80bcdf11a913bbe16e8fa49c173f1c7054edf87ae33aa705c3d71a552f4e619803117a6381e6228fc718252f4e619803117a633047e38c8897a7063c5e94df1a08640ca6e9cf650fa5366e0ec87b71f8e032c6694d6f988a0f5c6114d3783b20b2c13d87eb1f1208d467ac34d1f9530ce0b78031059607645e98bd5988a0e2c14087eb1eca3b1c6094bd380620b2c0ec801104fe0b2c0ec88431f260a6c13d87eb1eca3e243e98ec71f0a34c411c8fca8fa741b46a4427f99820e2c14087eb1eca3b1c644427d833e06546d7427382de)))) (q (q (ReplayFast.packedGroup 6 0x187c3194bdb80a6015461b86f70e3e0e4c47f8817075a1f245ed88dc986f1d2c0298055114e1d3440787cb07262f6c18e88dd18670eb447f4c2b914e0c74407839298470ea448c4c1b907e217a609c91911fe0c741c94c0b83c20a4a601c05700a213342424bdb80a601445d34bd9929a1ce41ba891097ab014c02883a911ba2e9e0db817a89ef13dc7c283531bf52e9625a8a3589c20262454c05700aa1a4c357867d1289221e25e86d0906313cc2ce482f85c20e841e9482d907e1f1a3f6c037106220b47a38f770012084a3ecc0b301311f5e237847307d212623dac7d7033a1ed23ebc7d71a4606946bf47d78346067c0d38d288fa703047c547b58342067c6a6464f8c9e30e416a8c408f5f03047bc47a3806a14cc457882f02291e660148035013e1e644548f5d0f151e660bb80608f271894344464f85920b1c62345c585ba1b942dbc4b70da113de7c28d48898f177c20ac5010b51103e2d18e8487e31cdc3b2436d869e043207cced901f20ccc38c8ed906ab188400f434b8a02174c2d4427381a206040b2418d82ca05a406c85a88083025c2734031859607641c583591c0d00460088041031a00c20fbc62d1f210636098905e809719243278718802300440188041009602fc08b818c809704940968cd2808300c402580411846048460941d385b60c4a0acc7390ec5012e00880bf0062045c0c6804a81d7176c305404b8062012c605811d1825012e008804b0061033e05f81c8809702fc025408b87e60fc438c407780aa0b341c58f528083004401881171aed00c60088031011601ec0208077186e0294054809d1b4238846588d731f02033c16d88a51efd033e11d81d51c2e34ec1ac8ec71ea2084203bc041011601dc03c807b006200440758da1019e027c1a58cb0819f36846b98bd917b600dc67d8ebb019605c46eb81d5005e033c3d087b51eae1db47db815709ee08e40ea82110426186418f834d06aa1c2c1c640eb9dc600c4045804102b232c41238d7300f201ec0088cfb02ea03ac16d8ccb0196075406787a10f6a3d5c0aa9023042103ae0208d7302b232c467d81750052022c03d8031002234ec70b80cb06b23b1c3d587b10f463d1c0758211066a074c0ea8dd704c60adc10541599dc60044018808b008205646b9807b19f609cc7fe8dd7005e0cec0c781d51f2634ec14d81f720d9056611c81591bad09ce70b834d19f609cc0b7836d1bae075406782111eae1e821b6c2631dde28d2139c8431f2634ec6eb829b1d8e0754017833b03ef07dc3ec87b082b3063c4214041811601ec04d80310022056405280a9013a01046b38d85192a091413982db114a10e46c042739af607641a68fcb0fba3df43cc827a83b70d640648fcb1ea20432020c08b02b20274018804104924122020c08b02b2029401880110082091461e903a8083022c0ac8031002209cc12280a520760b6c054807b0136416c3d0903500460db467a82db00f6416c06587a10082103c0b781da881f026c0e481cf0c1205121b6cd0b019e3fec0b785c484fb401c20542738116056405480a50062076403b807900f600dc00882731b5e33ac6e1838b0196008c1408cb90fd605bc7c4877310860f7c6ca823b1ef6103c31d81f51b7509ce0ac8031048a022c0ac807b006200441398023098e01ec04d818f108601b46ff8de084e707647058d0483eb12cc20f4159811601e4018801104e6306c0ac8c95013e359c12381f51dc6337a0fac41504f905661a581591af601ec66f85b706da359c0ac8d7b1ffa35ac66f802f00f63fec14d8f9302de34941a981f48b6f3ff46b5802f0472369a0acc5b702b2325404f8d67026e3f8c7788d6b054234da2dbc07919be0d34123827d9f961f847708d25019204320acc5b7174a0562139c08b00620044139824704fa1e4c81e82470f5e026c09b818c8f6f13e4290479384fa0d2c3c9436d8136410a1a5c2bb1f5509f616d81d900f201ec1a5827d18163f9c60180cb014632e462d838907960f3c1a3874f06da3e243f6427d84fa091c3d7d049013e40ea13ec2db03b201ec04d87af046a0c3c14d827b0fd63d946e387b7014605d413e8eb11aa91ede8368c888f5f01ec04d9049174e09f46698e131d7634c21a5c34b0f250db603e807b01361fac443827b05360c4c36c86e518a50d2e04d90430696076403b807b006e40ec0568c4b1d7630ac1b6903319a6033c065802f0f423d5c3b68f7b07be18ec3228d4e86db40cc695434b831e362a13fcecf0c1509ce13f82730062022c6b7809b205109fe1a58031011601ec13f436786ee25fa13fc0dd06cd09ce1a580dd0062022c03d8367202e09cc0d98ca084e70044018808b0696076403d809b04e60a6c13d87eb1eca1f4c0ec827b0fd63e2406e8367202e05bc13f8c3286cf41345ea434b80620764045807700f6026c008834b06ce0db43d787b71a0a36bc06580ad1c8a3aec6f0823903b200dc0178ffb03b60a6c3d080711eae1db42488f7b07be38f431d8eab07c239023dbc1d90f6e032c76f47af8f5e032c3db8cc1013e36ba3d7cceb013e31f21b6c03103b20044045807b06960d9c3d7836c898f0764705436d898e0db46a447af83b2366c6e987eb206e09ea1b3cc4506ce302a263c1d91f8e131a1a5c16f06961ebc3f7884319e205c43eb4cf1847233c23d7c34b02de) (q (ReplayFast.packedGroup 6 0x353a85cc4bd0d020fdc23650838b02420a85bc5010dfa1be42d585a9029611341c7903d0cf142d60a5844d0b5942ce40b88610b312b961bd8ae4a16321fc42f50af80d242b63eb8494918b231446580e7118d236e85688d701ca236a856c0e301c223da855c6b521531cd43b150a789f2429639f8718a1471cfc850c5010b5234ac2aa4d318c3e3da46988688a13f119424b4d239a4618c284ec05f2137227441f8488a1331cfc2a55097803e3a0c29180f501e6072284ac5b90b2d3f367e6888aa1271a5430b8678a123019c24a508f8b0e342a797c7351e5d42361fd8496a1171c7418f9089877a3272843c4cd1fb142166ff85fca10713e42ed90818e6e153a83fc895109a143a83ec511109a225283dc4511cf541e63498754a0ef1a4c1d98764a0eb081415f505f8b02239a82dc8690f3923be477874ca0b311442cb505389e61442826c74b18954126405884ea08b13e42c18522a0871e1c0108044a07f16cc3b3503d90fe205281dc61d0e3140de629867aa06b22d43aa5033913a1df63be86e2a06316147ff4ffd8a0217842d84c9d8e96046a648cc9d1921339e6838175198532767fe8ce702ea3272648cc911ac540a62dc8598a04713cc62d501d9896143a80bc74911093ffe2ed860c99b71abc3764c9199b605dc6484ffd82e205cc63b4ffb82ea32927fbc2df03ce08b27f3c2d903be09741164fe38df21c1429a4fdb89f214842a78551097e3aca7e7c7450d3e221445c8f80823709dc08d41ed83da07bc38c4fc990b621bc2fe4fc780aa0b0c3ce4fb79a520ebc0374fab894a0f9420b8ff708b13e9e30285ec9f3b030c2744f9989520f9432384169f2303346e94f8f9aaa11ca7c5c2d1034e3dda093c127022517ce2f985ce9f0b0e840b24f818e521d527bfc0bf01313d8e26084229ea70b5c1568eef83c20a4276fc01b1b863a0c0814ec78a0615241f987189d3b1404496447788f211dc63c4e459902049c6344e419f3e166271ec03f0a99389626087629c2f03040598c7e9a6b190469a4e138a820fcc3b18649083d382e14f80611f4e3ec2703c653046537fe43988ac9bf70b8404c4de18d163bb26ebc0c9019a31aa6e9c0351ec5371e2ed83cc9b87189c6ddc73d0e3136be2a08da7897e108a695c4b91a5536861d08d9b85c20f2a6cac3a11dfd20b602f848902fb20b40be4d8b90c222fc42f887f0d2e19e46c2c6f90ea50c5e05a807086230c5c04783109b03139c3074d7f9d0e1d4a6bdc4f10ab214426b3c4f11acd35ce2de87571adf17f46b5c873117d359e2ac87570a22212445d4d558a0216aa6a7c0d102c9353634b87549a931f0c4374d3b8e2618c269bc4fb0a4134c61718ef49a570fbc20f47f58fea223a694c0b700e134962478d2387d2102a4a6c70d0c651206240894c9a2716e42fe4d0b89f6148a682c4650695167e2e0859e99f713ec293439187720e4267ac4fb19e310242934ceb907621ba66fc8a710f219f2669c73f0aa9332e19088dc998313e429242a99d220aa2658c89d10fe19fa488c7130c620fac20548ff83fe007a473c4f90a451206240867111ce0dec1ba88ff1222081c650c3210689326623285ae990f102431b494f89b6184a46ec73f06c5120606e8481129e1c6c3a288ad0f9212044a7871b0e8a014c02888a702fa203c46e4c5b8a22312e42688ac987b1a5c33e4c339092204a611c61f0d11237646e8c2300a601541c9831d1865304e23285a8928f1f2445649458c4218c249dc86f0bf524d639f85830a9d24b60b085aa923b188c00f48ef8f9605f2461c2e1079d0d563118354915313142fd486389f616a2240c48110be218c3fb8819115223bc4a348a9928a24ec48e89350bae1204431881900a6015446188a90b561da41d983911895249638785a891df014402a88ef00a601541d383ab18250c0e1818ff2923b12043a4894d0e363a72454c48110be21fc45448c38902217c43f870f11521d8a240c05300ae120427788c30b3a24d248cc1c50c1d230e62d894512763284240870f0ec61abc35d86bd1186014c02b805100aa141c2808425125a24642d6846d09b6183c3ec8c99192614cc64349198a121c3c3b186bb0d7a1d9c2d388cf0132059427083a10c1e1f6465844818902237462d89451276328446188cf19821d8a467c6bd0d7602640e2883d89c2183a240c8cf124a316c4a2893b1942230c02b80511232131426c84e109b624741ff8481107a212477c892d0e6e1d8c5ecc6bd013124664a2893b1942183c0d4891917b21d9a48cc3b3128a24ec6508c3d126a16ac029805100aa05ec1cb87c11232203c1c848cf928a24ec6508ccb0c16161c46783851299332e62d8945127632845ec87630d761af44618a34838b071404c4cc1929a0eb447f873906de2442477c8ef19730bdc1534ca180a6015c2d985d70bb624d449684f50b3d325617486d09913039c0be4c5b928e19b44a64c5390fe2272625c397123131162658484987b251449d805300ae20c42cd859d124a16cc27784f5125a1cdc2c0854b0c163ad42904bdb901e1f025eac2890d1525165ed894500a6015c02a8bd50de61bdc38f867f11fe220c1d28819072624625eacbdb128a1d1c029805700aa1d3445387cb103221e433f870707262f5448c4bdb97b62464028805517aa0e9c3e388ef0fee0aa461cc1f3186f) (ReplayFast.packedGroup 6 0x11cc8f9c3f707d218c28f8c299003a11ca2a5c5850a9547be1fd8630a3db1c2428851eb87f618da8f4c3751555479e0db817ea3cb133c6ff51e38e521a643a9431581860c524b3c0e701ca259a84ac4f3212947862878535084e17ea8efc01f066247762828718a3b313cc8ec8830a3b73a1c3ab51d99e0e143a8ebc50519a547565c985b91711474e1bb837b14dd47461c189caa39f216443651cd897a1bb28e5c37b23930dac48a504ba0960f728e3c88910fa19fa8e2c3fb098a12628a3c55901ce06dc8a38d7aa3870dec8e0c36b165946fe1bd8b4ca37b0dec4a851bb9406039c5b951b98e361c7456c4a21870628828dbc6991f0146d61bd8b9299631d1c65851b3836e37fa876c03b21da04fc46351b1836e05e28d7c37b135146b64f1837513ad46ae17186e89a9306dc3008d4902f146a60f382df0531469e07381b719dd46960478299003205928d1c0d1020d4686583919f86ea2aba558cab106ea2c2a4bec98d06ea25f2615c74b185546761bd8a0091df1c7407388eea33715bc2ac8ae6a33324141ba88f2a32f0dd455a51958706287a66fc74719bd464e3a2874716110bce16182f28f230b1c3c84e138a8a384a03bc19f00ed1f3e04f87cea037091480d4f8b806e3e2a8c8c4b50bd917ce25085f29fb7160c7ed47a3834a1e8a0edc1a303b53ba61218ee89fa70b147e951118872444272cc4391cb13f760d08fdca17b0e1485e5069814641a28c7c2db1efd0db60d1836c8b3f13d42cf4279859a09e278dc4a91e3522de25288b691630b3c45848af807222ba7dcc25f1f71454e09e9152a1f7417c87d5131805244c2703c2e71c0d46361dd888c9f6f02dc7db489f813a227a8a0c2e122813a5e16f8e96a31711bc23684fb23130fa429351878e0a16728c2c1610b59460e261918185c60262831c4bf20c545fe26685faa2fb1c7c3a5889ca2f705848ae42a79d220a9a8bcc72b0ea545de16c8230a26702d4899479781661e5a8bac1df045d45ce1af89148fb71cf41b287150cb914b61a98125048a0324011852d021a021403c82170fb60112296c023048a1ec47708f470f0e085c03d852ca2e31c5c1b24f3584ba3cd28b7c0b700e545b625e82e30d0a1b428b5c4c30ec217aa44cc1d9113145a62f08d54a26f0e141bd897e99cf339c6be4ffba26e3fec6b4516799a2305408e8c0c980f1cbc393872b173904be0978c06a2271cf430e86569dd7444c775516581760c52889c4392225168e06c85a2a2c73d44089516183aa0b44108515f816201ba8aec4fb0b55456e05184a300c9456638c900722af18a400f515587ce3a9277ec1e71df9454e05c8048a2a304c4052804482b30f3c0ac83caa29f12ec2d285eaa29b18ac23186888d9f077c11946cd8d9a025c3674fc59f8a056a495cc0d024a3352491c55f0aca15ac5b549219256248c2b18920925715bc2ae892aa29713bc287514989e6143a8a3c84710de18023e7c0290f9d44560ea91149bff37fc30051458c06164c2f351438d5a196a8a0c3951de944fe0cb80ab1ba544f61a38da0a27714ac45151398a161c6289bc17702e2325a87dc03f0a9a025468590fb0bd544d62c381c89caf110c2248e56a2670aec187513182ee027c031512f8e7e0da23e7c1770f9d44b6318912b8e26149a894c5910b1e449e27c8526a22310c4888512586b222823bdc5cb10d61eca269c77b09a5448e13b8e7ea2431c4c3868554a23f1a641dd8f80a23b1c5c3888554a237029c12082c510ea374c3c080030089446621a843f18913966221844b1cb1445e00983ab075e04027bdc1d91ee52f0e1658f7a847708ec5e14fdb8e7e3f6a88ac23721a9438e39c90e2a22711242258e5ea22310ac626510f8c3a18ca886c7130e1a1542885c1b711c1442630e86368cbf20d43ee465b8cbe1c3432d510798da44160cb8c689acb008479c4c93992635940ba8c9e992705dc0b88c92a2071c2437e8534a2031c8c3a950ff88ca1a22610c735184143f61dc8f269f2306747c850fb8e6e43ca876c08d022e074487650f989e23c8a876c03b21d943de278850ea1eb06dc6de50f1812a00fc2f690f10bd543ce01f84f90aa1305e01f803b18ce305c2988c58a1e314042a84c0f8252303a876ccd121da04ac877c121180d43b6668803b1813303c08e8c0899a304c4096812519a143ae10c8f51022943a61af836506520f3a6bfcd7f10d9439e01f803d1aa60d4c70250e59db63f5e7eb88be984300fc01e86b50cbd307e60f82431841366612482591b31236e156830e918b236c46250e3807a43861e290df86520da286ec03f007a436e30e865ca05f1cbc8178f22a1b313c479185fb10a221b286bcf4d022543561628f72a037049480d50d38e261c5c0f850d185320e9c14950cf83aa0b4c10950cd9dba107a865c96506f62572864c091011e1d8436b50c787d211aa862c0cb02ea055a861c7390ec9168e2d1816c9c1707a4115479187160a7c3c881550006003470547918f7a3d2c7e1879104f200140304fdd8b2a056a0d3c1a705aa3f72705c2c31c1543060ce80cd022942fe1fb871891330b2c10c47f18346045217ec45d098d0bce01c864704f7015c33b81d904f63dcc10988990fca0be441186a484f70bcc13d87f11efa208c7de82fd0d490bce17a82f320b7416c35250bd87020de451150bb830e))) (q (ReplayFast.packedGroup 6 0x52c3a3844d18a64a864a391b098a71c7c955874718a62e4430b8679254223de34988f6a567188c0ff8632a5631d1c936837b11b2102495584fb0a4e03748bd85ab0e36052c1d392ad115a1f2495791b10cd2277a957c66915e94ab626d860f1ebe1262955c61d0c614aa619d82aaa54f06ec4b252a586d62a02945c4db0c1e4a2c30552a38e761c62945c587251607228c4d2a308da007400b91890b0e4052951c091096244d630791350c154a865cb926917214a7e1dd8fce9e871a7c9348f431f014a7619483a2a53749a47a1929091b323648d0529989e64a5e2788b76a52b185431852638962498a949c385131d4a4634f87290ea54a3e279901ca1bf088c86f528d86723a6a93dc37714c149d61c18a18a4d70e0c512526389b611ba92dc0b300d9495e071898ea387478491851a1a3e649ac2394b1d8b7a1d4a46cd26d08ba236447b86bd163a4684855923f06d62c64486809909be19ac377830d145546f63878766a3432c7493d88d8963b236458e903ba07648fc8d04b1da37a0ea491f8b1d24b542661bd89e6963b426447b8693247e42ac22680e70e8e1c7444d889d109221fc1b586790e0a185c2888b1d0aba2ca28ded0ab11ee1a4c91f844d0e8e1c7444e887f0cf2185c55683751601426639b9169072e1d9a81dd23f23852ad618d87310eed23de3b487630e1e0e5c2d548d991b223dc931837b075227d247bc8d924da117455a84db0c1e4a2c47b837b06d646f458d48f791ee478404c4ab5a4da23649218461089a426438f8ab50e8a0dec5b88927113a21fc9348b6f221e007c0ff903a923b2474319509991b2464c56d8ad115b246e40db8579210a0dd41c185bd154a19a484c503b86ee294a55ac37b16e923fe2628dfe91b349b41d488ff08ba2ad481d84db0c1e4a2c46c51e19f761bba46cc6ef0dce46f416e809911b247228dec6ef0dce3fc416e926f0dad3f067e086eea29721cc42b884d0e5646f281dcab524da0ea447f914b06f61d1438e924308c2113450088e1115a2274426887f24d227fc30e863107f60dac77c801f13ce27e4197903aa37b13c42de91e0a2970dec5024ab591fe0ea44f186710cd20dd44e589df13ae088c93748ffa4da23fc26d860f0c16117494581a90aae2ad4073837b06d6495c8de914b16592ad6936816f11fe136c22e860f2516182c946927515694a362c281c8a51702fc3775275a326155c26d871d089a16340e39275160e2b9c278889d203a21fc1fd926909322c04714910ea4eb0dd437786e71fe20b7436b809911e649be194873d06c9452e04c83c306be0b9c7f886ec956b06a42ab8b091212495c071898f038e2c3404c83750cd22ad458183290e7a08a41b248ffa29649b447f871d24de49d43a2844d1726227443f836b24d22c8c5c8832925164a3293ac0e706d615b40db92571e3a2cb45bf8329207549be5cb856d036e039c5d092578e3a1d1c3a688ad0f9621340bc926f0a21452e93688ff161a2be42b681b724862c1c8c9871d08c2113444e908510fe16f4934890515ce495c580503ba51640ea47fc37b24da490c2309193229649d447d86690ce22bd450d88ff221d49d6936846106ea49d4557832925164a3c946d03b0c3a443c76b863109161bbc75d8eeaa4eb1c74226889d24ea4a328a5d1930e3a2bec2b788ad232e213419486691606187439e86310e320fec8a5528f8cd22bf2946c71d248615bc0db8375210a0e0c2de909911e62a9c55692578a021cec78f910ea1330ca494592572077140484c873f207634aa92bced715c2285c30e873d24ad4a2e2c4850121461cfc81d501d8e3a4072944c0c9227d47b68f6833ca50f1cfc2a7528589b6183a941c4db0c154a061868305013149fe586869f160149f626d86e6a4f748fc552837515b149e634986e6a17f0fd485f5277913a49d643f9268a4e7443c32d86eb22263cd2938c1f3221d49be277814b0b5549b68f9846d24d712c493252698c2e1a7c33c448780be121a933c0c3061d41e683c86e6a4cb12f437352638752276a930c4bd0131437e39e90dea4bf017c4568841090d4976205863691b30dd446c522fa40248bc56c520186f64802928d251067946b68d6925b86f648aa92cc36b1645495e111865ca45b0dec9165255a44a278a8e8c37b23a1494e5c9837b15ed49463848514a49f02dc037524d86d62c52925d24508d949261bb8a48a48f0e0c509524589624732921c50902c616aa920c4b108d948fe1e2923d8e721d9a78ec5bd1e3948ee6258516a473039c62d52378652370a91ac5bd210948ce1f784b908d948c625e86d6a45f0dac58d522d86ee2992915c36b13cd48a61b58b20a44f288c1b88ab2a44b0ddc4e95223891612c429084fd09f611ca910c7370e3147c6047809123e1487e258860aa43b06dc6e6521b81ea007a90cc5b52109485e39585c11edd485623984b10931462600f81012311484e07980daa4231bec76d50158a42148c1f49014a41f034408051cb84e618328ccd1cb233146f68de8900a41b1c6c38f89049e133c241c9493b90b624ea905c37714e148261c18a14a40f0de44e4520586f22712901c72d07761d52900c375154947fe1ba8aa8a3f70f148fd51fd870a262a8fdc7390ed547e625e82e323e1461e8c386f30dea19fc858859ca30f229c6588859230d47de39a8660a3eb) (q (ReplayFast.packedGroup 6 0x30ae38f8c2aa7bf4c241bd836b27bb4c3c58d53db96ea15b45cb53d9a4064c149e8c72916514ea659f8e7f16414c1690193d10ea938b657885c115cd36d61ea83d71b5526d61dc838c935f0ed44ce49ad935a26d42e089ae936726ec2da89b29b5b36b41ea83db1b6936b671683d71b5908ee162823aa17b4ea485e930492d342f41c18968a7af4f5c1b8837312e94f5e4c98381147125ae1c28375070625aa9eaca5306ee2b629e9c3bb27a30ee458953cf966a2cfc5998f1916852cee1dc838d1f5a1d6259bcb3b1df22cda9e6cb21162a2c6c78c8b22a797452459f53c984b6095c1238c2ea78f034c06a8718a78b1c8c9ca53c3865a0d820e0c1c101314f06529855b14b549ae9358b0ca77f0f3c1b04b2b966219a45954a1b95f20e0c50d53bd877246da96fc4c925bd4eee2dc8f18a7730f3c1af53b78a1216aa5bec72516f9489e5079226a5bf0ffc2b68e5aa44f4b7c91353af96160bec5114a0f86f6283a9d6c50708d915d69d7857527594ed65b989c70abe2e0222dc4950fae116c76a49a18ae615fc4d04b618ae6159c5b053b389e64e5a9d8c73b0cb14ebe5b1856913514eb62ad89b092fb0e144be53ab8e522dea9d4d0bd13194e9e04783d0a3a7474c5835207a40e2c329d2c3e708414e8e7ac826ca0f31c8c45c9078a7430dd453f539f8e7a19629cec5d712594e6e1bc8ad8a73347244825397a676229a9cac72b0e5a2c7a9c9c0910bdd4e461dd88b5236d4e3e1e386bd0ec9233e4678762a71b13cc27a8b62a717137426a8098a16342c474553898cf242c42cd538786f226f29c2c73b0e32455e3139156a7074af400f53818ace2b7a9bfc4030a4d4df639d9158a5e71c242cc52e3a5c64bca961d2c315e128be1ba8a2e94570dd4515537b86f6465a9bccb0d26ef0dac59852598e7e0d927cfc5b920523e7c44651ffa4b22be21a8c37b23fd0d26442882507ba0d241a88e9aa6eb1ad485586e90f4e1b9a8e0d1c1160d49369268acaa6e748a45785371815e1b7c1648f3a912b1ccc18d8894a6df103432b4c1b983611fa9b6c79b10ce172a9b5c44d098a1252720c72b09ea17047208eda91130c6c3998888a6d316cc7b74d6f9ade3b6a6c2cd850cf54d9e2668dfe9aff35fc2fe49ad8b7216f44d6536586f226ea9b1c37906d60ddc4b553618bc611742d6535f897a42fc239535da16219e2820c03f20814d6e00e850aa6b3217498e535799d611fa9aac45108fd4d4e42888a6a6a3022c212534f8a9e154425f85eaa69b0b9c705534b8e6614da9a4c0910bd94d1e3a388ac9f3b3e74061809706254d162818ea2a687140c9104f31889a3cc2819c2f7206524ee49d8596a683140c38c533f8e46421499ec3d71edd4cee42c85989e330ffc264856d1e32452242ec85d1092452299cc3ff20394cde1fd901ca66b15bc84253338e8a1d1c5d05331910a22e43ac532f897611b2996c3ff1df14cae3a38884a6531a4c3b1532783c24b72992c4f308a215b41ff84c90a1e4c8e23f9321907e212a98fc3ff24a54c762798598a63711448ec5319803a102a6ddc61d1b752e2e3a38b8aa62f16cc948502989e640a2527c669149d3a762f08e9ca62b15d49834a0f86ea0e0c5074a4f8ce2293a989c62303fe18da988c72d0ea92db62bc8b6ca61f15b4591530d960219ac511530b970a13cc5b55309a6122be42b68ad8a61315e42b98ad0962f15cc58b52df86d64b7a983c9bd0ada26a2982c37712e925f6971897ca60712d422e8492a60312ec2f652fd89e2407297dc03b028d2d7e5af856d0af24bea4b9c66d12e5248e5af856d0af226a44918b6296bf2d7c2b992fc96bf2d7c2b38b6aa5ff107432d52fd8ab62de297dc56116c54be67da85b512754bde30b86950cf54bd63a4874715dd4bce4c6837315654b0629092c10a4d4bc6336866516014bbe9768af30b6a2ba2976c5bd0b722b72975c66d14414ba63368b04a5cf15fc2b389ae866302442f3432f865e0cc400f52e58c4607c2971c37b06d60de44c952e18e921d1c5c452df86ee28e290ad215092d4b7616b8292a5b71c5c38783c506c54b661f4846ca5af0cbc3118718a5ab16d449d8e7aa5a71cf4111861d0cb14b46228929aa59f0dec5cb51798b8245e2966c4b709d54b2e1bd9258a51f089c945c65d0cb2130420e526d9db2082a37cc6970cf21be43aa4b8b8e8a1d245c552538e924a3a911c4cd00be121278ec5591e3946861fb8630a33b1d148c4c4c9213945ee29a885510b940ee0db85fc8f8f468446c87c709f616ac921917b251646223e3d26d0f8e40ec8ce88d922f6117420483a725561264036808f016a1b5c375519d91b213ec2d587c722f6122c29380dd2446155c262814b24a646746a489e0a33b35248ce52c989ea165a963c04d028d3f067e086e6a58b0b6437452c386f226e2960c0fb0b1d4afe59083bb171d4af639e92bb8c521c6295cc5c10b722de295bc73b0b1d4ad61c28988942f0e0c50b52b1812e0f423e3c7c723414ab626485faa4d303ec8964c538652429a3e3c7c724d923de02f8ba68f8f4ac446c84fb0b56052c8bd844d0812149c95580dd18a6278c58083a70c2e4ab457c91b10f8e21fc934867911ee2c32629c8d925620e9c38f8409255645ec3a3844d18a627fc30b88a710f249a433c88f71409314e20484fb0a4e4ab438f80dd0b56) (ReplayFast.packedGroup 6 0x42f48ed83a91ed9476e42e926b27d642f4789893907521d14986948f0e3e0ddc1dc88a723b6296a8e2c5bd1fb125a61bd89689edb03ec0e185870c1a064c2d1852290bb21741d6910f244e24ee0f1820b0e7a089c1b2485d875a217244bcc9d16fd217642e855727b63db485e81c30c2613840e192c690bb46e4935885d075224ec26d93eb217a4f540e186130c1e16142d993ab24f2225a49dc85d24d61d148dc947f28ae52440e193eb27aa474c84691c506961614a4f861308a2131449d51c5915a21348e28377265a2b9a8e2d32d14b542369248aca92771d148dc88ad10820ffc23f485da372489c935819112724fac9ea943510ba0ea48e9893b293e4d1c439945528724dac2fd493ba3a64f542dc9439089a4234929485d9f7e1134232949f09e616e442e91c51275527e93d8af090bb217484a543592724fac93587452372489ca3f83a923a622b44428873117250d4a4f94558b6616f48518b3907725152a4fd2910bf613245ab5435a86a24e2a4ec20b2937077c92c4dc38642370a1c8c277072152660c3840b07d616baa4bc6b329021bb2152c277054952562e98d549e8711447a1549388de41a4a1b5491a90649168349244960719a4581548f968a19ac5214b498e961d1c5a44b418e921d2c5a0548d880e13f429354718d5a1a2a8eed1f308e1473637e8eda825b51c47a9812c9c2b1cec8ee4ddd8c3e443c356940b0d163a5ca434dd986e22a0254dca8b152213cc54d4cbd899237fa654cca923e64cbc659c9110b524914a414ca9a3e611c423984d723990a7e14f8e15197a0a846ee429f853e0a741518cb2853f32a414f8dd8a9170ee41c75489a7fa4292a43c65b27623b5a536c6710cd229b29dbc15f276d521616b8294a14b140485252ffa7624bfaa41d1f308d941a604b9068a9030b5c16e868aa8ff187c1d49473a8e618caa3ec277071951be0dd8dcca7cb4f94a37547ba7fe500c3745479a82e51de16d830ea8df2dd49298b8ea0d30244187402d805a41a2495c1e1052d04b6a05812d28dd078e0f1820a825b1ac49228c22823b24ac096811d182951d627286eca8e7187c691940aa8db006410554018d261ba29f9c3e9003d4f3e238862107d218da9e6cb7528da2e5a92ec01d24b9046e3a291b928024f3408d8af1167e4fcc5c453cda8e616e49e783bd279951ce59f83bd164151c630f868b0d1e1ac4a37d1f308d54f969f28b5ca8db2e845ae9325171d046ea0085b9279e3dbc37e872902362e629e5d3cb166951ae1708298a8032a1c5488a8b28023c62a34d40d14f9519e1fa846aa8cb149c38787171d06077c1b254638e2618daa2fc13f0b1d4fce18e811a962f15e458b53d1a68a511a98fcb5516d64c7c5c25345a81e4d127f1cedb111a4f420c8c3ad03213db62b9920883233db4955902d031e515c0c8813e912f1d149f988b911762154a2f946306ee225c52d8a6b08223f8aa31cae721f22c0244bc377063a296c2788896a8c329ac1bb8b00a7cf28341bb8a7ca52f4a5c7b751b98e3e46e29d5cc0727554a5ea0c83b9252e4f9c80e545f967243e45a2545da1e238f2a2dd25911ba5166172822ca8af4fac85e53018b564c042d7545596722a3ca108ae6a8a721349a3545185d21b5aa27c4111c39513625f841e9f773eec54f544b8a663e42a24cb4d076a2cc2a05c61f18461a3c0f0940aa88f0c84852544588d2308aa21c42b18ad51060fa8dc90dd550fe28280da9dbb14240af8edd287b4cbc2d75297a71a4a5a76ec5a90b5611b40af8edca8774e3494b8b66a87350ec1bb9438a8774a6c5355439a5362c02a1bd24508dd4a2602b84a9251150d69ea91d3286a0ddc565932515e150d653093251491437638890dd065d50ce3568c22a7ff1bbc9ff86e8a863294c2b68a64a85f1cf4a16d3fd0e3150ae5988ba116ba2e3c22884f6a8530c9438c5427968616f459c542590f219ea866c3e72199291609f858c947728ec1da8a449fa30eec7e85423a816308aa10c31d19394b9e2bc92e6a83f2b9c1bb8a5aa83b143c2788a16a4130dec9044ef99df22dd2a0dcfcf172550661dc8b34a82f023c1e7541587723f3a77cd33325fa2e0a574cadb1df22ba2a09c71d247550365608277160d3eee5d0827716993db61d78f6d281a02d47dd830ea82314f42a18ed8a81f1cfc8ee540d875e3db4377540b8d1e50263598290a0434084261815f0bd53efe30f868f1f7e18ca192c325064e007a9fec32b27f9501e01e809327715016a0186ec95372a6c54b8a8314fa2a2c30b8729063a1c7c83f5403811e024436b5401952a16e454853ff896e13929fec32d003d4fee25a84e4a7f30b9c11653f78bda130c9fac4b50dd509ee169827aa043130c81053f38ea61d6439483b91689446e01b911a942f0dec50b531589921802983c5bd16ed48b62d985a894374c54983857b16d528461bd83831421250e5a3869f168924e69168a1a9263250c49c85b5126149ae935837b06ee29d29f8c73f0a0a0cb438c53ef89ea17047914b0f8eaa2c3c3a953ed9d06007c07a8522a7d70e0c1bd866914394f6e984837b26124f542b6922c96db4f6c2b98b6ca7cf4f9c59a4b0fa4060ee458885b9161d4fa63ac8f81170e16e45c853e787fe2cca9acc5b926b14f961ff8b74a7c70dac58952938e2e0d82903d20706f64a4a9f0ccd30b11))))) (q (q (q (ReplayFast.packedGroup 6 0x4b414b801f146a03bc1fd8e2d03120e442c48b5f1b5938ae13186ee872303bc7a184911c5238ac3774189971603bc0a5818901ae03640c29197092a1c6409f85570b12135c26f87210e7e1cec2a1825f04c602641e6926505d61a4c1c84dad9b5a4ff4659814504be0d926d6c5e917160f346d6937b1df136b66d6930727a6393a6d6d1b9098e0d442dc933e961f4c1c1bd92ae872349e454d8dad161e475445c8811108e0e449e55279898e36b42dc8350a4cb4dec9bc51dd8d3e49fc1b58b28946b14240af85af1a4a122c22e91e11469465e077818502853d0e0778cb30a0a12540c984d709be4d3c04c8ec3060a09b417386e89c5b122c932847299671c3c38880da825b005c30f812d17bb1024318412d8322005c1d4861f0c6218cca058d250916117c0968beb146b02640e0830d27b904b618280f98d661baa00bc3af03224acc00b8b2b01f20ea45f5812d003e4fb49db86030dde0c34767412d832203e4959801716560ea45f58bdd25c6481c51a812d138b18746da412d875204b465989c51c5a2bc45808b0725a22b2a4e2c71f06f2266c4e194151389386e13b8e1a99670e1489b837b0772262c4c489851e8626025eec58727d928d607c83a903224acc00b8b2b17d616049f6412d8c3e04b431940f98322005c59592b301f20ea45f5930d0322005c07c83a917d64acc5958a350c3a2f749718db527fa429a5eec3a917d60a5c7898db517ba155c9f64bdd8bd232cc9bc939517b932ce9bd84c7268e32cc1eb88aa9b6b1cf4111928a97bb4c1c9e98bdd1edd32ce2638b8b268e1c6c84240b1816201c25f5d407233128d607c83a9146a52d4a3d4bdd8e3e51a45ee4b2b8c42101c3184a35802e06449718f130bd203e48ee83a9079a4acca3d8305046628d4a159395260e2faa51ac3a9098e28d4595836f232d28d61bd92ed277503e60c880172566187c3188633080e03e451a83a92816501c9f98467291217b49db4a35802e064407c861f0c62101c31992b323324b8c1d4801f1e26502c9db84670bd903e630f8633075204b200bc1912566244407c92ab221e1874a1683fb1dee005c691840b28660f9c6da83a906664b8c0e1915926fa28d465994991c57098c09f4a358e4238ac37486ef0d6e1ae451a523b86f60dd49298aa89c572e2c97181c3079a46e4182826304ba5154a53865b0aae0374372860f0b6638ac94b942a9c572e2c8dc923b240136d620583e7002e3bdc1d4927906664df46da85a927ee17b412e86b70cb536d62c493df25c60ea41e6816f1b6a38ac35b86b90382046a715c5e90b124f7c97183cd0dd6196c2628d291f7205b40a387b503521e447159307279938ae5c593df237237fc2634db58b12098c12e865b0dca3baa555cb830ab62dd208dcdb51c560f6c6d940f981f2064408d83a928722aac37486ef23d3136436b94511953087c1af4aab83220ea407c830528ae4d0207cc11b075250e4a39891123720f348cc92e303862aac65486e90dde136436b82e7196647a42ab860d0b66050c07780f90e424b1ca1593d31edd4b1e2b9920099671bbc1d494391952070c4888cb30b5e180c0c38142a3d32aac37483a928721a4c8dc8b8b27ca47a444288b927b147a61bd8b3786ea2ba63348aac9557064408d92e323320ea4a398911060a098ca5380ef28aa16143a080f8823751fc08d947a8f23333c7138e391b22393c0508790898f4b2c8f4411b82364b1c903411b83222444555947f07520c34182811b280e4d0477b92b327e6102c1f384c716be0feca39826303e646e49638b490e9a226c4058849166e2ba418e92cf067a03740a481a9210a16cc1bd85a927994b1e0c8811b060a51fc1d4891115560c34a0393411dee4acc9f9840b07ce131ca398263258e16a48048eeaa58f2e2c5af91b9258e4c1c9d59296a58f0dec9dd92afa5de4aba263d2c719a5046e0c88305061a51fc1d492b323324f7c08d84c70c62188498644c79dee102c9f98333200e131c3a05473a8e618e2971c97d25c52aaea3f8aab28f54eee1bd88ab07724c7e3348abc955751fc1d4855703224acc1828aab0c624d043109199261a046a555c191060a51fc1d485890aae24449598ef7002e102c9f986210c6609749dc8333200e150c2d4811ba7ca2aac08d931e955748041ba837b15562aa49dd8aa2a68318e4318825d268152d60c88305079e52ce1af825d0c6652c638a870d06c552be31181ff295b086c0f854ab9eb209aa5f5d3d317d63dbaa54c21f079d529e0e1813ea94b1c8c9d554a38ca21c62a50c66915a552462798514a91f16cc3065475827609b200bc0170815515e18283cf28ae51ce31987150e1a09f2a2bc25d06bd51560e18613174a18324c8c3b913214f969bd93e4a873187ca39542d8c3a088c830942ca86b0f3c46e44c7898e0262a16c73d0cb94f7602380c4a7b7011c1364b17962e4f720c8c3af03214efe39e8e8328594dae31182010c654d1e1bd92eea6831c5438693be9fbf135c7ef5307a5724c1c5c2530d9dba007a963d3fb0dce130c36b528f96de1a7c5b852799ea60a64047809705c651d292ec62324b949261949258a17b1cfc9a04b7d980e2df242ecad122922baa0c8c85d03224aac887861d080e0eb4913896904161cf4789928e83230eb40c8496992d242f28edc4091a75064642e819127d6) (q (ReplayFast.packedGroup 6 0x256496385fd10da3a1c3ab83b31a7245ca076c0950bda23ec01d80ed028a060449788d30aca04720c0c03b028a0604466857d0239060601d8145007e00f42b1811d11aa305c7318e0f1ab6335c322852c81db03b4484837b12b103b604a85ed11f6004c0768107020a1e842de8c1724f2356c01e8e0f022e00ec0a3824506a606040c58d91199e0274010883881db1e840768929012a17b447d808d0076305c46488d711a603ec46548d78aca04946ad48c986f6305c47d89050ac6356c46488d701f64c0a464c8fb02de2432076c8fb012a17b427d85ab11921e8460b80ed120a158c47c88d7121b3afc90e48f99ab63c440c0890d118d03b660b84fb0b560dec47c88e101da3c440c08d5b11a6243608f8dcc91f3004c0b78101011a00ec465c1cf028d232647d85bd0f4323e40e8c37b125d032647d80c903a2158c3d0837b11f11e863d08ebf11f603240e8857d0ade155c00992fb020243ec46547a18192074438787a111f615f42b1855712423c4446647a191f603240e8857d0ade1cfc1ba890d1e2623220e8c90511f603242ab803b03a23afc8e4892f0aca051c46941d181921c3c9d580ed8aae23ec93c85651e22234a064d37b120a4e549dd852b26f64e8c498858925a24dec9d193bb012a14ac2f688fb007e00ec0648dbf0376442c9a388d28193143401e93a3007e02549dd852b0bda4b447028d53007631649bd893112b21c3c04681d1039e04e408b816f1a224e645f58023019203b41af892d0f420ecc49b8f5d20da3902968d37b27764e6439e8411129524c604a852b0bda256447d870f011a00fc01e92d11cc6383c6ad8927126222fc439903b11c23c4446981d128dd4eee9bd93aaa7474dec9d193ab920a24bc8e4c73f23914e8e9bd88fb0a56241496393958e7247229bec3b526814dee1bd837511e61cf49bcc66911f94d66342846ca68f03ec09f4fb582a23ed29a0c31d071d4c360f982ed04c94c0e09288c6a5db0d3c6fc52d1807e00f47078d5b1cc624c48a588be92631c8476d875306b2191c48a873d129524a647d89310b7a16e449448d591aa16f446652cf90220e3a963c9590b7a24ba69cc03d069e0d3469c5297820e051249fc0e70a2d243e01e87150e1a0d9247dc93f11f64a5c957890e8eef1d2c18e8776a55f024c01e8321074a0d7c1b28739079d4a5e1ba893e8fb700fc01e87da91f70dec47d52958d5e308a947c84721ed49fe8958636a4f314ac49089270ab224fa8b0d2630fad1e560ea879522c13f4e1a98fd280d701ac24b51f98d0a47e25a0c74516812d263a28b489dbf007476f45bf806a16fa400c03510011ea616e87a8a4d31f843c38045000a084a7c8c0531f2148c62ed860ea4033bdc08151dd835e38b28eac7350d961d928cbd3751e5d448607e8fb8a0431d843074fdf81823e5a7dcc5870a453e7e3a588849e870bb43744ef985ee0f725ecc6bb17b138b627980e30a223c347944e2b85ba3dfa5b4c5d70c1d06465b085d303210ce644d88490a22407419c827f87f64a5474d41918ae615e45b4418f811e0244369412d875a0ebc00b812d075206445f58409031d064626d91e10dce4aac31884930c3e48c20c7c191002e04b426d86ef061a09fc715818f0b1938ae377830d03863b3c307418f89b61bbc18691e10dce02642ec8189897a183c0c78494825b064400b92b3075204b42048b2b0c621c4c29380f517d6007a096c3a917d604b40c880172566062495586310c4234247168e2b003e4edc98185ec9c5b005c0c492ab0c621884684861f025a164490a901f1c5a2d7c746ce592886313a716c6310c423424715c5912219342669581f50925062609685910322005c9598405003e0624389861d1a124edc0af944d0b5e117488685ec9a131c343898591161e2d7c2f48421240e34247318dad08623aa47364a9b9536023c1828f5904dd2c3e2a8944d0a9d2a6e11994ab061a099a0c4c1912566005c0968405003e062428493b702be16bc22e92e3291217b20c4c1912566005c0968405003e4b8c9fe8791281e2d7c0c447918e7a3a320c4c3a903224acc00b812d0b2218cc0c48a9b080a007c0b784050b224b8c9fe940f084217a49598297240e18cc3c894171eb22c3c6d6ce630872319a3c8c5e925c6481c1af94b30f6a3ee477584910f2234264d68385260d2a6e6ee940b091634ac7158eea946b4ff4a074189875206449598017025a101400f86330b2206249718db5084228d41af9417079e0c149d14a359f72087c7ef8eea831303642c8934f03071cfc971412d802e04b42049268825b0ea45f581912566062431887130e2a188454d8191031218c431087150e264acc0968017003e03bc06d80ef0c62188490a8183146a16240a14a358c421c3438992ab1c5a124c26b81f50bd644820c4c191002e4acc20281890e261c5451a8a9b803e03bc0af80da946b062431787150e26005c20283fb07520644959812d052e24740778dad01b61c3438a8a3502962e2c30e870d0e2a0f349328ef915364f4c7a18d091f3e4c1c9af90210b12393a7cfc61d1b921c343898e2d204244827a1d28f23ba2e4c5968f9f1711342670c8d091bc60ceca064ef9a402131c9ac83509c5b3bb476a85549b5b1c343898557269e2d7a51ac36529520d8a1c8d2870e2e23720c4c1910c66005c20283a92566) (ReplayFast.packedGroup 6 0x31fc63a82db11490f8632383e1095a105a9f4c395075e3bfa802d0050aa9495e07d8d4e9ba302645ec93f504292cf618686ef017a09ba50dc7471679269650d85730afe15e44d24c2f985e0de41c28aca8eab1d5439193e8984b151c2a481e8935f26bc4c849959ba208c24c8c9911329303e6078c25024a34b2607c135181d39869e994489ba31b3c13749ab92ce26aa6ccd3fd11b92cf63a4874b167930be4cf837b1301307e2ee821493e71eac7be827892c325844f980e513bd273e6cc8c1e92cf259c92b89e4837730bc0dd81af139d30be4b781b712b530a606b8164984f30bc6e88c27185e37446144c2f849a094c11e8c2e984f090c6134cd189ea14d2604d4810d661ba2095ccd102563022632cc6508723982a7fc1b71e5153f627c92a2a98f443ca6354fb8c3a47baa7cc1b726292826389870f141153de2668600a9eb017c073817ea9e722b43e481789ff713cc071851099d33fec67454f189f2160c9ee535d88a24d742cb54efa6a614d2a76c2b7221d53ae38887150cad53a613b93b91f5a480aa12c2a504ee50943f954e7844609b2a72c05f0911538e4078e7e9caf10e472b4dd1849209641298dd099cb15b49294c9b82ea326a649cc9319c9538627c85810aa106fe0b981bea9bf203c9a0482b915e20ac7ee54438e6a1894a2154dd803a006c199512b881244ac64352bb8e6a4aeaa6dc01b0a0e53660b285aea9af11742ea85a8a9ab188c1008c868ffb17843fe54d38cc23b5c34454d184c204faa67c45f0d1153362d285e6a99716cc78a54c9892201baa63c23304c922ae1dc88aaa98b2f643f454c38bca08524d9c4e1136553064fa80e513c552fe35e86e8a97b039c58054bb860a087c13654b99c561b9a4dfc6b91fbd26ce0e38612935b26b44d989bea71311449c454b7863a09dc1c954b58e5a1d141de9034a2ef18943454a7f94fe45dc37454ab8c4a529e35f868aa937150476b549987ea1684239547fa78e007aa3dc1f31ce951c62f08766a1bf0f1486f546f89f6148ca2bcd4f0b5d51560f68292a8871afc32b542b8412443a9fbc2050c654f9606e88e6a7bb10242904a35946a007a715c4c31c554f6639a86bf0cb134be0ce8195034234ba9e6c033014e0b0c3cd521389f60ca40b19212a79713e49ddc73f0aa106e62c3852880ef0e2c254867700ee06e44cc493589f224d2781d0f709e23c0a9dcc3bd063e0e3282cc4f520b14eae186822d27471894a3853a181a203542d5539989b6124a1a6c34d26f54e561718fde991b05dc0b88c8ca6f70b4410b52938e1e4a4a9a3c6cd0da2130c3b348bd85c60a62379c747117a21fc33c86f90de622d245ec8bd113a1bc43aa530d8966108a8c3c747230d397630580c10c19383638e88849c033974700863f1c19397632286411cb933966728c7a99b333646384ce99902338c0b98cee99cb33a40b98cdc99b333640b98ce4a43b009490e5303824204c40998c14a5f7090493452ed819a043a96cc51f028d4b4630f948120114b1e0f68290a4f30e840c6521f83da3bfa90ec24b0089472606184e6a2e712c496c50ef863e0e3a095c12b03523344877510b880e007a018cc7718d231ac638803118e543ee00e801b0666401a874c35325d9439e0f382df045541b625c83ef08494176061903f84c201327bcc00b001e3dca31ac9550b5e16ac31a8d1187d24cba551c4af094617ea542c5d70b5529fe173823094f3175490f85a892ef0dd41bd8aa291db344454388ed12ee29e43348a85255618741b78a7f1b6a2caca164cd78b6a17f2504c6b50cad23b654388ed0e7e4e82476ccd714122a1c4bb8a7911da19a4542836f14fe38161118c5127fa49626dfc227041525de54389772741354e28b80dd06892fae110809892ef2a1c6888beb12ed34e6103910e9a23282466bc671150d25de1c2897698a3189c20c865c982f0c84a4d945a97d70c8447683ed840e4acc75c8633068a0fb4078801e92ab1c4c2d585af07ee4cba498c4bb08d524a638b87110a9d0ce6278833892431d1481a491f88d216a2486c80f071d23f643788b90bf61b6c3a944158bc2105247dcb2906d62c0247cc0c11ecd23ce10583a51dfd235e0ef822a91ab02f401d8f78919b0fbc7768de10c4a1092465c0cb032a055a0f7c295052207bc34448c9834a41723edc0bd0c064fea246c0b7091a01ba296c61f0d15074635786e88303133478a4095919202543ed81d10e3e060406488fb007a0dac1bb891511d2438c1b2891b0e2e1d2c2968557119623348f28954919b232c48d871f119a132448f88d5076203ec67848d5807a00ec184826c919b1d2c6ff48cb807606a49a3910a91930dec3ed48c78d5e1a2a0e8c7db0302032447d803d007616240a38145035203748cc835f06ca0ecc18c81d1007a00ec1bd8377124e23a46bd884f104e202c1ee930d06791f6e8cc87a1920a19a43ed88fc8a5b00ec0a38f111d7d06060c088c7070a24120c0c37906f6234a076c3b3207d025604a80c9007a0dec076837506ca23ca076c093007a0dd447983292771025649780ed012a045c2c7409581da02542f680c911f6024c01e81810a5a1e8487489148f43256439580dd0aae00ec87387a1124e147c69c90e50866109c62847a192b234e46b3452da58e23ea0c0c8d301da155c04a85ed11f600f401d813f0352))) (q (ReplayFast.packedGroup 6 0x32023edc4c105ba54e211ec2dd1f2d049e0888c6d0076049c3ed8c74824f08f425a80bd024e32043018f4309d508f601d84b5017a02640938c810c0613ac0888c6d220a11dc63d82e705c62f646388c730bda08f43228bc30a565504634412788ee049a3edc7a72a6d11de23b83e718f2553c23b83e707de1f6c05e8f590222050a3edc4970fb511de25f803b289a10742a08c8108ee31c42228c7f017a2fac7584ee985820b24a9d4477a6f63ba463f84bf022231b411e847705820b14a9dd53918e911dea26863b097e10742958c69032e458c63b80ad1ef63e44639847718d54dee0888c6d097e107463481970a56513431d8089047a0d4c321516386b2458c9bd423d847a090c6378ebb18e93ba60888c6d097e107463481970a56513431d803b017a54ec6428ee918ee0d6404c811305c61ec463995439e8e2262a9dc11118da31a40cb953b2a85558e2248c7e815b02a4056955caac30444636555f8dca13aa053c0ab014e557663681111801556e63c8eb518f555660889504aaaf108c63d555588963202aa9c125180155460908c6caa8f096c600553f895a12bc2548c7b1906526c63e5449a89231b2a8cc34f18ed54361ec8c76aa0f503c20e544987b231d297fc4c10849456621c8c00a2a70b0c1678c75190a030c25b8ff0a07f02ec81f5129849e31ba875c43318f5403e26086d09d870444a804ec1869e31a2088c11122a63b0463b826121d50446a8c94492a1a0444093c43518f5044608884b7201e31a48a981170aae08d463895471d6a4554639863b0a56541c5e1954118ea049c4524111a2a608d4638803b190a19048948ec31902403c08b8c6906a654fc22284350fc231fc63d8ee11d6a455425983e70e764bfc29587130e2a04440639158a25331e4894843f190144a663c813d087631fc3049128aa1b111463f5153a2a632042228eb118fd541e05c803b2a1a0262760d55118f610bc63f8ec12a0d554601d80b905ca02642598c7f088a5462321c6430225553e21d8c7eaa9b34ac63e554b8886107c1f38c78aa8f130405c803b230143ae1ea8c7482af0f6463640af990a1b7c25180af0c760b042958c69006a068c86a8c7105be19346398fc710d21a9435486770ea231f46418de10a82055a86ac1a3006a0d640048f771f0e3e2400682188013001c00490eaa0b701540ec90d5046a09040268c0082af10641388191190a14ac31d80550582023c2e985a518d231ac01a819d2a9231d40ab93fb265e31fc33986df015e416a0abc63b0b4a31acaa48c75033a375c68585931902015416084752a8e31fc4d28117227e043c63687ab1eaa055c0b787d2aa930b0416c82db18e231dc0ec83591d79551e0ce80350dbe02bc269857b1f213af610c8f512181064664284ad095e12a463d8c8318fa150464091770a823bb447385d30bc22db43508191172615b45b8427b895209ea093c63b0a5631c40ec8c8118d2049c63b82e90e7606946418ebd0e26151c3304ebd98d2069464180870c7614ac0ec8c81024e31dc16d8c7505d2321439d85511d7a112c60041278582023c0d1835904321f847708113024e045c7ac8c00aa43111c60053ab8ca647c27f0c11f18d10a76161829d1fc23ec2864c2e50032035c8648719281e1cec11950c980360064172803d0c9608ccaa38dc918f6475c3ff8c6121924eac63a83db2a4231b2aa3c35b05ca079c1d082990d064294a07816caa8b3d74aa2834718d2049408955459d1247c621c8c7a8bf3128c63f44778742168c01f84bf1bf6026c23b8c75017630042fc8f0ba03631c22fcce97060e439c7fb873d06b6193438c44778742168c25f8dfb08ee31f476b85a523e215240b686871e1511deaa283a10b4612fc6fd809b05c200d402b849d0f3e1f8c2fc8c8120c6150463c8477083a0f8c22a801d234b19cc14c45f9806a0e8409185f902de3e148d28da100361894a175545806a34aca268daf18fa006c6408f85024605bc2fc55438a565504320953eaa831f847708353022554fe1698353042d54f60068212aa7708d47585539807602ec04c553787ae31daa9ac3a7117954ce02a82cd1eed54c624f84a1094631ec6418c851c56544463a552f9d9a54b621e8c789ff30b141658c751ff231caa95c4b70ec2180c2f6552981163a92a93d007003d549601e921d008a31bc0ef8027003e401c63c55238e9e173aa90c42f1c2d5416a828c6caa3f077c12f822c91ab12ac46a8c82aa3b10bc63f551b858e31da217c433085e3004a8ccec31901526625d9498aa2b12e432d4f7b80aa3dea206c24305a6191c2568693041a103432d8481086a32047618c6d18d202ac0cb83531ec145ce24591729dd300ec05e87fe91ab127c46a8c7e9d7b1a4c17695151dd202ac63686e91d79545636e864104860b14a8a8c6b033a31a2a8ad51518e62f0c3f288230d4a19cc33b8c7d2a2f16947765515897e00ec6fd80b9220d544e1a383d09dd31b743208243058a445402a8053001231cc6358ee904260e84170829b0fca0a5441186730d4944561628f73222a0764637914118e5544625f803f2a1a1ebc04c8c7f0172543e2248c00aa1b0ba41ea8c769d7b02bc75e8c7e9fdb31a47228fecaa170ea40b65509849631baa83c435190154161ed8c74aa073aec11c8c6eaa030f6c6365449887e31e29fac6db0dba) (q (ReplayFast.packedGroup 6 0x31a403d92fb18e220ac32980d7190a31ac2578f9088a7006c20e8c6908a6320c2a08c812a42044423b812318d916fe641854117d5114e056801b083e18ec20e85050a5631a403d80c7034a12847c38053001231ac63880d7105509ee63480c7003609ec16c82db05ae31c463b8c73083a107c295863b0fe20f067a8889884f72294a9c950f18fd00c602a8c6900f6031c00c81a3006231d413d8c7105b2229463f83c11fe254e405f8c0118da047c76088011f2e12746428c7d0ca63ba42fb43c1806231d413d8c7105b231a40d18055006a01ec00c849b097e12e4260879b0f3a320c63e8c85103e21a433b81a70ea20d1c355863b046509ee63481a300aa00d403d835904f6126c25f84c10f36320c642881f034d09ee634835903b200c463a81a300aa00d403d80c70036004c13d87eb103a3ddc14083c10d42321416e87db01323004212c0bf18da047c9bd8f4e806331a40d18055006a01ec063801b006231ac2128c7d08a631c41ac85bf04f620747bb83c107b21274253874f18da31fc64187d302be3aba2dfc49b097e13047e38c830b7e3212229c03118d6036406b8c69034600d400c882b08a6025c24d84bf098208cc7e38c83190a0d1c2dfc821034d114e0188c6b01ae036441587ba884b00c463580d901ae006c25c842518e220ac20f4425897200c46358c690346015401a807b018e006c0ec835904f61fac40e8f7705023ec41e0867305e2545c7e58c830fc2171c77087f084f73d947c4811520a22262018cc6903460ecc13880c702961ee40ad85931bc22334638827b18fa3bb43398243006109ee0638c6903461ee40ad807b00aa164c6f088cd18e20d642df8c8303b200d400d827b084a14ac7c390c108a62f1213dc63b04f63214a8881569bc312fc25c8c830b2a31f2466c05500f631a40d1803504e2052c466879b1dc23f1c434801b00323bcc642913b0c7619346f08c7d0dba19dc352513b98d2068c03d80c700361094295834f1f0d3bce1738653281d233600d8019093623347038653065a50fc21248cd8936321425784a9190631f44668de10e2a3bca3dccc69034609c402a803500f6006c3dc8f4b1eca1e6c24d87bd18e244ec20f82e70936006c0c8841ca277126c63480c70036004c00c8099281e194c64284a318fe385c8688c6d083a44ec600540f846610941a3852b21811ef63de8fc30f723e240ec835904f20bc41084fdd848631d4122950318010b3624d80c70032130426184bd18f6320c63e85951fba0f94166537b8486092463a953918014bfe3ad8718a34b004c04d80ad013212dc63f51539d763002864c42f18d9406670b80c32a0920ae32686550e310b3622c83892349020e80c8098810310c463f407b8582004c041807b190a0064040882b04661b0404c82cd18f640662188f7198fe02f48ac482b80f632141668c7b010602040638347065a20ac31d864b0d7e1b042e6940f0a1231a42f78c830f4631f43428c730862454c63f482b859a31ec04180810582006411684391802097c61b407b859a31ec04180810582006434982c918ea01ec3c9822d05ab09848ac407b85aa31dc166808301020b0400c807b0466510c1e8407b81060b3c6398687059231d416a8c770d260b34040807b058200641a3832d06ba1c6463480d918d6195c1168fe7046a09846378c01004a049441c42cd810602041668c7d1dd2321416a882b18ed3ba600d80191c0e194c340832d26f520ae1608013059a31f425c80990102006416782c91dd231cc63a918f105608ac1838291074a04fc971482b859a31f425c8083059e31cc343801b065a541a166c0830102021403d82c1018e0064226882b068e0cb41668c771ee231a48648c85059e0b246398c751ea631bc3c9822d207e08d46008125004a406408650c98036194c97f85052192036a166c32d0106020400d82d5059a321463986530d064deea0792fe9ee30e244158347010a031c6348f71180204446368121021a1eac7aa937b098212fc6428c83059e3f7463983a118d54dee040801b1dd23214329841ea1a3004c05e900a9ee320ac196801b089231fc8a984b318e60e8406d8505083920ae226808301020b0400c82331c0e1e4a165cc831fba31f2041c081059632141678c7323520b5404142cb859612dc26087bf98fe1dce2188c7a85970204160801300320264165829918e60b0c63a953918024eac2fbc6d1061a08b2165c2c100260264040801b00320cbc16585cd04661b4411686d7061a0f14a8d8c748b9b192ca5142cb8036004c197838901020b0406380190a1203642828c6908e631ac63e82cb0c76194c63d82d110563dc464142d1874e3bf41d142cb84661b5c1e290d12539020663882d1059631dc639839518e20b1463a82c1010254e460082d118ee004c7fc8c7f059631cc1698c850036006414c86830796230c196940f0d7e4bfc875408198e20b4463b82c101020f3c1658c7305a2020e1ca8c7681030b4c64284bd18fa130463d83e50986320c0098ff918fe0b2c63982c518ea0b4463b8089010a020c04082c1018e00643a786c505260a641568389074231bc63581d50b2a3f743dc87bf0ee621ac01285cd180217dcab04ff985a6321425b8ff8a2a7454c1658c709d7b0b4c29986471d793e5e25184ad18fe229463d4f4387ae02fc6364beb888e) (ReplayFast.packedGroup 6 0x31ec0638c691d8223243d988331eca002463881a50a66003c63580d7006a01ec00c8f872a66002c639841705be18ec0418233190a0d8c46e87390ea224ca004c453010231d40188c7b02aa3214323815d18d20694299807b018e171c0048f8682bb00c463d8c69018e0b5c16d8c7318ee0d641e088c882ab020463a8c69034a00c463d8533001e31ac03d80c705ba46940418dd31f0e055408b834706b231b463b80bf079605740e44083801e31ac00d801900aa015c639808318f905560408c7505ba469463481a5006231ec299807b018e09ea040cc69034a00c463d853300f6031c0538081180204446368221190a055413dc1211ba5055600c805500ae31cc63e81550d0a22f2110c0a718d206940188c7b0a6601ec3238243008505560078c6b07425432040c0a70101020e25e86850532058c239408198d201ec0d2901a80871fb47bc8416801f00c463d8c69006a01ec029819d010631c41668c7504f6029c31d8043190614cc255944b0f3e045c4198417001e3dcc11a8241009e3002021c15518ee0b3463a840d0026020404c8043190a020c638803118f631a43b08221093e235470b8c0118da544c4504221808632140aa8c770ec20b3463a840d0026029c040809918d20674029814b006a01ec063801b1f7a3d54110834707a60e24197815b01b6164c282939284430b3463a80a7044105561668c75010631c4634835902a90b360218c85010631c4634819d00f60b748d280812a72406c6004081808632140188c7b096e020213dcc69010631c41a98c75081a020c638803118f631a4009827b0936127c46a80991c2e30044508c6c84f731d40aa8c77014e010c6428c69033a014c0188c7b00f6031c7c3852b0a6614c46418c8118c254ac3774155881a029c0218c85010631c4634819d00a600c463d803500f600642fc8fbd116609ec0aa8f55106a14ac299853118e60e246418c81059a0a64339868518fa0f9422c85930bce18140ab45f9806231ec63480130936127c04c8c7f017a385c600912518d910360538043190a020c638814b196631a40ce803118f601ec063801b012e0ba41718c7718e60d641c587bd04f6056c25584a5093e164c6418c7d18fe11cc36385ef1f2a14147c64043810631c4634819d006231ec03d8647095a1aa43558c75014e10340218c0106b217e463b46ab8d52025c0188c7b010631c43238c69033a031c16b82db18e631dc0ec954907160d6475e852b0a6222c40218c8319021f740568f5518fe45140ad46a9806231ec0418c710c8e31a435483530b8d1aa6634808318e20d4c021c03118f612b4634819d00f6014c01a879d1e8e020c6388647018e20047b082190486075463a8c6f0086454a2e3c03118f631a40638013013602b404c8c7f096a12c464187a318f9020e0188c7b18d2031c00980190106171c04d80ad014e31fc63a82d91fe208f4804823309623214641834718fa18fc3d145c78b8e31a435482df05ca0b646398c7718ea0d3c13d46a980a631a40ce807b006a052c04185c70f363b840188c7b018e00641198347065a10c47c388c901b631fc29585311906142464084b50c06179a32ac76106c5171e0188c7b002612b4255849f190a320c63f82e71fbe4024a82422198d20674029807b018e20043b781212ab9020e0a5803104420b2c63f808305ca00c463d8013096e11de7b88098859700c43b94155806231ec6348053033a031c03d8f870a6232042998c831002045c01a8fbd1eaa0f640aa8c6d02de409a13dc03118f631a4029819d018e01ec7c38531190214cc6418801022e00d47de8f551a8205bc1ec902718d9020e63b814b006231ec009822105ce020c24d849f013231fc70b80c318da543463a40838062052c11082e7234a31a40ce805318f600d403d80c700261e6c7708ec11192320c2618082844332cca758657021f1c4c06d403184f600c47608c76806331a401a810f0b8e11dc63886ab18d6067403d80530fc21e744348fbd1eaa194c642803104421954326863b04f60d1c063801b002600649fa87b907120cbc8ef882b0a12056c35486a51bc219cc776874f0bde0b2a3f0c0310b8e11dc63882210026026c05680990f7712cc63f47b987a61d3c3b186a9097e208c04c809b0f3d1aae06b80d91055114e1a98c68806309ec634803108a517e616d82e118ea31cc05382411ef500c613d834700323e84873822b18ea31cc17280a718ee0ed4018447798d20d4c13d410f84f631a43559519021e300424d85c70036004c23b80991bf60ba40c88c851d4a17e223bc0bd08ee31fc2508c828d57043c600811118da0484634410f98d21aac092810e8d57126c13d834700321aac0478259049231d47f88c708d5708d4115824918e1043e03e80870936171c31d8c6900f6031c00d841d0a56043c770926918e2194c642953f2aa91a8663b8dfb18e517de63480130bed171e00d85c7083d17de3d380c318ee3fc41ac8c708b8f09ec1a38c690032025c119845386a631c213dc27b097e320c634849b034a12cc63f80ad018e01ec25c8c7d00ae200408b80911eb2554a13dcc6900f6006c20e841f0a5618ec2298c7f04f6300408890d1017a31b40268f59032e08d411081170c8631c213dc27b18ea006c20e85050a56107c63480c72aaa150464181a5022a3b8409280a70c76)))) (q (q (ReplayFast.packedGroup 6 0x31fc09381331149049e7618c75022231b4093953902670b6ca9b412798f608d47618c7504c631bc1308c71007600dc0568c7f0062321432090cf0fca20cc25884b518fa320c4578c68806f3b0c63a826118e200ec01b8ff905a631fc64287db0ee500de7618c75007600dc64280310fb61efa01bcec318ea049ca9c849b04c231c401b826318de08d40888c6d0c82433c7c48133220a3dda099cc710c821a4c02b84812a2a31f2093cec318ea09846388235022231b416082dd05b60b5c6428c7718e619040cc8f7b094612bca9f8c7f1906049c0998c8083ab36bc5f541cb9fe20576061956282ab31a40d18fec824710dc220955a82433ad463c41158c3e18da044cc0123e2300463480a718ea0b64638824905ba321432082db18ee02b463f8079024a458c295844322aa31e2041c081085a31ea040c2d9207e300403ec8a52ac501ee16d8f0480934fa47c2404382da31aa018c0c30479003e600807d010e0224018800f05ba4022018c03d1e15003e6368c752a1a31b4600803118e2126c0058761008617b48b5800f229e31f42528c7b0a8232040a08d0b1349003e24d87610bda14ac005811f00fa00246eb8c6b001e0e2445183d31dc20d6c1ae878704aa5492021cc01174a4eac630403180fa021c044901a801f1d84043849b0bda45ac29585931f8a228a005c2e705d231c48928c768013004c00d8c69006231ec0078c6b01ae0364004849b095a12ac252849f190a320c63e8c7f0b4a11cc23586810e321d6c757914f18da180c9c58c8105ce0b74174812318e231d463b8127224a3002004cc6900f6031c00980091906048408a8043190a020c2618099001631fc70b9009017a31b463a8c01023e44fa005c1150012320c0218c850106002c0908c6900f6031c0408c6d032e09ea021c009190604540058121006231ec634807b018e004c0aa8c75201231fc021823502ba31b40cb8433180254e405d84bb009231f408b80571ba5057608a80091906004c0aa8c75201231fc040c031085e31ea021c1150012320c009815518ea402463f803118f60204638864700160484634807b0086065c8644155806231ec0408c710c8e0024641811500160484634807b0026090c0218197039631b208ac121010231c40188c7b18d201ec0aa811502ba321432390d518ee0b6c1708c7518e6090c2188bc318fe1f944198f9907c231f47538c78822b025c090808118e20024641803118f631a40638079015a029c63f8c750bee0b7416b8115190a31cc3d886472a850576090808118e231a403d80c705d20b8c63b8c7303460d6480141558242020463880091906003c6358c6900f6031c2d28c7d00ae05540ae8c8505d231dc0d18fe882bb05540078c6b0012320c2d28c7d0b2604840408c71006231ec634807b0c8e43547d58c770cee0b846394155812e04840048c8318d2031c03c80ad014e31fc63a85f705ba0b5c08a8c8518e61eac41a815c824302046388009190600c463d8c690a5614c46408121015a029c0058c7f18ea025c30185f705ba0b5c2f38c8518e6191c44c865f02b904860188c7b18d214c4640852b0012320c0078c6b002604840cb8c6d02aa072e3d7951c82ab181404780970bce057c0e7412198d20204638835303aa31dc0188c7b18d214c4640852b0012320c03d80c70242072c642808302aa554440041d5806231ec634852b010231c40048c8306b204840e58c850106130c208807b010231c49bd8f60839704840408c710012320c0188c7b18d200d403d80c70026191c0e58f7710023d847c481170486086463a81d5201231bc63f84331de230020e5c03118f6020463886470d260024641800f18d6006c009805500ae12046398c7d09761694239809927261a1c8fb4121810231c40048c83001e31ac0188c7b0036025c090805500ae31cc63e82e30b4a11cc64285ef0d0e191c8fb84808243048463a808f010231c4634803500f6031c7bb88011f12045c0e58c8505c631cc7e582350482012460041cb806231ec03d86470486085a090c08118e200c463d8c69006a01ec16e82d7190a31cc32380551e822262040c08105b231d41728c770242055a0aec00f18d600c463d85930b4a22dc63e412181020b7c639805500f60b6463a80a718d200d41728c7703461e7c3f182e7190a025c0048c83001e31ac0188c7b02ba14ac2988c810c0a04842f38c7d0b2622da0aec1111802020416c8c75014e31a41728c7703460b7c639805505ce025c04780091906003c635803118f601ec0638dd3022e39140e586050866057c2fa8c7e81030b2c040415589861d847d3412189765332040c009190600c463d801318fe12d423b400b8026026c0568099096a31fa004c03118f600640048c7101020b9400583470456048405382d518e904860078c6b0b66020400583470032002463882e50466036406b85cd02aa31cc02a863b18d206940188c7b0a6600d403d80c70026374c3cf8431106631fc4578c7d024223e46364155a15220ba005c00918e202041728c69034a00c463d8533001e31ac06c80d700f6031c00c88c90f6620cc0aa8f8700aa015c0058c7318fa105c1d0863b235208cc343835d0e3105560188c7b234a0552040c00918e200c463d801318ee3b04040809b015a029c63f8c75047a0b640aacc850c7e171a040cc770062) (q (ReplayFast.packedGroup 6 0x2c04d8037180200cc79c8027004a020463c4043801201540298c7318d6079c0244005806e300463481251fba00040218005001b002c634819718da385c0d28c83006e300421e8c79085e111c63d9063190100160068c751fba31a4005809b012200dc60080331eee3ce488d8f89000a14ac10984110c76555a021cc690016026c01b8c0100aa014c03f8c7318d644f47a7400d98d2002c04d8037180202fc636819720350006000811118e900060218037180200041258241021631bc0ef8c708003002c04d8037180200cc6348c77034600047bb8f891eca21d43c08091000e31e403e8c7106b23d8409080af0c76003421987f118f614ac1ab407d98d231dc0d18037180200cc005809b000221d43c0800718f201f4012808198de077c005808d006e3004004801f07ce47c203ecc6918ee068c01b8c010066002c04d80010ee9001e01b8c01004e0202000c04318ee31a4005808d006e3004004805500ae00040038c7318fa01f463781e127e631e408580810f023d74092836c82430d64108410b8016023c01b8c01046a09041158c708103002c04d8037180210f40228e17010101f663b8037180231a409280371802001c63481a30016026c1a78120808731dc005808d001201f4638804300aa015c6398c7d03ce042c9f98c78824304347a6921c8223002c01b815d1801042e00580371802042c63a80c3087a31fa085c00b042e385c0ab40af801631fc70b80c32891010e63481a3006e30041a380430ede31d2053c1df2a4d01f6106835e80873d0c005c13318f6002c02184bf02a9010e03e804318fe04cc63d80372a5e300203ec00b008631fc0998c7b006e300463481a50b7d002e0218c7f006e3004a96810b18e6010c63f800b026631ec01f807d022231c416280371802029c01983e702423ddc02b8c7d097237ec04c8c7705c6048c0578ed6824704cc63d805718fa12e47594121821631cc0218c7f026631ec01f807d0242107c6fd8099083a31dc17180ae82433e24005813318f600dc600807d022231c412080a7097231f402b8121084218ec10c911518ed048601b8c01006601f4053800b022231c4162813318f612e463e80571f7a3d541208097021631cc0e58c7702421d3c1e888c3068e0e241d0821118d600346f0815a824314ac03e811118e20b140538037180200cc005813318f612e463e80570f3e208c4358241008631fc2608c850dbe3cec14d84bf1906025c0858c730be61a9c64086730a7e1514a2a410b808631fc005813318f601f40888c71058a00dc6008241014e00cc0ec8f7b1f8e18ec7e18869087a31e41f38d2b1b92107c63e8c85012e19dc36f82810d4e0ee42098c768087002c0998c7b007e01f40888c71058a00dc6008241014e12cc021809905c631cc0858f7b0c76110c090410b808604cc63d803f096602641748198808704cc63d84b3007e00dc600807d022231c412080a7024606646fd8c73008618ec75a8c79004e054c41b87851f1201140858fca82a704cc63d84b3008618ec20f83df032231f4642803f024606646fd8c730cee002c0048f1b08aa164c23a906702a6320c0cd81a118da31ac0c2816682a7181c8834043832231f4642813318f612cc01f8123033237ec6398677022231c40ec800b00fa0b1401b8c01048200245e187dd0fca3df441a882305021a941c486d909ce11d422b859302a6010a091c19118fa015c0998c7b0966002c01f807d022231c416280371802090405381231ef60864350412380fa044463882c5014e064463e8057006e3004019800b026631ec120863b1d6a048c63c8c81004e3ce46348117023e3e0c6364219801601f40888c71058a00dc6008241014e3d841ac8c68833331dc0d18c68832304cc63d8d2b0c7604440998c7b00fa064463b800b18e20b140538ed70a5643546344191826631ec259800b007e00dc600807d022231c40538dfb18e634ac31d819920b631e42208c812936055663481a51905002e0998c7b0432002c64284a92a99002e0998c7b007e086464284a918fa126c03e811118e20b14053803718020904005815518ee37ec0c88ed684330864641807d022231c416280a7006e3004120800b02aa31dc0998c7b007e1ffa10cc07d022231c416280a7006e3004120800b02aa31dc0998c7b007e128425784a718fe321463e82e91ecd002e634849b026631ec01f807d006e3004a9f8c850432320c25084a718fe31f47b38d2b00161ae48128c6c843354fc6428c69026631ec03e803720c631e410b8c7f2a22003a10bc037087a3002085c10b18d1044608882e518ee072e1ea807c833302b49d19172822304440998c7a8223044463f803d201504ce01b9158822300dca87407d80fa31d2056c48b09cd022616b88da81033f84636407d806e300403e808118e200f40e5808918f618fc64280312ac5022601b8c0108921eea040c07d0c8219146428c7b05ba410203ec07d006e300401f91f080fb00dc600825b015a321401b8111010231c432d807d1fea0264639808905b601545e18c771f1200dc6008443089631e464090632a7e3e2c6414081806e300404091f0824f07a41164111806e300403e91f1006e552c600407d806e300404b843900fa31ea056c037180200c416e8c7f013213048754037aab202ec026811118da3b0c63a8037015a) (ReplayFast.packedGroup 6 0x1a8e00b84db250a1a8c35288d9092a02cc1d3806c8d4b136c37783b10612191a351c0170d464a0a350cc4b2659005e35084db158e005c56a83ff0d4a2c1c2d986a70d562bbc2eb85d316122b8c3918f0308222bf400586468d571a8426c89010d4e0c0c26d8ac7002e2b541ff86a5160e16cc8a488451d0e1aac584940122011aae35084d912021a9c18184e117b21ba2353c6a11202136c563801715aa0ffc35284c5160e16cc53d86a70bb62b8c3938f0308221aa68cb8afc8d4f0ffc583871b2326427409689e0802f1a9435084db158e181c30184d9098a2c1c38d89010d4e005c4f08ba50d5229ec8b7805f17761aac69b83fb21391aae2f786ab271e1ce48cf46ab95de278455f816902a2325a354c9e112020e9c1818abf0d522bbc0b481511ad20f6c6bc46a99a6e342c27d9173217616ba00bc6a109b613845838901174a005c5ec8375155e0f2486146a78d42136c30185d30bb6417c27c8b090a420fec00b8b070d42136c5638aef25ea1a94303860309b2131438d85b312022784140909d14f60e9c1818abf02a235e46b483d907811a9635084db158e180c2628b070e3616cc2b3857f0ae62b8c4c58ad50ba6176c27c8f1325ea2bbc584852113c20fec84e8a7b074e2afc0a883b907811a8648086ef0d423b3a351c58723f91a8618686468d2310249554687816a116a33cce5d09ce182a32fc0e702f1191e8e9837b232918d655885f986d60dec59745f78bee2e6c34f8b9e8bef1a5c34c8b988beb2e745d18695174101460288033013a35922f9c4b72abd171e39d85508b7f02642f186c50b5a16a40c6870f0e2647ec3b58da10d21151602f8e91055514fe35f87928a6354d415f44c788ca515c284810289731a3c34482e30da912be2b389a0895752e437744a1a8da041a24dceb70c1511de30e92a288af0c7419e445586c60d94172812688a705440d783b51e522f6c877444788a242c433c444186424f4221ec1e927f110be79993fd293910962f090a288271404609440d8e8a4e421fbc5591ae50fc6040871319310f861dc875687bf07dc34742b38ac216d47ec407f8c3e020408a909f03c20acc03f43d38e6a1774364876287833c9c45c836d9022216c979838e86bb341c6818cd5181a33bc8928cf68117022c20e43578032040a182c08f03910bfe4b082ff01c6039c4c442ff934e038456942df816601ca16ac7350ecd0b4e7b58766859b0b941e542cb839e0b2604783ca858b09dc97b42a98cf640f41c6429d8642370c9c14299a7fa160c9e584f910564962144c9471e510a06068816684f702cc037426381161082125c5090a0e3a8a124c73b04460d9438b87150aa21064a1742438d5e0fc211ec4c723fd08869e98b30843316e46bf42178b723f242cc4213a60e2e5a108c4c926ae4c52106c01d05220a5c171914c83cf119465341d982763aa20eac3f708e1072e3578764833313e427e8db483230c14a5f415d8d6641ca0adc6270832195a0abc3a5079d0556190925882a7038c62d413580360402099c13313e20384567413381c603944ee412f807a0b9c93041298a4e1632092cee70bd9048e387871706c504862288c1b20b1047660f89b30131029e01e80a682231e2c3fd889f09960bfa085d303181d02be27c93dc811b017c1544087986e18d2042c58f0a45020e144868e81031194347407f80da023c05b84ed052501f62498497009302dc03640438e9200de38e93b2804f4c1c3a9400f8e2a1c341b0400d8d2a185ca12400b840a443a004c11d025204d40974007812a0324a2e400593220eec4d740038d9a1b5425e868e8003000c01b8c01022231d400091f0800700dcaa3400180020b1c63b82c318e60b2464282c518e20214634800b0136024401b8c010012194c744835b06ba4d44092852b2a4a55143c0400198d2002c04d80371802000404380050006012470b400580fe31d401b8c01048200146384003800200dc03f800b018a001c63e8c6d001e31ec6348c01004e31c400187811eba3d5c76b8d2b0a5618eca9e88a2800f31a401b84a9094e0032001cc6d004e31c463480371802047c03f800b018a31d4000800f18f6026c0228007000631e475a91550c7614ac97d8ee11145009e03f8c7500fa00040078c7b008631bc0ef8e07004e3212021cc69006e300408f807f18ea01f4005809b011e48743c087e7010231cc1ec804318ed02063c487790f0220a403f8c7500fa00040078c7b0016026c73e8e890c76321436e82ff07b20a6c63b93a71dfa1d3c33986a2800b01fc63a8001006e3004002950880ff00040438c690016026c01b8c01018631fc024c0491e1501f6000808718d2002c04d8091011e00dc600834700fa31c42128001068e01f4638807f098a002c04680372a62031203fcc69001600dc6008c7f1c2e030c63688a118e901f60058049203231fa024c00f18f600dc60084a10946320c642865303a9009e00584a31c2e5402007cc69001600dc24f84ad095631fc70b800d990a003c641400583be002c0478037180208d4116800504b231d2002c00b011e030c7cb8c7f190a127c3298c7a8003002c046803718020024000800518e20034013835b06ba09541278c7518de029c0418c78804f08d401b8c011e6e44a2006cc69006e3004092800d004d010e0eb829c804f00040028c710086))) (q (ReplayFast.packedGroup 6 0x46e41328a05172e2d340db874b16da4212132d1b918420dec57d89e515862b6c0db874b266906f607089aa835b05341d383af18420eac90383a707560ebc5f58fa90a0216ac0a68c210b06268436f9264829b14045f585ab0bbe16cc7d483a7075e30841d5829b115606b40de85571342342c29080dd07d21e6c3df80f315aa1b7c78f81e927a622d41328ab3029a2c4a132c1b7074e0f342d983ab0e5a3dbc9138bcb15c604dc132414d836e1d1438f836b1322207478a93311226245c1bb814d094522d691589e28f7f155c68580dd178a1efc417cac106f2266a3dfc7bf0af626323dfc3b9036e1d1438f899106f220749988f1506ee014c0a688d109451e6e61089a115f20dac59193870dbf342c280852107d24ff4a448c2101e6455c57741bd835a1d1428085ab0b663ea41d383af075631bc1dc86df0f3614841f481bd110a3dbc56a886f0e5a1ca43df903b16461fc45c847bf93ce1fc44ff479b8a0216ac2d983b90dbe160c0de46df8de21c7c76d8af90f7e278a0dec745037a0b3e9c38af8837b2214437908520764a9a0d6c5010b560eac1d383af18420a6c2c985b3035a155c4d091b90e8a229c40781bd0dbe27d4a0c8b3515b24cc416793408dbf0e9c1d583af184216cc2c981ad0aae26842b681bc859f1a4c02991b9036e053478a86a5098a0bb436f86ed1802254c11a84a2837b46e43a28885117246345918b4307723dbc49c872904922e420d6d1b90e8a229c4078c6f18e20ee49988f6f0df61bf41c682cf035a2dac57c923913f906b6029888510de421481d8aa3035a06f446f89f50f36316c7a5882e91571c6c3a2850117d616ac2d983a7075e30841d5837b115622d44d748ab86f614045f585ab0b660e9c1d783ab11561c6c3a289d9036e15e48424beb874e0ebc61083ab029631442d98d4f17d61c6c6398745110a21bc45c8c7106f626bc4ec903b0aae15bc6858ab698e70ebc1d38c21075631cc8df8ac298e72fac38d83a7075e30843a5888510de31446a785b3075631cc57d89e52076155c2b78d0b15b531ce1bd8beb875e0e9c6288d4f0b66052c61083ab17d628145cb8b0d169a06dc38f874b210a22b42ab87c91a16197c5ba4beb874e0ebc6288165002616cc0a58c210a020eac3a28c73158231bc1b583770aae2c4c521824917d531ce1dc8c710de21bdc76d8fad291531c61dc8745114e3dbc40786fd291531be5a189ed1582303e0db8c0e98db4734a454b05a14215546148b0498d741944494c69876a43ba630c1a322c5314628083a7075e30a438c861d214130862f0873713660b4a60dce0d10de1c741ff84c90ada504c30081772135303e38f9084981706dc8424c01a4162c2a5f5cc2915dd2f168658bc5070a278a5e2c37921952f0e1bd924697771c545774b0989b61bba4d9c5010bc21ff44d98b070b5212f47098cd293d30fec558499792be2c24550495f86f64f8a072c99713d203944af499781ce03844cb4b7d86f62c4a58ec36b16130dd45604b078a0217848404b0590560d9257ec8c323520d7a57bc97724992bbe1b2836329521152571c301060e026256ac583208a258445b80c921e52b1e5ca81b714052afe73e823305ce14b2558c2050c712abe85c85a88a2f145c824845694f7505c0e74a1f87564f524f8c80f12012786824833c93bb132487249b38a0245a46149220935f2aec87e8afa934f187c3198d231a61268606490f0932346c44c5cbdb12012586a4a85d3239524ce35787fc92030ee49a048db8bca389246cc4f50b8214d2446c3bd111923569e28733166123362da94ee9197114496a48c989ea45ec82c48bda60e2e3a45bc0f3003d22ce0e7813e837f06540df48b181824002457c55b229522963958b1c91431184a6d405580aa4f32444c0191db912b62568f2e8be7030c2f9415b8e76056a43ac62527b121a62c193ca906b1cec628482f82e2232a13dc74f2949062e0c5827a90531cdca614823816e5322410c3212689207e38e907e903b1c7c82548019e4e3f8a3ffc32d06c9128e25193708e471c7c44444ad98424dd2179c4ad05e515d63918b7c895f12bc2ba47fb92d64f5a3f8c32b25791fb6344868f098246021a8c35126e506fe04f81be8fd7067497640ad896202b23f3c5a51da91a16171868518151e2638791708f0b1c3438a8262859b0b3479746a9872e3eca352c74b2095192607e9044802f005c3528b050d522c1a00bc01715ee2c1c3c48b090f0a16f457185b915de0dd45578901214619c450f864925a51f962fd8f310b2d1f862718bfa8fbb16f487247db88122cac31887130c46486c29347bf9ad640ea3dec4cf0c011926280873f0b5247cc66990a10c9250ba3ddc22d1fce1ee631186328f5f178c10a47a38b724392354c9010cd21aa23c4c5b30f0b005c57b8b070af22c248c9801715ee1c6c99f4781844e07c23bcc71d18b51dd62c38f108ee7087c11186d08edf05449cb47518c3a321a0a9c71d02a5126e2c3849a8d4f34dc8b988628d4b19b45834017960e005c97446a398be411c3f44017802e1a8c8558afd0cd22c1a351cb07025a1a8a24dc4f909361482351c6a50d462b1a352c47506ea191c33486a5155e2bf435386b3a85a4aaa355c5850a991a9e00b89010c8e0e14940898b09b2161c30546a592021bbc37484e109b219a404c86b915f9) (q (ReplayFast.packedGroup 6 0x842c2804b1c7a397408b85f1029a14ac1ea8e4f0342352c2a68ec90fd6031c3d98e4710d603862ca84a70b95034e6ad859506a103360fe801e818f3d9c1f78eed05061a2c36181f48067014c2ca84a726da3e440198c14814b041c0a1404b8c0e17642ed802f0042161402540779dee041a025c3af0756050c0a3803b017a041c00d80d3013201941d383cd0756012c91340658e7e3d146cc404b8602046a017c021029a0ebc1d583a70b0a1edc24d860720be353c079908309f2045c29581471d6208d40178d271ad2065c03b85491d6a18ec0258d7118c20d4c6be80650c8501de43483cd006b0f5c6be402f8b0a1edc82f849b2106181c0a38eb1104603cc27c8117005e3294645803510d20f341eb8cc2806b08d429585491d6a18ec0258cad18c21f7c0328cc2805f16143db8eb1046a417c01d8ea70936181c079908309f2045c2f8852b006a152475a863b009601dc124802e80ef1fac3d88f651e8e1f440df8d9d069a1f7c6d9806585820f3a025c1e91056088c19940358b0a1edc24d8607210613e408b85f10a5653844348711079a00bc3f587b31eca20cc3e881bf1b8a36cc6de898107ca105c932866927a500be1e68d4b07ae34b2010c14d0a560ebc1d583a705361efc0d9874f005e417c3db8101222e04d400c80c701a603440668bc71a4e00d447c8ea9104603842d98c1d192e35a408f80a50042228c7708787008a31c41b34035806a1edc27c860b0c2636342ec8305212e1f641e78f7f013602e464b8d7d1af2307416381a3004201dc6c390c708ea01948ad849f1b26360c025841e819b0ebc14d83ab029a1efc017905f222e033418281b30e9e0404070860b0bb21f641d383cf0232006409a909701723dfc02980d30f6e13e42f884ab01c6044407280af218d044636a81110b8d038e04d874f0a561134071818f0f5a1b5434194fc81c7038c66684491809038e071864f0892392c1638e3481cb38cc62e8e6b1cce096401984a281c70464072849d01c504660cf819d1a95038e6ac8c631cde067425480e28223012c36a40e580a6038c6318c15187e11e401a86e109a5038e029803300423ddc03b8f651ab2392c1dd90c081c33abc47c40cda0be04043db860d0c2603342a48eb50c3a4f1a066c18329c102ae09989a301ce2612017c3a7029a0ebc0b483ab021206cc3a788ab0f7e14ac01783cd282e0f3c46182db068e072416082e90c2633a4246868d0156038408c815102e204cc4db8da31b9e19dc6e240ab99de338c66a8d031a3a34540298195019a02ac2548f86805f0e9c0a683af0f3605a42ec83ab021206cc3a788ab0f7e14ac14d802f0c26072404d80b9016602fc67380e519c633546818d17181a000407182c719ee0d6412090c11eba0442072c3b901c30384072897e81c7338c66a8d031a2e3034000819f006a0b1c01080771a2a038c8ad8065113e347424f878f1a1e3d9461283ef1de5038e23a847d218e343203bc47912c100be1d3814d075e05a41d581090a563abc674848d056a0af415d8823016e038c04c82c1005e0b9c34681bd19de338c6838cd51a3a33cc68a8cfd006a075c03b41bd823205c46d98dc51b46373c1c5867701c2266208ccd691a4e361c6bc8d9302324a22017c1bd005e35a46938d7d1aea35b46bc8d71023208dc0ed402f80a605c40658d2d1b6637146cb8dab1b72367401a83e3005e0d6411b8794837b33bc68383d91a05038e084803b007a23141ae40e181c2038c55b41b38f7e0ebc132845311561efc0a6852b075e0eac1d385db02d224243098967121606bc4dd815103661edc08481bd19c506ce0d98ea9104630746748c97004204040638d2711463b843c383770089242e4b387bf12120e9c0a683af02d2176c22988ab121635a24b3c3a70bb6259c2294981894a12a46de8dcf00963ad2484c14d074e176c1d7845311561efc0e480bf1212259e1bc899c92c3127403249098bb60c141e78169121235f4485c15126c924269b281510b370f546bc445391561efc0a6852b075e0eac1d3879b0b66176c2ec816915e6263c561890b121206bc716815115b635a482f83050c0e072408080dd1efe0f3c6c6809b018e114c7948d271af235f43e082c7076e21647c3849d0b351e6e3df879a91f313e475b852091a303ac4588ffe916b06a4a4747bf875e0eac5e287bf075616048dc814d075e0e9c45a88d1130a260c4b488df13d24522468c8f911a206bc716890d870a2bc247cc38515b122d61bc88b506f61b7a45ad1af06f626e44cd9053063a0544422880f29151efe2c0814d075e0eac1d388ab116a23e4073837b121a1cdc2ed876707660de44dc87bf133524364e48b4d23ba2e3a47cc379235d22d645a8ad9070a260a45ad1b9116a23144b380e30e6e176c3b18767130a0ba492983fb07fe26049c5860f1e7a126246fc749189522d646888b50e960e14811898491a344dc56048b595e247744c648ab875e0eac5e247bfa0a60c740a8890d10891e6e1d782659cba0724306414d875e0e9c0a694950ba614041d582650b0a4b8c39f8b048dbf1b7ca6080e301c22b6236fc9a912ca039c4c64265874e05341d785d3069614042a789610c16183471e854d0e7623e41f783051d5605120a6c14d0e7e1c341d581ada7ee489a0a6c3a7075e308428083ab17d616ac2d9814d035a) (ReplayFast.packedGroup 6 0x2cc38d81a311be45220d1c3fb07fe1264509419f817201320cec66900162bb20cbc3ab25d6465c334802f8ce22872010cadb077200bc010418386ea0dec1d5922700162ba2099c0dd074e05341d783ab00220dec82281cd21da5234099850d008904ce9fe90a706aa02760b4809c81c703740719045074e0eac89b40e381c60e9c1d5814d06f62ae455b813307f6494a099c3ab074e2ac4508411f899e46ca071c3a707560ebc00880dd0aae239c071837b156d038e2b789eb01ce2aea022d2e3208a48ba017cad10b722b3a008c14d075e0eac1d38045005e038c008837501ba417c8dc80eb16820dac5868af113c6046e0a88c6a82332dd40738a04802300bc07183a70022155c02280eb029a0ebc1d5811906d62c3457889e302a2224c40b88190f92230405588b5231904661ba802e8223081418486390dd24dac61b86ef021f208c29840e3805e0e9c1d58b1c806b2b0401a89ec805f0eac02283a7075e0534008802f01d649941dc810f0b6604441bd89e716420544071890082232aa44eb80211565043e2ab80eb168218340d4810f01ba417c088803301ce48ba088c0dd20be2acc2b98aa4821f043c55489d715661c6c144410f86a200cc0a8898b1e5103ae39b85db05a5038e40b881910c22304908859880570ed4015406585d20f3a022c0110aae011403287b7093621a41f385d9083e011403288690022155c3db83e720be03cc39f90f309f21fc400f40e1a3a2274c17d8a02814b05445b380e715e101be8af82be80cb0e9c02280110aae038c2ed8065075e0eac03780a5065a0382037c0e3008a071c1d380110aae176c03285d9013203840378715009603961f3863081c70e9c00885571c7a24a407040ab95e23ca44f140458022155c1d783ab008a09942ed9206808b0eac1d7814d0022011407183b901ca1b7c07585b3178a02ac1e08151015503ae1d780110aae0992072c04507560ebc0a6801101c6155c07285b304c903961dc810f01ca04442bb80eb13b5039657889e3131a06bc072410f86f60de44d489651372054427990b31201038e39f855709f2417c06e854f0b66038c087871f06f60de44dc896502a231c2087c3b9021e2634088c95d00422612087cbc501d706bc48680e58772054479487c11d0e203c63640e3a106481a051c01b020d027638a810e80df1cfc05140458022155c1d783ab074e034c04e8045002600ec94b40458022155c1d383ab01a6038c1d7809d0e7e038438b8715065a24a42a885db0bb2026405287d3008a051402583ef07ce01ba071c1c70c2602f40a340e191ba496417283cf11a21fa204ec73f09f2417c84187b721e603cc04e91571775034e89b882e813b4fc48538101013a4ff2063d44d221902761f3886880ab1b0c3c9402b82a213cc85990ee804305441e04011874e00842c2801101d600ac02a80658e7e00f401f80930aa20f3c38b912e80ab00842c280110c16184c07585d9038e00ac02a80450e7e0514032809d01471544050c12305ca1e2204ec3a7075e012c1f783e707e601be3f68493009a2bf4037830120e901960e3809880ab1cfc0e385850f6e43cc43483e70132012e9fe8064808b0e9c1d783ab008a0f3c1729259065a041a022c3af075652c49f88106806b039c59a402b829a0ebc1d583a706a200ac4cb8151235900ce84c89d6805f2df4550402b804216141d3804b029a0ebc0b48d7d00560adc2cd402b804216141d3814d075e05a40258d7d0056325c15d859a805700842c283a7009605341d781691afa35b41d580111b1a489c11a83510c1616cc30981170a56028c0158043245e417c09b8c1d1a4e01141a781a321ad00461d3814d075e00840b483ab005e00440198585006a1f4c02a904f18be35f493293d307720eec1bd8aa0806b16148188d691f6600d202ac7d312523b2492c93f120ba4a5a019c011074e05341d7802102d2161408b85f10a5635e401983471a4e0f541ed8d7d1ad2071c3e98e3d1b2215344948ec9034a4964063811305ca361c3d983cf094e21aca9140338042161400883a7029a0ebc0b480331af1012e6e3904e80670f541ed8d7d1ad21f4c8274011814200440108585009638f472e81170be20534295829b0a9a3b240638055055e0aec15b80d305820c0404e8eb1006502760728e468067052c3da811b0232075c07087eb1ab6322c60a809d006503863d587b31efa21ac13c80e11c9d034e2c2854d096638f404c40a1802200842c2804b1c7a397408b85f1029a14ac1d3904f0a9a3b2494384b3018e37ec34780551f660b6c3f485c50dca3a3c18a40559c7238cc0888d44802300842c2804b1c7a183472e814b022e17c40a6852b074e038c2a68ec900aa12cc0638e691aae37ec0d087eb1c461ec43d98f4710d6413c1a380a1079e0b941748e09002241bc73588990d3e173a050c4b30d45015671e8117029a14ac1d589290a9a12cc6fd811b0142356c0d08595094e038443288671eaa015460a813719aa034c862925919160b943ec40a18a56045c71e854d096637ec08d82c3053606743f587ab0f663b843ea886b01c2047c7c880550142319c6678137009a0af468d82351e92046208fc4a9116239c208dce271a7a04460d08110823337bc69981118b2a129c3bd87ea81cb388c6f58d5703ae27cc3f5405380a61654253936c81c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5361d783ab13c64fdc9124113875e0e9c4f6874b0756278c38f874c81c70cb406d4045875e00de1d589e30016489201ac62d03e100461d783ab004200d401b8045002227d41b58bc51fb6279a008c3af0042011401b80e300420ebc008804513fa05344fd863907f63392071c205244901160088021029a00dc01a83a7008a2d0c5c2815106f24b2c4de873f1fb62dac98580e701c6204c40b88490f92218428a8c8910620fec23d8059089a125c5aa40e382a24d0448083b307ae2e5c3b38f290b664cec3e0409b8f92213479490530352155c0a140458042053401b809b24f601142b6814d074e008404d8b3f0e9600dc07389e92825026e089814b006e011407381b700420e9c14d81510136213c42387cb10de05fc1b5805916261cfc2b685fd262a180468981bd0b662ccc26284cf237e0f240ac849509323b4c357882901c5026e022803701ce026a089c3a7029a008401b81b7008a039c32f87c510921f0442c880f06d6044c1d981b3044206fc829931d0aae16cc1c841bf967e26445c741b3874e05340108037036e0114073865f0f961f1442487c1101e044c1d988770e6e1d9c2d9856d2075044e9a08b3f013715b48294045836e00840a680370e3e0eac1d381b3008a2d9c59a874902a20de4917809b20ca4d02059c7290b723b6a04dc3a7075e053401089a902d21cfc1a38b35124e08d429583b307aa0edca0c835f16ea087c3b287670986026404d8307008e35846908c190166044c6478ee1208501160d98021029a00dc01a83ab037e075c1bc804502a20d42022c4f9008a03744c8836b1662264c39b85830a4206742a841d7837e06dc0088021075e053401b8035074e1cfc7ed81cd02d20de44dc815103ae00dc19d82051ab9075e0a888d3036e53fc4c887c11392203c9a083b307aa1d943b38d6109862b8a0dfc037006a00841d583a706d6034c7ed8b12837b06dc81d8d130b661d9c5a641b3806a0eac0d989691fb6489a0d9c021143d02961848205186e029437441a5836215c471641a382a231a201bc14d07560ebc01083a713c62bc45608151006e068c01a802107562c040a68011075e0e9c56089e315f206dc5788151006e069458581b3002e185c482886f117217fc94884c5161a1cdc41481bd07661d943498bd9271242bc56541bd80420eac1d383af029a004401b81a5161600d45808ac113c62be40db8af102a206cc00b88b925222c34414873710de17fc26288250c2e24141ee82ed0dda1a4c35e9389159642b40348dd083672bc457c81b306da209443788b907ba17fc17684c50dda1a4c3578755161906ce1d983b904862c320d2c9e315f206dc0d2886f099e17fa0d2cac113c62bc40a881a390b6166437a8f9e806f0eac0108035006e02ae9788b0a806f0eac00885b3004205345788af90b722c3439b876707660ebc4f181b7006e20941ee82ed0ec61abc0528257144502961d7820515621bbc9b5810e806f0eac1d38ac1075e278c0a88811071e1bdc7cf4035804200440a683ab074e1cec0d1803515f22bc456081b702a200dc2d985b9161a1d9c85583b3014a1a941ee86f7259e2092052c3ab00164eba01bc3ab00420e9c01a8ac103460534578815100222be41d78037014a26341b6886f0af640ea052caf102a22be40db80a515b24c240d240a5920a41140d780dd156602ac5ed8c68806f2b0457881510e922be40db8905076a2acc0b4803715b206bc0e68bc1210a0a242ab93e4806b00441d58035001624e201ac3770042053401a800b14c100d60d181b7014a1d2c01a871f051102961bb8021074e002c52140358e3e00841d7814d03460eac1d380dd01ce06cc01a80a5063a1d2c01083ab008a4f54111835f076636220d9c0dd07564114005896883470eac1d780210346278c1bb873b11c238144e941af89f21fc40cb41a387560ebc01089e3075e0084915419d8e6e0f9c46d841e80430dec010419789f241142c18869116e0f9c29040e387d23e3a010c385034600440a683ab01c61c6c1d3802112fe26144c3874b032d008600883ab075e060c0104197836e0a220c1c01300763afc09f81470b06041a010c3ab074e008450883a70756002c98f40218756008459b81338756002c9134021826605341d5802107060672010c01107564c240d1814d01c605440cb905315a200846a484c5099e2b5c0c194a0832f0eac42787cb2362065a0d1c3ab075e068a099c4f910d224d42c184bf0a420f9c14c841e81c70eac1bd83af002204cc98480e303470e0c4e583af075619a400589de81c700441d5837b01c606dc0cb41838d6a3cbc41486ed07923fca071c14d07560dec0718383030605440ce4183870605341d5837b030606760ce8a1883070e0c099837b0756060c50a866900162b4a0c1c37b00220eac0c18197927219a40058af4830706bc2798011075e069410b85b30b76060c0d181ce83070e9c1d7814d030605a41c1837b01ba0eac09f81970e7e358c1af876707aa28941308d60832f0e9c1d7814d02d2347c1c1838506ea14ac0cb83cf05820b9433486431abd065e0c180dd027e00ec0a1873f02660dec00881970792011c04c88db27c21c4c9fb41af826600440a683af074e07340b485911ad1069698e91cf2075068e1d583af00220dec09981a3060e011c102826e83470e0c90481cf0182) (q (ReplayFast.packedGroup 6 0x3c5c6bd46dd88ce16fa36dc62b12611b0e2c6873721411a8e35f90a88cef3b5ca21465f8bae18322e4c7e308b10e3639a82d50ec60ecc349838d0a5f1c1c33d45138e923a7a21cc4030a410d4e113939e847713c43bc418389e6054a064c91119a5025636887628127164c235403f8e2e149a01ecdfd0c8a390a01dcfb70325005634a801680271d2444d4007802a00ec1ba8013000d00ee00a8007012624541d283cb12360ed433b843906a50056957800680270e0c009820711c5004e01e803b06ea0e0c13588e2800f46643d08015007a46641af83b30f1200ec1bc837b11a605140a380dd0352001c8718095123609cc0e18a8511c224dc794815129be1f02003c03b002a0dec1bc88d3028e06a40a280dd06ee23a401e919906be0ecc1a3803f0026501c003895924de49240e1827b129624bc08384110192060c76d8f810a5e34d20c1c03d0076230441383dd05da09b2064c37b12b206a41bc83b3007e00f401d8c571c06032476d8e63117222ec4608607100621544138e5f22060f74054823b0679032601f8d51007a380c01d8c5712b216cc2e485c11fa624dc71786a922b9005601e919906be0ecc4878789002a155c289940724de0ca41b287210e7e032432f837906f6234c4ac894b125e161c208892703061a8c4228e8710a23b6c7c088d90b661a4c34f893712a22f542d58d950d151a8e27885570a21197e9bc89048a271e8401e873906ca0c64487855700760ddc1bc837b11d2234c04a865f0b0e24bc49384f1030609ac0f9833d101221348f78512830700ec06e80e7027e070c4704095a1c60dec48d837911a600f439c836506320d7c1d9890f0f124834049803f002a025466981830ec20ebc14888f10d1632744a84677807e00f433b4683874a0b4a33bd0e91a8d0d4e01e803b18620d4c608465f807a1e2401f924919a6176ca03464f89f63a12326c7150e221c5c32e934d29d5190e344868f05c64b1a2fac4092259173e226929a8b97058c1d845bba5ae477a254c6e70dd212a493344d3a78e147478f44a9811e025c27291e088fb188c0ef863288f70f140e54395872a46a223cd26b260e0fbe1bd830486b71b6c3708e3a860b4bbc1828aea858f170482c42c3aa16064a070c03b03be097c02682c7011e0244a8f80e10c9a18c41f393fd0a4a1072070c1df04be0b1c026808f2a3e172c32580e1074a013401d83210e7a127425487191d0602f4048902d282e510c31890ad04f9095e49f80e713c1038601d81df04be0b1c026808f2a3e172c32592ab04ae082c1d380e084af101c9df40e183be097c8168ebb009a02f4047951f0b96082c955804500760b1c39e864b07f6134c0cf80e105860a6c1a3825707b60fba12bc1df1b5211e412b866d07aa294c9298db106b62982161c20b0536013c1a38ebb033e40b4218847b08fa34fa070c1df04be40b475d804d017a023ca8f820b008a013c269819f0586052c2dd85cf027603822e7c1df04be3aec10584d30be916ee02680bd1d76067c02785bb19da0f6c68040e1832610c464980e119fd0b0e0ef825f009a02f4047951f0b964aac163873d0c96190c01d90072a4e1c6416180d90b9d190e02680bd041600ec9fe83af1852028c2e7463b9cc610c473645f5886211ec71745cf99ba10c467044d38076077c12f82c7009a155c027808f2a3e1cf42e5864b033e173c955820b0bea401c26945f58aae4ff4196814316560ebc08345cf8aae1cf405e803b0642149438c8e830c262d7a2e5c1df04be0b1c026808f2226547a1adc35b093916ee09d859b9c6a0f6c6e5447d9c5e369465b813b08f916662d084bb28cd15de0a88e408ae31a5c379454f8e7e154488687170a49152617882fb153914c674185268a4b42f451a450d8a1a0dd41b88a5a8a1b28b41c18b1e89a70b0c0a1422b85ce08aa254c73d093d129e45b8524894705a406d449f86420d8a24ec71909371424283801e891b2cbc1da8b4a8197032c1b8838313cd032e4e6837513a500a601480ca87eb0fd46e1447d8f3233fa23dc6e108f3095c538837b1d01114e2ae856f14a9105e597837114e10fce53882f714190fbe6a1879919750f8e127915081ab035408340558c3e015425c43d98a3a3b2a1e0c7670c1a22c430543b795f2115c5a140c5808e071c062439f89c21bb21c8c08f0bae05660ac8768871f271c1bc8b0a86db1d143a58b4c86cf18b4143868a86bb3a5c79f836086b31b9c37480c31f5d0d3625e9358862b142406d4309873e30a2182cafb0b822b7a172c7c710c5031e0638ec8858f0134047822a858700eca3f42bd81de064a157c5010a9d0a662ad8b82851339bc36e8e348197032c0ba87a484ff1d94715876684f317dc2fa424989b61bbc24a80b5042d09062d18d4f0a4508de38887150cb1085e036849483b705442234045a21e0adc3774037875e00444fc80450e5e00dc4ff4045875e01144fa801113f213c41d589e3074e27b418e874b0e3e09fc2ad92fc83af0a1c31694ac837f1ce42eb8766837b11943c9414da7ba1c4c6434045875e23841d5804529aa05341028c872256188445b8bc4829b0ebc1d592548227158427a85b5205d01161d783ab13c60e9c4f6831d0e961c7c00889f9008a27fc39781131032053430a861f1d3613d44fd895502964d049be83b32962279a0d9c5611bfd) (ReplayFast.packedGroup 6 0x3ac457dcebb0ddd2bce0a2819f02852bbe1b2836308fa5162558c1e515c6162431c86310e1a2bbc55883550ffe087c0708147028a3d7c567849895df171c575c63115d31c3438a871308a92b8e59584090bea18c431188b683cb53c42e381e50b77031c31884050b764acc574854e8b77224c56d40c78c42031a0f2c5c70e7e0794202889315c64acc92c801f043e23742828ae927c20f3c56786e70986514430f85ba95d33ad46e486e695c7079420288930b8e2b6ea2d847d24b1079639f85c70c7218c46f887130e2a18840f2925906c6087c12e944127c22b3c37584c328a12b3e26f84d70131079631887150c7207942e3945a94c719c43348a628b8f1cf430e85c71552171c09692ab221e2b3c56b86b312223bdc14e896895af187439e8aa90e7a102c2c483e721b603847628144959f171c955910f0c3a1cf40968409080a16245af928b112636d411380e1093a17a46dd8acf039a272c6e6867103752b5604881ce959f4aac88784050e7a18742e3928b044e007c20485891587038455cd3c70289171e955861d1546171c39e861d15722cac27c858311564d3a55cc23715464aac88793190816244441a923704520f3c6658ab78042082a554cb2b154b4a2c11389e08b8f171c59584f911f1171e20589110b2220d42e3815a95474aac88784051126187439e93f1014e0d92469c8d31543247453cc4e10ddd168e1d485a2949b0ee490b4a4b88a249da51ad27d09b6470c1244a2d8e964072512c0e70ef11e8635787a0943f06444148a1d923a026426f86ee943312d43734869926a21a4763944c942b0dec95a45fd87ae17f2076c74b210a03b4825437f86fe346a2aac4f90aa91a368ae84bb13e507be0f7868c94273ac40a34a11809a04fa4f9c4fb28ad27ae35b841b0cad0dfe4d6837f060927a635686e693cb13ec38c49e1902623e24edd28f1171276652585631499275e1e4809893973b2c8b389ac87870f0c04c49bf8a0e142423681650b5915fe2b3857f12d9100e40985230a42100c45b483d86520d8a343c83d0131194e3438b088a9b194c2a645c78ca6171a4ddc4e1013126e626d92830956253a11bc22324b20d7c93782370d6a1ae41e749b784461cf435a90ab0c4f196432d862720e126be22688628f9f1f3c15549ab8b8243f24d1c7452469242e0e3890a9343176c1e0499d81ee007a0a9c4f102a526663898658862b057c18a48fd8b7a1c6c47e4553926e154a47ec88511f926461dc898f8b7a35ba4c5c4f101ce2784288491b8a06246a4c3c0d102050abe2e982ae930b16e47b74983a1ce521a4bfc27712fd260613b91c692ff114427a81511e1216724b3c73728e11b6e22685ae873b072c3b1839d0db525869a3876492bb16cc1e049599026148a1e0c3c10ec5255627d8d0b150a175c8e5495181fa32824a5c3b3001d0106047804086030c041838098926f023c0e7476b8e6a1afc3b545e58bca0262497c3c923a9249e35f8e9884cf09ac6bb826683331c4c0cc45a39eda1dd407d8587038614a4309860d0922168c01d4073816a01ca269c09120d22412003c00709a514c60038530924b001c8c1454f800e153a24ec0070939126e003849a8783001c1e04525800e1492253c007094d16ee00385ba832f001c0cb41af800e06ba48fc0071e3d09fe003827e819b001c06648b7800e22da025c007009510be003842e9163001c45844ab800e12aa3edc0070fb52476003928087bf001c1ef424b800e092a48cc0071231246e0039384922b001ca14429d800e0a7208ec00702390576003815c921f001c7b3490d800e549a018c0070061242e00390469213001c6cc4905800e374247cc007285d0d56003835491e3001c8ef48e9800e4b42471c0072215238600389be91bf001c9ca48d3800e5312468c0071fbd0fb600383ec919f001c5ec41c1800e0702462c00727e520860038820916b001ca3248ab800e5222220c0070881228e00393ec913f001c4674325800e0c9244cc0072715224e00393fc865f001c1974877800e247243ac007202921ae0038ede90cf001c7bf484f800e463a181c00706051f6600387d8838b001c0e24833800e2e92417c0071d9d20ae0038ea28133001c04c401f800e007a409c0071d05202619483c511b91b760db886f19ad16fe2eb8c128507175c54293ad0b59079e00386af08ca079c36e880305060c0c78785be90071abc23281e721fe07bc38682e103951fc639c87608dbb001c04b80910db91fb60a585ac8fd7249437947df800e1ce446747d18d5e175c37986811f461c3c39c88c71b422a123e2c18d0b591f06190808a8f7f136c94187b58c261e5c22d47b382a23fec61990ee8f63229c456925310b221cc1fd87e48f4f09dc73a47a5844621d21cec2e103de0e7490f46db994e1b6c46347a183a21b9c3cdc0070e72430c3d387628b2f452478385968f3300649ad439d8e1e519c2cc8bd287330e743878398873b119430f868f073a32621d0c0071932058c23283a107bd1e5648885a88733001c30f83988f1f119404092790b590e66040828f073212723c3c0070936247c00f46818bae1c4c38685a90d021bca0fbc00703ed1dee00384fb0bae161c72e8a850ec229e429088630c16405438686a70916139c14788c68ec3001c2eb83c10de51d560e38b688de7175c3b146e1a076))) (q (ReplayFast.packedGroup 6 0x4dac4098a890a9722dc7dc4303a6d60d62064c07b025a019406486ef0dce0c0c18684a9098644d2254c6ef061a12868f0809886b3204c16ecb2b05b90c0e03280c923c21bbc03d8b2b11260c3c782860f0c2616042c3939309f636ec54442d788fa4a2a064c07b00ca04b426d84e109b203244348359094218bc16b8c0901310b5e032812d00f6138426c80c909b621a459592b310260b7400f82d71f7212a216bc4d905ae13840688303253a0ec216bc29320220b5c37444a19656224c319870d07620f0c1b4821f01310d66595889309b21384318870d06c60c0e1e183b085bb187447c40c980ca136c09684c500f62cac0648a6d0e8a1eec1fd86310c72043c389862328da2674293410f965618c4389870d123d032626c84e10c3a0d6404c407b825a01ec088807b09421bbc373830d02ba0194096807b0192128418186ef1fce0d7c032812d00f6032408784a10dde1b9c8f086d7098612f4176891105b91286032807b09c21284374815d00ca04b403d80c9094247a437444a99eb252ec04c44a189b22472181c065025a01ec064810f28e50b761d9860f0b5206a45c5871b2095043e93e8b09146a0c340ae40c98e7a4aac30e82230d6610143eb928a80f701ec08786ef056e019408786e700f601140648a6d149e4dac4ef89110c7218cc61b83fb20aa3f0426183ab06060b744a59079108e5072181c70d0a9625a2087c06500f604b402280c926d6277c48884d906061ba408781f3041212841fd8ef7118a29b43a28a4f074e0084a6c82dd116512863188df10e1a0d54a2893c2821f4dac31c8c37021d0c0e03284d9060601ea064d2ab0c3a0d6425483e722261adca7689bb0ddd011693e8b0909b6011406484bd1f820adc61b40c989b60aec24a404589b6011203dc07b09420074a39820b01920e94a1c40c98942188431883fb00f604b403280c90b8e29b43a289b9128a1bba4dcc4a10c4218c41fd807b00ca04b406485c714da1d148348fc1128b13143ddc71b0ce219a450589d1213a291a250c12d00ca03242e3807b15d212a216ec6710cd2159c52b407b80ca04b406485c724fa26e45848a350b1a0b7461b87bb1d7601ec1a184a080f70d7c03d813e8b8f4aac88785c700360fac14ec29d1e65171e887861d0e7a4a2c2548893044e49f45848249093a1ab435b884322c10326096806513d6171c3738aeb20aa032461b894515320e524a2cc370e7e078c57740c98b8e3f0451a85d90191171e39f84db09b224442e3860319a6107c75a894493d7443c30e83590fae140c91b8f33064250d23ebd10f15621bbc42189e90e7e18744f584a911561f5c1244ab18c3a0d6439f89eb13752a6630f93f095273fdc9fc868a942b2ba431949f78d62431a4efc22d27f24b124c4c623045a003a459d01d09e613c456e870909e613c412b89f686b31cf435c82290cb10356561836480cb0354032835910d34acc19082071d7218cc1a28621133a102a2e3c911018e154431883e709510d661ac85c70aeb19a450a45198e7e2c3a1acc0652566171c096878906b22cac45b81370aae14642e3806506b22cac44980d52566204c00f88b701b621a42ba814b0f1219a41bd8ac515ea2b8426487dd25f20ee4576921315790d6603287890b8e146403285c701aa04b41ac878986420fb228cc37b16050d663a283588953102c31843598cd20dec5698ac513be306c57a42678a321c62032c5c71512099c06a85c70f1203f41d283ab1942080c1ac84a900ca0d7a3c4c5c727d516ee2f6948310c50bfe99787c684cf171c54485c701aa099c0968ae90c6218cc20583e715fa051c0e780c11dd5099e096858915b62ba4195832d06520c84319810704bf097c1af9417009a22ca12fc22d01c224dc09f41e5965618c43898623094d055e1aa863281ab2a4c09680d50b8e079443b81cd0b764b9c0ab82070212099c0958f591d76097c26f93490dd61e24a018c1305fd099e334837b1311055e06a8a930c66099ca58821f02ae18cca588a9301aa099c10f87150e26171c2dd8341025a079443b92e70212036c1e781630bd20bfe1bf866905fd2a4e06a85c715130e145444a8d86aa24343184359a7f20d62544c67112e319a44b84877881234ec9ee45bb83ca171c2dd4491803e0d541f7c4050c610e56415862108810d0631c840510ed0bce0f1863283cb03542e3812d0b22163c595840909f217d439f86390682115439f804b06ca2b3c12e86ee81ab04b40f28ae30b122bec06a8137828a050c02381ce81ab0e542488ebb0dde2ac42028afb25660e54248825f06be3aec09b8047025a2b8c44983ed2346035410281e50b12171c9d28b5f0916135c2d785ed07863bfca05945107de36447318e691c1e38e47138e711a5e0bca248c12d15c62bec0f28589028e124458286ee89232bec0f28ae30b122ac420281470b8e4e94096889307da468c06a8b5f09161f4c2d783ef1b590e56558840515f64acc00f81e515c616242e3812d0c661c34a5887ff163a011c1308395039e050a1cacc3715c6037437783b316be16242488395057e0a7c3348a9315322a246b38a8c963b09bc0a38b05861a073a57dcab1080a171c0f28ae30b1204b44498b0515e62bec078882a95f72bcc57184a126d62c740a38a1315f52c7649b822d06be0e9c1e74b058c661c4c386845495fb) (q (ReplayFast.packedGroup 6 0xee011800901520c0c00480230152187406a819d00421ce414e402381aa00240108739095a2cac01d80230406277a01dc0210012043c595891f095a035439c803b26d60ebc40988b711262a3438c862f1312036c67d83c502d1043e48f87390b0e047201dc0210e72002406a946d03c60a7c3ba86bb15c62cac48f819d070a0f140b684d3021e079431780070762064c01d8fa50ddd043e0f1946d0012008439c810f04cf18bc13343858e72179c3b3429f93ca18bc08740d5a21e2852004c021001203543d287a1186e081c0a040d58012067401087390cee035419082070f120d141d6835706c60f243eb829f13b21ce4190878906c60f241d588690b1a22643da83c0853f002406a820706420eb43c48021033a248c2c58739068a3ae4081836501a20eac1ab83a5052e18cc389867710d21e1414f8385203e3d64754809121590e161378eeb0b8a1e6a14fc5af22e634947758261053e19a41c2897893b3175c379849b110e16a24e5c7130bae2abc37940d58cee03542ba406f80de09ba06ac009004203544e086770281270639c891f183e26ee550809881ab00840048677033a162406a814093570c1c023826e81ab1ce43ba87d701aa0d543ff94b11fce038437788b1028d03563eb87750d764acc39c80d5092226aa06ac32d01a926ae4d586bb119e26e648e93da93573f9c07086ef1faa051a3ebc7750d7626aa3e0c7ff0fad19de01080090e72088c0ce837d91a64aaa004c655015206740108677001200841be819d221e0c846dd824b07a61ce43e0911326be1ce41e987c122260c846dd892f1222226424a87d920420d8a004c655001202a24b9c52d1ed21b142354945a78e040a004c37d0642008430e8655033a1ce4318858911a6443c07080a7278e0354004838312e519de33b853e86fb19541be48d38c3a436c1f3928a8cab19544698021095a1ce410189df06422a3400d802291a700842568a148eeb1b9c3cd86e88cab008425693ea89a7134c7828fd50ddd067632a89bb033a21741bd87ad0ee919564dd8021033a2174414891f123a2cac04c88930dde429c05e86550c5e09ba42ec4f905b906761bd89bb1382067442e82070ee921760ce89c1137617ac1bd80210eea1e2443486330c7210144a28713009616442ed89b8833b27044dd85eb06f6008438d8829123a287c46986ef098a1954434891107f6067400b930919a61d1c2d985e111363f64424885c93830dfc4dd43698e7225841b487649377272c01089bb0e722704577862f08820cac55b49c1938218c24e5c9bb0c662706311871528b526ee1bd80210c3a12b49f892eb072a443a4dcc7390ec6403c669436985ce0da24d6c8291357247c59e80989297178485048d39052234a4a2c405068224ee28285188cab1ce44148631123a1c5431083550dd2510432a91d6923f0f2435e90c28f5b081c6508eb910d2147c0a647758cda1eb22e3c52109fa13fc16b40658eea4b02010c3850cda0194010837b0b8e19a457f8789138119f613b94b7216a19f2459c61d044622cc86d43159126007c07783148b8f008439e822321b618742e388b381ca36d241cc49b0b511f5e07282d68b8f19b42e347ad8cd22bfa2e3c02100ca0dfc2e38669070a27022f5c73f0c3e37c454c93f725660b5c462890d07d60ca432145c7804217ac10380650b8d17ae01085eb10d23284359c0f1068117ae03280210b8f0dfc0a0c66d0cd205021bfc61d044620d49f882d7a566007a010c0650152019401082d706fe13a630e873d1551114e409854a86ff13e42c080a90a42187420388f885af0194054866d0706187431883fb0e7a0dfc3198203064212740328a5f14e6294427982d70a1e2114743844114b20e944d58a4082930524758861286ff01941bec37b25d50b5e336857314a1008603280210151063e3108623133905061bd8afe8193023c04b84e8815319c4336866914d101ee22989d880471ffc415402181924dac1ac80210c3a18c403d85890282013c01183e71dd5008e010858916be03240a0804f0c3a0194a1592eb26d601ec39e8347003e224c47c93c7093a03642f4800906fe26b46c88d5b18ce39b401180a906fa20e20a0c021019218743198631028210141d78ad6828300842c4861d019218cc9b5873d0281008601080c88283007c44980d48193050419080c9221e080c4098dba8193050419080c9031e4b9c2c7807b0c3a1cf4887804f040612746dd85e92556401c1d681cd1396319c2248e6c853b3ccc552420b8c3a1cf48878f331b7e4a2a0c7c1410c3a110488741419276443a064c61d0e7a443c3188141012201340c7820b0642401c064418f8c3a1cf423e83530982436a0a0d10f0c3a18c439e8141031e2b5c1d6820b1e660b5a0c7c18f0036140c14e418f881622ac2f589348283443c30e86310e7a1024202889315464a2c2c4822701aa007a03dc06500f63ac430e863126d6063c39e84e309d6102420280c11126007c24e8ead028216444d2852511f2022c4e58dac8283023c39e83a7079e23749e38589028101ee032807a831f12cc25b911280f7187439e84e30c62122c887840500f611048aa928b222608a425b87ad074a3bd2064c82b075a03c41d2849f14f604fa03dc4e3221e1874318848b04163efc1a9818f2599019606480a500ca01ec06483031656) (ReplayFast.packedGroup 6 0x26f42b48b7894bb10242714a59949211445304a5187fe4cb42289322949f19945354a4784ee23ca520c9f513522dac0d88bcf23c928fe1ff9354946309dc5454a29898617b220ec4bf083a22842f34a1f87fe4272157c73f0b0a0aba05bc409291a485429894d500da024405b84731df5283e39c8a0b0bae1bcc3e284bd08da0a0c00d816494170f140df4a078e721bca3aac3d3125e22643aa809893d713ec4c083e90b5d276619488a11125272e74e89ca92ab520c14185a90e1e05b23bdc5870ef625524e8cf5f00da137430949cda256321c0798354807f00fc1a2441b81fa106a3dbc5830f6d272e39b871a91ab161446a49bb82a24762341c7370bb61a0a41ac61d106926e627a868c8abb1574566856315a126be48e86ec9343535440993dc933b10249ee9313102523ee59584528293161c47d819f02912666124927d161212f448e49958bae42a247dc58702890fb61f682070a4f1c54319441b8812063c47d841b0a4d194e329882e93130fbc4158340930313eca1e915c8ea307cc3a8497f8c3a53f24bec4c9159125e6203832492ef3b543e340f581ea0d5220acd2b08290b6616c823291b7185c346418f990e063c89547db91b6384a32ac7db0ca9031e30e80c68eef1c7c3bb48d58e6e2682393c72711a9236639588d8860b1c4418243538c520d4a1f5c4db09310f661f583d887c700941f148db8e6e236a444c01b11110fbe31083ee91f713f49bf476f8e961dba479c747206d0ace3a482b29043078447946d38e262082346c71f1569152e2a588fa8c4f0c84a2d457393e611b46a7868c860b1c5c1828a848acf1c64803851d08150b3635a82cd0c4d0d6e2b3857316c90a261ad82888193032436948698d264dba41ac73509391eee27e882a8f6b176c30843178bae0f4c85486cb12310ae615c83168f5b1cd43b0456f8b6a23222aec56f0aba2b7a3d2cc5f192a1fa2369c4b70da51e863e385ac8f372654136478999b2323464d8d5e8e871d2c3a38a3e8e37178416947098cb648cc2d4870f133119de0a8931a8ce309dc6cf44d3838e026201dc66d09a619a401d800906ea2c9a2bac31f1301134e2ba83ab075a134c2ba8b2b0ce2081c9598325133a0d12338c6690ce200ec004870889a71d0c2ba84d30eea19a4338803b0e36293c50589d1148e19dc53383ff0e8e497c929901d089a2974278834b14ad134e3a1857509a61dd6103947289a719a4338803b149e298c4e88a4709a6299a3a1c7430cd219c401d8009146a49f458486bb123a1c223a1c3750cd219c42ba803b00121c6c58b8b1914662c941038eb925661d1c44d849107f621241938d528e130dd45194677888a10fc334867114ce1d1c3dd465589b610245848499108618e22ddc70d139515d6334803b0aa300242a5c37b06ea2ab220dc4ff10550e162d989ae86df03740bf43058bae0e1201dc6710cda00ec1828d3906dd0e16184876686df19b401d80090c690c160048574807700ec004841a83cb395c8888c49087631520a0c8b7208900ee0a08009221e2cac01d81e5040e080c409854b12d507960048a0f25560024887830503ca1adc35c89ba860b4aac595910f0c3a1cec003905e80771d0c0a08b2b221e0024182836f040600ec4ce8085902602121b7c305001225f2182c385074a0024256861d02820e1459590dd29fa2f7438d8551171616ec1b78305110a21bc11e92ad12ed16ee2568b8b0c3a05041c28b2b25564374a7e83fb17ba443c096867100121c6c2dd86550d6e079232ac1411656437495988130c3a53f400486550d7217344dc80988cab443c0f292aa870b12b40a092ab07f618745ee910f025a19c4004871b16920e1410383750b7728c450389cd231228a22a8c4fb0b761adc2a885a9096a12fc9394551a466490493941418aa2050400486710cda1954887416d82da175c1694655840e15d61ba8a368aa30504004866d0c69134e3a38c1a828300240a0841b801650ac5074141a21e0504004922f040e19c451541418e86050201dd10f0406081c955861d0e7600ec38c85051219050620d83a5001212b4887841b040e4aac1fd8b4902824bf42864141895a2d24004910f0836081c95583fb0c3a1cec0a0441b8e860e14256812d0046106c1c284ad221e4aac30e800924ca25f426981e50d261adc35c874500120fec38d8a1d1a462444442923b117248b488044d3a5664aac30e873b0b0a23c428183e70aa1106e959910f03e64aac256800909a6079435b86b900120fec932823d0e8a28744bb84c908361c2480e44d3895a443c0f992ab07f61874004873b11e2401c1f7883506323cd437784c508371c6c93289770e8a0dd40198257213a29da1c2c4ad053f04b41d841e58dd23cd40f2429d863e25fa0f2c6e722aa196a0cec277203a1c1481b4141807640742778718823b3a7407540d58d6e106c32d403b8c9a106419240238012283a010c1df0459002600480d50f5a008c0a08009033a008439c803a8047002406a87ad00460084256857481ab008439c819d00121954054803b8c3a2aa2011c0230012067401080d5165607fc409873905ae224c45b854b007503560118009033a443c3c4802102821ce43eb89c116564acc4498a8d102622dc01dc71906c6036c31783c519f64b040b4402380120354011803b0642080c4098dbb0151)))) (q (q (ReplayFast.packedGroup 6 0x949eb8341804a25aa166ca070eaa1afc50740259a720092103c2cd215500961d280248207226424a4025875a0092028cb4b153a123464e8b9e804b01441a18103004a18cc38687b3043e0f3ca584131868630da081c1030262081c3eb413180a204c40788427040e0d02160c8430ddd0a5676a8473012e1aec0ac42738f2e04fa098c13102070eac0814261953618da0d2c0f104e6175c09c83550c1e18dc24587c482070fb40814183a5321452081c1a503061ce42138207031e0dcc65081030e721e944a241a5840e060c65080dd06421ce42138a77031e0dcc257858d156a353c1b28295039a06949b0877305820734263810b04c23aa414444c794ee131c4bd41a58b1a12bc56281a4852b060c190878f0e72109c1b98ca1031e16340df826513a2226422d4183884e29dc103818f052a1cdc1b98ab501d616444d28b07030606921b9c207031e2bbc30f8405128a0c941a24295884e081c0c78a77052a1f6c58e8373098f109c4508207031e29dc0e6858d095e131c55a8325068a03745208ab50e3a229c43c823b16f62ce41628b7e898f081c0c784c715792c7653b87db039a1634257820715862c7452080dd25320d1480e871523d50a562138207031e16342578a7704e62b0c14a81838cca060a58ec1cd0fb62b0c562cac51481109e1d68426963324743744b0f85d21ba2582cb6308222dba3bac5c115b5109e028842701fa1dd2581c70f0e1a18dca2b931911892bf61e581ca83472d144ff8b8703462ca256fc1b70421097612e801e93e71a3c34486c71ddd15ce2b990bf13e5109e103842700a2480431c4427840e109c0284ad1a9c6229a1b9c37315012b365cf8b5b165e2e0454e8a03171a0a745a5418b8316493c3094ab58e961d1c5a34aa18b2226948b347db959a271a14ac48d276a0a523d2c7130e7214642c887db0f4a40149184a9ba00e44e253bcafd00751efe3f887be910f01b405a839e8fab2da423943f982ba1a2a12ec49b07f1083612e86e883ef07dc106801e87bf007c23483de89af1abc26d84d70faa231c38685e70ec51f5677f85e71f451ece19083648f070c84078878306891e3e39c83c91f351e0e3ff80e10289190626184b88b7f1894a6943058092124a0dfc1bf0bae281c1e488870f8909ce182865f0ec20d1438782731509157e39a86bf0c4a196474b94aa873b1abc39b893307391296357839c886f175c34085bf0f1e46f21b9c37312f50e7ea01839e886b1d143a48b8e886734ac431944d1d8e369a214c1f713c9054e2af815287c7017c15342c195a2271a134c21d04d10a565a58a03165e271c5b987b3171909d67b1930d0dcd00961f6802483f7302448741f9986e00ea0e4c01d15bd00960128051840e0142098c207026100960128d39068604c69598a9a807f07243094025840e34e455a83a5079a00fc61b803b1cc20094028c5270689009636682791bc60eac1d683a5066a08d406e8427004a3e4c028813103b23ad472884351c8504c677184950c2604ec90040519dc645cc1f486130c1e102c09d845b0ba61632012c6cd04f20fec62380250852392421988231d6a331472184a5086e29dc72886030c12394c6db819b02620f8c028878305821f5414a81f903f609d470c443388660f9c20f8aa1081510a669591730865109e07b8156807f34e41d283cd075600fc577803b0d9a09e47308bed1c7e18dc98987150c420a5c1a28e190c823eec1ff84271c8634245ab8b5b081a2c52213c42d084e10a46238e4d03b2394201fc03f01ee2bfe1aa863695fb081c61b4ab5840e2ad257ac0bd0f352af655e8344956b2bfc88783a5079a0eac61b803b0d9a09e455a8e6117da2bf43328af495ff063c1d283cd186e00ec5a48e61221e00ec27186cd04f22fb472688a71ce63a1c5d19203165d2bee57d8b3295fb2dc45ba8fcf16dd2bee58a8a8722462d6257acb45152e2e645ce908b165128c65b88b6f0d3e2dd24a1c943169910ce7218e4d0866311a320cb7114622cd231fc6410c7e37e2577c20702292bb680f85911dd52b86315820d841a118a36ac08f01221b5256fc62b28452b7602381c7028d2b6e3a28fea95af3194224843118b10c4e061831287f311a41fc42d996d62dcc2668b4e84d709bc16c826a912f2ce444b8a8e95a70454462864295a32e045b9815314052b361b98b2e95932e745c885bd16f52af61918325041a2af2562d2990ef12b0e3a4874b167d2af638a846306492ade450801e88c7118c347418393fe270c5b78183170d22f65ab808d13fd06965018b73171a2d2c4e381a51729084e9838213117a16d45c14ab5953a2e7c5a58b2f16e6422c5d14ab19ce62d6c2648b948c9b10643264aaf965620aa556c5430e312aa6061906688973bac8308245848a112c21f844518992a967468e5922311e963f484b70f49246e70a891b003d2a8e30e8ae88887019c2754245848a10ec2218c6293071ab4a19898327452a8604882168b9317243cf4a6d9dae3d8c611457f8afe29b252fd2e714bd2a2608a88c51ed1000e001868a84ab07dc34542459cb61124627423f84aa08fc1228c3e84ab30d412a8df694f72d845bf855b16e129de5b893332825040e00d810294e70ab49934a6d92ea15a452d4a69897e3b32533ca5b082229aa531cb81171a17045d14a5f94be15ec2b089b094bf) (q (ReplayFast.packedGroup 6 0xbec2c683ed89fe2aba1dac12905f6003439c8203064200941b280a104590dce301889907921d9a187c331061e2412131c0250b9a4fe2094c129001a0c8439c87191b76098a1a4d3f9068351643b24263801a1ce419082fb0c5e0d041318aa4868300940274129801a0c8439c871905f618bc09442fb99420032175c3ab074a003439c83211d2e0d9216cc6a30b4214fa165c58319810a7625b84b50ed100ae015897514b61594532429593a6292402f8a0c801b0e9400642738e3a0b645f1422f9492294c5388a6114ca08bc03d871d0e92421a121c0f1003d08be5308a5b0b6a2992108cad50bcd081e36386c50131067e13b8149993a41dc47940eb86e22ca2006c3ad001a1cdc38d80eb095a081c012800d042219243418737075600ec3aa871d033e286c3a181491bb2032c11787a5261e06dc17880ec845f1c745a28b13167e06dc178861709e60d22108c025084e081e075800d0e6e2bf412182db03a1076e38e889c81d703ac012822f082d03ae337822f01d600940ed83ab040d076e006802521060eac3a140eb81d618740068737004a1afc0ed852d04221982117c0eb001a009401d86250d7e076c9d842119b36106431287370ed6151c48a41db8d7e439c8bb40eb875600940ed8417004a03ac0ed866f040f0c445328a391486274c1f983b5036e1a945e482cb17bd076e0128e77070600941ba8663146503ae075800d8756003439a820704220034012822f03b61d0c1398371165d09ce012866f0e8508be2af803a84230844256800c842308440068735004a08bc9eb80fd19f618744bc89e4845f076c108802527ae08bc20d8272845f009420d829c842300ec0edc55f0019068e30b81da801b0eac006419f8fae299205bc0b7163e1cbc59440b78e621ccc5bd400d801a0cfc293405199ea02da006c19f00a2068c006420f900626ea0d1c02501ba083c28681a306e22c6c5898b230e3a41346bd41a380f6290c0d18a52841f143473c838306ea28ac51381a38e9608ea0cfc00d01fa00949eb80fd0681052601d89308153156c11d4051801a0144054813186861aca028c00d015203c407e802500a204c42dd834315fe2c0c2b3413180762ad414e87db0eaa1c742638131159a524c1174131914e203c33381a2815311cc028c131001900ae015857d0ac625b2015ca550ad625ba006c149001a00941088372801b00341a28203029200948ba81f306e6106ca468075084200ac01d892b13a21f540288d0b19f6218c13387d30eb61b9c37480c31421014601d87db041e032a015c61f118e3024148400d82920d140f98373004a067c20d80a900560a5426b800d16962cbc5b9831f0e3a0142006c2fb06e22a045948b13001a2cb214ac2950a1a1d541b8855916450a56065850d15861d541b88e0d16461b74590402b83e61dcc26b802a833f05241b98025033e08462c48af2833f00940cf831102920d148ba81f31a1633ec13383fb042211344318d310bc61d7c3ad803b12560bac3b98099279202e4337803b173e2b1c2468b4b0ce22a72108c557052a0e0c33787d7158e08445ad4295804a0a545328a4915be274a14ac0250151067e1a2802503e6067c01d877304e719bc566419f9a62269ca4684ae82930d141b980250406067c0a484db049209cc14a8b6908ba128214ac3ed052909ce1f483eb205a09ca0a4c025029229dc3858025029245d4247803b29261f6c33b89f50e3a131a385c02502921e2426d870b04962da4a6b84a1838e1282385c203004a0fb401d8ab514de29ac52d8a39141a290c52986170e5e0c7c891871d25321c2a1f6c61f07d91e2601280750f12175c12587d10b5200ec495906d0fab25ac4e94789804a123c01d829d853a2832247c02502921abc30f852d104225cc7d1808f292e0134303813e833f00941a2917506e60c44450848f0f120fbc9e48f93033e0134047809109ba1f540814789891e00940a4878914ef175c12585bb1a4616a23c4c03b03e62b343ed82fb06e224c4594800d1625123e01281490c3e34c453b8d31062245d455e8df12792123c0cf81690196091c3c44abd829234c430f8d2291430d140f98025114200ec3b9c77314e12286012837302920d1430f8d31114229de21b8d2291430d14698844d004a0dcc0a48df107f602a452d8a530ab6228203dc07b14ca296c2ac8a529483030c27247d38fa612aa4ddc6af0c3e14b4611897308ce26ea4e8d24508d91f5e1b88b228e8700ec3a187d7141926ee04784e5292d25ce777925d052125ae5378a0d14862924533827700be32ba3f9c1b7243100ae5308a6514b616d4015420f80760bc41078931054a09dc3f98859101e2bec73f93a9164641ec58f429d94c229bc4e98a5b1472290c14e8a4892630dc4596402b94c2294c4e98a390056290a450ca6114a6274c4dd8a42845f08bc8ba8676845f49749e7822f0ced131e56189fb13de27e44f689ff13ce28049c684510e5e131a33bc7db05e21d541078371162a2c7c5908b2d07fe156c33b420f968a2c4c59f8b33168e083c228805f1bea01cc65547db9bb228323ebca6f14a628e452187a584ee1c74568477394de29ac5068a4307e600323aacb1b0aeb0dc452944d788ca34c2263c6170ae912be4b98931104247e43b4408584060212239c025084f00ec9eb43ed89ae231ca4b8eee86e7) (ReplayFast.packedGroup 6 0x13c445688a7144a21cc74385fd14091d5e278872f103d17f62de85fd0ead1d7e23286428e871cac2de8745267a48d2399c72707660ee446e832916951c9e5cd872901663b6c5c685b321451c6e3a58ed08e172be48cd8ad88dbb1ce487046d387523eca1dbc3e90c85075e78083b6819b03cc45b80cd1126075a0fec1fd03ad05a60b480e2894b304c87f80812692249223dc73908f61292364caf9159653e44f142cb8b4213e42c182cb0a3a0bea35fcb4326822be2359cb3f26822bc20a6c21b029a434a352cc1308ca18aa341c7390cef0f1441e45a186561682338cf75042d199e02583ce86e7253c3e99282805f0dec01743078e720dca062c4dd00d20c1c06246618ffe007a325c32d01e6128a180c89901320c0403480c48c9317bc9424641959e336a091c3cf024518ae32086888c534edc3c341ef812e117c0f7845f096e124a147c28f003d189e10394ce8bc71194a3745cd8b0e184a1d0c0e706790aee26d8465092a01a415d815d0dd9079e35781e721fe1c4c38683a1039516fe27785228b770c6c4c545b78d261e4a2d0c21b24b115f600883b08af31abc3f444af8b8212ba2b9c5850f6915ae39c82070ec6430c2ee89d68acf1ce435f82230b7d159634991768a9b0dec1ba8aa68a931afc4ca45478c4a260a293c7451135147600d893a80cb3c4c032451b804a189a1a4c629069113f6295872688c718ac231443989fa10e20cec71d0339146639588fc89ff1d1c525411b8e96046a0d0c749272d014e0d0805282271d2408944c78e6e252a02ac09700a912e65e1908c896b1cac3ee44af89ea4d72253c0bd27fd1286a6e90be893f01cc8b786ee891f0ca496d8dba85bb13ec16e40db8c661c5438980db02ad1236462883887930f246544487880e224c444835513c9036e48f873901b61ffc59e818529a22412239c7630b6e183a220c5d7113d09961bd826486d30ca41e28368885310446634427a8c6148220ec73906520f1491f90c30986179c27d921308334b5c04e44179a6e33ec45b858e87f3058c4f543f589f2160c25343059fb60c121f9c61f0d1e27dc296428d851a0fe21f6c617148d0f6627c84070a310ed69e38106872b16bc68885aa86fb0a144f0435d8c1e14f4309434986561e021a0c4f90b061cfc9a74305a0be13e42c081350a310bee86693ba85d7161406340f58c6e03d493f42d98d5e14b2139d321090d09962bc93808107119487f80830972130c3e2426388ca43fc0408287003e126c2d78c1301ae4bfa125c28706ce3da4360846a845f1cec47841f1838e05720f5c32f0761069623290ff09721b5425b8216829b230c9494103969e017c545408b86e22cc2028c54907e500361d683a5011612b4006805102aa00940f54051811612b41d5800d0642022c02882030e72009448f80210ffe2a3204ad28505050146045800d00a2247c0128095020611f41164103801a328407880fd0e720c84081820f06ba0d540f8849c8207003439c832102050256028800d194203f4045891f004a0254116814d034a4972094c73906c9022e00683210252022c6dd86d3221d08463f485db0b0a1532045c263001a04a4113808b064220d2045c3ab04960d0c1318129001a0c84028824b01c208442e687390c961afc1f68a1b09de1b241148025062218c404583fb0f06127c09f8557076606a44688e29121642b480e8009045e152459a82730d49084639c8763028a04fc302821081171874045863084c70034094873906f9092e0288129001a328407e832101e20eac39c8dbb0c3a098416c835d0f0220d20f5c627182e07ac319414d994203f439c8321004a127c22a879928b104a604a800d0e7200940948891093d04a60068051194203c40ab410386aa098204ec3550939022e3178a9a80a30e94028809d001a022c39c83210c3a25fc4a2409d801a009404a809d03be22449fc90c2813b003404e80950e72009417d835706910276012809500a2003439c8321214e13e40f582630681022e028800d13660bec1ca809d088101461d2800d0e72014404581030c3a2512081c00d00a2022c1ab87390642009404a80f7a8b20d8a04ac00d0e721eca045c00d0116014407b832102060254435882b00a203dc00683210116040c04a8dbb0a3a4422081d3dd0f76053204ac05101ee003439c8321012a10a42b9409580a203dc00687390642025438c84fd1056014400683210e72025438c83d90c6d0256006802515d1022e006832100a2146c6dd8051004a003428d873906421152028c3a5075611cc20b81290e260bac0068051118e1efc04590ab083a2822045c00d00a2247c39c8321004a1062028c12905f6092c04a810305d604a43898473294e0144012800d009e26940e684170e720c8413280d915420c14674806d009202440458aec860b258c337895a84cb0bac094871308e60254a538051001a1ce4190850b15360fd4182849708e5025609487130c66092c09484730206109c491800d082e1ce4132898901b20ed4036808f01220cc404a43b5801a07346748025009e2a84004896484cb04a401287130c66080c006873906422a4c1b241038252105c239800d04ca17741758713076a529c49794991132040c3ec861288e704a4213800d0e261ce4190827d0c61109e09484fd09fe20ac17d441985f600841b244178252))) (q (ReplayFast.packedGroup 6 0x11c09f80dd01de007c1aa93430632201220fc4ad0e721c7ca1d841f08c610ac2d9923d247e1d8c1d98b390d5e20d2215cf1908562d42231c5b51e320b0c2158b56883f1d245b78b630e5e1044466426784ce20242be42678e9212b4a1d858900f2099c20f8a2513f1107e3a485b50fca0b0e397841121b210ec781426796de27d45b181b70b6a10446de87d31cc50416959891f095a164413383c91052147448e810505ae1bbc37483ef1a52234416143c98dd61eec48f87c500f20ea420880d305220b6470e82770f7d099e3da81cd178a04248d340dba56612b439c8b2b1026007c44987190c2a0bec1e488b7083a192c13380da87931c7c37587c50d06044c18e80d285f71ce4414891d083e0d8c374916b23ad031e013871f171a1d241c780c70aae15b42b08b7317022674789893515622b1ca6540c78e921c7c0638b7309e60bec40483c90b420a442318503a6722d6a231cb4b153a0c7427987490e3e1de419d8839173e2a6423182d6885713cc3a487b085f72e042da8f1916b607743b68b9a83bb16d4279872f1e4610440ee8852818f031c07d8f13291a2e042da84f505f63c8c4e28b9a85f71d249a940c78e922b1c5018cbd16b653c43f98b808167009c21a80b314e2298453a812d13a625a406381b70b721c7c81d8cbd10de292442382fb14a6039c82942fb881253c49558a5b094a29aa063c56d0ac2294c1a08a5a8167009c21580b30aae15b42b085fd025a4acc3e08b5f06fe031c28e863105ae140c17d47c1a5662cac45b81368bfb2dcc5c0837f1fb502ce21a871f0bfa04b495980b3171e28140db8cbd16ba17d45ba84f314491d0e3948d6e81674acc09684350e3e221443780b313f61d0ca7c8b7716a60dfc1f78b87003e242454c83b31f9e2e22059c71f086a221445c886f256604b42dc8fd9255a131439383ef1126007c3c885f50f822a6448483b31ede1d6405986fb14621f9651289fe8f8317a42c480790c7517d61f788b70be91c9e60589ee8bfb10d438f8ba3171a16e444290850e8622e41eb8b8106fe1c9a252d3ef10ae17f2215c4350e3e009c1c79207258616e40968bc50856155c2bd89a5133a267c0db84c91e2910ae0968bc5240e4b0c2dc8435181d0f6669b82dd07b1009e337802686f313ec936424f835e3f6a013c24f127200241278af9004e0dfc1bc4027952a1c7c013837921be4b4c887892729562d0c0f991b5063a20e21bcc6651721009e5bc83790e3e250449e8347172e1d14016888516d622e4013866505ba2e42013cb79172e1cac109802723c61a4c9698b90849f002425286d90622133c5118a0d00a21c7c127842b1012290c3a590330d261994535861d06a6056c9f8801e8857129436c831100a228341278a230e3e133c53a842b070a40cc349869706a6191c0ad8a99003d093e511871f12d2133c36c8a5b0ac20acc93d87c10972138c5f28e35023e162491284fb049e0fec03247c194b615844b4866515c629ac9ea85890c3a13c45f3878ba66e18c2133c0fb1026523429885231126099a3b6c61d07de36d2380c46100f914263328b6e894b002425287390a124bc439c86d90e3e199454b87010bd620241e48b99168a0c7464e83b312c11c0639c8b7b0cee133c38f82b3170e158454b8b450e960c7481991e50d260f5c64e8b990e7214b4a228e970ffe0b5a252c4a50a771cf4284c61d04461f0432e44a588561c7c978442b899e1b643328a97173a1d14819874d0d2609e43fc852d186e09c4a3d438586da10d499983290c3e4292150c5fb1fb221c43a2870110aa2e747918b82849f3f641c28fcc8473376c1278239187637cc8168ff7196e0a8470844018c3e43fa0eec1dd1e050ff62de894483bb21541fd885b10e21f920d3c2771c3d01e63c293a50c61018e1f7861f094a142416b402d8e8a156c2788a250e560bdc99c901d115a22743a68781047610041fe88570fee209c06f833b1cea0aac0ee87710eda1eac40d878b00c644c4016807907ba40cc08683b9034e10ac29d4945915e43e42fec8bf10aa21c42fe493b8036199e333890892630c741dc82a8924b0ca42924799845a1e640934905863a1d5a47ec40511251926324846a82a725d40a989d291470e044d4415394b6054c52948a18702267a1abc3571419225e54a8a9f151e0d94545489194ca29d4529836514b50d5e1c0897a805706ec5328a7506ae00ac52d8991148521ae5388381138d08a611483ce907b0e9c521483984ee1d2c74983d5193920d618e889690430574373481f9402039c5b847dd96de039c4ff407b93a6294c03d87b314b51f6e3a28703172e2e0c5ba8a050ab2262a3ecca8b01ce27523ebca030ede2e323bfc77f10890d966b383d71e390d5e394872b14ad085e1ab836328b20d920fec32b03f907b6048845f09aa085a01ac32b04363b640f680348eeb1cac3ba47d58dd619941c745e59132019c85644398f8a1bac208858f14be0b3c2f28439039a2f1421090f48f8b2b9c1bc89b08dd7270c1bc8b008bcb10e445140d58446035485586b5123e24742f286eb017a539a3dfd205002d1eee4bd837914f91ed69cd89a88eaf156c3ab47b389e228923d2c74523891e264ed88a4888721bc45c85fc83df427c0f7844309d91e1e2ac87428f0713c451283af13fd1e06278928d04751dce4c58a048ed7) (q (ReplayFast.packedGroup 6 0x29f458592b300c612b40e58b01002e185c06385e10ffa48f491f869307662b04a0688f30dee0aa2063d2b30396247c14984ad16021ce453e8ae700f21584208807b15b216241618e1d0b6648fca06407ba5662cac082811880c72c34096874513c6018c39f850100f646e456c930918362b2c60589d90b6636ec850407b8e7e4acc595819707b222ac449898d0aae187421981b10aaa237458085b307661d0a031cb0d0e8a2b9c2de80632372031c56c406395ce15849598a7d1656041420b8acb07f613249568ceb29c900d605980270e3e018c01a8a71141a12b4535807b0bc224cc3fe923f14de1a4c1f68a4280f702cc031803500f6294c2b6802714e212b453587390f5e283452d8589084610442788bf101aa0ea4521842b041e191a06ac56d144a274a03dc02714e212b448f87390f5e13ec1bc81270dba4b1c03d8fdb12d101ee5068a43004e29c416c8a6f04ee12b45358a5b084615842088dd51c3a0cec2c78cf901f60ec201ac07b006a14042f080d5082a334a01ac07b006a247c39c87af136e2d7c2c492b3039607bc1d483c903820974a4189110b5e026485d8047027d097695983ef062907be39c86770761072e39c81cb05b20f1477f40358e7200d42f080d5214100d639c8105006a2cac95981199302105c00f84870b9501ee03d837f084901ee013871f153a01ec5b9856d170213c408c8b9f0e8e10ac11d8b4b075246ea08ccb810b122dcc2b687390c3e159c5cd8a6d082204641d481ef1562138c72f41ef94da15b42088bf109e24cdc0f74119a3760ed4687407b804e01ec2f08935071d01ee27d80270e7204145c0838f1562158401a8b9f0e8e37fc563848700c900d627d87390c3e159c01a89e514da0cb41948893076e0972031c71f0166009c0318a7114ea04b43a289d30232294c2b6807b0e7e140460d8a4904ce0ca496b8dbb28b5099e506871f148608dc5378277114e289461588790e0a052c36d867e846f187c3af407b94ea1d1403d4119804e29c4059811907b2160c4b44119825a29d452d85bd01b6292420492ab14d601fc03e85cf0c8d036e2b084c90f49018e05980db00c6046411b821f84ce4acc280873f052e0ca4924852511ba087c31082fb05fe16bc17ec16301390bee17e8acf28a226ba14bc267025a0e1438f893b052e229c44d8e871e0224ec959812d0e7e51cc04e82fb03e60c6450283a116e90bee95985010e7e51cc04e8355003e07cc18c863107ce0cf466987dd262e207a14bd2b3156d099e959861f153237c485288ab118a0ca40e4411980c60e1438f802717460dfc4538e870e65018e031873d1165023611188d280c7009c133812d05f62d7c38f829700c64ccc04688ad02321f245b189f916a206dca7a41198e3e22143b5844316e9023695983ef0936007c0b1930080c701e4096858916be1c7c61b861f00c637c40f98d2300ee1f6c7b48271117a04644fc808d16a1046638f84111a1e04644428442852f01e4959858916be0c3c14b8439083e10e42c48b5f0b7a1e94262863b269220ba21ccb8316f62ce4a0a8b7e883f3eeca278b9c861f018ca1c42fb8fb2225a150d4091d31099e38f8ba317021e1c5b940db816613ec06d83d90b06099c1508b2b2566224c00f88ab1b7610cc8eb94b10bbe514458c42a1804e0e3a133c73f09f6187c54c8c530c8611a416b40db816613ec06d855714be3c443e040db8166041427d871f004e036c0968b2b2566224c00f84171b760fec133921306da0a842d98863089a0bec5478b51231227e217dc36d180e0bec2de8a0524be2d72150d2b31656007c909836d09f6224c6dd812d0e4e132415042fb953e2a0c54385bd07722772133c7bb240e30bc8ce8bc481b71c7c5d180db1701041627d899d0812163c98980650e02105a06dcab10f49031e45788ac8167009c0598a2316164acc06384ad01b64c242b08b2b15ce007c44982fa81b7247c2568af101b62b640828829123a1bbc0e88acf002e4c94565410595b22c0457385b50585036e2568b010e724acc5788b2b1026007c449871905f6187c57380170b6a1cbc20888c9159617d421c40c795e204b40638557261215ec3e0898c818f04b44f181b7161a344c4378847018e46e456c932b2292005c1fd8df0818f04b44f181b7161a344c4368e870b724acc5958813003e224c0638a99002e1e449488b00818f2c3457384a51b762c02059c0270166031c53884ad12d2036c2b68561020a294a06dc0c70166009c5388a0d14c212b44b48749123e1ce438f80db14a613cc13388091052290c04c830f13a607042158647073b0e74320841f0176051a215c31d0e3e1de419d8838883f1abc16c87630a7a4b1a187c0e720a63c34a7f426794d6247c530873914b616242da8411061e08542118e6281b729ac06d81059fb6296a06dc7490b6a13d49a98f22818f02cc38f80c7020a0b2c06d826725850b2e2ab891f134a2d7c414891d01321bbc374804711a2051a082c0b3018e4acc48f84ad0e3e041454892c3170e099c165880910520a4459f891d05b21ba45c4869307d90b2e5b38b870e3e2ddc2c480790e5e10445f8833884cf4acc2568739165617d4409801f116e224c23d82cb01c60d8c970841d114e052c1d9880f0d65041605980c72566247c38f874901b60414133841f105226b404c81c103e6) (ReplayFast.packedGroup 6 0x181c30483b106520f0c07286a7021a0b441af410d8c9e0a047dc40e58c3e0a3206fc027000225a406981c70dde41a4a3b8ff106bd034e600866f00cd003e3cc800f05e60d8203dc0bb0099019e535866514e100b69c98670800300b41bf802d004e00044e088d50fa9000606992b3005a01ec013812d060a28d4033800081a7009c01687d50b42019e2c282eb0a3a161400f80e50a9d00d62c080ae805b009c01689c1011a00b40698027237204b44cc803500ce2b9c5658b0d09e203662ad87452671019e8dc8035025a24440338a8f17062d444fc874507fe017c07388ad24be23bc426844d029616bc0c14067a37200d406c812d237230dc0f980670e8a1c0c14c877281b34ccc8dc8067980e156c19c4035825a127c488807915162d8c5828b6f13ea2dd45a781030e5e2edc3a687cb006a327c1ed83d70a8a40d40f98c37146100d64fa81a90fa605ec664814b0b8216ac5b3402d8a7602ac3ea80d3004e46e4016803517022dcc278855b03de0ea45a5874b0a062d2c3a581c317362e045b984f112ae254c08b83470102037c5c64035805a1f540698027006a019c28483a90cca2dec5ab8b4509e2156c1ff8a2c80cf070c1d4808128762b0c28480670cca2e6454b8b7b168a156c2154067838602041d487390ad6187c570806709ba3cac4498a9b0e32036415e40df8822156c39787790f02226c07480df0c36186442a877121f214e43d585c30219020639c8212806b07bc016c7d501a6009c8dc802d0332070c5d1874517022dcc2ad84f117361044603820b0a0600d404086cd04f237041ed83d71c621b4c721420b97461d145c08b7309e2298ca77419997461d145c08b730ab613c45128a02805b045c8dc83470cca2a5c5bd8b6f090225240168b9c829b0f5ca7a40818c3e119404086a50c5601548c282911dde0532000cc2f0f762f1408486df000100d6836930d0069034e01380d3011a195495980791656114c00f87c50f761bac6178411138204b49038bc5093e1d1402f83b104162ed44c6889b0ad221540cc8cc6841704b432a92b31656114c3758411185e1eec5e2805f0762481c3a2872f003e204c38f874d11361f2c42a81990a46083c1b741998aae236496192430baa180c25440d3804e082c53e8b0b05ee087c39e822325a6443c30e88d317ba0664945869303e637c45658521246e005c265858701a61b8c3fa82a4843f02ac105c02704161cf4111910f0c3a234c0cc928b03e636ec6f888b50a4248dc18c80dd0b0e034c19e838f0f761efc40382770fee39d2105c71f004e082c39c87d50b0e168c3bd899d078216cc10f8b81171a13d43eb86771695087e33289ff170e1d2410f42198dba0ec2105c0270faa161c4ce85a304162e8c3328b9c84171c7c3a2820b043e08643328b80843f227441f8a9717362d5c26594e507f6171a10cc20b00ea1c7c3a284110cca2a745ad805f0b8e0fec9d2909d088a331a109c761060e2da2107c1a907ae4da4306420b93fe075e3328a028397187c0d2400180be01d400041c196f62dbc9968b56834f2a745c08b9b16962e7c20881a6836330dc13c41978e9216d484341278e921fca08cc1f304e23a4a082c69f15b503b65d08fbb00c62e7203dd2b30c3e249403d40278012009a059c37b1441026e959849080f74acc61b8a99281623146f840038c3e000a023c46529b100d69d28492804f009c01a8b95152a026c48f84ad172224e4959807b059e072c41489ad10122e4c04c891d03e62d0c30b80470dde1ba413b88d10d2619ec09f887d01ba075a03dc035004e2e5404d84ad17222de4397891f0e722be454a871f25660b3c0e5829317261d1c30b80b300f603b2059c4ad17222e4c30b874725662de4208872f0e3e02cc076cb6b05961e02059cb85172612b403c8b2b0bea10745aa84711686114470d409b806a009c5ca80b3127203b404d8af9059e093c10f40eda21e0dfc217409b92722e440968b9715f21c7c95982cf0682026c19488dd0a4a0ecc30f941a813727f457c8b6b01ce2e145cb8b4312760ee40a886bf102e041c04d40b3806a02340598939172e2de4395874515f21c7c16780ed16d62d7c19c40eda5662e5c3a2871f09f62cac45b801f01c6484c0a58b4301ab27c4453408d8e7a4aac046820a816700d45bc8027172a2e4420889390bd2084c0968079059e02cc2c48b5f1cc502ce95989fd152a17d403a8b5500be3322031c61711e500d601a80d500c6009c58584ad01d9018e0318035046a035408285010166018c01a80d5004e2c2c08285010e7e29f409689e3161a1d1411a8969049e06dc22a91b9261232f418c832915962b0411b83b9193a191a082c235041603b63358b008167443c0f18dba80c700d411a802700c61ce406a8a7d16162bc448f84ad160225a4178810515ce20a44048fdb01322b048dc8ad9261203b44f181c10166191ca068617264a32c4565844d09be4242076c1b701d904162b085b509ea3c8c429885510b621c496485fb255a11342628acb03ba3bec9ea40b3923e20a404c88090e720e72031c035046a10d4031812d01aa2bc44f18b0d0b7202cc8dc9309181502ce0598b0d15e204b44f18ae70ac21cac0db84a504322c04349835306b103561bb8034818f14740838af281670d044b44063804e00d411a8c00806b009c05980351446))))) (q (q (q (ReplayFast.packedGroup 6 0x18c446983ef01c22ae406240f78b1203d62748002819b24e41328561283d02e63188621019900be0179460800700040088001004e03bc001893916be162403c80e30166133c07a873901ee45940268eb10172166a07bceeb154a012c27140f5816601e407180f522ca013475886d5051102ce0598c0081eb3bac55284e3091646441d3818d0b5a11e46d640e3811e025c275804d1dd501be449806e8097101447e806e8007204c5958ae3003e224c45b80e308aa28545798739074e0ac407a804b000503d609f8a1101c2505c1af4003926e2b547d3800323160632077c02712d10336318870d0cc103169b5801e80df007c07b87fe80974dac595801f00de012c11640ab8c46080431b40278002004401340a7814e344a050c0a10245029e78b905280df1cfc3ff4027804e02940004027800208140fc8027000201bc0058205014e2e045858b9b0e361cbc0558b7309e2156c0628b9f0c2e03345d1836916961ddc4228511075e46ea066cb9b173e185c5c08b730e9e17dc366863908220fec9d281370ead03166f883fb17022dcc2ad84f10e364072055c00b173608142c380ef084e2e7c203861711f6224c10d94af04e204a41428ba304f224c45a540a7814e03d4000800b015619948dc8b9928a60702055c001001602ac0138001040a002c03780f5014e043c8dc80c50aae29ec0828aab0fe21d1c30b872f0e7250ec1e08e9b0bba0c643c78300818b009c0008205001601bc07a80a7021e03141fd866517322dbc3a392fc818b000400582050c6e185438a870d019a03141d7878f013222641d38493037e17749af8762821f02ac31c83fb021e19940824137866e379a087c7450cca4bf45b741058ab62dba07ac06f004e000410287b911f503be0fe88fa819b46e45ba8b0d180e4ccc3c0406f80de03345728b80819b00240378001001602aa037c06f0b122d7c000800b040a03340fc84e3156203bc5ad8b73172a2e6c96f8411274a397a077c589040a07e45588b5f09c62fe4005866516ae2dbc072c3ff25f9033600480e5019a01bc2c48b5f23720004005820516e62c2c5ca8b9b0e362e8c278872f082203d45cf8617020a18dc3c280ef1bc9041620883fb274a1d5c19b8de481eb002c5cd8b730c3e37c4202826303ba2e32072c00900de2d7c000800b01ca19945cc8b6f16021d1c3c140ef86760cdc83e40cd80121d3c000800b014e1b3403791b9040a17dc0668b6f0f0e2e42066cb5f0b12033431b87851cc903362c48b5f274a3992053c0e5000101be000800b040a07e40668001004e029c10289cd03f22ac40378b0b172a1c6c5d1871f0ac21ce407282b323662e34501848701e901be0538001040a009c0fc800b0cca2e740728739040a27349b593f7165622dc1aa87ff29620f14a3583af1356073ca68806e81cb081461b40a7800208140fc800b014e03365c080ab8cca2dea053c027000208144e681f915620a6c0538b950ac212d41dc8ed2814f1d3c000800b04f61d140138205139a07e455884e3014e1b3413c8bfd110a40d444783d50dc5029e3a78745004e000410289cd03f2002c6f883af080e033409b85570cca2e445808b5715921c7c8434081881218e2013c001040a07e400587d4801f0dec93a40018012009c000800f014e1ce405588d50b46507c9ea80810972039444f844108f616cca4f8647265a3c1c82c40e58002009c05580810972003c05385a327aa2354a0f81c300a230040728a0716d21a4c262932d0efa212a072c001004e02aca4f8749001e029c2d193d501022354a0f84b901bf13c40c140818002009c00780a701562354a0f85a327aa13c40e183a901022b0c2ad901d07f618c431c946d06a9029e0078001004e029c1c289690b0a0abc21781c31e26527c0a191b927aa13cc06e80ef06aa22b442691eb0a29029e0078001004e02ac935941f0e8a029c2d184b923721a849ea40a7800202ac007812d01be1cf430e83ef221e18c4945946d03c6029a06fcc0124d6507c395874501bd036636682791c6210c471b40ab800225a2007c001004e02ac00785db18be1fa44b486ab0982242c2c28a130ae5003e01380ab0e72000400784ad123e307c4b48099021e13840e38b690f320862069d32d07fe09ca007c0ab001e123c1d8400f8002009c0558969001e49549f384b900be3004028941f0622132c069916f261a32dc208866f14d5034e03a8cba801f1ce41d88ae3078a282c36e90c305ce003a055c0010156034c217910e81a70234055c027000225a405580c78b0a3f6c06340ab8002009c4b4941f24aa4f9c06980ab01b2131426d84b901ca4f541ff932d26425392072c4d909c2136c26285870c1a20cc2f7908f1a6e03741d883fb080e20b4072814b13010366a0f81050b9a12e49ea84f101b249aa0c1c3ff0ab64072082d41f24d609ec3a29255129e4a142ab85870b6646e49ea84f103061d4c34986ed20d217bc2008647020a2894580418389e222e445d884710aa144487c94bc815749ac13d874524aa4f9c1888051180202ac2628183097245bc02f8baf110a151444781f303621b8a0c1cc01283e037e57191b927aa156c19c92f08157507c935827b0e8a184c2ab858723724f5419c80aa81a70004013896924d61d1492a93e701a6037c26284db0972060c8dc8a1f27a9060e0e384d90132) (q (ReplayFast.packedGroup 6 0x14e59680c700de2c5413b86970e8a19943378b291472187434880250c622c6c55991b907f602842f8891305f20bbc13b86970e8a337c44e88851856067443f88b90ab6014c6c240c780de2c5434b87450cca2ca430e86910c622c6c58b83fb033902ce7b480551ddd01be0378b230d2e09dc0638c3d11061fe43d381f30165031e13b874b089a1144590834b278a031c58d871d11e61d3456d8707103216cc3f68392818f13ec43185af018e052c45c881110f614bc1c940b38d2e30f4440887b1082223c26586650dc62ca4151910907f6120a037c0b3150201bc4f384cd0e8e0bdc072802515661c7c84e90330a8a0fec34a81f322122ca2072c0b300de279c0db8a8105ee017c36c874708ea28e418880e304a21512071cbc905be2eba06cc71f113901be037871f0e8e2a041d48b13113a09dc3fb887f058a2ca430e8085810a39d2067c6930d3e03362008b2c818f16cc2e993c50ea502ce3328b290c3a02ca062c665165102ce33793f71471028647988850e0a223c80e84450dc502160f9863280f32c4c03b8085117201e49828b2d1a0a4f12042c31d102221ec48089b5029609c41f88b2d0cfa0ebc540407987522c4c9e993050eb24f142d990b680ef1a4c34b8699165a06f4594406f875a2aca034c02525c5019e07d81b8809f0d6c555404b9fa228ea01fc2452a522a9201ac0971fc900be2248431188500b685f924080570cc49fd4027811e4032001c71f2841000601380030e7e000428d8155074a07a400680a08007000c013c73d00020c8488792ab0406003448687ff06c60e94114400380020eb4001400996ea2d8c5b385c115ad000e001800106860022007cadb01d9002600180010012003ca394021a78200d2007c3ab00ea07e41d2800d004a254455183570c6e147c9d2800f11420e0417889c91362270c4b2899b08220ee402f823928f232fa007ca6b14b60a542bf8428801300040018131031e07e41d280dd001a0eac1908025042e1c3c027858d004e261c00484db2506253c01f802d019e32641cf400991220734451810b137a27241b289b080070004010800f00020c840068003004200ac0178345040600941d583a50aae002403a88fb03e60db401a804503e60db40258067170603945ae40678e3a0db4456884d05e2019c4fc932d13dd019e38e889d0fee0aac3a688270a8a2d44599823b077205dc1ee404b951e0394543404596ea0db44fa8b4f28322a2c08182f10a8a2ecca3c8bae806b292452980e514b500be190834504060e941d58025005e012c4c48a350e1e135c0b4402fa7320fac443925b09ae07b457086488057000c010800106420d1410188fb07560e94006802500f200ac4d3802e80570004190802500f200341a2820307560e941f7898900de1c3c015802f92560024366806704f219bc0d3402b839605a2010c00300020c841a28203075600844ac802b06e60024000802506420d140f983a5001a0d5c1b681531146228438e838112ca0bc42a2402b804a0e940068009004f0db4435866f02a500862c6800106420d1410183a5001a0eac01285310c5e10249d2802113be0d7ca3c8b0f079d00860278311004e4f240108a93011e025c273800900a20362013c009149e21aa007c02515e5000e000800d00060c841a28203074a009412f40038002000c491858b06420d1410183a5001a0eac012804f004e277c007823f28f20d7a013c04f062201e4007823f01c60082007c0090055000e19080850689000600083af01de000c017800f0b0a009c2ed821112524962013c00f005e000400180ef004e00d42c2861d035e01dc31840358b0a187439e8035221e080457980a311e2199a007c00301de009c017861d0002041403484ad221e4aac9358201008a23ec25c8ef7081603146918911265a48dca19884529b2191c42c82c7001d01a6013800301de041401780010166031c062855b09e203d449782cd07a6003c04c8749038e033444c80690c1e125424c85b3089a0fec2cb40f5804e041401780b3018e0314278855b24d61d1406680270c3a000431883fb26d61cac39e88fd093a003c1b185c122920ecc3bf40cda67212e2063c00301de009c30e873d0002161c16e89a1001e23ec25c801d04020cac05582270692092c265837d06c20fec32388c312ba0482017c00301de009c0638027005e000408280cd018a156c004866b15d6495451183fb01ce28540f985171079033600180ef000202e69b588fa80531b04296400380020ebc0008011004e000c0828939019a03dc06280290e7a12b4955861d24d60fec2de872b0f1221a47814029800603dc2c48027019a04144b481171272000414d802f0822043c39c891f074e02e400c801d0c46080419580ab2632041c2108261159e397c6f28d0f02ca4d84268833b1b0603d40148cc68173000c0138105019a03dc017810f123e1ce42c48969045a02e40258076821f031449c83fd24d503de000830300024dac013800301ee247c39c822d0172101c03740f780024dac07b4105942e507a07bc001004e25a459588b7142a0e9c12f400380024dac00140f58656080403482b501320894972407780ee2bca001c0010022000a062d20927a9003e007949e800703d4001873d01ee187406284e3221e18c446980e108950316001873d01ee18740778001221e) (ReplayFast.packedGroup 6 0xe9407a405585264b748d54047972e06dc5024005835a00044c98ab314720034598874507562a041d28e61079a2c4c1788005165a09dc0238fcf1d2649c4075404797be52145eb4005800228e41d58a8105e20e9400683cd1cc2187c02a80470e3a2f7c58d831108360014a114055840630da023c00114720eac54082f1074a00340238115035e0d140788243118a2a240e48055052106be30f87170e220c9c5694047801a2cc41d28b13075a279c7308a810e8a07cc1a1833f0a8a2c540fb8047164205447208b1f0a0a128a0d6c11700f1069e0238b20834b0c6c1ff8256811f3aa43074079811e01e20cec4ff002d06660008634831f07140c6c5d70de60ba43b34183984e10f40c18259049a30b20c1cc4104a6377a0bbc725020505a676c863282ab1bbc75d863282a7157438541438b26431a0a0c47d045504de1028639001600441d383fb27ee18540408c37075e0444012829b007603ac55a866501de3b4c5b98905161504ce33286348263156c87c4077877201da095c55b01dd04a627785af2875048e22f87cd184504868dd8b0a823f11442b840eb8002152c075802514d5043e27a872282171cb41de898481d7000407541058e3e3e7a081c7310e522cc2047c025011d03fe000922e81f3279c0738b1a81ef16f47eb88a481df00042a68ae706d62c7a06fc5930bd1033e326891a81431c743c34091841207e2043c3a51e6501ee1e9892f0131001606791f3000a11c423580911041001606786ef23e601fc0508087229e169c07780050c3a23e479a807b0d5a521a03dc46d097a1c22002c0cf000a1b9c85c8d22805f080400f400581de021c2d3807f0142453c8f980cf000a490c1d3835510560b5c31887c700f65204782892d248600bc29180df0046155c57c89e30d922c3456581b710de1d142648bcd1109037e000813f26c500160778fe7010e01fc050914f019e1b9c8f084bd21721b5c3189055000900be96c8100800b3aec8f08f5301ee0f7c31493a10132247405f835f027e04ac00280df005e06ec6d840f7856e080c14f40f58002489a077c0cf0c6642e4373408781de021c8ae8d2281df47cc389861f265e16aa06fc24704b630c2043c5a50b32021c06786e721720adc342863107d2037c48a8343196620aa072c32f0745037e15b84bb0142247409680d680ff033c05086ef0dce478425e90b90c6218cc86383e9057211b41a682b701ca525406f859909562474309807f01ae064c28f8d2280ff27a403f891481cb1694433860e81bf0adc30785ab1e0a07fc24d40d78762078c1d140cf81aa187c06784e103f503467a986e8819f03546f88c3707d212c486380cf0c3e348c7ea84e509f6457405e80d701be077c462887501a2039455f813f256d0396455945e81bf000406a8df107d212c430f8c37218e348c27d80cf22ba035c772914301421d0406a8c3701be07fc101922681bf035430f8df1186e12c48638d2309f6033c8ae80d70e760fa427280c3017a3f5401388c5028203443cd93c9025625c44ba40d78e323b6406b88c481ab49048b991a0819f12c430f80d509ca02f46f88c370962431c1f4861f014203548c888ab004e348c4748599019e150ca0888f10a82245406f81ad0cba009c3cd837881bf187c7058abf27ee3772067c61f019e03566048832819f12c46f890c70c3e348c68583e9186e001c38880a1025a23a42d291910dd20d341d183430af902860508fa30d5e1b9c47486e8818f003439c9226818b296c2b08a64814347cc05040b38002003491340a188da4cbc25e8768811f00043fd408981fe03ec03c408394de29ac52c929a80ff00043a0407980024b8a037cdc903ea1b9a035c0010a95014e029802503c202241d2829101f224aa029c08f074a3bba023c39900f201ac5918053165e01bc0f38b3108ca50cc59484011ed20a8406780190106011a03cc053165e01bc0f38b3113ce01ac591846528662ca41d3801104422c7c0db85bd0e860fdc2ab85e3163501be0298b2f075201bc1d7880280df014c0968b2e80d7014c59782bb00f20ea4401812c80a71b64232861f0142014c03f863700d60ea40594053814201bc4f383a900a501be2048b1b0e3a0284598874500de2c8c58b811e8143119429f80c4810713ec2808b1b163e16f42ac88a50f1222fc1fd8873115213b2037c08308ca50cc0378b2e810705bc21b80790c3e020c0d2407988ca0aec124406f82662a0403c806f16420e940068b310db200941888a8105ee18945708221079a30dc4158bdf242e0c9c70a8b1e80f304cc0b783b1156601e431292270d222c6c9598df107de039c11783fb2826156c58f40798e8a1d245988549164101de38f874b0d2e15c47cf88a71172203c3ac85951201014e1108b31162605bc1d68ab3014201dc2d98079164616f458f85011826014a03bc077075a2acc18e816f16761d6413888b9102224040a583f100a7014c01b8a8081432c4c1d68ab30e3e2cc4110874b014216cc44288a71172203c3ac906b0d261a5c138852d1659028658a83ad15661c7c3a580a11636229c40789010296355406f8b1e81432acc38f874b22ba052c06a406980d24f5a037c00d00de2cc402983a5162501be01286d905360c441d689e714720bd400683a5079a08840378b1500ea017c65a406f85361b6423280b3186d))) (q (ReplayFast.packedGroup 6 0x16a402986031d62051c03c4053808a01fc04780870b52175400480531f824aac0d7840a810f47cc043408b811604b2047c4fb1221022e022805300fe22241d4800916d2175c26c87df12a9021e03f800900a64cbc920860e81070b5c07a405594ea0004045404580f2000402a808f0b0e01fc0298585016e1c343198631081600eca1d92e107f607cc2ab80830e6a04b407a83ab010e01d40228020810701540478585016e02cc3a04055816e1c34319808300aa3cd410682e70ca21e6a02ac053011e16142c3807f016e1c34318840b007650ec97083e707f6155c041805504da034c39a865b0dca0722069c0b701a6014c047858500aa00243a087690b8a183a069c02500a6023c2c3807f016e1c34318840b00760f9c98c8d230106002409f80a3025a12b40c8875d046603ac70080cf80760d4457b8451238102de05b807f011e161c48880cf0e3203d419f8632819f023c03f8587016e020c00486311dee009420580cf020e04fa067c055075204b43ef90fa816f020c004813f011e01fc38a858704fa18742c2878500a6075430a803b011e03742c3807f0b0a155c041805301d650ec05b833503ca131407f833525c214444258845107e1a34000835115ee28fc59640b7811e161c03f80eb28e6023c2c3858500fe014c1a1801715e22b2c56c8ae708a20ffc2088e54811f0154004860c8107015403f80090106023c31986390e2a1c3413e80b18b0e1832047c08300aa01fc004805303e63aec07094370dd21bbc34984c509c201340128205016218342ab94750b0a161c000808f007602dc0678b51169e16ec58a40cfa876000406980cf164206945b340d380022dc40d28b2c819f11443f78e8b088e217c30a883f0c620fec9aa40b7802e2bc45658a7d15b22b9c22880d2811f1bbc029803b098a01fc029943b011e28044fd89f513de29444fc408f80a64b840008055001218342ab83a9025a0b4c917870d0f15020e02a8009011d011680e804480ab020c02a8191016e20cc37740b7810601542ee891c80ab033c07280832566009402985d90bb604b40528055021a1bbc37484e101321ae405b851d02ce03c42be40b781060434377807f0bb2138437480990d721a4c02985db256600942d980b701d6040c03c88fb237204449bb8122822346e456d410d8106176448e40e58106180c37786e70986247206ac4e1119d020e04180f5001a033e9c98fef105d020e03f80530022033c2ed85b3016e020c07a40cf8e764aac30e910f00fe033c82f8b2b000d033e30e840b12224c647999447019d020e19a8083000902de029803a816b499c373407f8012136c03f8b69250a014c329407f825a01fc88784db00a602dc05a80d500d9035e07c8ab281ab04dc0df40b780fe002426d928500a6443c24a84bb1f8101fe004928509b6014c03f849507d6116c1f494990fce12ec317809d161220bc7e0891d056e505c47c83b1007639841a18c91019501fe26d82c080970004025400980fe182437780bf0dce4784302855701ca014c0008079038604f42c3858510860264467803b09821adc25e9333016e03ac24a8911056e16a48348009004a1c740778339024501fe03f8607095501fe305807f1162182c03f84d9109e1ba203fc00100f2070c02992830c16035426c80e500fe1ba45398ebb056e247406b83430289035e06b946d02cd01fe30588e100a63974941807f0c16035403c811125660094029803b01d64a0c46788fb2372048c086836b165a2c8427f8b1482231b9401d804d02824f2451c8a6f14b213da06ac6a701a9039607280790c661c54310862304860d12041c371010629d2072c0e50dce07140dd80e500f2071c0e1860b027a16142c38111025e266407a412f822204a609b80f48223182c2ab8129022203d2094c05303f24ccc92e910f1ec61bbc81587a90c7209aca598911025e0fec35483950252072680e8008838b039425541bd8e521cbc5c141bb81ca01e40e388cf0dcd0396304860701ca25341e040e580a6136c303860901ca1a9ca39419d8c4218da06ac0d50f2904360dd8b0c81cb01e40e180e509b60434a39412395962c340ce8af081cb014c03c84db03f2443c07581c30c1206f4931812315962c34578801709fe114430b869f23722fd42578427080e237c4588ae701ca15f20dec60709b2136c3d089bf0b55048e26d8123037700049bb412382460dac0008b2c82471c7c0759333024605760008af682471a7c30b872909fe40d447983b307724afc138929d167d014e02984db024606f409180bf00a6136c410412380a6136c0ae8123061a2082091c15d0c3e014c26d94972266014c26d861f292e048c04c805309b61254232928507d606ec0599392837705741858053080a187c26d8579037604b419281ea83830dc400241bf875603d20dec6ed03e201e2029c05302bb0574374405380a6187c61b863100fe348c8a088c70a5a0fcc354915d000240e2029c61f0d1e308c35886e5186e0ab448e80531f7d057653c815c8377183c1ae8aad0c250346068852c813b0e9407a8399013903c61e1929c813b0e9c04e81ff00aa126c1f7832f0136058c2d783a308ba24745878a1c813b0e6407886330c721c4c38a870d0c4602740b185af08ba45cc25440b5816a50120dcc13f00f106c62b68c0a835f184c2c3807881e3) (q (ReplayFast.packedGroup 6 0xe6c20c41cd80da00240e581d514821b9c35a81c7007603ac0068001039901760e5805d03ab1aec50c821480db01b43488409038e20a489384c723ea124c24b84df20ad01b6204800903aa124c24b84df23b64b0403641d5801a10240e581c70012014c1d892c109f6526410a91f48397071c3868bdd03961cd439c803b01d61cdc004800d039b022c07780cf028203820e5c70d165618c45ee81c7001a020c09bc3f9026d055631980091d76129c0aa41c994c229bc52d8a4914ce15bc53241c781661abc94a86e703a212c448e41c5801a03fa0e0c02501fd06fe77b931906650426084879c837b04fc03441bb933a0024571858e836b0cd407740b7899a40cc44e8c370d261fdc0f980b6835f2c8c2b08b1e83571a5c34c8017034b45dc075419f899e25f20c7c74518d506361b88377046a0e0c0024185863a067a04ac6af012905b63ad868882cf280c50086971409059638e874c828f2b2c4f1805f14f90426000814702120dec1c188f5004a23920a3c375021105162d1807880a747cc02941418b6a39ec27a872f082215848bd410982820dac4838025021223aa0a0c001122d04e60128198824b003404541178c6e03de10280f481ab274c0db8a64819b4f1427e8b828193103c9078522810f1d244dc405d909e09fa02bc1c709ba173201cc5bd0e8a021c01c8561210d00e60438475099a033434e869b0be214ac39585bd01921d3c06a85e92322164c02e81b5035617b425d84bf17e62fbc02b803907ca172202ec52b0e9e17c406a85e90b26021c23a91910dea1334066869d0d361cac2de80c902de17fc5e6886f10e221b42f681250f8620ec42a8e87097612fc08b8c031db622345f98bef077e00e41f28459106e1f8c7b2879f00ba15847ad853681ab021c23a84cd0be216f436c87e0819b158407b40c98db21d3c339869715b603248c88a2917f903265ff80c917f5021e09c80d50b7a05041de8001099e158404380f70bf61a4c437885b1f6a033459041418ac2133c25a413d8ac21e9209cc0d50db217c45588561096a0ef40008b1481ab1d1406a413791120ec202ec05d036a05ea097c5b9266104a61de931082470034096411d800228dc1ba8a70822321742744033800200ca086c001245104261bb81c080a7014c17f410780021432065c0010195040e000926481e3000496540e58e4a06f2034c00100d10386000835081ab158c28c40d380024f7a068c0011ced02de29680ad84e239d2051c44d1f9902560688c36811f362c82c408b800208f2022c71f115900d60cc8335004a07045384031806a4722016c02d15760004018402d804a28f4000802c80630dac588402d86e22c4200dc02d0036265436585d705aa0f4c44c8030805b006c1e985d70d460a0c16a8735005a283c0454031816e2da2016c0450036265436585d70d461eb41e98735062e063c01687170b5245cc04c889919f602f4919911d148900b600d873507520c5c3d685d7005a0c1c169402d8062006c18b85d70d461cd4016403180361cd41d485d7276e00c42d640458bae4e84006808f02020254047800100361eb408e8317008a13ec2c64095811e00042eb93a1001a006c39a88630b5a04240b0816c811f00042eb801b05aa1cd4047808b0b59023e00d87ad02722da42eb86a3000226543658735008a1c5c44c802c808b003400d89950d96175c35187ad0e6a0b4c44c939d014500c6000816c8037025400d8b6901aa006c5b480790062175c06980450e1e02b42d4404580362da403c8031008a0634047809881a7006c5b480450e1a1a0407040ad827e02f4056409580f202541c8801b0bae1bcc38785a90e1a2da400480ad815a18c204ac5d70062006c3b486f30e1e16a45b483c7121e023e05e813e808b175c25884b70fd500c62eb93a1012a00c40478045001a0422047c16522b9011600680950036175c9d080e50cbd00c60698045074a006c5b480310d8e282c32f81d9011d034e2eb80450d02281c37987690e1e2a146d0868a808b006c5b480d30bae4a1426a80e10e1e16a48b9800d0cbe02549d080e5008a1b0a072c587020d03860c686d10de5034e04a801b16d2038437984b701a503865b4865f0bae1c3c2d4800d0147028c92040d38036175c0c686f30d0e1b42051c1350b0e028a04ac0950e1e061c54240958bae02540b0800105a502562eb87670752025400082c8812b175c2d686f3003606345b484b7012a11cc2328d80812b175c3e880948037000400d40b7921601e2047c79b01e9006e2eb801b0b5a16a4387876701170e5c169401b8bae022c37987690e1e2a146d0852d00f2006c1cb81588037070c0068097078e059400d846d02520ec2045c009097a022c3688079038e081a045c4bd031a1b1c006870f150a022c1d783a702ca006c094846c811712f40c6870f150a1b1c386871105ce00248b69483001a175c0c283b124861e5c04591730c61022e00685d70932123497281ff01e9021e34b80f680ff115c0008b12802b00545854053813a25da022c4fb0b56483c67d4009810e011403f808f0b52175c022807f011e021c2d785a90baa0d2c04580010012007400d862116565364a398631074a0e9c1cd8f33121a247437786e910661ae43a04009808a01fc04780870b5e022c0048025014a172c16b400980120114043807f011e) (ReplayFast.packedGroup 6 0x8c58f421780462ce210ac02316f1084e0118ae68423008c58a420f80462b2a106c02316a1082e0118b5a8413008c5aa42058046274a0fec023158107ee0118ab283f3008c56c41f780462cb20fac023163507c60118a6483df008c53a41ed80462a7a0f5c023164507a60118ba283cf008c5ae41e580462d320f1c023170507860118b9683bf008c59841dd80462d2a0ecc0231625075e0118b0c839f008c54041cd80462cba0e5c02313d907260118a42838f008c50241c180462a3a0dec02314b506d60118a7c834f008c50641a58046278a0cfc023144506760118a388323008c5374189804627e20c3c02313cd06160118a528247008c58681230331060e9db809882ef13ec04c405d80ba04b20b6c413013105a667d809882b711340a4c5a9013101ee8ae809880370f4c497801b0bca01ea09cc1390239050618f8148827f000495241358e3e229a068d1690131015601280548077006c04c401d803a23ea015c1352919008e015866d033200ec01581f90cd2008c2a8861f28661ab410694868047008c015c03b004a19b401580d08263101c44941238d2e005a076c6930d320692070c3a700a6102403e409981c203b4012809881db0004012818d145d02660c68a6080af161c201862d0032015c313820701da0262089cb4d16961a5c5a3410d869e4d2a05fc0bf039d02460cf808a8057024400080250a8e00aa080c3ab0169031e30b8184810f22640c489188027004c00f873500120034034d2f10331004e1bd8087186e007c00480690166081400d80870e6e50ec39a80eb038a00348dc870d1be2348c1fd89f30752075c07385151092004c070406980d2007c04380c70eb61b14363810109a6183a080c01f010e031c3638898818f007c043801b1846031c7538df0818f1cdc0da808718461134386868b003e1cd407581c50036040417080c70ed104060438c2308be007c26980871846113400f801b0e6a03ac0e2860f018f16cc098885310b637a40864087807604fc00f800900d700340cc401f803e01ac01d800d038e0662035c00d0e6a007c331806a803f044c04380c70b26007c080800d23721ce458d81370e6a03ac30b87470e6e1ce458f84f10e42048c1d490131625031e00f80c70e6a03ac080800d23721ce4386811316362c8c58a8141165e4fdc540815b0dfe185c05b8b2c82b7133439b8739163e13c4390914713ce0ea4589874b2025050639c8737163e1c3431881c707f62cb4a2990f682270dac00f408782821cdc2c492e12876007c063873501d6040400691b90e721c3433281130c6618c40c8827503820fec367850f108a2134428808702b62c7c46d8b7e82b710447918e030b6a18f444a8b20810f2de45918b85010e2e4a089cb9f172a2cbc5c08b8d0c2e0c6c08941418e6a03ac0808737027e162453681c717022e345ca84110e1a16d40a0844d02da398a00fc01f001a066409fc7350cca03aa00fc00d15b21ce455981010e1a04fc31883fb003d04fe063870d27ed04de0d38b2c82472c7c3d989e682031cdc5af40ed85160952043c617010d03263a783470012032438e80ed004a022c00581c10d2204b40a38acb00ea2ecc26493a7256213945dc40ed819203d438e80ed0d22063452940ed8e3a15d4a15910f024601d4004874f068e2cac0768101130220ac0b183cd17660dc414a41018e9e4c1c2f48371052a2ef2076cb2b0c3a1cec27c89148193032407a910f04061874004810101da0dc45374101a856063450640ed8e5a1d147b788a7101e448c1b88a4314ca0c8c2de891b020d0326887872d00120094045800b03fe005c53e89211ede261434985bd15e22b9c24d861d0e76056c23b88f10632422456040c581ea01be1d58025005700ac000818d06ea19a4519402b80de187c604802b0d2637c41fd800d00aa048c0048001031a28e453289d301aa28341dd92031172230445f883b104e21cc1ee82ed0dde131430094e50aae50c443b8a4880df01bc38e8001007603ac0068055031a29bc94f8a3880df000401d8a7f0eaa0004006803b01d605dc59583a500de0f34730863f018a248407640c597a219145f4403d8c7e00f205dc12d039d02d605280f480db16244e6858e80bb0ebc003401f800e00348dc81c70076005c53e874724a61d3480e8af1103213c48918ae71582014c00f404d83aa026446786e905b61d92015c0b50dd1007e39b80010a02259c4e587fd1ffa1af418483cb25ae0bf2003c007000200ac05992b30322007c18686ef017a531a01fc407033900ae00384f90396003476c802b28da3ccc47183f500f100ae25680010322007c1868af50ddd007e4148098800f013403681cb038e00240068b2b249600ac27d85af007e163c0038cfb026e0d540b4801e807f13ec0068d370a4604dc0c38007020100ae02686ef00da00249ff80bd0dd21ad434981cb038e00ac31981f90e2609bc0c180c501d6060c0e4872f14b500ae004804d0dde01b401593ff017a072c0ea8fd5165602cc959881300ba1c64317803f0b1e001c09f405d91260cbc169404d80da071c59581cb03aa11b4004800d009a07640e684fb0b5e218c003858f0191001e59588b70c4618c40038632809b02240e381cb03aa017401d81bd0176247402641d9801a071c0368b2b0396075423681cd09f616bc67d81370762)))) (q (q (ReplayFast.packedGroup 6 0x5e0eb8745114e3a1c44e887f0db206d409082450272079400b844d03a207ec37c8cdf076609c494e404380f602bc021803b03ae1d144538e8703ca050209cc1d703321a4c0918699027107960eb81992406447c3498123027303ac11c8792808701ec0578199027206a403c8043016207e2021c24b036a01ec05781990e9204e40d4807902f2075c4538859008620c42e0844d0426161430884c520661a4c611812282f3183c05884c500264ca48194139834a092c80b88250e9201ec0da94f31df203741d9800100f207ec1dd81d70ece1c3c7dc8012815f01ec12581a5000e4a1494184db03ae06a42ab87450e9a229c3e5885902f605e402c80dd07d612541fd844d0762095c8ec859f03f2417c109407b834a022c0db825303fa01ec12a81e5110a1d3445392a110de1f2c42c80dd031a2e9c02c80af0272001c0eb82510b72344c81481a10aae16fc0fc42518116095c0a4849504a223fa12bc2390f8d02be0d2807b04a607f412a80af03cb1d243a38017024208e40b181490e260794147868e84ab0694045824b036a083c0a388f70f961d343a281d7000e066417b825480f7022c12581b5029601ec3a287490e8e075c00b800703320bdc090820f028e09562668175817e2f948b78bb0824308e4122407b8296094c0fe81a5011606dc12581b5110a227441287f70242095403d81f9048a026411c84ef0e2e09443e38779033205d477c8cb9076609c41d14255834a022c12a8199015f022c26780af2365095644288b9000e075c2dc817fa31a0502090c24b034a022c0db874d0f96227441f814b041e051c0bf8257011601ec090802b047e113412a41218116084c0a993671346048212bc1a50116095c052821284af069404581b704961d343e5814702fe037410781b5110a229c42c889d107e21bc12b81f904b24254911812183ae001c0904259834a022c442886f0b2a4c2481d4257834a09542ca903b0aae239a12ac4c90909094e0d2824b036a0e243a58f9f0e9a209445c87cb1032094c0eb800103f639fc9018271046e1a4c29642538e960e2404581b7000e018c0cc820f1df20bdc1f1838b11ed0946015817702a509060bb85b322fe155c12085211a22090a127c03b0116001c0cc85b30476054c8bf424d8942024a125c3a703fa1d2c01c824f0e9a20640d28f9f10de022c126824b01a2084c12885b30ac240ea128c039049a093c1d381fd0e96001c3a68819033206947cf808b036e092c068886f013205dc0a987bc84970e9c0fe81a502a2092a127c039074e07f43a581a5007605443a68819049509361d381fd0e961d3440c814b049731a40a042498b26142a123c59308dd05ae2c9816a813316ac04c42458b5a0262121c5af013108fe2d880988473119404c423188ce0262117c4610131087e2e9809882c7058c04c416182c202620f2c507013100ae2808098803b00740154181831a087a099c001026502e638e8774811f06dc0c0406988a217040474039874e07f40eb874500d246e401c8009033222141dc88b9236e03ac00580f480d302e401cc1fd075e069405a808b03ae066401c806883ab044407540b9817201e204ed4d5013a01e2057c08b0aae4c242b080af042501a6008821280c701a4031829b0abd018e0318199027e1a54075829b046e07f43a581d52372229c40781e483ab066414d823703fa07540f2ce7f0281075640a87f70ea239d2031c29b046e04fc0cc81fd03a21d2c04581d52372229c4568063101e21e443980eb071a16cc9848f2c83ab1a4497841d1827e07f40eb94e90281023688780ea801f002400381e5066a1c7c0468239045e09ec007412d800e04b20a0c00103f502fe003800d034a051c0db8073017e3e7465141278e3e051c5dc40cf866a03fa059c14b254102762c38402812b0094065404d834a00ce1b58032803f06340e44007800e000404a4007874e002400380b3003e0754254401f8002027400f938f095a08c43678b3d0099007e1d38009000f001c00f40a58ac2049a04ec009014a025c35e938f078e1cdc3b485e7013a009a052c0a503a24a54061890e814b033c0a080c30149050609f8acf001212b4075800d119e243c9fd90671c021d8c00f82e5013211440ae40cf80122b3c256800d017a233c48793fb20ce1d8c91f80eb003e380417280ce814b09b40594095814a025409f40c7804606d2052c23f014a12b407586170ce6003400380132372031c0fd81b5046e0502063c007004612b4075800d2372004c063423f801a265a052c0a5016508f618e831b03b1067e0c6819e8477178404c406580ca01e2060c18d03dd02ee00480c1017507de0c6818483233f64045415f82be026209fc00103ee06341b58191004a005a011c023027d0156011805481db008c07641138046044a09bc023026d032601180c88357008c0d541478046051a11cc023284d035e01180d682cf008c0b341af804606ba066c0230199035601180d4801f008c007407f804601fa00ac023002900d60118034800b008c00240478046011a07cc02301f10486011812081d7008c07540218046008211bc02328d108d60118ab0845f008c4a1422d80460db2028c02300a100de01180368457008c13c422980463982113c023275d089601193048447008c95c42218046240a10fc023070d086e0118b808433) (q (ReplayFast.packedGroup 6 0x1cc09f803b00de09dc006917d000621fc1d980631d2a0572039c03b00de0e24006813f036a083c11b8451230e05440d28079007601bc006874b0386168c8dc80bd1d4216cc0bc40638d261a54031876480270494006807301ea187c01d800d00f20004037838911aa031c6f8801311f6161c1b38add040d004e006801321f63bdc0df80c880e7049403783890536187c01d8c371be227cc0a180970bba1b140ac406f801a01bc01d808b00d604440d4800d02fa0ea4039889d0fee22b43e4808f030e008c019805f033901ce0d483a902fa003438f8073034901be037800d017e02440d240bf80de0244006803281230ea40d4406f800201ba047c007001a0664047820e80e717c40b78007001a1c7c0da8199028e024417b81b7017e038a037c00d02fa05bc0d480530222001c03781b50332083c109814705ee13d40d5803d018601cc8b78be28187001c0068baf024e030c0e9829d09cd06ae006800703320bdc0b7801507c616cc13885131d4211340d5406f82fa0444003871f06d608440e7806f039a0bdc02283e3108209c4622844d08a206ae7b4813e835300340b1419d85ee4aa48f34111801a04440b14175836e072a088c74900760ea40be8007001a04440da8199028e022c04882f702e904463a3813f0e9200ec1d4817d000e0034088406b800e01aa0c3c00d02b9060600081d882fb00341d3816383fa053e000895e823b1c7c3a6880b0002053a056c243265e0262053c02b0131014e1d48052804f0004013409b83f2021e01281f680a7021c0048087000e00040b083350e3e055405681df0e8a014c4a3811c80a705540b083350002021c05680d7030e07ac0db800703be03d40fa809b162e1414053813702c619cc029824282f730dc887813f1f9e03aa056c36b02c1021e056808702c105b611c8492815b00040568161066a040c0aa816106d607d419a80d70e3e149c4248f0102da07cc8f6843f24a105b68878132815b058419a871f02aa05ec0be80d7039e061c0f5816d036e0bdc381831929e6227440e814b0fee0cdc1d980ad074505f60b0802302c20c6c19a803302db05540e2817b066a05b43a480bd01a628920b6c335011605540e280e70e3e00ac11d80d10292052c226817d02ba05b409f8747114e226c43c8f0121260cf493880ea82fb017c0be922282f7235403c41738b6609120b0c3a502aa07e40d291b9002a16cc0b085db0476022c3a481b082c305548dc80150b6607e40abc1d70e8a383445c817e82ab05542c1807882ab239c03c87b7080e03cc16b80fd01e9053e19e818d06360672043c3350331018e39a80ea803706d41c48063003616cc0a091b900261d8c3b382e9010e00520a0c1990d2204ce33280ea803704cc0758691036a0e24031813301d600ec3a591b9017a0504226853f027e0ec400d874d03f6206489141418a2600ea09cc1f926124ce2097c14b02c231a40fe408f834a00542d9808e823b061c0f580d700de479a088c0750e3e00040cc808b00660dac01181b7016e01bc17b8bad0aa62ec2087c3ff19c9007e012801e8193092438c4093897a024a062c7490b7242540978801089a16da05bc1cf039a02dc0f540bd89e6071205bc0b7042102ee108810f0419009e0f380272406084205acc23027d02c60c681ef004a040a03dc03d177101be0e7805f0421016e09c8ada808f075c10980b903f100f60cc84cb041d009e105869703cd00660238407004e01e422980190406055a013c03d01ea101c0238027018602f402d81ff04d1009e013840901ea00f4203804709ce12cc25b865b043a016e2298078808f2974013c409004e00f488781ff080e187400380bb00f222dc0aa81b8804f00f4013818d022206742a383bb06d60322013c00703de002401e8409004e04b48878eb10176011c08888d7139e17cc554865a807b03ac01e806f00b6001c33581ee80df01bc02dc05b14b901be012803d000e040a01ec03d00b601bc045403d80f610240ae807b0812016c52e812d0e9e02ec41180b1016a04249598813007a03ac39483fb018a04fc8b984ff0d3e2b6c2d9814882131c7c0d28147036e2eaa062c745098a03142f58187213a073a062c745098a04f40c4909d038102c607a807b807a0cd4012800480df0094075806f00f500f61dd83470e9e03ac02d8eb50812297401380c507a24acc119803d096e17cc27280bd04d902be0bb852280f71994335811c80b703ac03c80090cd6199408e92b311f5010e11181e10b6a078a00bc1770291005612581b500f600541078147002e066417b80570e9a229c15388271d0e09c40218ef90352000403c81fb00b6075c05880130ec61a4c265903280b7066490186930355010e12581b5002a01ec02b820f034a010c0d480790162183c0fc84c5143d015e3a287490076075a021c3b3002e066412581b505ee00540a381a50e9a0a9c3e5827102f600040a5838b03f607f41dd83a303ae1c443b34017801201ea00ac07b002a00240cc401580f6092c0da801700761d2480b8825002a40cc262860f0c1606a477c83b300f21d9c2c38012802b1b6434990a90ec603ac009801500ae01e200bc24b036a0bdc36c80430296069411081d70e8a1d3445388271d0e005c0a780af02461a6c34e80ed04e20a9c0b9805b1df204241dd81ad101a0602057d2030281) (ReplayFast.packedGroup 6 0x92c0088003003607f40b082130046022c0a986e08047015c0544021803e004409f87470042003400191b9004607e4125801b03fa058410980a9004204fc00f800d004606940fc91b904960044001801b03fa058410984f1036a00542d9932b10a6209400080d7004e3be4015c55b0219009e00681b7011605c40d0803a8047008400680ff0042007c00691b9027e1d1c01184f109e600ec013803301de03c405980d0804f007c006806a8047008400f800d00d6008409f87470ef201e401188d50061008e010800d01de04fc3a380a88043008c00f80110042009c0158047812a0692015c011003e008c0108027027e1c74015869700aa048a015c02b00aa075a015d32b1172480c0c087470e9a206499588b9077215c44908759089a1bf42d9948b0296054412240278e3a04fc3a3874d10324cac45c8027008e1a5c0154047866a040a015c71d0e8e4cac45c807301ce1c74456884d124246dc37d80eb29f61452013c13f038e072c0b383b9120201dc2b88759029611340b94021803e00ac012804d00461c7409f8011265622e4010802700560094011813f00a2007c38e8011074e4cac45c80530e8e013c9018063002a084c02385b30e56016a031c3a700a61d1c07380a900c3000410c404f83c6075c02787b280a3009409f8697020500ae09f802b0d2e0302015c01100461c7409f83a72656223c3a38053115a213402886e3087619bc22290f7037900860108023810e03fa010c13f0e3a02c434b802100464cac45c92030301008e058871d027e0e9c029932b1172008c6a680010199008e09f83a5003e1c7499588b900de0e9c3a3801f02ca1f2c011814d0065008609f80b10e3a1d1c0b281db103221fc09f932b11721a5c1dc818d1a9a1be408f87590dfa1cac22685b32916052c11f802b037a0094077401f8002007a00dc00d0035007e1d4801f066a008407f402984e2159407540218022007c19a8199003e08f4010806304520ebc3a5871f06d6077c0e782f7193a04fc2938885114e22740d6881d1e0222e442c880f0fee4ef4a4580eb032a00a423a813724e203143e7807e80530084008801f066a08f40318229075e0dac0ef871f0e96073c64e88a7101e522c0a589b504e2221445c93bd01d604fc0308721019a02147b48029049902160158099043e02da030c74b0e3e059449088190d2601848354063803e00442fc801f0e3e00843a5889d0fee229c43c8063075e0dac0e782771cea07cc162808c80c7007c38f874b113a1fdc09f836b00c609c41d781cf0c3e0212031d4ab026500864af801f80420ea400f81fc80430eb41d781fb002206648dc874b114e203c73f8271110a22e41c48237004202c407681288043006c0014011800e00848dc80090022075c0458745110a229c45c880f00de0ea40fe83e1042600040fd810b231a04bc031406f83ae46e400a85b302fd0046000812d004246e4008874b0e9a202c037836b01ae115a037c0110712001c1148021237207cc0bd8102802300440048021000e053c029810301fe03c405080ee80230ebc0378009002203c2039c001045101be01080fe802300848dc8007074e08b444d884900de35ec00880ee80df00848dc824b00d7039c01940638b66029a024c175005900860128335000e0634002818503de1cb41dd871d0e8a0eac0d3804902ca2064490869300c60724029802080c7448c9dc813f00c309c42964049875a00940c683ab034e001c0f78745030a1c7419a800507761cb40658f6f0e9a16cc40c8049074a0722024c31f031e51f408d814b024204fa01ec2391846187c34782e30c6e05b424b8eef07520122018c00d01a5002e6a780ac8007000c0358187099a002c0aa85f1001a01bc3a5800709c600c41098561007a05dc030844d1dae018c43794f722fe06dc0d292c107f63f345f78533177d018e26681550be220ec442888b17ee2fbc1fd842d0b1e05a409d8ba880c3002c001800d00de0e242f8806b030e05540188213007a05dc2b0800709c613343a58149048616cc0a5917f210e21bc43886f10dea2fdc40888550b1e31a429a925703f610440b4813101d64aec1ac403d8ac213340cb88cb0b6a13d496a86f1027e45fc22688710a7e215479080ea8063000c2f8800709c601ac0c384cd00160554006806f07121d2c38f8105115a21bc4478861007a1b8c332869301d61cd430e86570cb23b5c611813f2352018401884511cf6388413b81c080c3055476b85f102ee052453492c1048100f6006806f00061d2c0c3871f0016055403580ef0ac20f6c9b34013822a04fa005c00d00de1d2c00185f1237222b4439806b0016083c0fc8139021e0ffc277824f02b63f32005c06f001a46e400185f10e9e01ac0038235001604fc0ae80ff0e96229c407889b1092227441f810f0ada0ffc9b39087282624fc7e6848921ee40740cd809f0b6603a4226844f0ba213bc432823f0f1a052ca5b8060801700340ae800d2372000c035806f07121d2c30f8c3701fe03dc1ff80a313e5000e003800d0332000c0098125001a05741d7803b001a01bc09f845100c603ac1e98247001600c630e874b113a03dc41f863707f6132c9aa400b8016001c006871f044e2f8401e803117e5018e01d8451001a01bc3a58695212621fc8be889d034a1bd40d1400380260034045800d018e))) (q (ReplayFast.packedGroup 5 0x240219179005a4b2200cc00502aa000c004804301be1c7c0a380751779003e0038003001e00140aa801b0e3e084c10781d7033201a409f83a900ea37c40a3801900f5006e003801f0e9200140aa801b05ee0114019803b0eea084a022c007007b000c081403b800e007c3a4801b05ee00cc0028155114e0dac743917900c100ce3498697027e30dc08c852c8037000c0028155043607a410584f5003500c6001800903ae07840e3871f014900b62268749000a05543498c23027e416433a80010175007e001800502aa07040da88ed03da13d438f801b8b821cac56d85131d421a4c22680b4800f003c00d83a9000a10243a48155000e002434881bb01c2010c075811501ca07cc0cf811d0e3e04d406e888510a214a44378557003e085481d818880370504002400f818e003c002815502c6006c003800903c6075c021805d09ea1c7c3b781c68037003c08181630006006c016844d22fa1fdc0188198805b006c0b1800502aa03bc3a4804510c213d473d859d02a200b4019403185ee0014204849700b20aac0f98080801f00140aa874f0062085c0fe872b09ea170438f8adb0a263dbc349844d0452308c0078112806300140aa80ef077200143958577149a1c7c0d2805d005a06642b084cf0f4500b600280790b46022a012c025020500ae02f80c680530eb4012c00502aa00040668079031a00941d280fd020e07bc0e4804b005205dc05791210aae03544c781f0805300140aa81bd0aee0812013c1dd005a012426781b28037000c003800d003607f2011c00502aa03ba010c00502aa079c106813d0411007e2088cd0801705dc005401181d608ac7c04005802200d400f80050e3e0cd40118027005200841d3822d0e9a0dac405806b00fd008601480270046007c002871f066a0084339800106d600cc08180c701f21d1429382f70a8a3c04749821100fe09c409b805301da02e4077402998720082013c023003e001438f80210ce6000c000836b01f204dc3a4889b109252441fd802703e60452013c01f000a1c7c01086730002000c1b581370e92226c78080f900fe0e9c01086730002000c002836b026e007c07c8023066a1d24279877900a604aa011c0cf000b026c00f804700460034012871d0042009c116874d1032063400281ef039252d420680291cfd009e1d280238e3a008400f8011049600542d980230062000c00d81fd02c2084c27880270056211c706901700ae054c28783fb007900ae00f871d04960044001801b03fa058410984f1036a00542d9882510a63be4000802b01ad00c60eb87451c1a22e403740238e3a007c00a85b302ae1c7400f80150b66) (q (ReplayFast.packedGroup 4 0x5ac6c7803702a2009c10b4013800a03cc1aa8117000d003e0068007000a003c01f80130a3e02ac45b40138aae08d4271863907f6004c00380030e9e00e438f8745000a008406c883f08fe113400b85b30321004e001874f000e00e400281550446037c6f6833b1a31003e07b8006801b001c00281550025000e0068003024a0782001c005000e02c404e8002801b001c1d785f1000e00140aa800d001e004ea6a83ab10264f7407b806c801f000c0f3400d88ea000c0124007800e0034014400780320024003800f099600d2007c00f02b9001e007815d000e00ac0094007800e0132009c0c70032002400982f70069004e00a800f0032002400380750036004c01a401b97722ebc020831280271d1484d854520660fec0f986970025006600780030206003c003800500ea055400c8213041e022c0a384c901b604247928bb880331c7c007800502aa03bc0ae80db01150056007803c800f00140038177002a101c0324015800a001c0bb800f0006055400a80af0106057c0c1824309763e9c0c98071028a4d2200ac0890009003e002800702ee0554204800f2582019c03c400f800a001c0bb8cf1081201e407a80f305ae08bc03e4007800a05540038003001e002402e80df0032005401180310e92006445388591d0e226c00281550006) (ReplayFast.packedGroup 3 0x70756001c1d7800b000a001c001861f0002002400e80790b0e23ec1008367050e1a3c0498231015e19e40c582bf11d2520443385cc80170014003809d0001000e0008005000e000c3a780390e3e0e9c004874502aa221445c800b03ba085c089872b044a19940ea400b80061d3c003800100721c7c3a28885117200241dc80f7221e0042000c007075601e40038101000e000c3a78039001a00140aa84e3046a003c00580af0446037c736836b000206ba005c00d000e0e9c00280fb01e6004c203802f002a30dc0054015846a138c001874f000e00e438f83a70e8a00140aa822301be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40506 : (runProg 6 (evenMask 217) (s40506,get4 s40506 0) p40506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h64 h66 h69 h75 h79 h94 h96 h100 h114 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u50 := (R u114 Z2560 114)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s40506 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u114 Z897 114),(R Z5052 u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z1727 36),Z6713,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7612,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3808,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R Z5220 u124 124),Z1049,Z1049⟩,⟨(R Z1946 u46 46),Z6897,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2757⟩,⟨⟨(R Z487 u66 66),Z4298,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨Z1209,(R Z5410 u124 124),Z1209,Z1209⟩,⟨(R u121 Z2121 121),Z7123,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2943 57)⟩,⟨⟨Z679,Z4788,Z679,Z679⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5814 u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2269,Z7377,Z2269,Z2269⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z950,Z5085,Z950,Z950⟩,⟨(R Z1815 u100 100),Z6782,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7673,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3861,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,Z5313,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6940,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2839⟩,⟨⟨(R u28 Z552 28),Z4554,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1265 121),(R Z5486 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7177 u75 75),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3018⟩,⟨⟨(R u7 Z720 7),Z4859,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,(R Z5871 u124 124),Z1487,Z1487⟩,⟨Z2332,Z7428,Z2332,Z2332⟩,Z3412⟩⟩,⟨⟨⟨Z141,Z3677,Z141,Z141⟩,⟨Z976,Z5112,Z976,Z976⟩,⟨(R u36 Z1833 36),Z6838,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 Z2620 52),Z7776,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z369 71),Z3886,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R Z5338 u124 124),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z7003,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2863⟩,⟨⟨(R Z594 u75 75),(R Z4667 u124 124),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨Z1322,Z5565,Z1322,Z1322⟩,⟨Z2220,(R Z7242 u75 75),Z2220,Z2220⟩,(R Z3069 u124 124)⟩,⟨⟨Z795,Z4895,Z795,Z795⟩,⟨Z1579,Z6233,Z1579,Z1579⟩,⟨Z2413,Z7473,Z2413,Z2413⟩,Z3451⟩⟩,⟨⟨⟨Z268,Z3739,Z268,Z268⟩,⟨Z1002,(R Z5170 u124 124),Z1002,Z1002⟩,⟨Z1902,Z6873,Z1902,Z1902⟩,⟨Z2665,Z7824,Z2665,Z2665⟩⟩,⟨⟨Z452,(R Z4114 u124 124),Z452,Z452⟩,⟨(R u71 Z1169 71),Z5385,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z7063,Z2076,Z2076⟩,(R u52 Z2897 52)⟩,⟨⟨Z635,Z4746,Z635,Z635⟩,⟨(R Z1389 u92 92),Z5757,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2247 36),Z7296,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3257⟩,⟨⟨(R u65 Z843 65),Z4948,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z6509,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,Z7533,Z2439,Z2439⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z908 114),Z5062,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 Z1755 114),Z6733,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2498,Z7619,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1058,Z5272,Z1058,Z1058⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6911 u75 75),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R Z492 u66 66),Z4310,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1221,Z5414,Z1221,Z1221⟩,⟨(R u121 Z2128 121),Z7144,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u94 Z686 94),Z4794,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1447,(R Z5833 u124 124),Z1447,Z1447⟩,⟨(R (R Z2289 u100 100) u124 124),Z7385,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5091,Z961,Z961⟩,⟨(R u36 Z1820 36),Z6795,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2548 121),Z7699,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3874,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5319,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6955,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2850⟩,⟨⟨(R u28 Z556 28),Z4590,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1274 121),(R Z5501 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7185 u75 75),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u57 Z3029 57)⟩,⟨⟨Z758,(R Z4866 u124 124),Z758,Z758⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6009,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7439,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3422⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3710,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u52 Z980 52),(R Z5146 u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6856,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2651,Z7786,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z389 1),Z3990,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z5370,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2041 36),Z7019,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z2868⟩,⟨⟨(R Z598 u92 92),(R Z4701 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1342 28),Z5583,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2232,(R Z7259 u75 75),Z2232,Z2232⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z4903 u124 124),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1597,Z6305,Z1597,Z1597⟩,⟨Z2420,Z7478,Z2420,Z2420⟩,Z3456⟩⟩,⟨⟨⟨Z289,Z3756,Z289,Z289⟩,⟨(R Z1019 u116 116),Z5184,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1914,(R Z6884 u75 75),Z1914,Z1914⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7837,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨Z460,(R Z4182 u124 124),Z460,Z460⟩,⟨(R u71 Z1175 71),Z5389,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2080,Z7075,Z2080,Z2080⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4752,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1393 u75 75),Z5770,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u36 Z2251 36),Z7303,(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z851 65),Z4969,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z6573,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u79 79),Z7552,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,Z5074,Z938,Z938⟩,⟨(R u36 Z1773 36),(R Z6755 u75 75),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2505 u128 128),Z7636,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z3829,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1070 u69 69),(R Z5290 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1963,Z6923,Z1963,Z1963⟩,(R Z2771 u125 125)⟩,⟨⟨Z517,Z4351,Z517,Z517⟩,⟨(R Z1230 u96 96),Z5424,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2159 u46 46),Z7155,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u94 Z695 94),Z4799,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1471 u30 30),(R Z5845 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7392,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z968,Z5095,Z968,Z968⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6809,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),Z7717,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z3878,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1107 94),Z5324,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2007 71),Z6976,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2854⟩,⟨⟨(R u28 Z563 28),Z4618,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1280 121),(R Z5508 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z7209 u75 75),Z2198,Z2198⟩,(R u57 Z3033 57)⟩,⟨⟨Z771,(R Z4874 u124 124),Z771,Z771⟩,⟨(R (R u94 Z1547 94) u96 96),Z6059,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R Z2347 u125 125),Z7456,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5154,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1879,Z6860,Z1879,Z1879⟩,⟨Z2657,Z7793,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z418 65),(R Z4041 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),Z5375,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2048 36),(R Z7038 u75 75),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z2874⟩,⟨⟨Z609,(R Z4714 u124 124),Z609,Z609⟩,⟨(R u28 Z1348 28),(R Z5723 u124 124),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R Z2239 u75 75),(R Z7274 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3231⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4916,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6413,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2427,Z7490,Z2427,Z2427⟩,Z3471⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3760,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1023,(R Z5190 u124 124),Z1023,Z1023⟩,⟨(R Z1922 u69 69),Z6888,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z7850,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨Z469,(R Z4246 u124 124),Z469,Z469⟩,⟨(R u32 Z1193 32),(R Z5395 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2086 57),Z7089,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2933 57)⟩,⟨⟨Z653,Z4763,Z653,Z653⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5784 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2255,Z7328,Z2255,Z2255⟩,Z3319⟩,⟨⟨Z859,Z5013,Z859,Z859⟩,⟨(R u65 Z1700 65),Z6639,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z7572,Z2454,Z2454⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5080,Z943,Z943⟩,⟨Z1805,Z6768,Z1805,Z1805⟩,⟨(R u57 Z2521 57),Z7659,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3837,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R Z1075 u69 69),Z5306,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6929,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2830⟩,⟨⟨Z547,Z4403,Z547,Z547⟩,⟨Z1235,Z5468,Z1235,Z1235⟩,⟨Z2164,Z7164,Z2164,Z2164⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z713 7),Z4822,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1478 94),(R Z5864 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2318 u46 46),Z7412,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),(R Z5100 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6830,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),Z7727,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z3882,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,Z5332,Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6986,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2858⟩,⟨⟨Z585,Z4646,Z585,Z585⟩,⟨(R u28 Z1291 28),(R Z5557 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2213,(R Z7224 u75 75),Z2213,Z2213⟩,(R u121 Z3057 121)⟩,⟨⟨(R u32 Z775 32),(R Z4881 u124 124),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u32 Z1557 32),Z6081,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2404,Z7464,Z2404,Z2404⟩,Z3445⟩⟩,⟨⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u52 Z989 52),Z5162,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1897,Z6866,Z1897,Z1897⟩,⟨(R Z2661 u116 116),Z7799,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4062,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R Z5380 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,Z7055,Z2064,Z2064⟩,Z2878⟩,⟨⟨Z623,(R Z4730 u124 124),Z623,Z623⟩,⟨Z1358,(R Z5748 u124 124),Z1358,Z1358⟩,⟨Z2243,(R Z7283 u75 75),Z2243,Z2243⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z823 1),Z4938,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1614 32),Z6469,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2432,Z7508,Z2432,Z2432⟩,Z3495⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3801,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,Z5197,Z1044,Z1044⟩,⟨Z1928,Z6893,Z1928,Z1928⟩,(R Z2740 u54 54)⟩,⟨⟨Z478,Z4278,Z478,Z478⟩,⟨Z1198,(R Z5401 u124 124),Z1198,Z1198⟩,⟨(R u121 Z2112 121),Z7111,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4779,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5800 u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u36 Z2259 36),Z7349,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3326⟩,⟨⟨(R Z888 u50 50),(R Z5027 u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1706,Z6675,Z1706,Z1706⟩,⟨Z2472,Z7598,Z2472,Z2472⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z899 114),(R Z5054 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1743,Z6725,Z1743,Z1743⟩,⟨Z2485,Z7614,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z312 7),Z3809,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1053,(R Z5233 u124 124),Z1053,Z1053⟩,⟨(R Z1947 u54 54),Z6898,(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z2758⟩,⟨⟨(R Z488 u66 66),(R Z4305 u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1212,Z5411,Z1212,Z1212⟩,⟨(R u121 Z2123 121),Z7124,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2944 57)⟩,⟨⟨Z680,Z4789,Z680,Z680⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5816 u124 124),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2272,Z7379,Z2272,Z2272⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z952,(R Z5086 u124 124),Z952,Z952⟩,⟨(R Z1816 u100 100),Z6787,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7674,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3866,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1088,Z5316,Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6941,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2847⟩,⟨⟨Z553,Z4562,Z553,Z553⟩,⟨(R u121 Z1268 121),(R Z5492 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7179 u75 75),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z722 7),Z4860,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),(R Z5872 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z7430,Z2334,Z2334⟩,Z3413⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3696,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u52 Z977 52),(R Z5113 u124 124),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6849,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 Z2622 52),Z7781,(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3955,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z5339,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z7005,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2864⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z4670,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u94 Z1331 94),(R Z5570 u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2221,(R Z7243 u75 75),Z2221,Z2221⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨Z797,(R Z4896 u124 124),Z797,Z797⟩,⟨Z1590,Z6269,Z1590,Z1590⟩,⟨Z2414,Z7474,Z2414,Z2414⟩,Z3452⟩⟩,⟨⟨⟨Z269,Z3741,Z269,Z269⟩,⟨Z1008,Z5173,Z1008,Z1008⟩,⟨Z1903,Z6874,Z1903,Z1903⟩,⟨(R u52 Z2671 52),Z7827,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z453,Z4130,Z453,Z453⟩,⟨(R u71 Z1171 71),Z5386,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u100 100),Z7064,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z644,Z4748,Z644,Z644⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5759 u124 124),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2248,Z7298,Z2248,Z2248⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z845 65),(R Z4950 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z6513,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,Z7538,Z2441,Z2441⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z911 u66 66),Z5068,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R (R Z1760 u66 66) u100 100),Z6742,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7620,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z3824,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1062,(R Z5275 u124 124),Z1062,Z1062⟩,⟨Z1951,(R Z6913 u75 75),Z1951,Z1951⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z499,Z4311,Z499,Z499⟩,⟨Z1224,(R Z5415 u124 124),Z1224,Z1224⟩,⟨Z2131,Z7146,Z2131,Z2131⟩,(R u57 Z2948 57)⟩,⟨⟨Z689,Z4795,Z689,Z689⟩,⟨Z1461,Z5834,Z1461,Z1461⟩,⟨(R Z2291 u124 124),Z7387,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z964,Z5092,Z964,Z964⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6800,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u121 Z2550 121),Z7701,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3875,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5320,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6965,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2851⟩,⟨⟨(R u28 Z558 28),Z4594,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1276 121),Z5502,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z7196 u75 75),Z2189,Z2189⟩,(R u57 Z3030 57)⟩,⟨⟨Z762,Z4867,Z762,Z762⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6041,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7440,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3424⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3712,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z982,Z5148,Z982,Z982⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6857,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2652,Z7787,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z392 1),Z4010,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5371 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2042 36),Z7022,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z2869⟩,⟨⟨Z599,(R Z4702 u124 124),Z599,Z599⟩,⟨(R u28 Z1344 28),(R Z5584 u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2236,(R Z7261 u75 75),Z2236,Z2236⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z806 u79 79),Z4905,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6313,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2423,Z7479,Z2423,Z2423⟩,Z3458⟩⟩,⟨⟨⟨Z293,Z3757,Z293,Z293⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5185 u124 124),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1919 u69 69),Z6885,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z7839,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨Z461,(R Z4183 u124 124),Z461,Z461⟩,⟨Z1177,Z5390,Z1177,Z1177⟩,⟨(R Z2081 u100 100),Z7076,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R Z650 u69 69),Z4753,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5772 u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2252,Z7314,Z2252,Z2252⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z853 65),Z4972,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z6589,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u79 79),Z7553,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,Z5077,Z940,Z940⟩,⟨Z1777,(R Z6758 u75 75),Z1777,Z1777⟩,⟨(R (R Z2506 u110 110) u128 128),Z7637,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z3830,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1072 u69 69),Z5293,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6925,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2825⟩,⟨⟨Z518,(R Z4361 u124 124),Z518,Z518⟩,⟨(R Z1232 u96 96),(R Z5429 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2160,Z7158,Z2160,Z2160⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z700 u110 110),(R Z4811 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1472 u30 30),(R Z5848 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,Z7394,Z2295,Z2295⟩,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5097,Z969,Z969⟩,⟨(R u36 Z1825 36),Z6812,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),Z7719,(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3879,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,(R Z5325 u124 124),Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z6978,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2855⟩,⟨⟨(R u28 Z565 28),Z4619,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1282,(R Z5540 u124 124),Z1282,Z1282⟩,⟨Z2207,(R Z7211 u75 75),Z2207,Z2207⟩,(R u57 Z3034 57)⟩,⟨⟨(R u32 Z772 32),Z4875,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1553,Z6065,Z1553,Z1553⟩,⟨Z2401,Z7457,Z2401,Z2401⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3718,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z986 52),(R Z5155 u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1885,Z6863,Z1885,Z1885⟩,⟨Z2658,Z7795,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z421 65),(R Z4042 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),Z5377,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,(R Z7047 u75 75),Z2054,Z2054⟩,Z2875⟩,⟨⟨Z615,(R Z4721 u124 124),Z615,Z615⟩,⟨(R u28 Z1349 28),(R Z5730 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2240 u75 75),(R Z7275 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R Z3232 u64 64)⟩,⟨⟨Z811,(R Z4919 u124 124),Z811,Z811⟩,⟨(R Z1605 u79 79),Z6425,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2428,Z7495,Z2428,Z2428⟩,Z3472⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3762,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1025,Z5191,Z1025,Z1025⟩,⟨(R Z1923 u69 69),Z6889,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2719⟩,⟨⟨Z470,Z4254,Z470,Z470⟩,⟨Z1194,Z5396,Z1194,Z1194⟩,⟨(R u57 Z2089 57),Z7091,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2935 57)⟩,⟨⟨Z654,Z4765,Z654,Z654⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5786 u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u36 Z2256 36),Z7337,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3321⟩,⟨⟨Z864,Z5016,Z864,Z864⟩,⟨(R u65 Z1701 65),Z6653,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z7581,Z2459,Z2459⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3608,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z5081,Z945,Z945⟩,⟨Z1808,Z6773,Z1808,Z1808⟩,⟨(R u57 Z2522 57),Z7667,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z334,Z3840,Z334,Z334⟩,⟨Z1076,(R Z5308 u124 124),Z1076,Z1076⟩,⟨Z1977,Z6933,Z1977,Z1977⟩,Z2833⟩,⟨⟨Z548,(R Z4414 u124 124),Z548,Z548⟩,⟨(R u57 Z1239 57),(R Z5471 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,Z7167,Z2166,Z2166⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z714 7),(R Z4824 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1479 94),(R Z5866 u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2319 u46 46),Z7417,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3672,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z5101,Z973,Z973⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6832,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2613,Z7729,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z366 71),Z3883,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1116 94),Z5333,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2018 71),Z6987,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2859⟩,⟨⟨Z587,Z4655,Z587,Z587⟩,⟨(R u28 Z1302 28),Z5558,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2214,(R Z7232 u75 75),Z2214,Z2214⟩,(R u121 Z3058 121)⟩,⟨⟨(R u32 Z777 32),Z4882,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1560 32),Z6087,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2405,Z7468,Z2405,Z2405⟩,Z3446⟩⟩,⟨⟨⟨Z261,Z3735,Z261,Z261⟩,⟨(R u52 (R u28 Z990 28) 52),(R Z5163 u124 124),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1898,Z6869,Z1898,Z1898⟩,⟨(R Z2662 u116 116),Z7808,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z436 u75 75),Z4082,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u71 Z1163 71),Z5381,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2070,Z7059,Z2070,Z2070⟩,(R u52 Z2884 52)⟩,⟨⟨Z625,Z4733,Z625,Z625⟩,⟨Z1378,(R Z5750 u124 124),Z1378,Z1378⟩,⟨(R u36 Z2244 36),(R Z7287 u75 75),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3254⟩,⟨⟨(R u1 Z827 1),Z4942,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6471,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2433,Z7515,Z2433,Z2433⟩,Z3498⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3803,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,Z5204,Z1046,Z1046⟩,⟨Z1931,Z6894,Z1931,Z1931⟩,(R Z2741 u54 54)⟩,⟨⟨Z479,Z4286,Z479,Z479⟩,⟨(R u32 Z1200 32),Z5402,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2115 121),Z7112,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4782 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5809 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u36 Z2260 36),Z7364,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3328⟩,⟨⟨(R Z890 u50 50),(R Z5034 u124 124),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1712,Z6677,Z1712,Z1712⟩,⟨(R (R Z2475 u46 46) u64 64),Z7599,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z903 114),(R Z5056 u124 124),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u114 Z1744 114),Z6727,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2487,Z7615,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z314 7),Z3818,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1054,Z5263,Z1054,Z1054⟩,⟨(R (R Z1948 u46 46) u54 54),Z6900,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2761⟩,⟨⟨(R Z490 u66 66),(R Z4306 u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1215,Z5412,Z1215,Z1215⟩,⟨(R u121 Z2125 121),Z7139,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u94 Z681 94),Z4791,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5821 u124 124),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2275,Z7383,Z2275,Z2275⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,Z5087,Z954,Z954⟩,⟨Z1817,Z6789,Z1817,Z1817⟩,⟨(R u121 Z2544 121),Z7677,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5317,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6942,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2848⟩,⟨⟨(R u28 Z554 28),Z4571,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1270 121),Z5499,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2186 u122 122),(R Z7182 u75 75),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z723 7),Z4861,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6005,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2336,Z7437,Z2336,Z2336⟩,Z3415⟩⟩,⟨⟨⟨Z162,Z3707,Z162,Z162⟩,⟨(R u28 Z978 28),Z5114,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6850,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 Z2623 52),Z7782,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z386,Z3974,Z386,Z386⟩,⟨(R u7 Z1135 7),Z5368,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z7008,Z2030,Z2030⟩,Z2865⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4695,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5579 u124 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2223,(R Z7244 u75 75),Z2223,Z2223⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z799,(R Z4899 u124 124),Z799,Z799⟩,⟨Z1592,Z6271,Z1592,Z1592⟩,⟨Z2415,Z7475,Z2415,Z2415⟩,Z3454⟩⟩,⟨⟨⟨Z270,Z3752,Z270,Z270⟩,⟨(R Z1017 u92 92),(R Z5176 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1905,Z6875,Z1905,Z1905⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7829,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨Z456,Z4131,Z456,Z456⟩,⟨(R u71 Z1172 71),Z5387,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u100 100),Z7069,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2914⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4749 u124 124),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1391 u75 75) u92 92),Z5760,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2249,Z7300,Z2249,Z2249⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z847 65),Z4951,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z6515,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2444,Z7548,Z2444,Z2444⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5071 u124 124),Z917,Z917⟩,⟨Z1765,Z6744,Z1765,Z1765⟩,⟨(R (R Z2503 u110 110) u128 128),Z7622,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z3825,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1064,Z5280,Z1064,Z1064⟩,⟨Z1954,Z6919,Z1954,Z1954⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z514,Z4330,Z514,Z514⟩,⟨Z1227,(R Z5417 u124 124),Z1227,Z1227⟩,⟨Z2136,Z7148,Z2136,Z2136⟩,(R u121 Z2955 121)⟩,⟨⟨(R u94 Z690 94),(R Z4797 u124 124),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R Z1469 u30 30),(R Z5835 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7388,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z966,Z5093,Z966,Z966⟩,⟨(R u36 Z1822 36),Z6805,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2551 121),Z7702,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3876,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z5322,Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6967,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2852⟩,⟨⟨(R u28 Z560 28),Z4603,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1277 121),(R Z5504 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2193,(R Z7198 u75 75),Z2193,Z2193⟩,(R u57 Z3031 57)⟩,⟨⟨(R u32 Z768 32),Z4868,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6043,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7441,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3425⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3713,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u52 Z983 52),Z5150,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1871,Z6858,Z1871,Z1871⟩,⟨Z2655,Z7790,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z4014,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),Z5373,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,Z7027,Z2044,Z2044⟩,Z2872⟩,⟨⟨Z602,(R Z4703 u124 124),Z602,Z602⟩,⟨(R u28 Z1346 28),(R Z5586 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2237 u75 75),(R Z7262 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4906,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6329,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2425,Z7483,Z2425,Z2425⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3758,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5186,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1920 u69 69),Z6886,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7843,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨Z462,Z4210,Z462,Z462⟩,⟨Z1182,Z5392,Z1182,Z1182⟩,⟨(R Z2082 u100 100),Z7077,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4759,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u28 Z1396 28),Z5773,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u36 Z2253 36),Z7316,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3317⟩,⟨⟨(R u65 Z854 65),(R Z4977 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z6597,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u79 79),Z7558,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,Z5078,Z941,Z941⟩,⟨Z1782,(R Z6760 u75 75),Z1782,Z1782⟩,⟨Z2507,Z7639,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z329 71),Z3833,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1073 u69 69),(R Z5296 u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6926,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2826⟩,⟨⟨Z519,(R Z4362 u124 124),Z519,Z519⟩,⟨(R Z1233 u96 96),(R Z5462 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2161 u46 46),Z7159,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z707 7),Z4812,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1475 94),(R Z5850 u124 124),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2310,Z7405,Z2310,Z2310⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,Z5098,Z970,Z970⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6814,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),Z7723,(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3880,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1110 94),Z5326,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2012 71),Z6983,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2856⟩,⟨⟨(R u28 Z566 28),Z4631,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1288,(R Z5549 u124 124),Z1288,Z1288⟩,⟨Z2210,(R Z7220 u75 75),Z2210,Z2210⟩,(R u121 Z3055 121)⟩,⟨⟨Z773,Z4876,Z773,Z773⟩,⟨(R u32 Z1554 32),Z6073,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2402,Z7458,Z2402,Z2402⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3719,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z987 28),Z5158,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1894,Z6864,Z1894,Z1894⟩,⟨Z2659,Z7797,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z422 65),Z4046,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),Z5378,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z7049 u75 75),Z2058,Z2058⟩,Z2876⟩,⟨⟨Z620,(R Z4722 u124 124),Z620,Z620⟩,⟨(R u28 Z1350 28),(R Z5736 u124 124),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2241 u75 75),(R Z7278 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z814 1),(R Z4935 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6427,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2429,Z7505,Z2429,Z2429⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3763,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1030,(R Z5192 u124 124),Z1030,Z1030⟩,⟨Z1924,Z6890,Z1924,Z1924⟩,Z2731⟩,⟨⟨Z473,Z4255,Z473,Z473⟩,⟨Z1195,Z5398,Z1195,Z1195⟩,⟨(R u57 Z2095 57),Z7101,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2936 57)⟩,⟨⟨Z657,(R Z4766 u124 124),Z657,Z657⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5788 u124 124),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u36 Z2257 36),Z7339,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3322⟩,⟨⟨Z875,(R Z5019 u124 124),Z875,Z875⟩,⟨(R u65 Z1703 65),Z6669,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z7582,Z2461,Z2461⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3609,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z5083,Z947,Z947⟩,⟨(R Z1813 u100 100),Z6775,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7669,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3841,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,(R Z5310 u124 124),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6937,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2834⟩,⟨⟨(R u28 Z549 28),Z4535,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1242 57),Z5476,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z7169,Z2171,Z2171⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z716 7),Z4825,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1481 94),(R Z5868 u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2320 u46 46),Z7419,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3674,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z974 52),Z5108,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u36 Z1831 36),Z6833,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 Z2617 52),Z7770,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u71 Z367 71),Z3884,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 Z1119 94),Z5335,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2019 71),Z6988,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2860⟩,⟨⟨Z590,(R Z4665 u124 124),Z590,Z590⟩,⟨(R Z1313 u30 30),Z5562,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2216,(R Z7234 u75 75),Z2216,Z2216⟩,(R u121 Z3059 121)⟩,⟨⟨(R u32 Z778 32),(R Z4887 u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1566,Z6089,Z1566,Z1566⟩,⟨Z2407,Z7470,Z2407,Z2407⟩,Z3447⟩⟩,⟨⟨⟨Z262,Z3737,Z262,Z262⟩,⟨Z997,Z5167,Z997,Z997⟩,⟨Z1899,Z6870,Z1899,Z1899⟩,⟨(R Z2663 u116 116),Z7822,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z440,Z4103,Z440,Z440⟩,⟨(R u71 Z1165 71),Z5382,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z7061,Z2071,Z2071⟩,(R u52 Z2885 52)⟩,⟨⟨Z631,Z4735,Z631,Z631⟩,⟨Z1385,(R Z5752 u124 124),Z1385,Z1385⟩,⟨Z2245,Z7293,Z2245,Z2245⟩,Z3255⟩,⟨⟨(R u1 Z830 1),Z4944,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6481,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2435,Z7518,Z2435,Z2435⟩,Z3500⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3805,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1047,(R Z5206 u124 124),Z1047,Z1047⟩,⟨Z1937,Z6895,Z1937,Z1937⟩,(R Z2743 u54 54)⟩,⟨⟨Z482,Z4294,Z482,Z482⟩,⟨Z1201,Z5408,Z1201,Z1201⟩,⟨(R u121 Z2117 121),Z7114,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4784,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u28 Z1409 28),Z5810,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2261,Z7366,Z2261,Z2261⟩,Z3335⟩,⟨⟨Z891,(R Z5040 u124 124),Z891,Z891⟩,⟨(R u36 Z1714 36),Z6685,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7604,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z905 114),Z5058,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u114 Z1746 114),(R Z6731 u75 75),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2489,Z7618,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z315 7),Z3821,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1056,(R Z5266 u124 124),Z1056,Z1056⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6901 u75 75),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2764⟩,⟨⟨(R Z491 u66 66),(R Z4307 u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1220,(R Z5413 u124 124),Z1220,Z1220⟩,⟨(R u121 Z2126 121),Z7141,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u94 Z684 94),Z4792,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u28 Z1418 28),(R Z5830 u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2281,Z7384,Z2281,Z2281⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5088,Z958,Z958⟩,⟨(R u36 Z1819 36),Z6793,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2547 121),Z7682,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3873,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5318,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6953,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2849⟩,⟨⟨Z555,(R Z4582 u124 124),Z555,Z555⟩,⟨(R u121 Z1271 121),Z5500,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7184 u75 75),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z725 7),Z4863,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6007,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2339,Z7438,Z2339,Z2339⟩,Z3418⟩⟩,⟨⟨⟨Z184,Z3708,Z184,Z184⟩,⟨(R u52 (R u28 Z979 28) 52),Z5143,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u36 Z1836 36),Z6855,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2632,Z7783,Z2632,Z2632⟩⟩,⟨⟨Z387,Z3986,Z387,Z387⟩,⟨(R u7 Z1137 7),Z5369,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,Z7018,Z2032,Z2032⟩,Z2866⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z4699,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1341,(R Z5582 u124 124),Z1341,Z1341⟩,⟨Z2226,(R Z7258 u75 75),Z2226,Z2226⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z802,(R Z4901 u124 124),Z802,Z802⟩,⟨Z1594,Z6277,Z1594,Z1594⟩,⟨Z2418,Z7476,Z2418,Z2418⟩,Z3455⟩⟩,⟨⟨⟨Z288,Z3754,Z288,Z288⟩,⟨(R (R Z1018 u92 92) u116 116),Z5183,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1911,Z6878,Z1911,Z1911⟩,⟨(R u52 Z2673 52),Z7833,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z459,Z4171,Z459,Z459⟩,⟨(R u71 Z1174 71),(R Z5388 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u100 100),Z7073,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4750,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5766 u124 124),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u36 Z2250 36),Z7301,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z849 65),(R Z4964 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z6519,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u79 79),Z7551,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z5073,Z926,Z926⟩,⟨(R u36 Z1768 36),(R Z6749 u75 75),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7627,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z3827,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,(R Z5283 u124 124),Z1067,Z1067⟩,⟨Z1957,Z6921,Z1957,Z1957⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z515,Z4342,Z515,Z515⟩,⟨(R Z1229 u96 96),Z5423,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2157 u46 46),Z7154,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u94 Z692 94),Z4798,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1470 u30 30),(R Z5837 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7389,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,Z5094,Z967,Z967⟩,⟨(R u36 Z1823 36),Z6807,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u114 Z2596 114),Z7714,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u7 Z344 7),Z3877,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1104 94),Z5323,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1997 7),Z6975,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2853⟩,⟨⟨(R u28 Z562 28),(R Z4614 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1279 121),(R Z5506 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z7199 u75 75),Z2196,Z2196⟩,(R u57 Z3032 57)⟩,⟨⟨(R u32 Z770 32),Z4869,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6057,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7455,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3427⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3715,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u28 Z984 28),Z5152,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1874,Z6859,Z1874,Z1874⟩,⟨Z2656,Z7791,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z405 1),Z4031,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1145 7),Z5374,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2047 36),Z7031,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2873⟩,⟨⟨Z603,Z4707,Z603,Z603⟩,⟨(R u28 Z1347 28),(R Z5715 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2238 u75 75),(R Z7272 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3211⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4914,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6333,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2426,Z7485,Z2426,Z2426⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3759,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5188 u124 124),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z1921 u69 69),Z6887,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z7845,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨Z467,Z4235,Z467,Z467⟩,⟨Z1186,Z5393,Z1186,Z1186⟩,⟨Z2083,Z7078,Z2083,Z2083⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z652,Z4761,Z652,Z652⟩,⟨(R u28 Z1398 28),(R Z5781 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2254,Z7326,Z2254,Z2254⟩,Z3318⟩,⟨⟨(R u65 Z856 65),(R Z5010 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z6633,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u79 79),Z7561,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,Z5079,Z942,Z942⟩,⟨Z1791,(R Z6761 u75 75),Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z7654,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3835,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1074 u69 69),(R Z5305 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6928,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2827⟩,⟨⟨Z546,(R Z4363 u124 124),Z546,Z546⟩,⟨(R Z1234 u96 96),Z5466,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2162 u46 46),Z7163,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z710 7),Z4816,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1476 94),(R Z5852 u124 124),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2316 u46 46),Z7407,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z5099,Z971,Z971⟩,⟨(R u36 Z1827 36),Z6823,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7726,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z3881,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1113 94),Z5330,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2013 71),Z6985,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2857⟩,⟨⟨Z583,(R Z4642 u124 124),Z583,Z583⟩,⟨(R u28 Z1290 28),Z5550,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2212,(R Z7221 u75 75),Z2212,Z2212⟩,(R u121 Z3056 121)⟩,⟨⟨(R u32 Z774 32),Z4879,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1556 32),Z6075,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2403,Z7460,Z2403,Z2403⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5160,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1895,Z6865,Z1895,Z1895⟩,⟨(R Z2660 u116 116),Z7798,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4058,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z5379,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,(R Z7050 u75 75),Z2059,Z2059⟩,Z2877⟩,⟨⟨Z621,(R Z4723 u124 124),Z621,Z621⟩,⟨(R u28 Z1351 28),(R Z5745 u124 124),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2242,(R Z7279 u75 75),Z2242,Z2242⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z817 1),Z4937,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6457,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2430,Z7506,Z2430,Z2430⟩,Z3491⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3764,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1032,Z5193,Z1032,Z1032⟩,⟨Z1925,Z6892,Z1925,Z1925⟩,Z2735⟩,⟨⟨Z476,Z4274,Z476,Z476⟩,⟨(R u32 Z1197 32),Z5399,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2100 57),Z7103,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2937 57)⟩,⟨⟨Z663,Z4773,Z663,Z663⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5794 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2258,Z7347,Z2258,Z2258⟩,Z3325⟩,⟨⟨Z885,Z5021,Z885,Z885⟩,⟨(R u65 Z1704 65),Z6673,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z7584,Z2463,Z2463⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3610,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z948,Z5084,Z948,Z948⟩,⟨(R Z1814 u100 100),Z6780,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7672,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3854,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,(R Z5312 u124 124),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z6939,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2836⟩,⟨⟨Z551,(R Z4546 u124 124),Z551,Z551⟩,⟨(R u57 Z1248 57),(R Z5479 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,(R Z7173 u75 75),Z2177,Z2177⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z719 7),(R Z4857 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R Z5869 u124 124),Z1485,Z1485⟩,⟨Z2321,Z7425,Z2321,Z2321⟩,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3675,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z975 28),Z5111,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6835,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 Z2619 52),Z7775,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z368 71),Z3885,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1125 u118 118),Z5336,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),Z7002,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2862⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R Z4666 u124 124),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u94 Z1319 94),(R Z5564 u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2217,(R Z7241 u75 75),Z2217,Z2217⟩,(R u121 Z3060 121)⟩,⟨⟨Z780,Z4888,Z780,Z780⟩,⟨Z1569,(R Z6213 u75 75),Z1569,Z1569⟩,⟨Z2412,Z7471,Z2412,Z2412⟩,Z3449⟩⟩,⟨⟨⟨Z267,Z3738,Z267,Z267⟩,⟨Z999,Z5169,Z999,Z999⟩,⟨Z1900,Z6871,Z1900,Z1900⟩,⟨(R Z2664 u116 116),Z7823,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z450,(R Z4113 u124 124),Z450,Z450⟩,⟨(R u71 Z1167 71),Z5383,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,Z7062,Z2072,Z2072⟩,Z2888⟩,⟨⟨Z632,Z4737,Z632,Z632⟩,⟨(R (R Z1388 u75 75) u92 92),Z5754,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2246,Z7294,Z2246,Z2246⟩,Z3256⟩,⟨⟨(R u65 Z840 65),Z4947,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z6497,Z1659,Z1659⟩,⟨Z2438,Z7521,Z2438,Z2438⟩,Z3501⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3806,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1048,Z5211,Z1048,Z1048⟩,⟨(R (R Z1945 u46 46) u54 54),Z6896,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2744 u54 54)⟩,⟨⟨Z485,Z4295,Z485,Z485⟩,⟨Z1205,Z5409,Z1205,Z1205⟩,⟨(R u121 Z2119 121),Z7121,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2942 57)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4785,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u28 Z1410 28),(R Z5812 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u36 Z2262 36),Z7367,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3341⟩,⟨⟨(R u114 Z894 114),(R Z5049 u124 124),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u36 Z1723 36),Z6705,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7606,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40506 ok40506)
