import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32762 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100066028249116) (lf 90117) (lf 90117)) (node (lf 1302685) (lf 7822338305145354944536) (lf 1302685) (lf 1302685)) (node (lf 1712265) (lf 112162400829516) (lf 1712265) (lf 1712265)) (node (lf 2007157) (lf 134706147672102) (lf 2007157) (lf 2007157))) (node (node (lf 221195) (lf 98965107015732) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 810733702887145500) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027432081) (lf 8265105227498765598796) (lf 14027432081) (lf 14027432081)) (node (lf 3260687) (lf 7969660047360073564168) (lf 3260687) (lf 3260687))) (node (node (lf 14027202705) (lf 1008922871206674443) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 1008906383632629804) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509781) (lf 6845923418) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293511) (lf 1071975468502810644) (lf 3293511) (lf 3293511))) (node (node (lf 7896026205551422750854) (lf 9329115238) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228341807) (lf 7822257255745224917044) (lf 4228341807) (lf 4228341807)) (node (lf 1603345245797105700) (lf 1130507969470382092) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3252619))) (node (node (node (lf 1204359) (lf 85770967646236) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 963853889986805784) (lf 2886000675) (lf 2886000675)) (node (lf 1053955576194228362) (lf 123157516910682) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8121147481) (lf 1130514568956166192) (lf 8121147481) (lf 8121147481))) (node (node (lf 95118293049477) (lf 102266796302394) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 837755300114546716) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 963886874530332756) (lf 46734814781461) (lf 46734814781461)) (node (lf 3473693) (lf 7674755336560062316552) (lf 3473693) (lf 3473693))) (node (node (lf 1220629) (lf 1008923973335646294) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 7896125292435443646508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101305045) (lf 1053965465624068192) (lf 15101305045) (lf 15101305045)) (node (lf 3342673) (lf 1071978767440396314) (lf 3342673) (lf 3342673))) (node (node (lf 1269787) (lf 702645111598841880) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 7896161325630509187124) (lf 5033730115) (lf 5033730115)) (node (lf 130307900334283) (lf 138004682407956) (lf 130307900334283) (lf 130307900334283)) (lf 3539325))) (node (node (node (lf 2483200005) (lf 94567328858156) (lf 2483200005) (lf 2483200005)) (node (lf 12148056227) (lf 83570400722968) (lf 12148056227) (lf 12148056227)) (node (lf 8707854109071898132676) (lf 128655075246186) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 25636552798) (lf 1130517868833275972) (lf 25636552798) (lf 25636552798))) (node (node (lf 647215) (lf 128655075401834) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 963856088875843612) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 116555749556308) (lf 48934106587207) (lf 48934106587207)) (node (lf 3375405) (lf 7969660049559096819724) (lf 3375405) (lf 3375405))) (node (node (lf 117108525703317) (lf 128652189450330) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220062870) (lf 963864885774172204) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123160269340878) (lf 1103464381204840456) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375457) (lf 1071978768916791344) (lf 3375457) (lf 3375457))) (node (node (lf 837755303000948874) (lf 774702706844860440) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55531042021381) (lf 98962758123572) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040935598) (lf 1130496975293464602) (lf 16040935598) (lf 16040935598)) (lf 810731505138958360))) (node (node (node (lf 1122439) (lf 837768495797583924) (lf 1122439) (lf 1122439)) (node (lf 1450151) (lf 774704904525938716) (lf 1450151) (lf 1450151)) (node (lf 16040730831) (lf 1053944574500356154) (lf 16040730831) (lf 16040730831)) (node (lf 3383707) (lf 138004682899536) (lf 3383707) (lf 3383707))) (node (node (lf 7600842271574581133446) (lf 102263642062906) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 1053928082228723740) (lf 16040583343) (lf 16040583343)) (node (lf 8191327264458147414166) (lf 1008923971792142422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309881) (lf 1071975467965939724) (lf 3309881) (lf 3309881))) (node (node (lf 84023517438318590189256710) (lf 9060532324) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584825526706189451290) (lf 94566053888044) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305049) (lf 1103500665089097736) (lf 15101305049) (lf 15101305049)) (lf 3391851)) (node (node (lf 2080595991) (lf 963870386016665624) (lf 2080595991) (lf 2080595991)) (node (lf 963883583311200390) (lf 98964100399156) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13651122103079349665842) (lf 1130514568150859812) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 83571944226840)))) (node (node (node (node (lf 548871) (lf 954848888546885643) (lf 548871) (lf 548871)) (node (lf 1286297) (lf 918817894384107544) (lf 1286297) (lf 1286297)) (node (lf 58829979623499) (lf 116560447176788) (lf 58829979623499) (lf 58829979623499)) (node (lf 958517) (lf 1130507971483648042) (lf 958517) (lf 958517))) (node (node (lf 1269899) (lf 98965107032116) (lf 1269899) (lf 1269899)) (node (lf 129205167022243) (lf 963870386285101084) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839167571) (lf 112156897656908) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 6272568599774962565128) (lf 3162391) (lf 3162391))) (node (node (lf 3422773267) (lf 116557561495636) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 100067101769772) (lf 12282388627) (lf 12282388627)) (node (lf 14564384921) (lf 128649974825050) (lf 14564384921) (lf 14564384921)) (node (lf 3244363) (lf 8191120063133374562326) (lf 3244363) (lf 3244363))) (node (node (lf 1677910025) (lf 128652189565034) (lf 1677910025) (lf 1677910025)) (node (lf 12819325103) (lf 837768493448773684) (lf 12819325103) (lf 12819325103)) (node (lf 65427854647335) (lf 1130517865075179532) (lf 65427854647335) (lf 65427854647335)) (lf 3449251))) (node (node (node (lf 1335435) (lf 810742500255236140) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 83569595334680) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 123157516943456) (lf 44535388921925) (lf 44535388921925)) (node (lf 25502318652) (lf 1130522265537675312) (lf 25502318652) (lf 25502318652))) (node (node (lf 6346382602072256233604) (lf 116560447496276) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068316684945203691532) (lf 918820092736274460) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544308434414017740820) (lf 8634040113371674230868) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195173) (lf 1071978766232436744) (lf 3195173) (lf 3195173))) (node (node (lf 29139004497941) (lf 117654455762955) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 7896161321232462676012) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832803997) (lf 128650914381924) (lf 14832803997) (lf 14832803997)) (node (lf 3473749) (lf 1071975469576552484) (lf 3473749) (lf 3473749))) (node (node (lf 50031738740763) (lf 6641602569237720039448) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 954862083894837300) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962027) (lf 1130494776001740822) (lf 131407411962027) (lf 131407411962027)) (lf 3441023))) (node (node (node (lf 10000343173) (lf 94567328940076) (lf 10000343173) (lf 10000343173)) (node (lf 810742502000967812) (lf 83570937610264) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854107422429315212) (lf 918836586618650682) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105569) (lf 1130517868967493702) (lf 2105569) (lf 2105569))) (node (node (lf 1302673) (lf 12214952056) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 85769423896604) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 116556286443604) (lf 52232641470535) (lf 52232641470535)) (node (lf 3522861) (lf 7453160222693544607756) (lf 3522861) (lf 3522861))) (node (node (lf 99516339626117) (lf 9329115226) (lf 99516339626117) (lf 99516339626117)) (node (lf 20938948660) (lf 1053936877918961708) (lf 20938948660) (lf 20938948660)) (node (lf 1008928926440472734) (lf 1103472077786349576) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3514795) (lf 1071978770393186374) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 7822230218754297856024) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295802051) (lf 98964100300852) (lf 14295802051) (lf 14295802051)) (node (lf 131407344681134) (lf 1130512368456482842) (lf 131407344681134) (lf 131407344681134)) (lf 837753102903230488))) (node (node (node (lf 1122313) (lf 954862086109429812) (lf 1122313) (lf 1122313)) (node (lf 1351817) (lf 774704905868115996) (lf 1351817) (lf 1351817)) (node (lf 14966972615) (lf 1008908579166224442) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 138004682965080) (lf 3260681) (lf 3260681))) (node (node (lf 5435957261) (lf 112159246549068) (lf 5435957261) (lf 5435957261)) (node (lf 1369121227842879504) (lf 7527082324569524437036) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9076798001593970114710) (lf 117655261184086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522875) (lf 7969687075554907602964) (lf 3522875) (lf 3522875))) (node (node (lf 100615582834835) (lf 9060614244) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816351084699) (lf 837769598329110580) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005191888) (lf 134706147426312) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3539307)) (node (node (lf 6375596055) (lf 100065759510552) (lf 6375596055) (lf 6375596055)) (node (lf 13356277897) (lf 918836590779400250) (lf 13356277897) (lf 13356277897)) (node (lf 2007251) (lf 134706147655716) (lf 2007251) (lf 2007251)) (lf 83569729011723)))) (node (node (node (node (lf 548883) (lf 1008892087498440732) (lf 548883) (lf 548883)) (node (lf 1253521) (lf 954846690597830680) (lf 1253521) (lf 1253521)) (node (lf 99740291179273090748661770) (lf 116560447340628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991351) (lf 1130522265135022122) (lf 991351) (lf 991351))) (node (node (lf 24740152582149) (lf 1053941275965161483) (lf 24740152582149) (lf 24740152582149)) (node (lf 8633913991695816810634) (lf 1053942378832674844) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14430150867) (lf 1008918474234003532) (lf 14430150867) (lf 14430150867)) (node (lf 3293463) (lf 7969669054559328321544) (lf 3293463) (lf 3293463))) (node (node (lf 12013707411) (lf 1053958868151468043) (lf 12013707411) (lf 12013707411)) (node (lf 4094074931) (lf 837764094731173932) (lf 4094074931) (lf 4094074931)) (node (lf 1008925627905638552) (lf 8053981274) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3391821) (lf 8191246163922941165590) (lf 3391821) (lf 3391821))) (node (node (lf 5972893717) (lf 6641530511643681980440) (lf 5972893717) (lf 5972893717)) (node (lf 860289795624386718) (lf 7822338320538517733428) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1612353544697462822) (lf 1130488178797658132) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3187075))) (node (node (node (lf 1597603) (lf 918828887084204043) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 83570937511960) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104516) (lf 123157517107296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2105589) (lf 138004682637360) (lf 2105589) (lf 2105589))) (node (node (lf 7527046286980775231620) (lf 12214952026) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 7896161312436369653788) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 116556286345300) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711))) (node (node (lf 46732801187861) (lf 117656804851798) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 8634031084182186917932) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338139) (lf 137997837049864) (lf 6510338139) (lf 6510338139)) (node (lf 3391835) (lf 1071978768245702694) (lf 3391835) (lf 3391835))) (node (node (lf 85232590957988797898440714) (lf 7822194189957278826520) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14161600707) (lf 963869282344288308) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023324234301610) (lf 1130507970141470742) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 702645113813434392))) (node (node (node (lf 11074183301) (lf 1053936877918584843) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 6641602571436743295004) (lf 11745419427) (lf 11745419427)) (node (lf 5436465223) (lf 954865383637680186) (lf 5436465223) (lf 5436465223)) (node (lf 3219847) (lf 1130517869235929162) (lf 3219847) (lf 3219847))) (node (node (lf 1433739) (lf 102263910252602) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 8634085118581622439964) (lf 11879702695) (lf 11879702695)) (node (lf 122610110881991) (lf 117654455795798) (lf 122610110881991) (lf 122610110881991)) (node (lf 3375413) (lf 7453178237092054122508) (lf 3375413) (lf 3375413))) (node (node (lf 6641530511650192507012) (lf 123154631278688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638710399019) (lf 1008900881376870444) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401457315920) (lf 1103478674856214536) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457381)) (node (node (lf 1279055281468375052) (lf 810731502521712664) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 14295801989) (lf 1008905280094470196) (lf 14295801989) (lf 14295801989)) (node (lf 974965) (lf 138004682457114) (lf 974965) (lf 974965)) (lf 954846693215076376))) (node (node (node (lf 1188963496369373188) (lf 963869285632622644) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 58827831877675) (lf 7822230220953321111580) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 102262635364410) (lf 1712209) (lf 1712209)) (node (lf 3195149) (lf 5460866824533992112136) (lf 3195149) (lf 3195149))) (node (node (lf 9731940489) (lf 112159515000908) (lf 9731940489) (lf 9731940489)) (node (lf 1450157) (lf 8264952087519248678956) (lf 1450157) (lf 1450157)) (node (lf 48934106603545) (lf 117655798071382) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309887) (lf 1071946881200062484) (lf 3309887) (lf 3309887))) (node (node (lf 118209782161559) (lf 8053882891) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126002723126591642) (lf 100067638460468) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778806339) (lf 1130484879725854732) (lf 6778806339) (lf 6778806339)) (lf 3441009)) (node (node (lf 1564831) (lf 7527109335172172431384) (lf 1564831) (lf 1564831)) (node (lf 1777863) (lf 1008908583326974010) (lf 1777863) (lf 1777863)) (node (lf 2023635) (lf 1130500274633703462) (lf 2023635) (lf 2023635)) (lf 83571944325144)))) (node (node (node (node (lf 1138821) (lf 85768618082315) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 954846691940007960) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 117659958820950) (lf 129206509478091) (lf 129206509478091)) (node (lf 974935) (lf 1130507971886301232) (lf 974935) (lf 974935))) (node (node (lf 81000834017446539126980612) (lf 98965107179572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 8264979100320919928860) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 112158239932492) (lf 14430134419) (lf 14430134419)) (node (lf 3293467) (lf 7969741112153366380552) (lf 3293467) (lf 3293467))) (node (node (lf 14161207443) (lf 116557293224020) (lf 14161207443) (lf 14161207443)) (node (lf 4094074917) (lf 8633913990591875072044) (lf 4094074917) (lf 4094074917)) (node (lf 1558297154224275482) (lf 123153356193888) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3539277) (lf 1071975468637028374) (lf 3539277) (lf 3539277))) (node (node (lf 14563877015) (lf 7822122132363240767512) (lf 14563877015) (lf 14563877015)) (node (lf 2105521) (lf 918833286875807796) (lf 2105521) (lf 2105521)) (node (lf 199018786078762) (lf 1130507970007253012) (lf 199018786078762) (lf 199018786078762)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 963864887586111532) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 1008889886931681304) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 12214796388) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007261) (lf 1103500668712976446) (lf 2007261) (lf 2007261))) (node (node (lf 253963) (lf 12214632459) (lf 253963) (lf 253963)) (node (lf 1062946280693907620) (lf 8634031075386093895708) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 1008922872280514644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195179) (lf 7231790286609372577804) (lf 3195179) (lf 3195179))) (node (node (lf 99516339626131) (lf 123154631229530) (lf 99516339626131) (lf 99516339626131)) (node (lf 855784546461073558) (lf 8265105209906579554348) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376087639) (lf 16846274677) (lf 6376087639) (lf 6376087639)) (node (lf 3539291) (lf 1071975469979205674) (lf 3539291) (lf 3539291))) (node (node (lf 102815008776339) (lf 774702705502683160) (lf 102815008776339) (lf 102815008776339)) (node (lf 8338874188302428700867) (lf 8634040095779488186420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906726061) (lf 1130525562327777302) (lf 15906726061) (lf 15906726061)) (lf 774702708119928856))) (node (node (node (lf 73735) (lf 94566053412875) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 7822194192156302082076) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 963872581684478010) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 138004682850378) (lf 3318163) (lf 3318163))) (node (node (lf 1695879) (lf 102263910334522) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 85769960849436) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068487) (lf 117655797973078) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522869) (lf 7969759128750899150860) (lf 3522869) (lf 3522869))) (node (node (lf 7822230220957683957892) (lf 123154631360608) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 32439015923739) (lf 94564845912108) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321437) (lf 1130512367248523272) (lf 15101321437) (lf 15101321437)) (lf 3408231)) (node (node (lf 10537312397) (lf 810731503863889944) (lf 10537312397) (lf 10537312397)) (node (lf 12027664488512300269574) (lf 98963563511860) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974899) (lf 1103478676735262756) (lf 974899) (lf 974899)) (lf 1008889885857349639))) (node (node (node (lf 1187977) (lf 1008905279020367879) (lf 1187977) (lf 1187977)) (node (lf 90068884532267570048622602) (lf 810733701544968220) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448525) (lf 954875278034370636) (lf 14027448525) (lf 14027448525)) (node (lf 3326221) (lf 7674476113383164837896) (lf 3326221) (lf 3326221))) (node (node (lf 1187977) (lf 112159515148364) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 810742498980167724) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 123152148201562) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195205) (lf 1071961174851436564) (lf 3195205) (lf 3195205))) (node (node (lf 6715326495144419672198) (lf 7517028363) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074925) (lf 1053942380443287604) (lf 4094074925) (lf 4094074925)) (node (lf 15772442787) (lf 1103475376589717516) (lf 15772442787) (lf 15772442787)) (lf 3359091)) (node (node (lf 14966579355) (lf 837753100285984792) (lf 14966579355) (lf 14966579355)) (node (lf 14564237449) (lf 1008918478931624012) (lf 14564237449) (lf 14564237449)) (node (lf 1859795) (lf 1130517866820010022) (lf 1859795) (lf 1859795)) (lf 810733703893778460))))) (node (node (node (node (node (lf 155653) (lf 918820090991050759) (lf 155653) (lf 155653)) (node (lf 1302681) (lf 8265060162915189489688) (lf 1302681) (lf 1302681)) (node (lf 1777801) (lf 963886880704348244) (lf 1777801) (lf 1777801)) (node (lf 991349) (lf 138004682555430) (lf 991349) (lf 991349))) (node (node (lf 352267) (lf 98962757812235) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 837769596718497820) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206673) (lf 963882477154910284) (lf 15101206673) (lf 15101206673)) (node (lf 3293455) (lf 1071938084301602824) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 1008922874092453972) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 100067101671468) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 128649974808666) (lf 14564384981) (lf 14564384981)) (node (lf 3342663) (lf 1071978767037743124) (lf 3342663) (lf 3342663))) (node (node (lf 1253401) (lf 128650377510923) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 7896044232040197341236) (lf 4228341791) (lf 4228341791)) (node (lf 13134604253569890156580) (lf 1130511268005314572) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375481))) (node (node (node (lf 1335431) (lf 85769960259595) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 963853890657894424) (lf 11208532131) (lf 11208532131)) (node (lf 1053954476615417994) (lf 12214632538) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1693419988264583256) (lf 1103496269726875696) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112710479093893) (lf 102266796335162) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350181) (lf 837755300651417628) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933972254741) (lf 8265105231896812109908) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490077) (lf 8191264170624869285896) (lf 3490077) (lf 3490077))) (node (node (lf 29138736029715) (lf 1008923973604081750) (lf 29138736029715) (lf 29138736029715)) (node (lf 99517816152213) (lf 8265060173910305767468) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 1053965466160939104) (lf 15101305037) (lf 15101305037)) (node (lf 3375445) (lf 7969759141945038684196) (lf 3375445) (lf 3375445))) (node (node (lf 32437673631771) (lf 8633778871607937433624) (lf 32437673631771) (lf 32437673631771)) (node (lf 5570601027) (lf 954862083089530932) (lf 5570601027) (lf 5570601027)) (node (lf 130307900334251) (lf 1130488178931875862) (lf 130307900334251) (lf 130307900334251)) (lf 3359103))) (node (node (node (lf 4630683653) (lf 1008900880973791243) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 83570937593880) (lf 12148121765) (lf 12148121765)) (node (lf 8117504253868195217548) (lf 12214796400) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 25636552766) (lf 134706147917892) (lf 25636552766) (lf 25636552766))) (node (node (lf 81605370723245044590002182) (lf 12214919280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 963856089010061340) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 116556286427220) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440941) (lf 8191020978444014092300) (lf 3440941) (lf 3440941))) (node (node (lf 99516071190661) (lf 7516930059) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 963864886311043116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926440472734) (lf 1130485978969063432) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3408225) (lf 1071975471321382974) (lf 3408225) (lf 3408225))) (node (node (lf 837756402512576650) (lf 819754098428903448) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11953868503918561476612) (lf 98962892341300) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407344681134) (lf 1103478676064174106) (lf 131407344681134) (lf 131407344681134)) (lf 100065759780888))) (node (node (node (lf 1237127) (lf 837768496066019380) (lf 1237127) (lf 1237127)) (node (lf 1368201) (lf 774704904660156444) (lf 1368201) (lf 1368201)) (node (lf 13893198023) (lf 102262098313274) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 1103503968992739416) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 102262634921995) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 1053928082765594652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061571222) (lf 1008923972329013334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3359035) (lf 1071978766500872204) (lf 3359035) (lf 3359035))) (node (node (lf 10256777027746147745798) (lf 6845923339) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911276715) (lf 1053936878321745964) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305041) (lf 1130522262853320712) (lf 15101305041) (lf 15101305041)) (lf 3441003)) (node (node (lf 4228112411) (lf 100065759412248) (lf 4228112411) (lf 4228112411)) (node (lf 14027382981) (lf 1053941276368257076) (lf 14027382981) (lf 14027382981)) (node (lf 2023669) (lf 1103496268921569316) (lf 2023669) (lf 2023669)) (lf 83569594793995)))) (node (node (node (node (lf 155659) (lf 954848892238331932) (lf 155659) (lf 155659)) (node (lf 15100780697) (lf 918817894920978456) (lf 15100780697) (lf 15100780697)) (node (lf 58829979639883) (lf 116560447193172) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007253) (lf 1130512369530224682) (lf 2007253) (lf 2007253))) (node (node (lf 1400971) (lf 98962892029963) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 1008906382558887964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107603027) (lf 112158239834188) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 6493929528659879837704) (lf 3211543) (lf 3211543))) (node (node (lf 5570256915) (lf 116555078336519) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 100067101835308) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 7517028442) (lf 15101272277) (lf 15101272277)) (node (lf 3260747) (lf 7969786155846221561878) (lf 3260747) (lf 3260747))) (node (node (lf 48929945346057) (lf 9060679792) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325087) (lf 837768493582991412) (lf 12819325087) (lf 12819325087)) (node (lf 1612353544697692230) (lf 1130525561656688652) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3473785))) (node (node (node (lf 1597579) (lf 100067101958188) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 83569729552408) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 123157516959840) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105595) (lf 1103503966308384816) (lf 2105595) (lf 2105595))) (node (node (lf 7526974222789667537028) (lf 117659959091286) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068316686594672459788) (lf 8633995046589074866204) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12544308436063486509076) (lf 963886876006727764) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162407) (lf 5534689831825006821388) (lf 3162407) (lf 3162407))) (node (node (lf 46731190542357) (lf 117657073123414) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152566636692) (lf 8265096202707324796972) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832738461) (lf 8053981284) (lf 14832738461) (lf 14832738461)) (node (lf 3490133) (lf 1071978768111484964) (lf 3490133) (lf 3490133))) (node (node (lf 85231410240267290920763402) (lf 819749700382326808) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 8634031088580233429044) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 1130496975025029142) (lf 131407411765419) (lf 131407411765419)) (lf 3473791))) (node (node (node (lf 10000375941) (lf 94567060521004) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1053925883205468184) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 7896161328929044070458) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3162371) (lf 1130525565549002822) (lf 3162371) (lf 3162371))) (node (node (lf 1433745) (lf 954865384644313146) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 85769960767516) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 1053958868554301524) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178801) (lf 7674521151578461880332) (lf 3178801) (lf 3178801))) (node (node (lf 117108525670533) (lf 123152013983755) (lf 117108525670533) (lf 117108525670533)) (node (lf 20938948632) (lf 94565516918828) (lf 20938948632) (lf 20938948632)) (node (lf 122609909481630) (lf 1130494775062216712) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375461) (lf 1071978771601145944) (lf 3375461) (lf 3375461))) (node (node (lf 1279055281468424212) (lf 7896017195049270280216) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 117111747289283) (lf 1008905279289163828) (lf 117111747289283) (lf 117111747289283)) (node (lf 24696987728) (lf 1130514567479771162) (lf 24696987728) (lf 24696987728)) (lf 918817895927611416))) (node (node (node (lf 9739988966106397196292) (lf 954862082686615563) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450121) (lf 819754098697338908) (lf 1450121) (lf 1450121)) (node (lf 16040714439) (lf 102262635266106) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 130856782831710) (lf 3293449) (lf 3293449))) (node (node (lf 3288473609) (lf 112156897542155) (lf 3288473609) (lf 3288473609)) (node (lf 1369155862660497424) (lf 7822230229749414133804) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1777753) (lf 117655798054998) (lf 1777753) (lf 1777753)) (node (lf 3162431) (lf 6272631656766815633428) (lf 3162431) (lf 3162431))) (node (node (lf 118207768879251) (lf 7517011979) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004372998078634) (lf 918834391621926964) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1859683) (lf 138004682309640) (lf 1859683) (lf 1859683)) (lf 3285391)) (node (node (lf 6375858207) (lf 1053942378564239384) (lf 6375858207) (lf 6375858207)) (node (lf 14564335815) (lf 954865387798429754) (lf 14564335815) (lf 14564335815)) (node (lf 2007219) (lf 138004682539044) (lf 2007219) (lf 2007219)) (lf 83572212678680)))) (node (node (node (node (lf 548899) (lf 1008892084880637963) (lf 548899) (lf 548899)) (node (lf 1843353) (lf 954846690732048408) (lf 1843353) (lf 1843353)) (node (lf 99740291233317385855918090) (lf 117659958722646) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147495) (lf 1130525563669954602) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217805837) (lf 1053941278180196404) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913990596238000266) (lf 100066028027932) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916739) (lf 1008918474770874444) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 8191029983444245594120) (lf 3195163) (lf 3195163))) (node (node (lf 14161191059) (lf 1053958870366240852) (lf 14161191059) (lf 14161191059)) (node (lf 3557187621) (lf 8264979109117012951084) (lf 3557187621) (lf 3557187621)) (node (lf 52232909905995) (lf 123152148234336) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440973) (lf 1071965573032230934) (lf 3440973) (lf 3440973))) (node (node (lf 5972893705) (lf 819740904289173528) (lf 5972893705) (lf 5972893705)) (node (lf 1564849) (lf 7896125296833490157620) (lf 1564849) (lf 1564849)) (node (lf 1925227) (lf 1130496974890811412) (lf 1925227) (lf 1925227)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 954857688062918700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1008889886126374936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104460) (lf 12214648932) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2105581) (lf 1130512370872401982) (lf 2105581) (lf 2105581))) (node (node (lf 253969) (lf 123157517230176) (lf 253969) (lf 253969)) (node (lf 130303739125925) (lf 8265096193911231774748) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510330671253) (lf 1008922871475208276) (lf 121510330671253) (lf 121510330671253)) (node (lf 3309863) (lf 6272559594774731063308) (lf 3309863) (lf 3309863))) (node (node (lf 83417800140907063963435012) (lf 117657073287254) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505322663) (lf 954857686519414828) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338135) (lf 137999045009434) (lf 6510338135) (lf 6510338135)) (node (lf 3440987) (lf 7969786166841337839658) (lf 3440987) (lf 3440987))) (node (node (lf 85232590957989897410068490) (lf 7895981166252251250712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 8265105214304626065460) (lf 15235342531) (lf 15235342531)) (node (lf 9224435015574619766954) (lf 1130514567211335702) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 702645106632753163))) (node (node (node (lf 13221666949) (lf 1053936880133685292) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 819749700650762268) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 963872580879171642) (lf 6376005711) (lf 6376005711)) (node (lf 3252619) (lf 1130522267282505802) (lf 3252619) (lf 3252619))) (node (node (lf 1695883) (lf 1008908580172857402) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 1008892085954936860) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881943) (lf 117654590013526) (lf 122610110881943) (lf 122610110881943)) (node (lf 3391797) (lf 7969687071156861091852) (lf 3391797) (lf 3391797))) (node (node (lf 7822122132367603810436) (lf 1053965465221333003) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064422427) (lf 8634085127377715462188) (lf 33539064422427) (lf 33539064422427)) (node (lf 193520556818520) (lf 1130507969201946632) (lf 193520556818520) (lf 193520556818520)) (lf 3506533)) (node (node (lf 10537361557) (lf 810731502655930392) (lf 10537361557) (lf 10537361557)) (node (lf 117111747289221) (lf 1008905280631341108) (lf 117111747289221) (lf 117111747289221)) (node (lf 958563) (lf 1103473179177041956) (lf 958563) (lf 958563)) (lf 963853892201398296))) (node (node (node (lf 1188963496839159814) (lf 98965106933812) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 58827831894059) (lf 7896017197248293535772) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 7896161338824648720460) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244301) (lf 5534653800828964536328) (lf 3244301) (lf 3244301))) (node (node (lf 1187981) (lf 1053954470104891403) (lf 1187981) (lf 1187981)) (node (lf 11879686289) (lf 810742497637990444) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 1053959968602800214) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 7969759133148945661972) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532435) (lf 9329115236) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124085) (lf 1008906384169500724) (lf 4094124085) (lf 4094124085)) (node (lf 6778806307) (lf 1130485979237498892) (lf 6778806307) (lf 6778806307)) (lf 3457393)) (node (node (lf 1826975) (lf 7896044216647034552344) (lf 1826975) (lf 1826975)) (node (lf 1630345) (lf 1053944579600760890) (lf 1630345) (lf 1630345)) (node (lf 2023603) (lf 1130507971215212582) (lf 2023603) (lf 2023603)) (lf 83571944390680)))) (node (node (node (node (lf 1204357) (lf 85770967498780) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 963853889181499416) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 1053959972763549782) (lf 129206375243971) (lf 129206375243971)) (node (lf 7986798679) (lf 1103489672657010736) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293082253) (lf 98964099989515) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350187) (lf 837755299309240348) (lf 33538393350187) (lf 33538393350187)) (node (lf 1744981) (lf 1053954470507790412) (lf 1744981) (lf 1744981)) (node (lf 3375389) (lf 7453367386077380771848) (lf 3375389) (lf 3375389))) (node (node (lf 12013756563) (lf 116556286296075) (lf 12013756563) (lf 12013756563)) (node (lf 4094074901) (lf 837764096207568940) (lf 4094074901) (lf 4094074901)) (node (lf 1558297154224209946) (lf 1053965465221382240) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178833) (lf 8191102050933888303130) (lf 3178833) (lf 3178833))) (node (node (lf 10268876937) (lf 7895909108658213191704) (lf 10268876937) (lf 10268876937)) (node (lf 17181425840) (lf 8633995059783214399540) (lf 17181425840) (lf 17181425840)) (node (lf 199018785882154) (lf 1130514567077117972) (lf 199018785882154) (lf 199018785882154)) (lf 3441021))) (node (node (node (lf 2483101701) (lf 94564040146951) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 1008889887468552216) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724082829) (lf 128655075131494) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941725) (lf 1130525565012131902) (lf 1941725) (lf 1941725))) (node (node (lf 253959) (lf 12214952036) (lf 253959) (lf 253959)) (node (lf 1062946280693907596) (lf 954848890426392604) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 1008922872817385556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244331) (lf 7305577262904345001996) (lf 3244331) (lf 3244331))) (node (node (lf 117108525670547) (lf 6845841419) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161190) (lf 963864884968865836) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 105784551419033653416149022) (lf 1103458883646619656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162463) (lf 1071978768514138154) (lf 3162463) (lf 3162463))) (node (node (lf 6862900449933387776138) (lf 774702705636900888) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 963869283820683316) (lf 1613893) (lf 1613893)) (node (lf 15906480301) (lf 138004682424342) (lf 15906480301) (lf 15906480301)) (lf 810731499300257799))) (node (node (node (lf 188423) (lf 94567329103916) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 7895981168451274506268) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 963872582892437562) (lf 14027448523) (lf 14027448523)) (node (lf 3350935) (lf 1103500669920936016) (lf 3350935) (lf 3350935))) (node (node (lf 1433759) (lf 102263641915450) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1053928081826037788) (lf 16040452267) (lf 16040452267)) (node (lf 122609976533143) (lf 1008923970986836054) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178809) (lf 7674638245168773726220) (lf 3178809) (lf 3178809))) (node (node (lf 7822230220957885309060) (lf 123154362990688) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11584834534455804051498) (lf 1053936877919043628) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025179345) (lf 1103492968507588616) (lf 123710025179345) (lf 123710025179345)) (lf 3424615)) (node (node (lf 14832345237) (lf 837769596450062360) (lf 14832345237) (lf 14832345237)) (node (lf 13893165251) (lf 98964100382772) (lf 13893165251) (lf 13893165251)) (node (lf 811091) (lf 1130500274499485732) (lf 811091) (lf 811091)) (lf 1008889888475185176))) (node (node (node (lf 1253513) (lf 1008905281637974068) (lf 1253513) (lf 1253513)) (node (lf 90068884532267569981440010) (lf 810733701679185948) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573325) (lf 8634031101774372962380) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162383) (lf 7969624018563054534664) (lf 3162383) (lf 3162383))) (node (node (lf 11879456905) (lf 963886877550231636) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 918834391085056044) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 1053965465221333082) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162439) (lf 1071965572898013204) (lf 3162439) (lf 3162439))) (node (node (lf 7895918115861830975622) (lf 8053899271) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 100067638640692) (lf 4094074909) (lf 4094074909)) (node (lf 128658095751330) (lf 1130496974353940492) (lf 128658095751330) (lf 128658095751330)) (lf 3391859)) (node (node (lf 12819095703) (lf 837753100420202520) (lf 12819095703) (lf 12819095703)) (node (lf 1613961) (lf 112162400665676) (lf 1613961) (lf 1613961)) (node (lf 1859763) (lf 1103500667102363686) (lf 1859763) (lf 1859763)) (lf 810733698323546123))))) (node (node (node (node (node (lf 286725) (lf 918820090991050763) (lf 286725) (lf 286725)) (node (lf 1843359) (lf 918817893578801176) (lf 1843359) (lf 1843359)) (node (lf 972891882010476680) (lf 116560447094868) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 958565) (lf 1103478677137915946) (lf 958565) (lf 958565))) (node (node (lf 614411) (lf 98965375451188) (lf 614411) (lf 614411)) (node (lf 129205167038635) (lf 918834390011314204) (lf 129205167038635) (lf 129205167038635)) (node (lf 1008921229322190992) (lf 963882477289128012) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326223) (lf 5682272789415183171592) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 116557293060180) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 100067101687852) (lf 12550856883) (lf 12550856883)) (node (lf 119311441764505) (lf 7517012058) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162443) (lf 8191048005539336503318) (lf 3162443) (lf 3162443))) (node (node (lf 13745439023113) (lf 128651921129578) (lf 13745439023113) (lf 13745439023113)) (node (lf 1432179320012783646) (lf 837768492777685044) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1603345245796859940) (lf 1130512367516958732) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3408249))) (node (node (node (lf 1597575) (lf 85771236081692) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 963853891194765336) (lf 11476967587) (lf 11476967587)) (node (lf 1053955576127045770) (lf 128655075131482) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2056427) (lf 1130517867491098672) (lf 2056427) (lf 2056427))) (node (node (lf 112711552835717) (lf 112162400985164) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 7822338307344378200092) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 963886875201421396) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3522845) (lf 8191327221019652587528) (lf 3522845) (lf 3522845))) (node (node (lf 29139004465171) (lf 117654455762951) (lf 29139004465171) (lf 29139004465171)) (node (lf 134152566751396) (lf 918828888829296684) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101304989) (lf 123153356292192) (lf 15101304989) (lf 15101304989)) (node (lf 3391829) (lf 7969786163542802956324) (lf 3391829) (lf 3391829))) (node (node (lf 50029725442067) (lf 702645112269930520) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 8265096207105371308084) (lf 5033746499) (lf 5033746499)) (node (lf 130307900137643) (lf 1103472078725873686) (lf 130307900137643) (lf 130307900137643)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 94567060504620) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 1053925882802782232) (lf 11611185285) (lf 11611185285)) (node (lf 8707800064226900869260) (lf 7822338323837052616762) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 210014640521278) (lf 138004682801220) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1187979) (lf 12214919288) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 963856090218020892) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 1053958868151615572) (lf 52232775720983) (lf 52232775720983)) (node (lf 3457325) (lf 1071938084570038284) (lf 3457325) (lf 3457325))) (node (node (lf 117108257235077) (lf 9060679770) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120606745) (lf 1008900880974168108) (lf 8120606745) (lf 8120606745)) (node (lf 123160269340830) (lf 1103466580228128776) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440993) (lf 1071978769856315454) (lf 3440993) (lf 3440993))) (node (node (lf 1286173) (lf 6862999526919656341528) (lf 1286173) (lf 1286173)) (node (lf 11953940561512599404548) (lf 1053941275965472820) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407344681134) (lf 1130500273828397082) (lf 131407344681134) (lf 131407344681134)) (lf 100065759813656))) (node (node (node (lf 1368199) (lf 918833285130780679) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 8633850931400998748188) (lf 11879620745) (lf 11879620745)) (node (lf 14966972619) (lf 102262635184186) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 1130525566756962392) (lf 3211529) (lf 3211529))) (node (node (lf 1140957193) (lf 102263910498362) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 819754099771080748) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 117654590095446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391803) (lf 7969669061156398088212) (lf 3391803) (lf 3391803))) (node (node (lf 10256777031044749778950) (lf 9328967780) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105015911276699) (lf 1053936878858616876) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272273) (lf 1103503963624030216) (lf 15101272273) (lf 15101272273)) (lf 3457387)) (node (node (lf 6375596059) (lf 1008906382290452504) (lf 6375596059) (lf 6375596059)) (node (lf 14564253893) (lf 1053941276905127988) (lf 14564253893) (lf 14564253893)) (node (lf 2056437) (lf 1103500666968145956) (lf 2056437) (lf 2056437)) (lf 83572212662296)))) (node (node (node (node (lf 286731) (lf 963856091224653852) (lf 286731) (lf 286731)) (node (lf 1286289) (lf 7896161310237346398232) (lf 1286289) (lf 1286289)) (node (lf 58829979607107) (lf 1053958873251922004) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007221) (lf 1130514568553513002) (lf 2007221) (lf 2007221))) (node (node (lf 1663115) (lf 1053941275965161479) (lf 1663115) (lf 1663115)) (node (lf 8633913991695816810658) (lf 100066027929628) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6107619411) (lf 1008918473428697164) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 7231799291609604079624) (lf 3227927) (lf 3227927))) (node (node (lf 10134659219) (lf 116557293076564) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 7822257251347178405932) (lf 12550824083) (lf 12550824083)) (node (lf 14564368537) (lf 8053899354) (lf 14564368537) (lf 14564368537)) (node (lf 3342667) (lf 7453367393773962166294) (lf 3342667) (lf 3342667))) (node (node (lf 5972893719) (lf 9329115248) (lf 5972893719) (lf 5972893719)) (node (lf 12819292335) (lf 837768494254080052) (lf 12819292335) (lf 12819292335)) (node (lf 1612353544697692198) (lf 138004682342412) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3506553))) (node (node (node (lf 1335443) (lf 100067101990956) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 1053925882802683928) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1053965470321688672) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 1130525564072607792) (lf 2056429) (lf 2056429))) (node (node (lf 7527046280383705464964) (lf 117659959124054) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 918820093407363100) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330785989) (lf 963886876543598676) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211559) (lf 5682263784414951669772) (lf 3211559) (lf 3211559))) (node (node (lf 46732801155093) (lf 117654589980683) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 954857685714108460) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 128650914381926) (lf 1826911) (lf 1826911)) (node (lf 3359063) (lf 8191246172719034187814) (lf 3359063) (lf 3359063))) (node (node (lf 85232590831888008332066826) (lf 6862963498122637312024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 954862084565925940) (lf 15235326147) (lf 15235326147)) (node (lf 9224444023324234498250) (lf 1103478675795738646) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 94564845453323) (lf 11074117765) (lf 11074117765)) (node (lf 1324083581831888902) (lf 1053925883742339096) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1695823) (lf 8265096210403906191418) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 134706147934278) (lf 3187075) (lf 3187075))) (node (node (lf 1695889) (lf 963872583899070522) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1008892085149630492) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 1053958869091172436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211569) (lf 7969669056758351577100) (lf 3211569) (lf 3211569))) (node (node (lf 117110136348821) (lf 123154631262304) (lf 117110136348821) (lf 117110136348821)) (node (lf 171531867422744) (lf 94566053789740) (lf 171531867422744) (lf 171531867422744)) (node (lf 1843297) (lf 1103475376321282056) (lf 1843297) (lf 1843297)) (lf 3391845)) (node (node (lf 1279055281468424204) (lf 810731501850624024) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 14295867589) (lf 1008905279423381556) (lf 14295867589) (lf 14295867589)) (node (lf 24696987696) (lf 1130517866014703642) (lf 24696987696) (lf 24696987696)) (lf 954846692946640920))) (node (node (node (lf 9739988966106397196292) (lf 954862086377865268) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 6862999529118679597084) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040845519) (lf 102262635282490) (lf 16040845519) (lf 16040845519)) (node (lf 3326217) (lf 134706148130910) (lf 3326217) (lf 3326217))) (node (node (lf 5435957257) (lf 112159514984524) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 7896017206044386557996) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 1053959967663243350) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244351) (lf 6493992585651732906004) (lf 3244351) (lf 3244351))) (node (node (lf 100615985504407) (lf 9329049700) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126004372998078618) (lf 954863188640956468) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6913040483) (lf 666609718516678668) (lf 6913040483) (lf 6913040483)) (lf 3375473)) (node (node (lf 1302683) (lf 100065759592472) (lf 1302683) (lf 1302683)) (node (lf 1712327) (lf 963872587053187130) (lf 1712327) (lf 1712327)) (node (lf 2056439) (lf 1130496976098770982) (lf 2056439) (lf 2056439)) (lf 1053925884748972056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892087766876188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1843345) (lf 8634031073187070640152) (lf 1843345) (lf 1843345)) (node (lf 99740291233317385788735498) (lf 1008923976489762902) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 138004682588202) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 98963563118603) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695749628042) (lf 100066028093468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916691) (lf 112158239916108) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 6272586614173472079880) (lf 3244315) (lf 3244315))) (node (node (lf 10403111059) (lf 116555749425163) (lf 10403111059) (lf 10403111059)) (node (lf 3557187605) (lf 837764095402262572) (lf 3557187605) (lf 3557187605)) (node (lf 52232909840411) (lf 1053965465221365856) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457357) (lf 7674755344256643710998) (lf 3457357) (lf 3457357))) (node (node (lf 10268893333) (lf 6862891440528599253016) (lf 10268893333) (lf 10268893333)) (node (lf 17248542897) (lf 8265060178308352278580) (lf 17248542897) (lf 17248542897)) (node (lf 58830516477995) (lf 1103478675661520916) (lf 58830516477995) (lf 58830516477995)) (lf 3375485))) (node (node (node (lf 1089541) (lf 954857684640038923) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1008889886260592664) (lf 1351717) (lf 1351717)) (node (lf 1495237412451287052) (lf 128655075131492) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2105565) (lf 1130514569895690302) (lf 2105565) (lf 2105565))) (node (node (lf 385041) (lf 123157517262944) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 954848889621086236) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 1008922871609426004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326247) (lf 6493920523659648335884) (lf 3326247) (lf 3326247))) (node (node (lf 99516071190675) (lf 123154362794074) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322647) (lf 954857687056285740) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338127) (lf 138000521404464) (lf 6510338127) (lf 6510338127)) (node (lf 3473755) (lf 8191237167718802685994) (lf 3473755) (lf 3473755))) (node (node (lf 102815008792731) (lf 774702704831594520) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 963869283015376948) (lf 14161633475) (lf 14161633475)) (node (lf 9224444022773874507946) (lf 1130517865746268182) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 702645114081869848))) (node (node (node (lf 13221798021) (lf 94565516541963) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 6862963500321660567580) (lf 12282355879) (lf 12282355879)) (node (lf 5302214727) (lf 8265105217603160948794) (lf 5302214727) (lf 5302214727)) (node (lf 3260675) (lf 1130525565817438282) (lf 3260675) (lf 3260675))) (node (node (lf 1302663) (lf 1008908580441292858) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1008892086491807772) (lf 16040468655) (lf 16040468655)) (node (lf 119311441649815) (lf 1053959967663145046) (lf 119311441649815) (lf 119311441649815)) (node (lf 3424565) (lf 7969732107153134878732) (lf 3424565) (lf 3424565))) (node (node (lf 7822230220957885309074) (lf 1053965467436007520) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638576115755) (lf 1008900882047959084) (lf 34638576115755) (lf 34638576115755)) (node (lf 193520556818512) (lf 1103489669972656136) (lf 193520556818512) (lf 193520556818512)) (lf 3539301)) (node (node (lf 10537361549) (lf 8633886957998994522136) (lf 10537361549) (lf 10537361549)) (node (lf 954875284410613892) (lf 98962892423220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974947) (lf 1103475378200330276) (lf 974947) (lf 974947)) (lf 963853892469833752))) (node (node (node (lf 1122437) (lf 98962086723595) (lf 1122437) (lf 1122437)) (node (lf 90067113590792198824411146) (lf 810733700873879580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192721) (lf 8265096220299510841420) (lf 62128917192721) (lf 62128917192721)) (node (lf 3260685) (lf 7231754255613330292744) (lf 3260685) (lf 3260685))) (node (node (lf 11879456909) (lf 112158239719431) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 810742497772208172) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348761) (lf 117655798153302) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 7969786154746709934100) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 128649974824971) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 100067638542388) (lf 4094124077) (lf 4094124077)) (node (lf 7181492323) (lf 1130488178260787212) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 10671579287) (lf 837753099614896152) (lf 10671579287) (lf 10671579287)) (node (lf 1712325) (lf 102266796113978) (lf 1712325) (lf 1712325)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403)) (lf 83572212826136)))) (node (node (node (node (lf 1335429) (lf 85768752300043) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 8265105198911463276568) (lf 2885984291) (lf 2885984291)) (node (lf 129206509461699) (lf 117659958902870) (lf 129206509461699) (lf 129206509461699)) (node (lf 16577650871) (lf 1130512369932877872) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479126669) (lf 98965375615028) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 837755299443458076) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972369477) (lf 1053954471044661324) (lf 48933972369477) (lf 48933972369477)) (node (lf 3391773) (lf 7674728314962298044424) (lf 3391773) (lf 3391773))) (node (node (lf 14161240211) (lf 116557561659476) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 837764096744439852) (lf 3557072917) (lf 3557072917)) (node (lf 1558295504352788506) (lf 123152819339360) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211601) (lf 8191120065332397817882) (lf 3211601) (lf 3211601))) (node (node (lf 14563877013) (lf 8264843990133075312664) (lf 14563877013) (lf 14563877013)) (node (lf 1597507) (lf 918833287546896436) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 1103503964429336596) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 94567060422700) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 83569729634328) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713566560397) (lf 12214730854) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058959936815324) (lf 138004682752062) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 385055) (lf 12214919270) (lf 385055) (lf 385055)) (node (lf 1062944631225090188) (lf 954848890963263516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 116555078467668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260715) (lf 7453151215494289850380) (lf 3260715) (lf 3260715))) (node (node (lf 117110136283283) (lf 9328967770) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161174) (lf 963864885103083564) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025162959) (lf 1103463281693196296) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211615) (lf 8191327243009885143088) (lf 3211615) (lf 3211615))) (node (node (lf 711654513434574986) (lf 8633850929201975492632) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042021443) (lf 963869284357554228) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307833036972) (lf 1130493676758532122) (lf 130307833036972) (lf 130307833036972)) (lf 810731504870522904))) (node (node (node (lf 319495) (lf 100067638829108) (lf 319495) (lf 319495)) (node (lf 1368229) (lf 774704903854850076) (lf 1368229) (lf 1368229)) (node (lf 14027448519) (lf 1008908577555562554) (lf 14027448519) (lf 14027448519)) (node (lf 3449251) (lf 1130522267685158992) (lf 3449251) (lf 3449251))) (node (node (lf 1695903) (lf 102261426962443) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 85769423994908) (lf 12819226791) (lf 12819226791)) (node (lf 135804116066455) (lf 1008923971121053782) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211577) (lf 7969786150348663422988) (lf 3211577) (lf 3211577))) (node (node (lf 1237015) (lf 123153356161035) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051482) (lf 94566053871660) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101321433) (lf 1130514566271811592) (lf 15101321433) (lf 15101321433)) (lf 3457383)) (node (node (lf 990878240020267148) (lf 918834389742878744) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430036163) (lf 1053941275965571124) (lf 14430036163) (lf 14430036163)) (node (lf 811059) (lf 1103486373316771876) (lf 811059) (lf 811059)) (lf 1008889885857349643))) (node (node (node (lf 1138699) (lf 1008905279020367883) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 8633886960198017777692) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 954875278705459276) (lf 15101206735) (lf 15101206735)) (node (lf 3211535) (lf 8190984947447971807240) (lf 3211535) (lf 3211535))) (node (node (lf 1450129) (lf 963886877818667092) (lf 1450129) (lf 1450129)) (node (lf 12282405043) (lf 954863188104085548) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865689) (lf 123152819290202) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211591) (lf 7674755343157132083220) (lf 3211591) (lf 3211591))) (node (node (lf 7896026202252887867526) (lf 9060679782) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 100067638706228) (lf 4094009373) (lf 4094009373)) (node (lf 55531981545509) (lf 1103478675124649996) (lf 55531981545509) (lf 55531981545509)) (lf 3424627)) (node (node (lf 14966579351) (lf 8633913979596758794264) (lf 14966579351) (lf 14966579351)) (node (lf 1777873) (lf 112162400682060) (lf 1777873) (lf 1777873)) (node (lf 1728691) (lf 1130522264866586662) (lf 1728691) (lf 1728691)) (lf 810733704162213916))))) (node (node (node (node (node (lf 548869) (lf 954848891969896476) (lf 548869) (lf 548869)) (node (lf 10537345169) (lf 918817893713018904) (lf 10537345169) (lf 10537345169)) (node (lf 1663051) (lf 1008922876978135124) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 1130500274902138922) (lf 958549) (lf 958549))) (node (node (lf 1155211) (lf 98962892029959) (lf 1155211) (lf 1155211)) (node (lf 129205167055019) (lf 954863187030343708) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 963882478497087564) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 6124994647185017716744) (lf 3195157) (lf 3195157))) (node (node (lf 1812127763) (lf 116554944118795) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1053942379906416684) (lf 12282388643) (lf 12282388643)) (node (lf 15101272279) (lf 8053882970) (lf 15101272279) (lf 15101272279)) (node (lf 3195211) (lf 7969759134248457289750) (lf 3195211) (lf 3195211))) (node (node (lf 1677910037) (lf 128650914381835) (lf 1677910037) (lf 1677910037)) (node (lf 12819325111) (lf 8264979113515059462196) (lf 12819325111) (lf 12819325111)) (node (lf 56631493189671) (lf 1130514566540247052) (lf 56631493189671) (lf 56631493189671)) (lf 3424633))) (node (node (node (lf 1204363) (lf 810742494416699403) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 1008889885857890328) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 12214796378) (lf 1679437) (lf 1679437)) (node (lf 2056379) (lf 1103500667773452336) (lf 2056379) (lf 2056379))) (node (node (lf 112711552966797) (lf 116560447463508) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316686594672508964) (lf 918820092602056732) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12544308436063486623764) (lf 963886875335639124) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178789) (lf 1071975467697504264) (lf 3178789) (lf 3178789))) (node (node (lf 46732801122323) (lf 117656804687958) (lf 46732801122323) (lf 46732801122323)) (node (lf 134152566751380) (lf 918828890037256236) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832804045) (lf 8053899364) (lf 14832804045) (lf 14832804045)) (node (lf 3424597) (lf 8191327236412815376420) (lf 3424597) (lf 3424597))) (node (node (lf 50031738724379) (lf 702645112806801432) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 954862083760619572) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962059) (lf 1130493676490096662) (lf 131407411962059) (lf 131407411962059)) (lf 3408255))) (node (node (node (lf 9463472261) (lf 94564711235595) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 83570400739352) (lf 12148056197) (lf 12148056197)) (node (lf 8707854109071898132620) (lf 918836585410691130) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 25636356158) (lf 1130514570432561222) (lf 25636356158) (lf 25636356158))) (node (node (lf 1187975) (lf 12214796299) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 85768752807964) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 116555749572692) (lf 48934106488855) (lf 48934106488855)) (node (lf 3506477) (lf 7231799293808627335180) (lf 3506477) (lf 3506477))) (node (node (lf 117110136316053) (lf 8053800971) (lf 117110136316053) (lf 117110136316053)) (node (lf 20938391576) (lf 94564711612460) (lf 20938391576) (lf 20938391576)) (node (lf 123160269275294) (lf 1130488177992351752) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490145) (lf 1071978770258968644) (lf 3490145) (lf 3490145))) (node (node (lf 15944730714125) (lf 7527082313574408159256) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 98963563429940) (lf 13758931139) (lf 13758931139)) (node (lf 16040706222) (lf 1130507970409906202) (lf 16040706222) (lf 16040706222)) (lf 837753102634795032))) (node (node (node (lf 1630343) (lf 918833285130780683) (lf 1630343) (lf 1630343)) (node (lf 1450149) (lf 774704905331245084) (lf 1450149) (lf 1450149)) (node (lf 16040714443) (lf 1008908577958264890) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 134706148081752) (lf 3227913) (lf 3227913))) (node (node (lf 3288473613) (lf 112159514902604) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688749) (lf 6862999537914772619308) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061472918) (lf 1053959967663226966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3506491) (lf 6051225691885624573972) (lf 3506491) (lf 3506491))) (node (node (lf 10256777031044682629126) (lf 128649974808587) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 94566053969964) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248821457) (lf 1130525561388253192) (lf 17248821457) (lf 17248821457)) (lf 3506539)) (node (node (lf 4228112407) (lf 100065759494168) (lf 4228112407) (lf 4228112407)) (node (lf 1630405) (lf 98964100481076) (lf 1630405) (lf 1630405)) (node (lf 2007267) (lf 1103503965503078436) (lf 2007267) (lf 2007267)) (lf 83571944243224)))) (node (node (node (node (lf 286739) (lf 1008892084880637959) (lf 286739) (lf 286739)) (node (lf 1843357) (lf 8265096191712208519192) (lf 1843357) (lf 1843357)) (node (lf 99739700883462732043010058) (lf 116560447275092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 1130517867088445482) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 1053941277911760948) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 100066027946012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107586579) (lf 1008918473562914892) (lf 6107586579) (lf 6107586579)) (node (lf 3277079) (lf 7305586267904576503816) (lf 3277079) (lf 3277079))) (node (node (lf 10403094675) (lf 116555078336523) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 7896044227642150830124) (lf 1482805) (lf 1482805)) (node (lf 15101272217) (lf 128650914381914) (lf 15101272217) (lf 15101272217)) (node (lf 3375437) (lf 7674728322658879438870) (lf 3375437) (lf 3375437))) (node (node (lf 1677893641) (lf 6346382606463792283672) (lf 1677893641) (lf 1677893641)) (node (lf 12819292319) (lf 837768494790950964) (lf 12819292319) (lf 12819292319)) (node (lf 13208400238163494748198) (lf 1130485979774369812) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539321))) (node (node (node (lf 1597587) (lf 837764098019508268) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 83570400641048) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 123157517041760) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056413) (lf 134706147754032) (lf 2056413) (lf 2056413))) (node (node (lf 7527046286980976582794) (lf 12214919258) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 918820093944234012) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 1008922871206723668) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943))) (node (node (lf 46731190509573) (lf 1053959969877868630) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841239) (lf 954857685848326188) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 8053981286) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359067) (lf 8191327237512327004198) (lf 3359067) (lf 3359067))) (node (node (lf 85232590957989897477251082) (lf 7527046284777389129752) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 954862085102796852) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023324234498218) (lf 1130500273559961622) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 9329115143))) (node (node (node (lf 13221601413) (lf 94567328956460) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 83570937692184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 954865382295502906) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 138004682817606) (lf 3195139) (lf 3195139))) (node (node (lf 1302667) (lf 102263641817146) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1008892085283848220) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748119) (lf 116556286525524) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244337) (lf 6272586616372495335436) (lf 3244337) (lf 3244337))) (node (node (lf 117110136283269) (lf 123152148201483) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 1008900881242652716) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 1130496974085505032) (lf 53332690018385) (lf 53332690018385)) (lf 3424613)) (node (node (lf 10478020865789331144716) (lf 8264952076524132401176) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13758931077) (lf 8634085131775761973300) (lf 13758931077) (lf 13758931077)) (node (lf 202317723467824) (lf 1130525562596212762) (lf 202317723467824) (lf 202317723467824)) (lf 954846689523597323))) (node (node (node (lf 1188959098322862084) (lf 963869285364187188) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 7527082315773431414812) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 1053944575440011322) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3178765) (lf 138004683014238) (lf 3178765) (lf 3178765))) (node (node (lf 5436219409) (lf 112157031759883) (lf 5436219409) (lf 5436219409)) (node (lf 1450159) (lf 810742496966901804) (lf 1450159) (lf 1450159)) (node (lf 66526426882133) (lf 117655261200470) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277119) (lf 7010501419716539875348) (lf 3277119) (lf 3277119))) (node (node (lf 118208171548823) (lf 9060679780) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004372998013082) (lf 963870387895713844) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181475939) (lf 1103463281961631756) (lf 7181475939) (lf 7181475939)) (lf 3408241)) (node (node (lf 1302679) (lf 100065759658008) (lf 1302679) (lf 1302679)) (node (lf 14027382921) (lf 102266795933754) (lf 14027382921) (lf 14027382921)) (node (lf 2023651) (lf 1103478676869480486) (lf 2023651) (lf 2023651)) (lf 1053925885017407512)))) (node (node (node (node (lf 1106053) (lf 85770967482396) (lf 1106053) (lf 1106053)) (node (lf 1008893188419813520) (lf 954846691403137048) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 113813212455107) (lf 117659958804566) (lf 113813212455107) (lf 113813212455107)) (node (lf 974951) (lf 1103486374122078256) (lf 974951) (lf 974951))) (node (node (lf 81000833945388945089052676) (lf 98964099989511) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 1053954470105104460) (lf 14430134467) (lf 14430134467)) (node (lf 3277083) (lf 7969687068957837836296) (lf 3277083) (lf 3277083))) (node (node (lf 12013723795) (lf 116556286296071) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834789) (lf 837764095536480300) (lf 33538661834789) (lf 33538661834789)) (node (lf 1558297154224275530) (lf 123152819322976) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490125) (lf 8191327228716233981974) (lf 3490125) (lf 3490125))) (node (node (lf 10268893321) (lf 7526974227183351070744) (lf 10268893321) (lf 10268893321)) (node (lf 2105535) (lf 918833286741590068) (lf 2105535) (lf 2105535)) (node (lf 199018786078794) (lf 1130500273425743892) (lf 199018786078794) (lf 199018786078794)) (lf 3391869))) (node (node (node (lf 872488965) (lf 963864887317676076) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 8634085116382599184408) (lf 55528894275619) (lf 55528894275619)) (node (lf 1495239061920055308) (lf 12214730852) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007277) (lf 1130517868430622782) (lf 2007277) (lf 2007277))) (node (node (lf 647185) (lf 12214919268) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 954848889755303964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 8634085149367948017748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162411) (lf 7010429357724455305228) (lf 3162411) (lf 3162411))) (node (node (lf 117108257235091) (lf 123151745499147) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 963864884297777196) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338079) (lf 138001997799494) (lf 6510338079) (lf 6510338079)) (node (lf 3490139) (lf 8191327239711350259754) (lf 3490139) (lf 3490139))) (node (node (lf 102814874558611) (lf 8264916047727113371672) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 963869283149594676) (lf 15235375299) (lf 15235375299)) (node (lf 15906726093) (lf 1103500666028621846) (lf 15906726093) (lf 15906726093)) (lf 774702707851493400))) (node (node (node (lf 7231862348606289805445) (lf 94567329038380) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 7527046286976412385308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 963872581550260282) (lf 6375989323) (lf 6375989323)) (node (lf 3285391) (lf 134706147967050) (lf 3285391) (lf 3285391))) (node (node (lf 1433735) (lf 102263641899066) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 85769423978524) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415255) (lf 117655261102166) (lf 135804250415255) (lf 135804250415255)) (node (lf 3473717) (lf 7453250294686092181516) (lf 3473717) (lf 3473717))) (node (node (lf 7822230218758660702340) (lf 123152819290123) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576050203) (lf 1008900882584829996) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556769360) (lf 1103490769484300296) (lf 193520556769360) (lf 193520556769360)) (lf 3359079)) (node (node (lf 86322065875085) (lf 810731503327019032) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1053941275965554740) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 1130496975964553252) (lf 974931) (lf 974931)) (lf 83572212580376))) (node (node (node (lf 10268844169) (lf 98965375369268) (lf 10268844169) (lf 10268844169)) (node (lf 90068884478223274941366282) (lf 8264952078723155656732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 954875277900152908) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3293453) (lf 7453115184498247565320) (lf 3293453) (lf 3293453))) (node (node (lf 14026940557) (lf 112158239719435) (lf 14026940557) (lf 14026940557)) (node (lf 1450129) (lf 810742498443296812) (lf 1450129) (lf 1450129)) (node (lf 66526426882073) (lf 123152013983834) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178821) (lf 1071953478269927444) (lf 3178821) (lf 3178821))) (node (node (lf 118209782210711) (lf 128652189450342) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 100067638558772) (lf 4094124061) (lf 4094124061)) (node (lf 15772442819) (lf 1103472078054785036) (lf 15772442819) (lf 15772442819)) (lf 3506545)) (node (node (lf 12819095707) (lf 8264979098121896673304) (lf 12819095707) (lf 12819095707)) (node (lf 1777861) (lf 102266796179514) (lf 1777861) (lf 1777861)) (node (lf 2056371) (lf 1130514568285077542) (lf 2056371) (lf 2056371)) (lf 774704900767711243)))) (node (node (node (node (lf 1597573) (lf 1053928081825431563) (lf 1597573) (lf 1597573)) (node (lf 3422855203) (lf 963853889852588056) (lf 3422855203) (lf 3422855203)) (node (lf 927853687049044106) (lf 117659958968406) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577642678) (lf 1103492971191943216) (lf 16577642678) (lf 16577642678))) (node (node (lf 112711552868493) (lf 102266795671559) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124898341) (lf 8633913981795782049820) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933972369429) (lf 112158240014412) (lf 48933972369429) (lf 48933972369429)) (node (lf 3440925) (lf 8191246156226359771144) (lf 3440925) (lf 3440925))) (node (node (lf 7748434236364146507923) (lf 117656804606038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 7822338316140471222316) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765570287405265141786) (lf 123153356210272) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244369) (lf 8191327230915257237530) (lf 3244369) (lf 3244369))) (node (node (lf 972861642219094152) (lf 702645111464624152) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4765294659) (lf 918833288083767348) (lf 4765294659) (lf 4765294659)) (node (lf 131407546245291) (lf 1130525562193559572) (lf 131407546245291) (lf 131407546245291)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 94564040146955) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 1053925882802765848) (lf 11611185315) (lf 11611185315)) (node (lf 114912724033677) (lf 12214796390) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986733119) (lf 1130512371275055172) (lf 7986733119) (lf 7986733119))) (node (node (lf 647199) (lf 12214952038) (lf 647199) (lf 647199)) (node (lf 1062946280693858444) (lf 8265105201110486532124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 1053958868151599188) (lf 1761367) (lf 1761367)) (node (lf 3309867) (lf 7674512144379207122956) (lf 3309867) (lf 3309867))) (node (node (lf 99516339658901) (lf 128649974726667) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107986125593821334) (lf 8634040091381441675308) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025162911) (lf 1130484879457419272) (lf 123710025162911) (lf 123710025162911)) (node (lf 3318163) (lf 1071975470381858864) (lf 3318163) (lf 3318163))) (node (node (lf 837756402579759242) (lf 774702706307989528) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 55531042086981) (lf 1008905279020679220) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040935630) (lf 765696606900404250) (lf 16040935630) (lf 16040935630)) (lf 810731499300257803))) (node (node (node (lf 581639) (lf 100067638861876) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 8264916049926136627228) (lf 11879637129) (lf 11879637129)) (node (lf 14966989007) (lf 102261427224634) (lf 14966989007) (lf 14966989007)) (node (lf 3482023) (lf 1130525566220091472) (lf 3482023) (lf 3482023))) (node (node (lf 1695919) (lf 1053944576715079738) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 85769960865820) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571270) (lf 8634085150467459645526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277113) (lf 8191327223218675843084) (lf 3277113) (lf 3277113))) (node (node (lf 10256524826167014998022) (lf 123154631426144) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11584834534455803985946) (lf 1053936877919060012) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101321425) (lf 1103496267042521096) (lf 15101321425) (lf 15101321425)) (lf 3359083)) (node (node (lf 1302559) (lf 954863186761908248) (lf 1302559) (lf 1302559)) (node (lf 14430101703) (lf 98963563528244) (lf 14430101703) (lf 14430101703)) (node (lf 679987) (lf 1103489671851704356) (lf 679987) (lf 679987)) (lf 1008889888743620632))) (node (node (node (lf 106507) (lf 98962757812231) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 810733702350274588) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206733) (lf 954875279242330188) (lf 15101206733) (lf 15101206733)) (node (lf 3244303) (lf 5534689829625983565832) (lf 3244303) (lf 3244303))) (node (node (lf 1712273) (lf 1008922873824018516) (lf 1712273) (lf 1712273)) (node (lf 12550840499) (lf 100067101589548) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769369) (lf 123153356161114) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227975) (lf 8191264177221939052564) (lf 3227975) (lf 3227975))) (node (node (lf 7896026205551489900678) (lf 8053899275) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564735) (lf 7527109350565335220276) (lf 1564735) (lf 1564735)) (node (lf 1603345245797105732) (lf 1130500272888872972) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3506547)) (node (node (lf 14966841503) (lf 837753101628162072) (lf 14966841503) (lf 14966841503)) (node (lf 14564335753) (lf 112162400763980) (lf 14564335753) (lf 14564335753)) (node (lf 9224480056518695862450) (lf 1130525563401519142) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 100066028216348))))))
set_option maxRecDepth 524288 in
private def p32762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f5c0758d6b032e0ffc0bf83ef09bd210633080bb10a63852330cdbb0cc202ec70a8627046e2c443128b4904e620f4420883b007e020c2fa85ed072638c47e98e611eda03fc73780e108ba393c27484cb166d198611b838d15fd08de05d82371c290a363d287788177189c312808b017508de11b81f1007e020c3308e6f10a60b0416e82d31c0638c402e828c90a7020c01f862707220cc4701805d04420b2412686ab0c9a1b2c1c98e3110a60ba2330c083046e07c401f86271f9e19841c883311c06017411082c9049a1abc329867f01860e4c429c0e300c638c47e980e701d639846c68d6b010e011c0708479015919867e7862501a2037c16082dd05a63f647018e311ba201747eb85151fa6039c3308e588d4f10ec21046618842398421d8d8c8b23040c0838b58846f19847378dbb00b600fc11b82c105a60b647188e1501060a367e9823b9eda398211bc6611cde36ec0f8803f0b22189c31285f70bda0dfc1c8833f00ca094c1468e150d4e3744083823b046e0e744298e591f1302347c448538c4a10344298fea846f1a2c328864f0d12193433781070106016c11b8035002a08746f58051009a096c6d08d8d1ad603940e380948477016c0b3815f097e06347f18540846f016c344868b0c9a194436d864f1fda09247ef823b1bd608dc00a4fed8bee0c3c7cf834704b606246b5423b84923f7c11d8dea9fd737443138625081a0e9458c8e4f034e11a4532820d01c13f7e1a38349031a3f12353c05b0c4e17dc2f280890386006c081810f1b420c9c0c3824902be37ac344831d0c9a1b6c1a346619b76016c0f8803f0c4e17dc2f285390cc214546e8808903863f7c00d802d0206043c70a8da102ce0c9c34482490c9a37ac353821d063a010411e4fdd8d220884587c24d0cb3196435946618a6214e429681f10b2234e431386250bea17b472c808d1f423f7c2748e1516722c3c59f856f0b2e1d7c33087951fd63f746e84feb86a618a27f4c2dd067d3f9e3d387618f321d827f0c6b3018619643414fd98c4e3f627efc6270c4a02ee16c829081733db4737403f872638c431381df1fc20e4405e80b90166189417486cb0d9a193432886ab0df619c47ef80d305223f6c70a8e6f08be11947308e590176380c1988dbb03c237440df81d303aa36846c6842b007e026205dc0bd01763f96110824c9fbf077c05f80bd01763f7c6e881e103ca36ec73783310a96380c25f84db049a393c00983d89fbf077c0448fdf1fb6151c7374fe183be034406f82dd05a60b647ed8e031c62385473782211fc2151a7f1c55d1cd13f860ef80bd017202cc7ef82e91ba21b2c32686b7041e09d40d481a314b93f7e3138fdd841e06fa7edc62703d207946dd8dd11fb304540e14fd785d2030c3658fd58f2219ea7e9c62501de0ba4365864d0cf6030c22784511f993f4602580a89f9f189422c84571f9b393c7d08e589f97189c06a80d707213f260648fc781960e423b9c5cd0cbf197c3b94fc58c22190c7e1cf570c452d666e888498c4e197604481c28b232c0c32e8591109119765ae837f0c22190c3d186610f063f0c734862f0bea179432e89b909fa064c5968d6b07f612d2424c5f70bda0cfa32ecb0316ba0dfc30886430f4619843c18fc31cd2189c58a8b47109218bc2fa85e503f605c40b48b3b038613bc6e88b2d034e12dc0a08a608b232c0c5ae837f0c22190c3d186610f063f0c3d4865d0eb6092c1988fc507ae16445ac4fc59b7639a42fa85ed09ca393c2638b3a9f87184427586229f83182c1e6852709693efe0b8833e9f7b02742254fbb834e072a7dcc6110c891b4e3cc86d29f6f04fc7dac60d05fa0c9a7d9c7250f321d0a7c5c60b092214142948141096d1b563148f8b0da91df63be85e08d3f1a7c393c7890e4d1a6e39787a50d353ec63d2872e8e5b1e943964faf8f121b527d6c02d005e15ea247c2d905150e8e31487950f36198432e872f0eae1d3c28b857f0b02175c1d180450b1a086c24746f785ae0a3a247c48b091e192e1e180150dee1e443254fab8c82172c3d187a50ed93ea62a887870f121d127d3c227044a0dc27d2c36d06e2022c11282d9051d3e8e31a8521042e07c41cd44e7875e139a7d0c08d08c60ebc2124f9f8c1a0c927cec195021a05427cdc6ab0f221b2a1b8c62706e1150e23481fd09b6150a375c7910dd53e6606680dd042d3e5e3b5868e9f2b0bfc1924f9383e6151a7c8c0d301b200ca7c7c6050b0a3e36314874f1f171e243cd4229844e08a42ff4f8988ca10927c3c46d01c13e1629184469f0717bc2fc84e29f0307cc2a14f7f805e0eac1d68159064617fa7bec5310aa93dee07c81ef032e085a39dc7910e753de608681529eef148c2254f7587b211dc37d87910e353dce16a85c689cf0234231841e89c3139c2f884e08acf159c2b1863c9ee3357428a8d669edf07cc10b86490ab218f27b4c3e309c1151604683a91ed115062a280dd0a813db60f9855f1ed7117c2a34f698872116c20f4f678a5618f27b2c5171ec718a43978f618f4a1e527afc22b05153d763c2874d8f321d32362c6290d8a1dd43ce4f5b8bea17a42dd85230c793d6623e848301c13d5e3c18f558f4a1e8a08ec11d03793d4e7a98cb909de33827a9c4f309f232aa7a8c493092a00ca7a7c22b05ae095a7a6c52f091a145a311c6030c45) (ReplayFast.packedGroup 6 0x1cc63cc87308f0f1e243c350178d06030a392cdc71fb236c2192c7990e4906fe81d81bf0c4a405c17885f70bda18948228b06837f189480b903b037e410431282970c4e237c17782911b8217dc2f68bf3064a096419d50418c4a189c2fb85ed1fb20cf45f9503ba05636420dfc625037e405e81d85c100111cbe30c85330c8906fe0df872f1b8d36f6130839a9093022431286271091364e0fb839090930a4c148802d01b621220dfcdbd06fe0a5c2fb85ed0c561894313904101123f6419e839b03da0bbc0e181bf0522043c1048dab202e364a820c2970c4a189c6e0808b05220b6c6e84dbd86fe410c6de4dc5807a01ba6ded04106493646315839a864b0a5c2f285f70bda36f414c82a11b8a35d41928d91208b098419d4d918c4a2de418e8d90a0870dfc397c3750e5e4106315903f84ce0e6a397cfd9011218bc2f285f70bda189431385f5067a0c945bc8c250c1207b40e181bf021e083c61685310c521e543cb87a50f321cbc3a185190aa6122c27584b7181936463658d909fb307d47ec503d8112189c01b80391b02366408781d7038140ee17080088d9703cc36550398c4a0b8481bc4610b891e8e3d287a31f713dc67b88d46a06b2d3429c8b42a06711ac2e450318c4a1722817c46101c140b62368546a057002417090289fa303240678fd0a05318942e050278f221ada2adc55b09c940963128e0d1f42382a811c625084210ec2138037012d40863c086aea03f36ac6c98d4f203b06140af46678f02199a80ac05d2029406e02d80c31076059a371c7a50dc5406606e8390887718940468fa10842361421d8e48a02f061c4f55015807201aa809c6270bee17b40f8833f072140463c986709ec317843148f610ef1403e8058644a01b180c7dc900b8c523d843d150099f72401e7aa874aa00b39247ff8e5e851b1784146874aa007013405450018f261ae27ffc4691fe11a9e22d86a68cb71c0c061865b0d093ff633f80c29ff71e0437f4ff985620a427fbc6b30e7e1c027fac05d00be37d2353c0870c4a1a9a7f9c02d05293fc626d854a8ca7194c3578fe49fdf38847d08e1c9fb302247ec4fed831219827f5cfa11c953f8e02d80eb03121936061867b0cfe193432986630d1a3f7e035800302bd3f6e04a82e90ce21b363c986cc9fab02347e9c45b01c13f2e3c0868c90771a343c0867e8e1702040418dc08d97021c0ec8fd08d2f1e44344466180d6030c328cfd50cc516463b5869687ff07c41c840098c5a189c31280090e16021c33080b305ba0ffc15c822b05290ffe1788008816719846f58e0304360174004829707fe02cc05e839316b238c21ffc00907fe0bc471843ff8cc237ac701821b0e16021c3288009052e18b431386250bee17d42f682e5058a0ae416c8295004600b441d8dd101023f2c36580ef01d639846b581f11eda0ffc1c880e1067e11742c884df02f53f2e31382d90c4a1c2c0438295004619442268fcf01c207fc73746cb858a01747eb466183e21b2a05ccfd31fae39847e780b88b2301740c181971b7616440f086609eeb07840af46cb8e163e6c6e88f7500120ad471882691ad603ac02c82b11c2a0b0c04180870ca20a5c1c6883d0d960384326844d0d563f5c7f281e11c060cc46dd4f9b83aa214a365c0eb0d960ba27bac70b00120ad471882691ad603ac02c82b11c2a0b0c14b862707220b74701822116b30ba47cd824c96231e4435549f58f261a4a385c00905e21a2e31686270c4a0aec15f808b05b200fa328c0090c5a189c31280c501960bd407982bb057e00fe1128294801302ec70a803f072638c414e8d8d01e602ec70a83931c6200fc14e8d8d010e0a646f5804d015207646d081d51ba219440e280088ca306440c78e69080635aa004c03f017638541c98e31053a363404382991bd6013405481d91b4202b416181f1010604145ac80091b76016c0f0815f0d161a3432886530d2619fc0d680c30a863f3c72c86fb9cde195e227823a80132d642fb85e5007e02ec70a83931c620a746c68087053237ac02680a903b20c9c05682c303e2020c317862d0012150c72c85151cde3db473084410cae12fc37d84db1c9d1bee22783a500be0f6437d864d0cc601cc1fd8d6a8caf083c2a04543884e18947d0843d0876393c7228e6100be11441cf81b11cde11942a3854b0a9a12fc7ba443f8f221bea0d8c45100be0794061867b0cfe1934329871b0dfe11dc29783d8801338c414e8d8d03b2368408282c3010e0a646f5804d010618940048e591f4210ec7278e6100be11440d88e6f03ca06b4209c0c30d261e4c33e41b18c4a1194212803104910026718829d1b1a07646d08105084e0b0c04380830c4a10fc730844f00123f6c73784130e16195c34b81b104e2082451644138106189c209840f04e20e944fa8e4f0416150a004c1ad0d261a5c32886570cfa1c2c0618009081d10fe2138f6d087e39bc7228fcf03ca2c425acc3931c6203bc0758e61080235aa588c3a1035a103c34b876b0e152c3e0618b0f0d05214e3138841811206fa41ec5f70bda018c032833f1f9520ee0fb88488d0f04340bc466182be0934347876b0d610fbe0af806b04e71a243c88662846f1e4c343403f83e202ec70a8627046e2c443128b4904e620f441d803f010617d42f6866110820b4c1c68e311fa639847b68e6f1f9e)) (q (ReplayFast.packedGroup 6 0x40483d84249b8b016404686250a7214c41ec8477073a109c2114023a11e008c2a1c0091c79008e848802301be0b042a182cf1b8a1a9e07580ed1afe1a9c7124dc5a11e1894848808d084a0ea47e781e5010201648454d7380b237147224543a11e3852011d091211e008c83b85428047023401f86250c4e038c07580e501da35cc14a802301c2116c712905f1b11150e847837f1fd642447e781e501020164061867b0f2219bc2a15093806e02622a1c08d010200fc31286271c2a0a4414a8297006208942118deb084e150c01d80991b19424684785151cb1423e312902901be16fa6bfc0eb01ca35fa844c6250b7d40c62339030a10f12fc0c1817aa0f700940704de185c217126edc6270116189416d82950062119c212443980b218943138e0d1ca2022c55c82db01da10e26c7c46118a71894610c2db0b8910e614a8df7044a0b346f080c30076308201fc62501b6037401f85c5212100fe06e80db03e640c47378d8f0c4e41ec06d80dd087203b481881ef1b76398401f8c53098a14cc734856518b900fe0f780db01ba10e4076803f2062398472781f31bb541ee84780db01ba40c40f883571c7941de82b8e149bb717b42fa83eb09c500fe0f981f103de00fc82b85ed0c4e17d41eb84e91bb6363c70a8e3d06ae314c832ce6f099636ea6c7cddb087203b40728da71b1e39626d3cd8d0d4e39826c7c1f31bb635ee28a8e6e9ae7384c6bd8e0f0a2a1a9c706443981ba036c21c9031212110e60f6803f20ae1c2c0ef80dd01b6016421c81ef03e207cc6c78d73018619f43c98693206238546dd8e3d020e0d5c0d946858d0a030a21cc43903e6376c6d34fcd9b7214546d94da79cde14543774d8f9b1e0b2c83b4d8fa0ae3824818908c9b0f423471e4d7381ba036c8188fcf20c91bbe3128fcc887310e46ed81f11c7910e68438ddb0dde07b401f90570e16077c02c908d018619f43c986930d7241ec0f78d830872361c0d58e15001e041408382751b1e0a5c12c86cb1b4e0a846b94d87807e415c0f690629b071c2c83181b3020e36ea21cc1c503da00fc82b870b210e077c02c8ddb211a030c83d84390cfa1e4c35c86ef034e38546c18d8704b2363484482972139422606e80c9019e18bc3168625015202bc00f804f084a11026c3c1c71b41360e0ef803f03da415c38586ef210e376c8468059018641ec0f98e15211210e433e87930d720374067862f0c5a189412c909b212a361c84e82971fa2360c8498446a13b07b401f90570e1609d410e8deaa13700dc0f6803f20ae1c2c84381df00b2376c8468dd6a133109c2105097830a01b26c5c18502c1361e06e80c9019e189421080ab1b0e14546c55095807e415c6ed908d210e07b438581df00a6012c8448d82a1270ea4212508980b2422283ec059006a01ba21ccddb08724244847907d06ae0f5c2f686270bea14b40f784e91b763964265851518a542460f68dd0a11f00fc82b8ddb1c2942361658e148873376c01f905701ba033c31284210872423470a5089a112030a846d0871bb607b401f90570e16077c02c82cb2117030c72290898cf61e4433180591b89421e6ed845920f942161be8f60a1070b2c1ab8011002606cc206827a8ddf1bbc6ed8e308ddf037406d86250b92002471e803f20ae002482781ed007e415c38581df00b2418c0f98e6f1f9e030c340876b0dde0e12840c4cb203541e672784551cb141ce33d80c2a0e30164039504fa0ce0b1c7044feb9c060b3471e4fe19fd639526ebc0c3184319ec3c8866300dd13262648f60807f07bc01f40b99fc2093a01fc03f01ba036c31285c91b7500fe2fb85ed02ba41c483c837f068641ec05c908101ca07cc16681df01b6016401f8e2d1b16062482f904f1fba384a01fc107059a036c06780590c4a189c83983571842093410c821b052a00fc6eb8d7b04020ad2610c1df0d661cfc34881670a6614e41028c20a1030b340ef907f83120fba05cd07120f205742fb85ed06fe0d0c6ed80b920fb07cc73740b980b20b340758ddb20f602040f681df01b6033c83986250c4e02e48318297052141ee0f6906b81ba036c312906aa0e7189c8398beea0f341e406d815d20251dee3cc877b0bc141e606e80db20ef18942e28e3ca0eb08841ab829704e941ce296815d0bda189c2fa85310a722fc45f6850709c541c606d80dd0c4a1714701406b80b201aa837c35707091b3e33386cea0db12fc2a6854080d700ec035506b8b92374282ace1520aa37aa834c05900d9419e16582c31c31419606e80db0c4a17247374fdf80b200f40364ddb81ba036c81843ef80b2376c39f86b3049a003c00283ee9bb7016433586911fbd1afe39f86be807f18943138ddb1c0e022c01f5063a0c6374282ac22520a9418e1ab8e14a0bb078c040905ca0c3089415d47038de61c0a82fc0870c4a189c1578290a0bb0e140d586f10e7e1a6282dc67d0185416670383571c31415e0458ab8a0ab1894313808b055a0a4a829c05901ca025403690518cce19ca827c10702bd41361ab8274a09712342978518a007020c13a4ab98c4a189c55c46e58f321b9233cc7210de619e233bc6bf0e7e19da15ac08701ea0ad48014ab984560b5c14a4a15942a04a40968ab8942b285409889a2a09318a43c287990f2d411e274819909bd1946328806ca0870e941ec50418f4e) (ReplayFast.packedGroup 6 0x1e0434986ff073a12fc07e883d011a1094012802f01c20b3c7088d82907b1144011883d0cfa1e4c38380811cde3964261840f1cd210a41fb8e44907b0e9472c439d87b20e741d2883d1cb11c6e38d8e410a851c6e22883d708e2020401f805903c639047f5846f018619ec3c886630e3612fc8328e5d0306065403680391b411c6e33f87810dfe19f43c986930cf61e4438d866303c6033406984510046020401f80590c4a0f641ce80070022108c03681ad084e060c0e284770a9a085a72ec0d91ca717dc2f68e51867605fa720c0df2051384619d81809b53141c2724da7818620ec0b04d898c4a378269bc0c30cf619fc3c887810cc61bfc7fc83d8834b3db471b402380460694844854293fb0cc41c8483d8c4a1c7604684248d6f20f40704673a0be150a011c1a5004610ee2368542849f00dc1d2842b012e19cc33887810f261bfc38e8da6834b008c0d280ed01d610ec127823a8d57019416880e08477417c11d443b9eda389221ccd890d4e383a13cce150d4e3632127c1a501da376c01141a5804610e4165835704f2101c23281a5049e0e8e3128e110ddd093e04686250046119421283a91f4238fc69b839d0842109c203852d010237d421d905f1c3a088401e805900de198c33287910f261aac35b86f9049e09ec13a83c50aea0a6c1d1443b880e1bba0d2c1a5004609e423284390c4a114421d8e11011a18942328425075200fc2a3842108fe0b2c02c8df91c8200f403786630f221aac7f2443b811a18940118465007e151c210847f1cc10696011803f04f211942a3854d0a9612fc0468625084a0ea41ce8421084e3e8421c82cb03c6020402c80c30cf619fc3c887810cde1c6c37f868d206238fc01e81a51b5227f470e847708760a7404c49fd811a189421283a9004a108431682d11c7a038407a8f76834b09e404686250046119421283a91f4200fc2a38421084e0e742a584bf08720b2c04081e300b2030c33d87910e3619fc3c086ff206238fc01e867d0f26193c337854d044200540d28477204509e621c81e3004600fc13c844d0a9639444fe8e471ffe13446d98e53031639748458e589cbb36cc16583ef1bed27f6011843904f239441ab844f081600fc22685470a9614b401f86250c4e41f426882131eda27f4802818b1cb941f67b68e489ca311542288e5084f309e483e508b8c4a384283dc03f20da152c25f80591c9e41ec268810702c2062c734507d804600fc836854b097e10e416586251b8a16fc83d5005a00a36d283dce4f1ffe36ea6e2c1e301023712836c46908da393a812c0591ff3001c0374279804618947fc82791cb211b47084ff988720b2c04081e300b2030c33f87810d5e3fe47f28df69bfb11b42e2427988720b2c04081e300b2030c33f87810dfe19f43c986b90d2619ec3c8871b0cc60d5c011803f0c4a189c8418dfd1b4e0f642138409085612fc83e88df04f2152c14b80cd08da02b46c64ff988720b2c04081e300b2030c33f87810dfe19f43c986b90d2619ec3c8871b06ae008c8418dfd007e01646d383d9081212fc13d854b044211b47014dfd807e01647fc8ddb88be11b47304da780b20f6483684768873078c01180810c4a189c21c8407011a11942108425084e00c41d48dfd204a376c14982970dde11447228da71ae600f48288098a04b02343128465007e151c2108407204a114423f8e0e9bfb11940468625084a0ea41bf80591bfa2ae46ed8feb211540c602c83d89bfb11940468625084a0e742038059204a37f437f87810cfe030c1609031211939467b68e509bfb00fc02c8ff89b5300fc02c8df51ffe11a46d4854b020e12fc2688161031637f2714c0591c5236bc0c58164a0ab03cc0704ff98a9612fc1ec465781fa038221cc0230872396432b8e1501162ae41bf8feb03c6020401f8059018619ec33f87910f02198c37f8deb1c9e3ffc2348dbb0a96041c25f901a9bd70e94045803f00b2189431383d900de12fc01b803b0a9636346f580df1ff1410e33f87810d5e38540458ab91c060dfc7f5805920aa086c12644398c4a11b421c8e1185be171221cc03f08da152c0f19077184210e48218fff09a2314c6f68e111b56062c1f75043a086391c705844f1b1e3922821c45508a238346c78e5098430b1c1668df0887300fc23681e30102016431280c30cfe1e0437f843920863084705504388da152c25f81e301023ffc6298dc51b5510e601f846d0a9612fc02c90431c1a363c21c507788da417e31282d50b893716083901a8047423c0118e6e8d4f0b3c82f40238046423c84890770a860794040907b05a21a9c83d82d11b8941ee83d82cb212a3712849c48101c137167e782cb00b2030c33f87810dfe19ec3c8871b0cde18947d08e4f1c62371404686251b4e398414e845b2132424a84ac03f1c7a3f3c02c80c30cfe1e0437f867b0f221c6c3128fa11c9e37147305077a11e424483b808d0c4a037c212839d05823e847e781e50102016484a907b0185425633f87810dfe3f3c02c8e4f0a720f6283bd08f20ee150a71ec08d0c4a38f283bd08f2122008c0f2808106ae41dc83dc0e501da369a83bce0304420b2c312808d1f9e0164061867b0cfa19fc3c887930f02198c38d86b90dfe09d483b8e311ae60a741d48d8d087a108a83bc6251f42393c0468fcf007e37147308e3d88b6))) (q (q (ReplayFast.packedGroup 6 0x16403480bb010a030c41d901e919f36cc6cd80830072061433046ff821219f435bc62701be1894069803f038600b414a810f02063f6435b86ef83ce36ea35bd08d01da113402c8e150d67020c061867f0f021a34357c0591b7640746d046839f36363233ec0111ba119ce317862d0112021c0468d75088e19cc6e545c5838600b421cc5f70bda0cf412b4291859a37b213cc0890386008432b42198072425a0d6c46120bd042616a90288177004401f86250c4e372c7068ff30385008e0f381eb1b723f646e74011807e004407180eb01da008c05d8d7f1c4a021c00482e108c21ada05dc3930047004407580bb1c62098405d854300460424059c3570165042600880eb017638c400880e504f202ee05d846120be364205dc01101da039407580231c4a38dc21c835704c202ce2fb85ed0c4e0cec5f74011821200240848011089a3622008c1090012042400880b3007e189431382e1072202ec16181ad206e02046fc8331211636d462f88e7020e078484041ad802202ec161810905c202cc04080590c4a3f94359873f0d06030c0f288e70b8902ee00880b302120b8481c862700b21894707808b157202ec14a8df9052e08641628b58821304246c840118022002400880b3021240e47124011821238c408480b31c4a118484580b3021238942308e1903c634d4011808100b218943138c211be2030c33e867f0f261e0434986b90d1a004470e81ad18a61bfc703905918c238b2008c1091c32078c0598e251b1e004470340b3852202ca353c35717dd0a4622784510dde189422685be835b18947f740b3a11e002484786a70522423c059803f1c9e06b40f181e10d5e0e720d6d08f0a8634e4045908f1fd6020402c80c30cf61e4433180b3119e1bbc037808100b2030c33e87930e0e1a4c0118035000e000c01b840f035a37ac6c68427038a0a5c0584d39a11e3fac69c4291a11e0a44353d0571b0e150c0f1808100b2030c33e87930d2619ec3c8866320ae1a9a148d08f0166393c234839d211e233c7f5854301be034c31286271a720a4414b8deb8102361602c8fd69a73020402c80c30cfa1e4c349867b0f22198c353d08f0d4d233e084908f1c611bfe01f854b09b612fc2688e288d5f3fc46d845c181be1702059c0b3001202cc66a80b30a8602cc35790571b0e020402c80c30cfa1e4c349867b0f22198c353ce1506ae1a9a357c0b3010201647f586af19aa030a357cfeb0cf619fc3c887810cc61abc02c8e0300db01bc002824c8023020402c810920ce030c33f87810dfe19f43c986930cf61e44331826f004600fc3139059119e06cc08180110006041c1ec806d210e36ba059d0891c82335405990571c8200246c38d388d4f008c04080590d4d35ce71684cb1b5d02ce72080b319ab078c2a140b39c8202cc66a826f1a73020402c80c30cfa1e4c349867b0f22198c01181a100de000c2a19063036502ce0598fea99ab18b4084862501be034c31384711c8238541488295044a0afc01883d701020164061867b0cfe1e443c086630dfe33542378deb1cb133563128423087a35ca62fc46108d63922473c46d08c2397a468c54b1b52151a339c42b11cd10ee67d853319a904261308108873b078c0f28e3a82130e4c084423b85e20a42085c2c91fc9042608486730876042471b84610a85042621d8109089a08ec0858fcf1cdd042e226905e8213042421d8ddb03c6020402c905f1fd6030c33f87810dfe1a3401f854b097e0e72084cd8520be380c0f1808100b210ec6c2905f1fd6030c08483d703c6020402c80c30cfa1e4c38386b90d26008c3138e6120861bbc08083570442420c20788d1035e09d42138093038a0a5c0578d8c82133fac727867d0f261ae434981e3004602043138e6f1a72410c1ab8221035e06cc13a8c5f0c7e042c084837d0b0e3d826c2c43b1c823fac70181e301020164061867d0f261ae434980230c4a189c7378d391cc2410c22d8e5906ae31861108c61035e06cc13a871b8b2a18fc0858109210919be0cc8e5088771c6c337843b0ce5360e37e883d8f261c1a38dc71b089a1144227905f0ddd1c6e0f1866f010200fc02c871b0a9612fc82f8feb018619fc3c086ff0d1a0e761ce907a88430234210439d80b20e7238dc66f08da3fac701808103c60164061867d0f261c1c35c867b0f22198c236846908ca0364011871b1c8e20f4812840e8e3702040f18059018619fc3c086ff0cfa1e4c349867b0f22198c011803f0e360d5c0d981030022000c08383d900da421c6dd471b8102078c02c9043018519be38d866f1b0a360c3394d858c4a114c2278fe09b0719bc82f8feb0102078c02c80c30cfa1e4c349867b0f22198c0f180230102016482183570d4f06cc001806e8cdf1c6c3378e3308d6150a337c44d0e36008c040805903c619bc7f580c30d4e19f43c987070d26078c22680cd01a6008c04086ef2086103c1ab8427085210ac0d78e451b1a071402780aa8d4f19ec3c88663204919be0f1844d01be034c04086250c4e119c2358e471bea0b34061867b0cfa1e443c9866f0d261ae4383883d081e001c8418e0b0d4e0a446c28297013120f616680cd01a602042138429085638fc6c286a7009e382c83a80ac8e371c6c82f85430e36417c7f58451004602040d0803f00b217dc2f6862503c6030c33e867f0f26) (ReplayFast.packedGroup 6 0x6160118fd90bee17b41a18fd9034206fc0f68f9b10a6074c13580110c5e18b46ae8d431a7e08240c38d6b13c606b4204844713b9008e6c88261004504260f780e0820300c41ea40c3821a1392059c6810185008e6c8802320d6008c06e905f0a86008c06e905f1cb2008c0f980b30046037482f80db019e189431381a504763852059c1ef00450246080845d01c101a6080803f88be0382011c0230c4e189404582cf0475008e01f802319aa3742011c0691b8e41dc0114069a0ee0e7201fc70b007e04246e88185035e01a400883f31aa501a672c85f70bda0d0c03483d7016603ec1ab86250c4e227c4518bef17e6102c28a8dbb081a041c7018e6f20da08842a584bf1b8a059c347868d0ed61e0432a86bd0d2a005413a81ab006a024414b81c5015236320d7c1090a86042472c8185021237442fb85ed007e0d0c0d2821908be06ba10cc5ed0bea23420d7c3570166189c5f7862f0c5a18943138bf308122fa41fd8440834b0d5c2fb85ed068635ec13c41859c2a04262fb85ed007e0d0c008862f0c5a0b540d68109037e371c6e58d471b82373403080fb030a11ac0708087034a19ca0c2cda3037e165469985ed0c4e17d483b8dc909d2373c2658bed182618fc1a883550a25042616a803f0c4a061481985f70bda0d0c2fa907709d206bc10c8e351c6638ec0848db0843317d42f6907709d206b4313835704f23f3410c8e471caa132c5f642798c4e2fba10cc5f50bda13a4317862d0c4a189c7e685151c962fcc5f68409098e2fa473283f9088106be2fb85ed068600443138d531ee21a9a0c2c1ad05aa17dc2f68343002218bc31686251a9e383403080fb030a11ac0708087118222c40d2c447081222920c2cdab0bda17d483b8e0b09d2384c084c4cb0a2a304a01fc03f04d602ce0088d6a807f417c008803f04d6351a01fc46b08da06140318069002217942fb85ed0c4e02cc01f8e3b1ace0d5c0cb833b02f2040c08689db20ba367c193812916d102ce7fa8e351bee41bc32986ec807f11ac236818500d21c2c2f685f5007e1e4c37e873d0166042420184de8213065c0318e52816714542358ff508da11340d68063002218bc2fb85ed0c56189c6a98d5906ae0e940598c5d0a7615a425f866e816714cc1ec403f8a2a11ac236844d01a603f40d68707007e02cc71b8e33074a103c213842b1b02011c08440b38a2a02ca01fc6b90d2614540088d4b1aa634c4110835704f600fc0d9871b035d0616008826b1a9d042617880ac80d301a416582c91be501a61488e08807f09d40078221036637dc28a8dfe802340ac008803f0c4a189c0348dc70112070c01781091c6a109423385428213004403487251b8e189c044803f0386043c6cc81850212171481e8085034a37cc82b82790a86086412781e91c7611b4845424f80b2198210cc44d21150696042801100d21c946e38627011200fc0e1810f1b32061442981c50212171481e90150cca1e4c338821903d238ec0d28f9b1b0210ac04b4219821201a470c80110e4a371c3138089007e070c0878d99030a171480a86630f221a2433d82c5010a040c02c80c302c2113422b84bf0a9638ea034c06904321894046803f0c4e093c0e1802f084a1adc22d8e60849f19f410cc62508ce16fa034d08f0cfa3f64377908f049e415c33e8627011200fc0e1810f021217147ec908d00d2016410c8db31b36383401c818501061944061844d0745194602c86508433423c12790570cfa189c044803f0386043c08485c51fb2423402c808504321a0c06142199b7619ec3c8866300b208646d0424fa11e19f47ec86ef0212423c7f5867d0c4e022401f81c3021e17147ec883b211e3fac084867d049e19fc341c4570df519fe42480850c4e022401f81c3021e040c2e28fd900b2030c33f87810d1a1a0c0428b588d0701646d7901d1b2d093e3138089007e070c08781031fb21aba05dc0eb00db01640364069a11e042403490570cfa3f642e286ef0cfa189c044803f0386043c7ec908d07ae41e402c80bb049e233c706424f807e3f641eb85ed0bea2344042803f10a607146ed824f0d0502ee33e8627011200fc0e1810f02063f641eb907900b202ec04280c30cfe1e043468dbb20ca362c6d040bb80b238346d98d9b1caa020c0c284cb1b4d01a61eb908f002219f47ec806900461acc35b8dda80d304248478feb0cfa189c044803f0386043c081802d0bda3f642e283d70bea01a4468908f02123fac33e8fd91572189c044803f0386040c2e283d720f202ec473884916b30a5c6c24ab9810a3962473ce211b5e35cc042901a817702ec33e40698c4a189c06f829500d1144e2898f60907737dc6d98d9b030a0fba359c011007e17b42fa88d10045171601f8f9b1afd09e6833904f1c0d04260848543021200fc2e286b305a209e433e46b382123fac2e2803f0c4e19f40448fd9038609e4081810f059e1abe02c8dbb1c2a380c0f38fdd0d5d02ee00880230c4e022401f81c3021e040c7ec80591c2a39bc35780831f9e1a3c3b586810176030a13cc62704f1171635980df01b2042433e8fd90c4e034c01f85c48dff020c80d46b38dfe376c08486ff01be00fc3598e3d1cc11ace008802302123fac06f80d3007e1894313867d1fb2070c0168103021e0a5403480bb81ca1a0a034c44d00b21acc22680df01a6)) (q (ReplayFast.packedGroup 6 0xc943a6857f0bb612924b1c9630e621d3440e8081010a36044878c5f081a12dc1dd85010afe24b42ed893b0a72147a6c0c731010202143cd893a86530bfc1944d7585fe0c9a6b5c61d0679356624884389a9719242b44975892212da46ec50b0849222e1e688ee909b18740b8833c903b24ec6ac894f024221344ba8d4b103a0dec1bb888b11ba183432486270c7a148c29088e711de243c399848b0e4e12a41df89629a973564107894e92eb24ec09086030102021403f8d6a909b24ec6ac894f0242180c040808500fe25e44ba884d1a9635ae2da85c91f6219ec3cd81cf1ad6243a6a5c37d06f220746a5888a92eb18ec31986110102021404185b912ea166c3b187670ec21e1c340876f1aea146a6a5c93b0242053409f890f0fd213f46a54d7f8c92183431e4d7b850a0dc26bac52d0b96188c23884eb0ad1353e6a784a69ae718740b8850509c535660908603010201fc6ac890f1ae613cc27f892d0fd23e2c0a3881d111607241bd8d349ae7184431187851ab2243c34e8121010201fc0e48d6b903a05340a0888b068a1fa26b3c93b1ac714c428d4c5f810202142438c5e9abb1d143c386229ab3048427c8d4b1275354e3088d4f8cfe1e343114d4b810202143cd8d478916350e3998d3f8e4e129a69cc6110c4534d634385e09a67090c1ce4d3184861df266ac6530b693186238855098bf147449d4c5d828212da629c131039d308634482a896b311c455cc50b0ad1239e04080850a4224ec3cd890e91a30a1425e48cfa092188a44fc28506d5214e17f836a90930bec1b0483b844a0a3a3d0c08500fe1e823cfc08501061e7a3dcc6230f0e1d8a3d2c2f107351e8623984328f3f15bc2ce479d8c9218f23cdc48b0a391e6616c83671b251a86040808500fe0724219866f0d411e5e04390548f2b013c055479381da03940758eda807f07cc07f803e8f2300f43c4c0eb00dd011e02380aa8f0316ec22443b38102017416681e3161d0a462bc829087630ecc1d885fe8eff1c0c1ec477d85fa3e7a36ac6d506411de603181fb01c11dd6588810a8ed700dc21790690ecb414404b475f83fa05e23aec3990c791d6e2db84b88213018c084475781ca00dc8344751871603823a7c2d303fe01a2395c1ff0e550e561ca863c8e93054c0ad81111f3d1d1e28184911f811cfe1cf83d88e7b198c838434383f6018c1a1413380aa0f52020c041063a04ca1adc72106b51cde23687168e570b847c346fb8df6042a358c62d0d611c9617d835a8e431b8c2da471b8996059a38bc2e10b8d1c5609c824100651c461d382188e1b12fc10c470b8cb219ac838470783f61c1608681788df71ac431683468df316dc31e46f79f1a160a37acfb10a2d1bce34b81068de316e415d46ef868a1ee21d6c0ff042d09ce139906887570eb41d585fe8ddb41a413981068dd30e5c31e46e18b921a0c2a846df8cfa17221a0c17b0c3a0cea19cc3390be60d02039c05900e506c604081b08db301fc7ed40b980ba02e2366c0531efd1b26041904c8d7b03b423b46b9859a371235bc07f20a51ace2948fa28d5f189c7d2409180ce0242037c05900dd01c602c80708b0718142c141ab810206aa126c05d0499026603f809884ef020c13b41b3810206ca04ac07f01291046042841087b3017c1ec416780b6059a0b0c05b02c1058e02d816282cb016c0b2415f80b6057a207c085081d025e03f8096886311cc21843218c120c82255c607095512a630384a8894f181c253427b810609ea20ac0850829129630384a48b0b18142c2457f8c0a15fa2c0c6050b011aa63c4877c8d4f1e243ad46a58f121d3a2e2c7990b891a8e3cc87108d3b1e6434e46958f2241ca349c7910e091a3e37a86e88d1b1bd436c46898dea1b22343c6f50d491a0e3a487468d031d2439b467f8e921caa33ec7490e2d19ee3a486a28ce71dd43b246718eea1d72337c7750e2919563ba87508b5b1e942d646538f4a1d7a328c7a50ead193e37987208c7f1cfc370462d8ed61b7a2cac7930b2918a63c986f88bcb1e4c35445e18f4218a22e4c79f0c5117163cb86288b6b1e5431445b38f3a18a22d8c79b0c5116be3bf85e08b5b1de42f040158caa00522cac64f0029150e1ab81e305960e12085c05d0215041e083805b1ee9144e04586f6891f022c247441f811a107a058c087016102b604380ac865318341944423811a108a25ec6250b5d095e0328256852b022c14a428b81160a2a147c08b051d12ee0458f5e8527022c149436d8c4e0db225bc60b096d12e631285b282f3018c0bc417f80c605fa0c0c063030102ae04380aa8153021c05440af810e02ba0bec06302f905ee031817a896b182c25e44398c1612e2212c60b0969103630584ba881718942d843e18c4a16d21d1c6250b590c9e306832686571834195436f8c4e0dba1b5c62706d50476044811c837b02240de41bb811206ea0e0c08903810e763068f9486ab01947a740118022359a1a8c0111ac50d0e170902e859307bc03181950d0d0a462bb803284f3018c0f7819702f109d62dd82b884bf1b3435c407381d601ca11dc1f30aba085a10cc06707c1070e39f86f0837f03ac83f41af8c6a0e6a0d2c533166d0616379870c804718ac1cd818504be06140118011034a35aa0d6c02f07a9069616880651fb2022431286270b9210e406e802d0385) (q (ReplayFast.packedGroup 6 0x31c0338061004a005c1ea848508093e9606c80d71f49400e293840c9fff07540554ff9891612926d8cdb10aad3fd603180671f9e138239dc1e71fd514ee39d853a9fe7086c1264ea18bfa17cc2744e799d4210b473c4ff18bf217bc2724fef8ada15fa7f5c2cd07dd198601b86609fcb18443204fe18b76029c225440f874a103a7eec2390b090f1601e9069078a18a43324fdb8cc610fc1ec4e9f80ce018c0308e9f03123c427ecc48909493f3e06c80d50a8d3f360338063092213927d2c5b70b853e8e033806300c23a9474984c71d3d3c3e6c687409dd33ba478749fd80ca018c17e833e8d9317e42fe82328d7f0c141b64699958213cc566467782ae054429484248ceb007c012802b00623d4421c409585ba27f2007c3a9083d000e1ab829d012a06ac001800f0ced025634c85910d7e19d43648005012906ce28a81b28cef0b0c33b4f9b81e607540544f95892e3e1e1db85fe9eff06540bd4f7583ce059a7b8c5070ad236d47ac4f5f8b6619cc2cb4f578ce61cd27a7cf4f1eae267c0968ab49eaf04a40988a109e9f274453c812b174d3c3e3d887cd02621ef2774cee90ff204b44034ee9825604a44344edb80c605ec01380e09da7189c31e4ecb8c26188a763c4911d2f18742ff4e6f8ade15fa734c1f11b5d39962988e650bb6175c2cb8fe70c8139962988d9b1ca939862ed84a10b05397e33e8752886f16cc33784369cbb187426f4e598ade23bc2cb4e558a62145a729c56f0e96194c2cb4e518aea165a724c5bb014e0aea0d6c01b035938f61cd8e1185ca173245fc6a50ee1228e043808b05e2090c15b41cf839e228a45dc37d0b8922d62918e3c916322740988824914b076c3ae485f8ada18147b0482d905a3b2c2148ec6905b10ac2168f0e90030fec21241cf839e2322390cdb10aa5073e41688a51c22200445a88b106ea180c2f086871c92217c0e783750c0616c435288bb1b1622fa0e7c1a706ea08d47cf832b05f2048439082a1039d39261a282130f89391e7aa86429c7b023404385b71c7938561df857e9c23083c45a48ad8cfe12922d7c4a70cfe16ba452c82d025e22b445248a98a56111a452c54d06ea180c4008e151c2222a42e4867f0d06229410487c4914b023404385571c8e14ac45288b1091638cc252842f0852061c7644e47810e02240ee81211c6622c270ac087011214a40ee8209029a1f141a2885e915b20b41ba86031c2a22a42f085b50d0e3ec445881a7209622b42488e471c9207142a68e4f819e392e06282169c93124404380890a0a3b4c0498fc11149391e2758fc1114a024c0e64e458b8e0f8271bc50d096d38564168e3709f23852720c4f9119d38fe3c286229c7b11fc22346d78caa1b5a71dc5210a0225d271bc613117d38d62b785809c6713ec718c48b094d202e4058e310f8204c43e84e31825604a4436480b8f6a1ff4096880a9c53122427884a6825f04bc4644e198b6636fe32f85ca8e43022c04483611b7e1c82707c2f1035d09e63b985b2825f383c451812f100238a470c880106ee09e2460c5b30caa15fa13cc63b0c06034c068808d0116171c20582c9118209e42f0868f06c209c44164e2d8ce61662714c12f1c3b18ec04580871c3938962e3840a9c43402c3214e1d85e20aea70cc1a7116119ae133832a84f30be417d832710bd04be01380cf02f204bc2848180825f22c4067802702f2084c067802703020b244ba8e0f114605e40c18087011209e440081a7115238447748ed31d2e04c409780e5068e41a431fc63f0cd538561ba88ce9c2714c428c4e11915213e445a4e0f804e033c10481789a7f34fc2d84e0d8fd21292467c603119d382e1dd8f8e9c13013c05642318b8a1e9c6f8422f845e08c42ff4e078bfe08c41b84e038e621d0c2a94dff819212126fcc55d0a9137de16681eb1ff9050e0a1832a9beb03d415780ac9be707dc1b381ba9be3185c3214ded81fa37ae0f880e09bb703f46e8c1f301c1373e16782ad1b9b089414547a38f461e0a6e5c3dd006536d60318db49b9315bc2c14dc7885610a475c4dc58b9a370632f878a9b773b040c58eaa9b73410428c4db580ce13826d9c0ff01e63afa04bc0370856025a33bc29d012a19dc8014db18d0617226d7c08b05b203826d5c5b70979369e02a80329b470bd42dd809f0575097e16182e904be400a13bc2c3043a0a6413b4da186ce123a6cfc59906fe09bc1b54d9b8d021eb439a86730b2e36662ea86409b2f076c31e4d93870e0c141b54d919eae19126c7c2d307211c8e6c485330e4636367aa86409b1715b42c04d89891213b42534d878b1a3606328874a9acf1d342c04c5f8aa625fe34187ac827f04fc1934979879200ca4a7c147064d24ee290879c925b1484212415b821e06ea0aac15b00360552218c43112fd243e34e874291df15fc445c6a50ec520762d9865f0b9d1fa633f85c8886325e440e87e9121e10c4275893b01020214293852111de253c2798d63125a1cd4248866f111525e640e87e9121e10c4275808500fe12d425b83bb079a317c47787350cde10d2218c43112c71e1469c48e78a62154a3f4c4310f0a184431184f909fa253c10987e89117021403f8439077610d2351c2ff06e110c63988081010a10c44738d67129d10c64bc87310d4620740428963129e36044878c5f081a0eec218888a9b0b) (ReplayFast.packedGroup 6 0x41d6066871c8f731ee472850738c3214e4807506f868a28da836c71d08b6112a835c345147d35766ae855299a314cc66850678ec61a947375065821e0542831c6030c0a2f6a82fc0dd02f14176016802f052a037c38e5059805a1972814c4970065409625584a5063a398280fc17120a5351e6a38bd2a0270a342c14fe18cfe1d4a4b3cba312ce2eaa6f6cded0e653eee2fc85ef09bd3dfe19e8ed183ea3b1e08a81bc9bf3177c2534df781de0b1c7eb4ded8e4e0c6c2534d439296122c27c8d429a8f39945e44d0b86fe33560d0836c984334d40e848c18ada23025c4cd47129528563b089838ede172a4b5c6170c81259e7328ba492c70b3483f49578a6214cc65049538a62342a4a5c48b1ca9250e24c85fe927f14e466e49379a4614c4687491589f212aa424c3731091133617a82be82bb0574266435b85f60d6a488c6030c0e2eba483c1ed01c124061b9837b153123ce27988188f7318443dc48eb8b8a258a445ca7f06ee2e3242ac88b0b01211e17882be908708ac16b8294907f043c0ac483589e62832418c3cf0895207e1b9837b152d20662998fc290132e241bb8a788ff713e42768bbc8fef13e427d89d880070b1c0014715848e1c5236cc0e70db1196e22c865a8f9f185c2c547a180ba37da391c6190e4506fe16281be8ed70ddc7dd47198b72407a0d9c1e503651c4e3058ec68e1f0b4c6f646df83e637e2360c1e702bd1a86074876a8cfb148446e466f83f240922a2ce3b1fe9147e2958fe0897707bc7bf409583f60252219c2df04ad009631280d700c6009406c871d00ca404c01142a986e61a820e6c2d7097507260e681c912d6147c2dc8855047201fc041885506f20aa434486090bc1073628f81c90a8a260c418808500fe25ac3cf87670cfa10d421983bf08e224543378957039a14c44a146a18102020c424466f8c7618cc55c459b85b603822a2c1c90a5a07364c18081010a25ac3cf87670d02146c4a141c98a3e0204042859b039214b42a281cd0a3624fa287c4730aa107362cd8831010201fc39a87390cde1a1c3d086c1041e143c0e6881e8a8b072428f86a10b7214b4040808506f215143878fb10a3620fa2a2c59b0ff616e4418808500fe10d42a283bf10691a8628f86090dbe147c2cd88310f421b04107851f1062072403f8085086a166c3d086c10a8a084c2dc842702aa085405787131e9e0efc40481290f9d1516042807f106210d41dd859b0f421b042dc863b0102020c28584b5125a07cc36590291da2169476741c98a3e166c0e486c10b3620c43d0866f0e1e3ec404080850a8a16e46b1893e8a8b18242a283790b65151604080851ac620fa287c37b06f2207c2dc87f68393147c2cd88310c7618cc040808500fe143c2b4847101fe0814107821308661c6434386a11086072440f837b03990726042807f106211c421987190d121a1c213863b0102020c2dc80af0a8a04840e488190fee1f8e1bc87b384720aa22a2c081010a01fc25b84b5023a151476846a1884e147c24d81550d4216e40578713025a04c43d94713810a01fc0418eb30b4a3af2350c81f142a1a82287c59b0a16210c389850f12e20d143f147fb8ff6211a389c4eb10621824042807f077e10d4389866f0d4a1c9c25584a51cc20c7c2d94843810201fc04189110b7220d4483837904720aa4363867b041e073440447fb8b72259a360c8310c76021403f808312a616e4421894b06f208e415486c10d8e3ec433e843507760efc48087fb084a14344ae83450fb91fee0408085126d166e418863b0102021403f859b06f61fec3b187670f0e19f434087a1086a10cc1dd847111e623ac1df8c21120233542128937890e147449b4cd589d634e44ae4c218c7618cc2b4820f09d634e441148f38ff614b404080850ece19cc34087ab0a3614b47f2894691d72064107894a8b370214041859b0c123352418c8310c1223ac2dd85b7108e259c1bc8cd50ff521d63cf823906f230843b448318c12416441885b90b7621d447950598c1201fc041823906f2214636282a89063182441885b710a221d63cf856f0ec619cc3528874a0ab0c1419d4895825a38a243ac5b306321602413c6a50b011fee04280830b35147e441889510fa181428f87670f3e22442dc88270b92083c1be87fa90d73974164451f8a3e219c44a887d0c76021403f867d0d02415228fc89510fa21d482c886b0a1618ec3198081010a16dc7e0847f1106224424385690f3e14b43b386810a3d416604080850f361cd43399059010202143cd87350cde01fc21a83bf1105225643a8081010a225439a8d62912b225433786730f42416643385b711061e7c44850578a06109282ac435010202141dd83bf10d6142c21284870a3a21d2829c50909c1414619c88c4a09f17f419f504d85fe0db2824c46705b616ac2e1504383fe151a820c05102b140f61df8dc8a0730dec1be8af8a06f148425b4e7f832239fa35bccc9077e326210dc0370d6d03c610d82cd0499011e07880469f8718447e18640a0630dc41c845138456144a814c1d3023940962328546a04716dc2bb841b0745170601c80eb20d116fe2e085bea03f0a1415c4d878ada361c6c54ee5809e02a2740ce8103123b9280ec4f109ea13dc65d465b8102017c26181e50cb61cfa80ad01511fe13cc47d501589f213bc490500581b2))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc6138d9304de34342cc896a854744cc399919b22b245541518c24943713cc27f8a1aa3433724204874b1f62146a8cfc50312e94676120824700650a8e27c86110545466e8aa8c0d0e66466c27f8e2ca337455409f89de9c5b18448c091948e6b0c1461c47338e66330c3038b5d1a32341c39a8bdb06f216d47d88e130342426c61c4735a2aa30e2399c7350e660c1461847338e6a2d5c3998bd306f2348c30285c50b6a1e9c3298d9f1a3d1cd68cd8e2d0e6a0c14585473596ca2d348ce81a11c261cd434086730f5a367c5b0519da1362c2a716d19b0e6618147168be51a1e0de42da8fb11c26068484d8c409c5b15bc8ce916b213606846c9826f1792384c7168734a33b45ac5be4fbf8c3a3efa399c7331a4a348c14f8b568e6745543998b0aa2ab0bfc09f91231fcd1cce620919b05fe04fc8ce839d0d5e068470987330e4e45544f7519d853e34428cdcb3523362ebc8b58ccca3370bfc891813f18223f9e6c983870a26439c30e913a8b333f9c2cc516da1721e12151d16d23290a7e302829f0b8a16d483d876f0ca6173414c917a853f0a8c3b7874d0ec238d414f917aa0cf419c8bd51978c0a465c8ccc3791615465e2e486812096309a8cac6231eba38d28c9c4fd09de287237ac6f50e954646723876ca31f2efc1bc8b44a31b186424685391b721912891c02d2245462e296900e968f2f041bc8b4698bf317c3225189978a0de45a45187834a0de48984f4da2f63f9c3234d999b321662701c4f51c063d328c2c53106d60dc41bf81a1201e460e2eb8518a30308d47cf50b586fe42d2151c56f0b9a0a6c151885590aa45ea8bfc6191e1f3c3c2a94cd78a6214cc66b41a58a6206928bec5310a66286a8bdc56f0b31381e3138e0721bd45e67c68e6ea2ef0a8c2e651758b6615bc716517387b60ee28b8c3cd2225424e23c9092a2df1e6c7abcf570b2d45b611a839ca2d718148585169876208628b3c60520f53f861df8ff91fc216128b2c4e309ca11a42a35163892e0f741dc516185fe04fa8aad1551c65457e2328420a2bb125c2ff515b88b610828acc53109160bfc27c91590e661ea47098fb903420dfc82651598e4e451e8aa84a692cf2e445d18bab0812259a7b1cf63228d455e7d88518a2ab04841935153a17a384a8a8c7330e4e3fe28a7c53312d51dde3418776a29b102472850bd8d0242f28a5c6510ed945262e287a70c8d06ae2e58dc11d9500560d585910029451e2458518a28b077407980ac9bdb122c27c8ded1c27122c70951438c26302a7b4c2c91ed145063978c1ea27f447c1b5513d80c601840cf513ba1360e1c0da817b067138262988bc4840f14a40a082071c1207725d8cbc909e62ec289cc52909d612d40a0912d17a62ef427a89d8a26f15d42cc513585fe44ce0a68326a26314cc2988bb0a25f2efc5d98b95179e442620491089cab102472a512da256273c27b8bb2a25713fc27989ca9a8f2f945e48b9f0812351a894c36d06de022c88f5127938213d45a151258112022c1b75123836e437a890cb4d20962d0a88fc30b061a00ca82fc089010e07727d0cfa10842417c274506da0da112288ec34513d5415e248852920ad446e2048e64a233124482b4d9f8aea367c6f85117a016190285ac26f216944561a28a2ca22714a40a0850d096944463088faaa0ab0e1c82a510fa01625aa886c4870849435e29c8fe49cab16d47d885b30ce614c46b18e550342176c2eb859d201e09bc86b510b868a278a884c48d0a72366c28b5107868a279228ec1a10a39439e18290e6a20b186432151038b2e17543215101870e397e6c9861d1cbd43fe11c8f8ea1fb14cc2a94a3796a6345411c8345185a28dc1c38d930a260ce40b88cdf1a3643ee2b68d8b0e9619547aa86510f1625ac3e784c31d9543e61d48422a1ef16d46c6c6170a66363287ac53112d543ce0d0909aa1e3074c0de50d98c4e4362877c37904724342668c53119a143b67d790eb8bba0c82874c37914d1439e72f836aa1cb012c07a80a8a1c714e42988ce291df15bc4778e50a1c3149c05183d30895437e1b8836d05b20a3a4f3c34513cd43761bd837914c1436e7ae8622a19b177c86650d9860a1c4a86bc37f06dd435629c8cdaa1a717ec1b550d18b6243367d786a5064243342c150cf87761032866c3bb02421032865c7630d4e1632685cd0b1f7143267288fe71be1431e14790c587160daa7d4c48d165122b67d48d388ea722b43a94fbd8a563ef2861c3790b9143061df8e0ca17f04841904f678c4e3d9a85ec7ad12d542ee2e48f610cfe0c5425350b9877e3612858c379216142de04981d0a16b06841b750b389f230a2858c23920f542be07980a8a12342443a950ad8a661902855c3d70b1542a627c8bcc9c1b181c70648958c0e22542e450a79b260e1c72f4df99bf20c82852c61d02e2138a851c08f03a1225633f88949cbf144c82a4435886a397c2c150a1809a02c27c3c3b51f0d427e2d986731ca1427627784f919b5426e182838706d942662f080930d0e0742428c09310a1425e02680aaa12b03dc05550918cfe12aa847c3b70af542363f484aaa11734642768cea9fb30efc7ec50898a661c82843c3a9080942162778abea107184430b8d26a10313bc66f507d86d607dc0de507b8ade41e67c68580a0ef029415d4f5f8ade3d7a435c86b09c1) (ReplayFast.packedGroup 6 0x34a44468ce71f1641aa446c015020a2d6c3f78bd706f2340c69486030a5e28da3f7d135040f00540828207220230d2103c015020a34a465f860316b6339c2998207060a340c8ac87ef17ad081e00a8c35020b00541038105060a0bfc1048732840f22341c38e5f111a364c2898207224641542f885290b5e44ea446c891040e041400a888d1f161cca446c891020a00544464891a266081a39ac4f30e69081e1039101020a005444884f91811224661185311eba3022399c9e716e9081e08280150e66081c8aa8cd121360684301889112f226142e28a370f0a3b2c672498586f237b45964979974e454c5ea4891968e443c6804207802a0414103888d99a2180c6118b751606305c3f7c379146d081e00a820702091fb62998c168e6b13fc50f4733a13a0a8e2798ca4840f30248ac8c22820b005439a801516ba04145ed83790c12341c29885c50b6616d43d386731f6246141378d98820b0bfc50d401585460c1400a8c2d002a0a8c1828b5322d62c0200ac2a3061a0c2c2fe8207002a14a408284eb096e10940a0814b0e6613fc1e487ed0fde447a399c989130a25e2082c2a3040e1ccc44683050209223610382a3060a3102399c20705460bfc5f28d0905fe30145e245af828238da00ac20705460c14399801509f23032082d0bd160d005615182070e6600541828b070c220de4467401585461ccc103861105fe0be430281c5069e22444468bab178a38242458d390f0a1e0c19287310ef636147aa84a71c2615c42b983c11f7204140f180148b3345b469c420785460c1417c85fd0b32081c5a98b310b5e3e2c5164b318b320a8c1828b3109f22bf414f8c0e96632d4c2cc82a3060a45ac5984b5385460bfc1828ae505460c1417f829f16f523be8af8fa0840f1664151830505f217f44778b530b5e33541038b4899ab2cdc279918896a723bc1518599060a45ac5948b3196922bfa477c2a305fe44c42cc90b11f8516be294856f0c0a43ba2ccc2a3060a2c2c30282a305f20bfc182856f0e6617f45be852921dd0a8e15188ef0b5e16646918b311f1641ba598c8ef054616643028cdf16a60de467d8539146d16662cc91010b5e16647c58b310546441c4774599966215bc15188ef19aa364c137851320aa183c6878b39168a14e42cc86409a1f2cc447782a319aa364c137823910ab15bc42a4cd58412441a598c2a3166244046184b31854633fc4778b570472438c68f8d8b200e25aa51bc48d0b9241cc340837f19aa14622d7c8ef05461ccc51b85af0e6623bc1518d0f22d62cc2687cf531a1e13bc14f8b389a1f15bc5958ca3195e08e429c8581200e3f922d7c73311de0a8c2d74b31a2022c022d7c6110ade181459885af1a1e122c85d4d0fa1a22d122d7c30f06220c6c8c7848b0b5d2cc630890d1165523be1518d0f11de44cc5e748ef9a1e14a41518e55177e2cc42758e2d092210941dd8bcd0e8e23bc2048b949c5b44e41e6912e9663343c1518e551662448c77f8f8b1c593bfe5df8bb30a723f0a72ad1331a1f0a8c6878bcf22aa30b2687cd0f05462bc414f8bd09c5b3f9c5b94d0f96620a8c687813f1c5a3e7c11a8e350e963d543298d9f196a13f414f8a389c5b2cac27e89b69a1f38b45984c138a72304a5d8c3bb22192cfe1e5840c96630a8c5e98a1ba2661cca151cd0f14360a8c5d884f309fe13e472a85311dfe2cfc4de8f8b16613bfe308860504720de480785b10b920dfc352868106da068428c85db0b0139566878bb109f213fc1518a1b22d6081c72a8f8b22022bf272ad1011355081e29884ff09e6181459485411366444c0a091710776081c1e48b21084606842048e5523420c7c77f50cd8242466a85ec60506f223aa516c34513550a8e68782a3176213cc27f84f9145a2ee44ea8f8b175528b650d8d0f05462ec427984ff09f228b427590b1217a3e2c14f8baca17b272429484910e8e10944e383bb081223bc4e950b1841244aa7aecd391a17122c6094d09a2022de2609c7850f061cc47aa8d0b0a3130166028ecb17b930165dc87850e62412c8798b789763286c6878b498a623f0a516caed15d63e2c4d44a1b9a1e181450d8b491f162ec460284ff136a42c45164c0597622d2450d8f8b1a1e445450d9101176245046874bb1943644041518b709693286c6878b4909f244046024b4994362d248808c249693286c8808d0f0c220a8c85e8ba309f22f1469c87850f061d847aa8d9f1785286e68782a3219a14a45d88b4909d613cc50d8141096e304c2f890a6969344845a48d09047215b47658f5d0b01462661291418c2242f68688afe97632ec485e50cd9a1e0a8c3028ca1219a45048c488eaa2833284890c61121a206947e150d184724652866cca1217b44c47e14ca189e613e46504b2989e613e459448278bba209a687c2a30e66343c85e91010c16124429486050a622df486881a1161608e41bc85b10b921a048668518a1a318141b683711c0e0dfc137860f0c8a403c3d383790ec245ec5b250bd9a1e1ccc29482a30c0a45046c9909b0a26068482a85f10a6242f48cb86812242146411c83790bb6177c86851978f5a17241bc896b16c142f62988bbd17c242f48255141854645040d08b7d232e307a8a0c60506da0dfc8a087a70b8a46645be50cd8bb643328cdc3bb0969343e6879101184d343e6878cd90ade)) (q (ReplayFast.packedGroup 6 0x18148ba48cd8e9a0c942e28585063e12a2459c03f08ba137a44cc28704fa0052439c1ed011203fc7e9486180b2375a424c4590e7d0b5e04582d701c11fe622a83a507b11c6e0f4871a8e5f452c2c546e58ff21cbc372861501ae13ac032806310c20ce41bf884901ad21864598d5c909313ac29987a28ff31cbc37284eb115644cc3a0c37f1f891cbe49886e509d6035c03280631092154c3a08f550e5e0dfc82846e581ae018c03086e5033e1fe449887f309ea3a023fcc06300c2067c3fc87d309fe3a023fcc06300c2067c2798e8112423f0a372c021002e234c43489350dca21bc498891f02420194031834511561f4c19c905502820dfc466880d1f721dac34e87a68dcb24d406c80d50a9221a406b806500c600847d187f910c2251443987f3028220840de86e51132131c78f81a7118a4154470489980c63c140d388e121362312439c4f503123c5a430c0d709e63f0a3fccfa301ae018c44c84f31e2e217443087f90282256a430c87301aa00840e281bd1e3e069c84d886090d331744348f1311fe187c687913298bb3c4c74f80d711fe180c434860f0be2019403184eb09e613fc80a87d318ba20341bd88ab06720dfc8074c5d8a523172899c06500c60ce2897c2391b153d260d3904a8b5f14a42d74f2d868a1f0a1aec2fb06e60d72789c86912693c462c985c29d3f035c434886f0a6623fc279806500c61e8c1bf833910b9256e0c487bc91ff23fc44c493581ae14cc298891e924314cc3e948ff90d2182406b806500c62124462833906fe0e1c47083730c1e403a424c53312611b962998e9f0a66019c03280631e223cb4462833906960dfc1c386db0e5e238434b8b110f4e041c08586e5109122ce29988aa90d3187446288690c3a217406c83450f8614147c98db490d3035c03180610042005c45988ff113221a427c89210f7a055c740492180c61e3e0308021002e1e3a47fc8b311fe187403180610042005c3c787c291ff0d1430e88c491a70564104815691671874462861d10ba18741a285090f85035e06b892111a6187445948d391a617f40328063067e22ca3c7c78f033d234e4ad80d71242019c03184e509d213ac43dc52d1f8520466c5837d1f191f6e2818fcc8da318744fe40d791660194031833906fe1b444ad84bf01b203542a480d901ae019c7e285c7098a131c7a446d180ca018c459833906fe1b442758fc512b51b4606c806700ca018c36888b306721c5c78946d1897e256c06c80d500c61b443ed84f70a923c5c29c89348da3256c30a84bf00c601840cf81210da223fc80a84891a9d1e3e10481588da3018c030819f0242051c0a0887b10220dec459895b0c2a0194031806106720e1c1bf839311a609b417d823506421b443468f550f1e19142618d38a2571d343b08d8b224f45ec11a826f0571448e05582bea2430b941cd511591a20a1486948d18b722342831c4bf202a2464276895a9b0f185c6c34781814e1e0225dc60920c5111608684ba8887111431d844285eb18142e242ed85ea0bb4070510f825634fa886c61509ee188a883c303064d40be07f902ea2030ddc2e2469f891604ac253869f0ed543fe16a8ddaa1df01ec0b88509033d1e8e3d18d38a1a30afc15e82ed0529026e04d84cca193021c0468448a177135c4a150b182d20cfa852c171214a17f46b550738be217cc08f400381ce000a837c25304652d6e3088b5aa0d7122c2544cff83da1972513d0e3144e33fa82cc033036e44a27f3c49707713ea60b5811e9f4318748ae4f89a2a2252a7aec4ff18e93cce8938b569e4b10248644f238112022c1b84ee1a0b20a2a74bc08d1d2d3b760ff836c9dab3b547998edd05423c9276cc29d1dc13b5676a8299054a3b6276aced5053a3c8a793cf271dbe0a9479e41f583ea05ea748c22505253a06740818f030e3a4277fc1f5022a05e266cc1f70cb92cc666c8b3119e53a5e1d480329cbf0de41b98b128e4b0dcc3924e5585b20a5271bc5fd064d38b619f833b03f605ea673cce70c8922460648890922318244884b5b8c322d6a09fc5fb0bde3fc409f832709be07f409c81789bdb0bf474b434186820ce26dcc33f023217fa4a1c61d1285364609c80329a2b0c0418180329a1f184469c837f1b21135e1838d0e899f135c26785fe9a1f0c240194a278a6633624abc957144d34262948f51006604ec25b4d038c8e37c468685311a3d22a605388a89a0305c419c4cfb8bfa0cea5f5c4f917d5339e30b8c3e995f273429c89ca944f328c29c8cae943b45f451385391439044608881130bfd2616308898499bf0c2419d47818a561e023a8c3890ea1335604d82f5057530d61bc90fe980b13dc50b4a2d804e28b241dc83b10a51d7e272875f09bd2f5629283cd08fe3f0425a849317aa18cc0ec844a97ab14942b481d91f12110a5adc61719e12d4e5b0823917c12d1e2b78596966310246434b07a33a3e7a51bcdc51a7128b600c815720bd260e3a689829437083c00a49e7a2ae16d24c2c619183d25e630c8539091a36e43204891819a152a146c28d1b1522362458fa88fdf0d1451942078a5212da082ca3309ee336a00ac015020a1fbc00a81051a2a2d3c68c8603040e2f2c1bc85c50b661e9c3398d9f1a251fbe1828c28840f005408291551851041600a8105040e0c1461a4207802a04143f78bd7040e) (ReplayFast.packedGroup 6 0x2a0237ac3430c16183443786f5116706444e4486f8c1606444cc46f58686182c09489de879f182c306899b23a213f4558812917410d0e275812100f608240cf821123ae0f3c1a186f50c6218dc130825d06aa0e6c15c82dd0ef246c412b46f5879e0d0c09084eb00f6067c31883311b790f3e09084eb00f6084c0cf8209235e43bc8d38abe868713ac03d820923ae084c2f385e30c6218dc30685e906860bbc1cd826d06fe0e3416c82e1046a12f41e784df0a5a1bd4251886f09f20a9c8db8131179a2a645e8486fa3aa16143a58f5519cd1bd630586f51986251466446f58dea182c60446f58c22182c32287a70e9a38d460643cf8c62182c8d28abf23a246a427c8a9919490d0e275807b02420824437819f03de475c10882130bc618c42f480e1079e0e6c1a1840507761bd423284df11651bd603d83cf04da18c41cd807b09d6475c0908209033e084c1088343080a01541dd823506fe21bc0f785e70bc618dc30685e91d8e22cc87784df02d60e44296872b1f4e0e8c01983c712ce2b2c27c82a7236e04c45ca8bcf0dea2efa565c60d1a8e04c456549678c1618344b38e57239e0dec55e4e57994246d41bd900c99430c6c7c748b38c1618043068abf23a246a427c8ab1194a2e841bd88c0868713ac43781ef01c2179c30586370686424c459845b07462afc8e884f9194232a488d8c72879f0484275807b04220824437819f03de03848eb82130bce178c2f5860b0c6e0bc41c9833b079e40bc459845b07463b721e7c4eb0242067c43781ef01c246c40c186390c1618dc2028e57079e0f1c0548f91088e05ac20c8edda34a2afc8e884f91652329414f8ca89caf21bc0f780e10bc6182c2f481ad0302137c76e84651ad200e40388e570cc546c60f786390bc6182c31b85e9003a00b401880a90302137c4598465236210128ebc12109d601ec108819f03de18c48eb826107360cc416e91af04ae1de401683df0301475e2758213041221bc30586010c1a475c55f91d1235213e45588ca517420dec8ecc56d063a41e28ebc3e7024213ac03d8211033e07bc31890ef07be46bc07082ef073609b438b82350c62182c72184a31816302454c8c0ea39f182c8e78ccc887b10f41ea4e57887e39343fc8e56a3ab18345ed813115b1474e30085b2a3a318348e84d0f8ada343a437d1b310dd2b2e3058ae315b22b2c55e86f5155d47465de860b195a04c456251cf8c16180483d8cc2916747348d985e30bd222cc0704931a02a24c28e6c5e30bd207cc0f784e2a39714f47b851c9996a13fc50951c78c1618345d78a1902522af28e2c4f909fa28d28e1cabd025a2a028e0c1210c72182c306905f101546fe27c84fd147146f60bc91bb805a095a8dcc4f9157546de30684f902622f2a8dac60b156a13e456648b1824218e4305860d20be22c448e51af8bd646ba8d9c5e30bd2018c03384e4a363111c1ea51af9e4604ba8d6c4fd143d46ae0968a4e941b29240968be09337182c30689cb133604c450651a98c1618345618bb70262329a8d3c60b126613e447e51a58c163d4c67a4abf8c16183455f8bb30262328a437c60b0c1a23ec406813110dd0d8617d827106c1468e32190071c694686172891e876b0ed438e519b822200ca8ccc60b06760cfc0fd8db90e2605ea8cbcd851c7d43fe07c8216a17742ec0194edd88da43fa0fcc1f91db90ba6174806aa31f124430e817109c946262988fe4a30b18ec15d46c38a521b0a6b9c4911ae51bd6245856f077e15fc20486f4a30738ec290850122fb014c212517582e2067a8b6c5290819457e30b8faaa2bb33c452484f1199133ee2f88cfaa2070394037500b85b60a522e9d15d0ce6165c88185d3201545763d585b30ba2190a8acc5311eaa3ec48c18640a2af149c25a51558c0e17128a9c97310b608e444e5151805a05428a5c22f05150ba636782e884bf142c81b421d843a0a6412f4f6b83fa3daa157c2b5055e08ca0fac11503e945066898cbd09f2349a89dc463075e086289cc2fd00a20c9a89ac2f1073618cc15c45358a6a1902899c10d02f9449e0a3832aa24314bc2a94fd780aa04041244fd39a2a00cc09a83269aa712242778d53094d3e8e30288cf0baa41e2789c1470a1a10e274fce9f136e13e44d84f05966a2d5c27d89c09d3f13fc27e8b2a9c7b3f946184ad5930638d2569c37f0ede38f2358c0f10d620d22407c76f0f4e17344078642959f0e341cd4a99928a2a64407c37f22410a9e153880f14ee08d45668ad5159e361c4a290fb04960dfc55f8a8b0c3a0bf419d4a999b1622fc2e64a5f86ea0bd2409c5270895203e1538ad5068a2a2c4ce8acf046a203c3d3874d1b162b32407c25d046a37c41bf8d01157e43ec56646c39ea21092153cad50c062b3440782e505e2297c545877d14ee08e440983791b2609bc15386c30d4a362c567481394be2b4c54c88131bef1dbc2e6481386ea1712407cacd15a6203c545826d1d3e2b541a28df6901f2b543088813101e092c5458acf0ada361c2c686710d4e1eac3b8896b1be2172c2e681eb058e248411c8e9f8efa29da6fbc07b1339375e22981eb1bed343e2bf874b1eaa19446f8858d06fe092c19d4c5d8ce21eaa50ac2f10e31256e24c84e4928b37c48038d8a924303bc2298fd6923f15bc32a8673224e160247fca150b2d238602a8e9691a7))) (q (q (ReplayFast.packedGroup 6 0x3bc01d806f0cc62c447748eb120f70b147f94ee99d6a03bc01d806f0cc610fc2268ec508da119c7618ebd010a1fe425f84cb09863aac7608199237a07d41988ead1d6e078c7744edb84c63ac21d9c26b1d6903e625f91a507663aac0f780f88767131c83d40f981f2065c0fa8edb1d5a0b5417082db05be100475a8eb71d663ac475f80ef04420eca8d2c46d1d86130c83dc4031d81411e076806ea08b0e4c75b43b588ca0ed21f7ceab1b760fba4cec999133a13e44d350139f3e3ed402881529a07190c3088d029efb13f427f8cb29e0b15b42c74e9f9d3e3c1226ec4dd0bfd3d7e26b8d6a82ef05dc7abc61d09c53bfe77f8f5714b204b45284f57825204ac5754eff9362263c09889a89dfb14ac22046ed807a1bb2776ceed1dfa10b475f4eed885e10a475e4ee9858e218221ec04b02b1013e027860b08793b760298158887b0ea421e41018c1600740804ed793422adc0968a7a83772dcc58082391851046e08d81ba9d8f0534481482f905e218c1ba8828924704c425449038a52417a47ec8fd09de13e449148fd91fa13cc4814e5b88e6155a722c379012604c40e84e39891213bc2534de9891604ac25348df84e20234043808b0112024c76b8ecf0812069c46f47df868a1f7a6dec4731ef920be1b98379105d0876077821c9a6b34d43b54db781a2033c1c886fc9b63021c04586f09a8f0eec88c451788123d5c28b4d4585420a7477648a38c0a3d7a0e7c6a31146073a687c8bb0f4d25de35181ce927b0bc40e748f192a225dc49e911b11e122c60458d928e1f034c068808d0116391237ec087011644940e782f10f4a18cc15d46a3811602243514475826e05ac282819e862b436c73742e78896111c1dd84071cb108de142871903630af407a80aa831f0efc7374041862a182c3068041046e22c46a38db71a1e1bf45d789d9030e063c0958a810362396c2018d5e836318c4306820f17a611d423981b1239a358407c870f073506c63068b9f0c7218dc1f8840307ee35446a08d571aaa147c22584d3073e2be40ea8d6505ce35140d88bc88dfb0c5411b8db71b7a0c6c300820f0dfa396c2018d5f031e36c451d46fd846e36dc6de8201041a083c0208631073638e418a8d47063a0c6c68788b10bce180431b870f07e2100c1fb86fd1d8e290c6f4907b149a10640708e6905c212f2763c6310736063c6b48e5788ce1c5a71cc60b0fe604b448c46fd846e36dc68786390c6e11046f4818f1aaa356c37e8d569bd328ec2398a0a8e1f178c2f491b30e1d36f68e3812d0262269a6dbcd470a120c5402082371a8e22c431891cd2366399c108839b05c21cac070846b1335351e11b860d177a0c7418d8ceb19e2362c32a91d2916722cc5d746fd88a21834021839f07b21bf43148429173e282c09683c29a1f182c3068be72356333a650cd8b0b1a08d4125826c9337178c2f4904692cf17ac31b808b010e3c8c15d81ce8e1f399c170872b01c20f7c26f423780820c5411b46ab8a62273211bc6310e820e6a0bfc393067501061c9804102fe0c5411b81990d560c741338de48d57178c2f5860d208a2dba11bc5e30bd6183419e8b6f0bd6178c19e817f0c16300c0988209151105fe2f185eb072605fc19e89e1030e063c1358d4082ff08dc06e817f02f6178c1308cde846f470407e85e3046e018c0f7870f02f605fc3558cde846f470407e85e30bd6182c30682370d560cfc5b78c03025a278211bc3150c160804102899b0a22061c6db404181fa0c542f185eb0bd209ac1338261194247044b3839306760bbc0208109046e376c673c3f109d108de305860d114e1f0c096885c8083328413085e30bd60c54135826712ce0e4c19d82ef05e2470407e85e901b2037455f83f107ee085c0e28ce708ca119c2748179020635a401c818f00e2199411b80411bd1339e07e80dd042e178c2f5833b024218e431b844119ce343c0c3818f1a81343e300860d138627bc18d88ea99cf18e477f8179003645124b3ce5b1bf635846f2818f12cd3286130826704d60c540c185091cb637ec6b08de512cf03b40358663162203c41c98e3891670efc5cf43cf87be13921a1c0ed01d6388a18ac4eb0c72178c31885e906860c5445984a3079e04b44b384f919ce328450f8a3309be0fb42b44ca191660d0c18a84a319420f3a673c8b306860c5425183cf0a5a04b42518ce7147a328618e8ca099cf18044b587a7063617124b3ca43144a29242b6857f0e963d544b38acb8a5a25aa4b3ca430ada15fc3a5865109d6178c2f484df07ae1f3a1e7c4eb0bc618342f48967177a2f6c5f0856d0c2e15fc3a58f550ca225ac1e7858a92cf18343fb84fd041e273a459c3430c16183445981910686182c3008a11142621be18d91d88deb0a146c943cf87ae14b426f431583220f3c1a1860b0c1a3d3c2f185eb062a27244ec84a313a61884687449f863a362a18ac3430c160c54098860d1e9e284c318860b063a2a6450b43158c1618347a786011332269c4c884a3093e2684309856d063a0c5480943cf86860f3c37a886f12ce04c44c9496790de128c305860d1dd23d3c8e087f71322273c3188205042a2afc4b382ef0735259e1028215157e179c30086370c1a259c16c8389097a27144ea837722f12afe31c8631239603824b3c6390c621cac1708f7090df183427e812d0256) (ReplayFast.packedGroup 6 0x16ac38e40fb80ba3aac05a81e920fd02ce08c8ec501663ac402e8eab03c202d401381cd05aa150c0b080fb20fe39c20b0cec500ba3aac0f0808101223aec02d80b5089a119c23686851d7a3b0c38183a509960f6208cceb502c2024475d8021004e07340b18eb502323adc8d98ec500ba3aac0f0808101223aec05a81032036132c0d9c7371d8504660b091b31d8a02cc758805d1d56078404080911d76016c05a8021004e07340d9905b0d7204644fa883d097e132c7598ec304c6224407041b381223aec0108027039a058e22684510e2105868d98ec500ba068483980911d76073406f82e105b63adc759811908b211447618ebf0a9640b424c855a816702cc08ad1b31db502ce762808100ba3aac0f080b500b606840b080b31f2e024475d8103022905860488ebb00ba0084013802d039a113422c8ec51d860b7c12b80e10612047c24c889082330174755808103c202d402d81c2822b1c6c761846d03bd02de81981608123017475580b502060244226846908c611747618ebd1d7e07a40428ff3203613141f88ec08123017408c8f970cd20fcc73880b71d62024475a80b91b760f943c88eb8817346cc8384091804e07346b88d6f01720b4404881151d7d02de1f98e7102323e5c33486910cb202d405d81631d6a02dc05c4163816a01b2002c0050499046602e8eab005e04640f48ec301f239c410c805d1d56040c25f84d11b76058a08cc05d1d56040c8d4815e81730174755805b016a040c017811905a60b3c75b8eb303ce020c05c8ffd1fe6059e1f68ebe8233008401381cd0cad04562278ec51d7a10cc2e140b99f961c340b3405d816a040c0178d711ade045408b81191d5a020405c81e51d8a0b5417082db05be3ad475b8eb31d6246cc1ab805d066e3aec2d48ec307663af40d9845708250cde05c8ec505be3ac416d8eb3021602e476282df1d62017408a8ead05c23adc16d8eb306ae088416a8eb52366079406f8081016a00bc356902120023ff413d84550b261c7475e41e58172032c08a8ead0042009c0f281e31d863adc14ac72b1d8902e676285c701723aec0c2c46b1d8902e619b8eb1052a06147598221089a017408a8ead010202d40818d6d1d8a11b42338ec31d7a07940598ffd017216447fd85870b1206cc3fc835306b2132214ac2951d6e03e473880eb07263ad20c2c1151d5a06140f28ec308da3b120c2c44d066e3ac402e81151d5a020405a80b30d0a16440c282631d891376327907084c71134081802d08d611b42338ebb1d863af428a81b3074a098a14ac3371d62017408a8ead0102045c05a8103005a0dfc0f18ec50a86169c2c884dd089a11ac23684670d0a3aec7618ebd030a14540d983a506ae0a5420a44dd8b8e3b121d9c3b312c613722d4c4db0765169e76281151d5a078c04080b5066e3ac402e8543016611342e345438042009c0e680e31fe603842308ebe852b164c759836d0529070e80b81c30a850cde0108027039a0cdc0718ff301c23afc2308ec4866f169c75d805f022a3ab48dd83311d6e078c08b81191ae235bc19b85ff010202d476289431d7e114480b81c303c602d40168543070a3acc1a785a92015250e7628021004e073481747119b6603822d3d1bb02ea00bc1d98ec484c710541a78710816b00b41608fdf016a095a0efc1cd0e36059c76184bf098e15242ae8ec0816b3f7c05e80b50206098475a82c71d6e0cc475582630312077a219c02f005a10cc2d38309128509ce01d827302bd250e4a183b29fbf3ac41628eb5059a41124b1c4670b4e1c72327c1931d810ba62a784531fe6193c17484768d7b39c42a784531fe60f9c75c8fdf0cda193c35e82e9884e139a0efd03302bd07361748ebf1fe6073475881df01f207bc0f88e711d56258c75b4ff381da1cf2174c2e9080239c2174c2e903e23ada174c2e903de3aaa7f5c3ed1d750ba67f982e90d2219640e68eb103be3fac07880eb1d5e099c75a4eed845e0a520e6c1cd01f207bc7768e70a36703ac39ec0f91ce1098e1318e70839b03e473881cd04b23ad4075873d0d2e0ba20e6ceaf039a3b6a174c1ef03da3aac0838eac839b03e4738803b03be03ac83486630dd607c475b80eb058e0ba41c2829705323acc1a781cca0673e5c3349070a04f09747574ff383de3bb60c48eaa87c70f8c75c43b388d6086213bc1fb030103be16f826304c209747388eb51d5e09dc75d83b301ba03ba1d9c2df0b8d09de01d847107ce0ecc75c8593208e198c813869304ee3acc8248ebd1dda113c1d084109db7098475a43b385be40ca07cc3f31d760ecc76d82631d623b141348eaf08020fec7f98ebf1d721ad4228839f0e0603e41ec51b187d63afa8d7c7371d8946ae161829905d146a60c681891d82469e2018e70a34b1a5c1aa83311d5606240b24ee989b63b0a6d3d07f1d611c462c9829481f7018407d80e0832f066476040c182da018c0c1844d032e39c46d387111d7611540608ebd1d8a3ac404682df01c11c460318171032e369c73880b7089a05b40c1871104323ae40158fdf01c23b1433182df05b62c44758810b1d65369e0b88db308a21c2e2278ebb22763af2060c0b70182113422a8ebd1d8a023407082db1d660884385824c80d70eac6d3403580ca35c46b7806b20d23abc01a8223007a00cc1d58eb89db70b1476d40ef9d6a)) (q (ReplayFast.packedGroup 6 0x31407c8e7100b635c46b78355065a0ccc8b48189097e00d48d286628003001c755800501c603e47388001017e36cc6d3800d1d7603e4738845301f5003600284511b6500060038eab01f239c40c48000801701744214001800a00340038eab03c23ab4000800b1d6202cc75a80e301f239c402d80131d6646ac8134013841a37ca006c001001a001c755800501c603e473880590c99003602d81cd010602047598ead06ce1972005c0f91ce2001c7558189000201b43318b110d2e001c755800500b60834085810701690006002805f000a038c07c8e7100b2001c7558eb703ce002c7fe90210d2a198c00080bb1d61000600080f91ce2003401d8eaf044600140658256801b001c7558eb703ce03e47388059000a038c7f6800b9d6e001c7558005018e03e4738805b010602140058eb31d7a0034757822511c23ae400986630d2e06243604013800a03e473881151b65003675b80f91ce2001c755818901f239c400580071d56079c00280e304e5000675b800d1d62004c0488eb900b6020c759822b010a3af400280c711c23abc0058001000e3aac0f380e301f239c41398dbb0172198c34b8f75097e0f9475d871b1d8615740b040b981f239c416780048123004c00580071d56079c0028db3000e3aac07c8e7101221a5c0c4815e812303e473886630229004e0038eab03ce03e473882611fc63ad2006c00704960ce2003c00501fa00340038ebb09b63b0c26a8ec101f239c475a80ef1d62001407181c30e3e024475f84530a9e11dc1f38dc71d723af40cb8114800f024400684bf000e198c21f8eb501de3ac41628b111d7e11441ec80130499001e07c8e711d6a03bc758800d097e001407180071d86134c26e4007858a03e4738800508b236cc82380bb000e1dfc35a405f81fa3ad2006c05b039a05ec1088005800a3aec0c2800d000a3aec033805f1d56079c0f081e91d6e3ab476180890529017e02f80051d76019c0778eb100b607340bd818300da198c588810b1d66022c07082db1d8901b607c8e710172059202fc06d1d6e003402f8eab03d246bc761405f81823afc02f80051d7603bc7588165236603e473884d509b63b0476181930a9e1af40e18ebd0e3e11dc1f38dc680db00340028ebb03ce07ac036400d81823afc02f816501de3ac416280f91ce246cc0b38eb9007a04544308663001a04620b3c00507ce3aea08ac03d208d03060028fea80bf001475d816703523b0c0b280ef1d620b148d980f91ce2017c06081151d6e001475d8067089e3b1475e808d0e5506a60b280ef1d620b148d980f91ce2017c06081151d6e001475d8067039a114c22b8ebf1d8a3af41708fd48183001475d80c11d86114c8d840c1800a3aec26891b1000a1c2a02fc0051d76019c07c8e7102ca03bc758805b039a017c0bd84db1d86114c22b8ebf1d8a3af47ea82db1d66042c58886630f220f8a02fc0051d76019c07c8e7102ca03bc75891b300b607340c180c10302136c761845308ae3afc7628ebd1faa41c416d86630eea3aca002c1e507ae05940778eb1058a03e473891b3039a017c2288ec503523acc04582db01c2018c75581b3000a02148248ebc800b01647fe8861204200120d9c1e703663ada0d4c0ef1d6203e47388165058a114476283d700be08841688eb705c20b4c0d98eab0ef202240468ead1d7a0e946f081c30b261aec384827b035210520d9c1e903650b4e0778eb10442020c22880f91ce2059416291b300b22c3a168c0ef1d620884041845101f239c40b282c523660164587845101f239c40b280ef1d620b148d9805b039a079c755824d0d6a2c44331878920e2001c0c1817b097e1dfa07dc0fb1d8503be07781e581223afa077c0ef1d8905960598eb482332c4412640b384c23ac40488ebf01f239c41338eaf0076411c3318b1101e24112048c0b31d8901b67748eaa80bf3aec75882c500be3fcc2268ec508ce11b475e8ec3010a0e9403690170d2a3ff432c86631ff60f6426181e51d8101b60f48eab01f2024473887f90e021c0c32c866d00d903ee13083f108d23ad407d8219097e136c7558dbb0172198c34b816503ce046207dc3a71d7200f41d78ebd08d23fcc0378ec505be03ea167c0e300dd098e02d81cd097e131c75583310301070e1628667204202ea0cbc66d09d60b148d9913b05d23b0c26d8115023346bc75b41159d56079c1f740fb8cc61a4c22783e71d72371c1d084111e223b1205aceb31be63ab2059c3fd01663ad476080b508c2171a05ad1b305b60b7c7598eb102162c4433184011ce2064c83840b388c23dca048c05b039a12fc261819702f501762dc82be80b700bc0488ebb01663ab402d844d08b211542288ec31d7a3afc20f847f0cdd016e0488ebb1d8a03ec76180f91ce2017475580b500b6070c1318115023234dc0f387371d6d098e16782631d890b3e8d98eb505aa3b12131c1c300ba3aac05a810305c20b6c75b8eb303ce1bfa0f2c06d234d077e0c490708387024475d805d1d56131c76084bf01f63b0c762816388da1b7a0b0c4651f0104560108027039a038c7f980e108be3afa07dc0fb1d6204540488ebb0206017475581e9099602d480d81191d8903ee76280fb1d6a017475581e901223aec26580b502060b542a1901b023300bc04180851d66046475e40fb8e7a46cc07d411988ce) (q (ReplayFast.packedGroup 6 0x13bc602411b83ee0d9408d4b878a722eca5c1cb79223218ec248860b0c4a12e411791630d292de62bb85790d29165e214859680930184024919a94ab0dcc52a4b598c76102a59fc0011de60a7477a4b2f96ba25145b04b0f8c7612e2586c221134a04c44eb4a7d86fa403a505c37d161927d64fa8a0b13de13bc4f04a0b89e213f460f49f593be300c27b8c1093cf3514000406b8bfe0c9c089806a8ff32cac2648b32881f103c6c187f893b30efc8488e1493ab111c77284409307029c2dd906c92c70a0c2bc906e80ef01dc1364943850608ca487c07b0809240624a81508ef312543bc48eb8a1a03e2454c6170a621912449c6052201224630291788f671ecc3c2488f88e6173a445c4f91c610e9e1cf83a690f7135c01985790e2521a6233841e90c314fc0bb4851810e0ada424c12121dd20d606884d7106920f611f8245006520d630e8fe91ebd1fbe248892c8f670c9471847a98f52470c0958129175d1ea650c89a7026227623c8c4fd1eb91dfe69284fb199d1de605281508eeb098442182b68e7b09b41aa82b68e5721a47e6471f808e09b238dc7ef17951c462f985eb0bee17f4776470d91160dcc1bd8aa084ef0dec1bb8b82822f045c13b470b920229dc4808377170d1a5609b81450065198607f86608aeb185c2ba451b8a361a52384c61921591c0e3098f0488ab142c5ea400383c6000a207c455081d1a4e286869288a3114439f47018a4e2cfa37fc03722051b7e282918e8daf130c42442d780ca0b5a174c1d905d10cb60e9832c8dab12448c146d3861236e2362c60311d51b061bd8c528d7b18346f6459b874612e4235859a8d7703cc3ca46b981e63ffa35ac5f1209d1ab61df84f9232d1a5600a85bb1ecd15662ac8bcf0d6a2ee434a86ac8d6b1ad45d58559179e2f945f18747173611cc70491108d6b1ab42ac8bcf09f22f921b4c5bb06d241dc88f46ad97ca18442ac8bcf0c461e0c7aa91891789058e2968d5c82bb121c0ae81628d2b13cc5f24693828a0f4421c45598ab22f92336c6071a7d1566349821313aa0854107866d03e615645bc888f112613dc27e8bb9175614f471d849122320f240709183071a3e747af469390f619b2348c3c908491a160d389e68cdb1924336466f8c0e443a336cbe50cda083c53e821313aa2f8c308866f17ba06ac27e84f717562f5c5dc8d47022919be2908bab178a13f4245812b1a9d19b6109866d175614845ac466d93aa11c424d866d0ad2149453e8155025619bc2df8f008cdf13f45f2466d93aa141c5f28bb90cda083c53e466d8256354a330c461001916a62d4892c8cb30df42d846578b021b5c2c8405980fe016407286608aeb15d42c642ab86fa024c36282aa8c9f15b44b58c5d0f9d19364c18e6e8bbf12e41d182db0b8d170e8c885ca8b57149c21245a99ed215a22d3c4e5021a1d7a2c8c2fb06e60c822c4c26d0b0f0b7412b455b8ed6243c890451b8b6e3d9a264c51b09f22bf428d84f91652153474f824d15d613241b98b0d0a870e1c182884c8993146c30184c904f1146e2a1851b1669150e59a84ed1686153474f824d161513262a684c909f213b474f8b431616150c126c77d04ba09322a1c4c909f2146e2a68e9f15f22d841048a6906f6146a24ec49d1ec1146e30384dd8b8a38643d384db8a9e25aa264c2e50a9a2cd474f8b2d165e01ec309856d09a2153c4b587a709921ea2268c56d0c26172c3b7877109931d343538ca0898f08e43a686d321d61602262c60909f604b42628609025a1b52262c5df1a7d1166111857b1f5a00740a844579eae39740ba8dca88670df41bb8b1c8457119411544158c0e4232209ce9d08563a6a208c82d1e190fbe76b83ef025604c44e943ef942604a45d443e581e602ba1f1c6491da50f6627384050767116c20f40dd81ba37fa1d3d04708a23f6a1d2c271226d0e86089902886c309541c68d0086b30ddc69a4353821e06f219bc04b21290cb608781ed03790ba607982d5809602aa169c5311e1d0b46018828b05260b6c81142cf8b720a1415e42c388e6172a14ac3d3200509ee31a844a84e744e43be42638bae34fa126c2fd1f7d08ae1d4871c844700bc00f815084430884095812d14fd088655d8129175906ce80e81b309fa13fc65141e5a38a47220efc08d08ca37420e6c52f1c05071e319839a836740740d98ce2838711fc7bb41b3a03a13ec65641a999a614cc67c419799ae33f20c2c37d1f45059e0b38a3b143213b4512416782ce464c507416789f220d20b2ca01140613e450541638be217f419e41619ca215d4865415f83d6248208cc4091b36146a08ac56d0b9622fc2bf40fd85f60dec11c836104e21ecc0e3832081f70df442840f9879a455a077c48d182503061dd84070f0102fe2778fd8817b180c475831b1aa502ee1ba8b86817316e414284b8816b16dc2dd8014816718d431984410892024607b80a880db07b47708d75021e43c202fc6071ec501762dd88a880b7289c32040359d0206340c98e7e80273fd4372400d85c237aa003c5bf0b8e119c25c4005810e028c82c40018002001407e8eb5058e3adc1618eb31d8a0b1475880bd000e3aac07c8e71001a3aec0098663234a12fc13184cb1d82058c7614013800a03e473880071d56038c0ef400d80020b1c75b82c31d660b1475880bd000e3aac00280e3019a) (ReplayFast.packedGroup 6 0x35406b85111b7614b446288331ab903561078184804b019411a8f9f0bfa17cc2b18185065618342aa80c7004a036406a806700c613941cc820f1b2e40147d28549126a3d2a2b1c555030a019c03184eb09ca083c49844a59f3e17cc2fe839d0aaa031c178816300ce018c3f987b70f8e20cc1ba88cf09d613943e940658ac613ac252806300ca031c1c98339118a0d1442e44a582c612922b1c01702c615540108157018e0bc4172806700c60184202803508e21fc43db87e10f7a1f9c2e78239117e362a2aac1850aaa35bc107872a8aab031c0c2814d0cd5129639487c2830b031c1338185094a058c010801706563e7c0a985f30fb506162b184a502c6019c0328063030a1ef479686b50c3a1ca427584e4830b0d14063806500c6061442e44a5894a018c03280c707260ce446144a58ac6018c03280c7094a0e4c19c82e51b8a1552368c3450ab112962b180170042058c25281510dca019403186d10d6a1ca427590370fa51ca6032806306720dfc0b18dc68da33cb43de4563818e0194031839320a112962528545818e099c3be44a582c61f0c4628d45018e0bc43ff882b11560df427b88ce87870e7c1e1418587260ce20b1c21302c606140638267094a082436885630a891b46109816309d624c44a786e48ac734e43c286030ac6051c37245638042005c4038159073a440446544a5818e099c178821302c6061410480d709f234e43c283250f0e1294090854586561b92252c6031b1220dc32c880c82c7084c2a281630f1e151436888a682c7035c0c2806700c613e46d984a502c6414a252c6d1117906166e880c713160bc413382e50412449c1ce8821123210cc8aa8df6818f2204252806500c6018447d826d046a031c10782130aca157c6da85631b4e00d43f987b70fc21ec43e981848ac7129406385650abe36d42b18213041e0184032826d046a23ec031896f07ea180c21286b50e5215543c2874d103617141be88451b16212a394c7b70fce1f8440887b08aab443445540c7894a0354063855507ea366c4574555894a25bc06b806100ca09b411a847110661ca42ab80d7173614b42aa47298e861d143a687870c4613e44828d8b12191296252888112de019c032806300c223ec1368213041e20cc11a87291b4e0c9c6ba85fd0be636a43e986230f0a1d34192881b0f96224c6c588da8f9b16dc2918d7e8f971f844828b2b124d1ca6324839b06fe083c301806700c2142c55c84050a5a0eec394884514fa205a394c52d20121612252c88112de019c032806101ae222420283bb04da08d441984a5079a253c39484ff0fe21f843f387cb08e60452394c6230f0a1e343a686830b0a25a472d88e8894b035c39484a50f9a241427f90db0b091296031806109f2188c3c2874d064a129425585db0242160c01a87e09067183c4fe88bc8e5323ec06b806300c208240cf8121106613e448a87290cfe19543c686231d9617542c1896090672414419890d100e0df47d18613173614b406b8d5d09f21fe4482890d100e0df43aa488987ee13ac440896f00ca018444482090a1223ec136823511ae20344938185106d235e11a850d041213ac03280630c2a188c3c2874d064a206c4be88d71f6a0ce4090837f1c72360a4bec19d1ae9206e40b8d8b1035235e31187850e9a08d44be88db1b16235a4bec893116d2226444888101aa031c457cd6d042d222627588810a221b44453896f1102222424586d1115d22f630988bc9113035c69c88890f0a14b41928dbb228d222669c878d0d06154a440c96f12fa019403180610042005c1368235110222246c586130caa1e2c31184eb1ba21ef401a84ff02a2083c06b497d92de0194030834504da08d44be8f2d1ba3084c6d9497d80ca018c19c837f12fa084c3f089450fcd25f60098db309d6371a4b7c06500c60184136823512de25f446283391b970dfc4a24da78042005c107821302a515162828da70a891e3e03185090f1d371e7e287f29263418c4984dbb80ce018c7504d7186ee1a12337c48b0cdd23ee032806105e235c23e9c8fb0fa613bc3e647899622198c3c4472b8e561b926dcc0a70b760afa6d9c06700c61b947e790529b4f051c3954d9b8a1a051c89e4d83846a24344a289049ae3090c1364d6f8a06142c37248fb89fa13dc47d4d6d829a38dc8b64ab98a422ae253cc28906e11d5630288c08d134374579837d14f103f63a587550dc61a2434680fc9a8f299c1bd8af69a8b18544554d3f86ea0ddc5344d01891e12f2543c50d129f051c7da913d039e253c2fe8d01150d34de1d184b905b6452a388c2d90e2134d61be8f8e950f1a4c7e983c9150d3406180894e99fb14a425a45978b2e172a595c12b1c712ca65948b3909de2caa005c00b056d241e0448906970f44c45c38bbe8cf3020c0408f1c88ef18143038cc28133113c21584770cf20262651c50b1943148425a4c5d9ea2103221bc3bf086d06ce7d090ba82cf06cc0b34c539a3234a47328d0698271a5421c4a879ea23c4a416c4f9150d104641684111d9210bc78a41c38b76070a602c11320812f960f9856891a302e423388d097c72f4c2c88c6897bb0ddc1b98a8097af16e44234bd59ea6349467a84ed199d2f3e1aa826c978b345c2998ce883170d145ec40b7831602da5dcc2850de12eae121832a973713ac6da901486cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66c136409f8b76027c2664ddb963619f23bbc8cb0eee0caa14ac30111960a543c74d6d8ad617ec8c085808baf233c2eb8d6c8f7b1e3c3de4d6d9f3e0c9c11a81211f4619b46044cab9d8e35b2601c5fd092a124c0334b1b87a20f24465866b04bd2c561ba8379171926b61b98345135910f61dd843c95cf2b341be8b4e94c3298454d837d162929861ba837714c12a862948503233e4464483813b07921d4c3f3803305020dc40eb82b694db34cc00a4a6794da2a841ba8a6694db0ddc1be8b1a93cb0d144ee473593ca0d145b941058e6a0412500ca0109ee31ca511c4f916a91ef63de802d00cd205e2858816818f031c6ba4143848e050a1b2c365195613f45114a5195ce29441ba8a6c927f24fc27c84ff13bd06e660181b9180d300e27c84f31805374661784f9181d371e27c8d1a9b8b2dcc27c8b6c9b7729ec1be8af49b07360c5724db589f213bc5d94db3956e13e41534ab5956a38e45604daf86f62a4a6d4c5031ab1369e1e6844a99a30f4402884b4995319ac348815100660f2440646918a1a12dc28686910d2925866688960982b2f2c27c8ba6861b0d5415c41f989f213cc65441b989de30520b9c01d047e448a08fc30d093205cc0dc811e82df05bc0fc905287d70fac1dc4c338bae184c8a18c3317f90a8e84e82a2986743046194d6f8c2635ba49fc9e509fa301a0d4c1a90a6224fa58bc4ff1479298e6d38a6306ee2c5a6d3c37d06ea2a724bed0a9175107de61584f91815056e7be897c8237046c0fb815b064d2fb65f884f317d935b60a68d6d064e366e1e883c90f1d365e2fe83030ebd36467cf832b02921e3a0fdc1ff03f61382559c4fd156527de62a84f713ed0a3e06d828f10a70e2c4294ae786fa0ddc5734d8386f20df45354d6f8c2a30626a3c34513d12c1e58382b89a8b03cc15d49ed96f60d144f6453f8a7e16a268ac0f7212d2fd6584837517e934260aa800099af351c66b837d14fd20ee06d838b107533fe1be837914d933de08881528827104c2d84cd7861e0de46a3419799ae065c29c8ce0997346fc65c84ff142d31765ce855908122f1a4a9c9531a39315e06580df0909312e31d84b4982703fc2424861892214044304b838a062e0c2714b9b89f213bc6404b8383fe45921e7c509079d05b61c7816c96f3312c2798c4c965742145594b07a12e0aea55fcc5709ee27e245fc8bf235a329253ec99f140a024c4dc4a1f943e329c27b8a12943f13f42778a2093fb102484f49cb89fe13cc510498b86fa072a4beca3309f228424b7c3c90f2d25a60fa833892c3435467b494f888a0ce249ac90702a124c650e8345170d249e1e8805685470a8c659416d82da0ce2465c14f119524662938915921a12dc21283cb0d29243629384930cd61a541e984b4813b02740704907a2fa12da482c905139213dc5d0490589de13f44e548fb83fe0382474c21501c1238608781c091b70c141c38f7f2135235e46b8ce109ee28e246bc4ff09e6288a3f8c6250fe1232e09e8032918b123429c8d708d0b123429c868491870d1450848bf89ee13bc50848bd868a267a45bc3092161062e0c58a40915f287c1a28bb4915704ec40648a7846a36e2369c6d31c5922863bb877c91270bfc7cf82470d5e35d4444c10f02a522061dd812122d921ee1bf81ae8aab14ac2aa487383e221767e382168b53124429085a88fdf14043f745a99c7614042d4484b86fa0bd240bc14d102e40da138c27122f510f6295843c908b08e42c8483d85ee0bbc07048378e2a0ada41ac1b505d920ce29484b7092a2082415c4110312005e00b8e79085210bc73b482199fe077240dc1fb09d1205e0a68e3681eb03d40574811846a362a009c013170520360098c5c900f004c48341b3802606ca3ffc01318251fce0098b788fe3004c43d406b802601aa3f3c01310791a5600986948fc3004c41a459b8026166a330c0130cc10da6009836883bf004c0ef43a180260e8222bc01308ad001600980048fb7004c7ea47d380262382006c01300191f2e0098f5e8f8f004c55f46c380261b0a3e1c013227d0bb600982ec8f7b004c7e947b7802641623d8c0131d2d1d4600987508f2f004c684478f8026345226bc01309ad1e0600990928eef004c8ce47538026447a3a7c01322511d160098e688e57004c6ed4729802636ba38ac0130f2d00fe009803e8dcb004c38a46b580261d3a034c01300d1038600980e08d5b004c7ac4033802600ca335c0131ea1175620488a2851b15b430d828c8b9f08e432b4563917e0b0a2aac013014e147c3c0887303b915162ed8e148a3b0efc35685d50bae1d4c2bf44a5a17238fa21ec0a70f020774203851c88273ebc2c842918b76029c15e41858cbe46842e641638812396206cc28521a602e206bc5ff01ab004c14840c7826a019e0098b0680cb1ddc16140638026021c21e80331ea201861e585aa804b0ba40ec815102aa044c7e04021802605246c84017882639d2009c0c704ce061401280170aaa058c010801302ae0364033806300c23e7c25285fd0be60fdc2b184e5041e3e0449a8f1703123a92009c0c70cd60614107802507ee004a012c02500ca031c13384a4804b01942a28555118a229c27e8025018e0bc446288b71056035445083751f450356063806504ce0e72012c0650aaa058c11a8f9f0efa17f42f98563004a) (ReplayFast.packedGroup 6 0xfec1f983b902ce14440908541082e0b4405681971616307c6138c310a5e3c9a0cbc5411a721e143c683250d062334793819718660dd45f48e5b17e1105e2a0840702ce144409087b90a563a8420b8717114a1cac79f8f3905323ca2452ca4b039a0a6e79f829b1e711ee60b38511015a3b540e687b8911b3e7c3be81cf001e01d420187cc91173e7c2a4832b0efa073c00780750bfa0e7443987490c6a366c2018424903b1f6c2048b4d053e341a3edcccd1a5a37dc694454984d6003a16fca271e95052662088a318a5003e7cf877d039e0c041958121001e09b42c383551d26095c0e382b91956364406d80df05be23bc0ec81490a22059c2a48ed5039a1cae81a8f4a839b35bc57e8d4f0912223459b41498be617f41ee8eb280cf347c6368b6106ea1c82007c77d039e0bbc17b800f1b2205241ed80668293003c6558f9f02921df419581cf073a0c046c8860d02ce144417782f105ee17ec2fb85fd0242073439583b9078e16f4452472b8752101410087da839b0a2c17285fb1d2a16dc0e68c01187e30446fb8c38839b34e4619878b0ee62fd206ec0dd0fb505263be82ef06563e7c0e7800f1b22052417b85f30bf617f41ee87cd07ee0ee40e680670847105c21146f3966630bc60783751116318a0e6c41d00cf0804070400f873a3e7c18082ef05e20a2c17b82e50be61df40e785fb0bfa0cac09090e51f32085c164872b001e156c03383d722760f9c1f68443039a12c450e89ab1d721bcc6208a43053e293a379c60311ae041440e864f153d12c6221882b096232745938c95053e327a258c4f709fe32020e6c6f31d15019e7cf85f3073a0cac3be81cf05de3e643958f73024217f42fd82f106020a2c17b82170592003c2ad81cd060612c40b387771b36019c1dc915b080912c6178877d1d4e3a6c71b41cd873a0bc47cf877d039e0b9418083030bf617f419584eb0a2212c41f887770772101c26689ef099a10cc75e81cc8ab717cc2fe8ce6801f3dcc1728dab07c2037420384e7001e101427484eb14ce10cc75e81cd144a269c4ff8a3b0ab628c20e6c5cd19ea34940e68d1096672d545998b8916951ee65ab8b4d17122cd2266ca4b099a1ee45314ebd8ede0bd461c4a679a72292c3c5877314cd1bce3018d390f0a1bcc3c54ce799ce138a75dc6c50b66172432f867f0b9a303c7188d109d73299c530829f09993ade0ed86e89d6b17cc2fe8eb38a8e13a2758ca11105631da743c5b91d0d1bce32f86f29a7f08c469344339a7e10cc5514eaf8c223a3e74788ce9d5b11bc0704eab8882110c2dd86ca9d43071c365844a9cff180c73f8d389d3b30cc3088e8e9d3311cc0d54e939cf2095a477c2c9220e05e2211c8ef005e108a34fcad91a0e31ac34f8cc29c0f003c2ef4853883a0ee2330c66107350a3e14786270c1a08bc703885306a53a3e266919514c13a36196904c851f0bfc86f828f06a50ffe6e684b907fe071a745c443180220ac4f74e87838e0ba419782b6884316ac7cc84209d0b149c224465b811a106c3de42c58ea2123c00683e081cf3a6c7438ea7031a3a2c7478e851d1a3a4c73982c501ce196a743ce99031a3a1a74dc19303123c6274bc79320e13a5600384bc9d1310741d14e818ace3dcc00385771f21159e25e840b011a0352029c05319ed0eb62b383ac9c6f27bc4c989ab06fa1b12175c2c505d51b3e7cf83010b110bae07582eb0d9e41a2525cd6f119d22265258e37148909ce7da82731112426a73fc785064a1e1c25588430b6139e606580db042d1bce17282f10b8a1734533463f868e1bec36d8e890de63a520c0c327033e0c0c1018180869b18fc1a64e778c0e0d62729ce531c6939d63a683251c6a129c4844039807200dc00045898b120e6a738c60d02a61d2418181131f5a099c2ff8e69a0560e6a439c87307350a5629c8d0680cf149c60185ab096e0f2c09e829500cd39962b08d7e9cb345544074e3f81be406271ccf9f064e01447bc4e039f6a04845718ccd152e1224087909b1c0631ba71bca99147d38264a28cc49c070ddc3364dff825637de2b689d89bd701ec23f8dea9be736e4724851f00ba0894045805507521f4c3db905c84c7098c4674ded8c2a13cc46743cf87420f3a24ec603093a233a6f5c4050b7644ec2204c339866233a6dad0b31811365e5b68b730a3a2daa437c74d064a15fc2ed84a88a8b1514437443d9c623fe4090843c857b022c04382bc98eb247c3d54c7398ea13cc6394cff9b6a2e842798ba499fb311434a4c4da27610125d8c56f0afe2ec42d64c4586160a04595c371218a0d4a58cc3bb024233f2586c3bf02c52ac64e484f9139d2a7e51a8473140d28de63b84731965285e622847318991ec628f87b100b9233657e8e3115fd218651b8fc51fca375c2e54221961a088450b47cd8be6365c1ee878e8d9319ac14086c8852b17f414a40c785fe031a28ec4f90a39131e1bc84c68a7f218429f471186ea33fa23bc6250f990d8e3018476865f0d8c3884117865e045a380c4930e0121be30488cc8ba3182443742638ba2098a54bc2fd202504fe2fc813e846f16e411b4a1f943e4572532c465001d1f0e89287c294172cac27c84f31561210e42183771415210e54b837514b105f6899910702f91336266837d06ea2a7a266cb1906ee29920cdcbab1a66090c17882751086)) (q (ReplayFast.packedGroup 6 0x3c191861d0166090419e81af03de392c3dc40b384b205fa010c951129a2a644ac4003801e090c0598003064603240a6860d1d1a059c288837f0a82005431381db03a61ba41b8859f1e96059c1f04003819202cc0a6800f048625dc12080210e920c8c3068541074a059c30f8003078e0d441bf8e3f0e2e3d2c1f0cfc5144d0d461cd83ff0c563e1a001c60d001e090419180b30e92090c4bb8021029a03241d2861f02ce0d44001848f1c7e1c5c00481cd0b7a3ada0e6c57707c1000e0a6816712ee00840e283230242071c0e981d905b616fc1498f4302ce15040018a27039a0a6c2eb40039e6e3cf478f80031dbd0b6e2bb82da86a33e1c134835087ff14ac0e381d908910e9606480b3029a1442064c0b30192189c007824312ee0c8c1208021002a15dc3068247074217fc30781390e5605e41ee814d024208d4746837f074a1384296902d20460ffc5f48a4f12d625143d38d071a32290c66183251c650ffe3d18c5f0eed0e9600a857707ba0fdc7f3841d041a1d42115cb371b16254c322413f827e0a7c1ff8d3e827f1f6c64e40c9801e091c121897704820e84059802107ba053409c8749019204fc3af83630c1e08ac0ec886b0a5a3e4c1d284651d3e293c7f3864107761e9c3a685c51fde0ffe1ba8c6a874b0e942df82931e7e3ce476c8b0a874b08d41d283ff0196037c16281c70bbd0e9609088cc84570324059814d001e091c121897704820e8401083dd027e08d4115893f07ba048469c87850e9a0c943b0852f1fce0eec2c284ab189e2cb465e83a5197d14be43584651f2503260078247048625dc12083a1016600841ee814d0e920c8c09082350c1a13ac064852f0e0e123c71f87170dca207482184e90bde1bca40ec40718a6394c6e58d2c8dcb15dc46683e08a5f13ac1d083dd024208d41cd81c70c56076416486e50bde285c6218a3b1fce0f1c297881d180128ee0d784eb0242101c1d4852f07fa3a8250bc235119a0b6e1d184b905b60ffa466c407083614bc6928ccf1a56327c68883bf1f1114be3bb88cd1cb61d0c3a683250a5d23366458b8918fd1dde65d8c931a3237dc68f452f8a5e1ddc6c58a428eef14bc6c58d071a3238cc66146e587563e542748f6d04d23a2a064c4eb001e090c4bb8241016600840a687491a721e143a686e50bde1d0406446f387ee3f9a064c4eb1a721e343418785064a1d341ee8121046a071c0d781d901923f9c1dd83c70b0a12ac61b8c291cb631da064cd390f16197c3c283250c22101c1d488cf0de6032422584710b95032620380c88dcb003c12182410c22091c4bb83a1016600841ee874906461b943838e3f208613a2372c60d073618ac16485ff09d235b42968d5d185108ae0078247039e09041d080b30272035437283dd19561d24121822b06fe1c1c71f8f9309c213ac7e2422b87ba071c1648201045613847c9902d1d1108ae1ee822a819334e4619878501921e32115c4eb035e04841fb83fd1a720ee475087850f1a101c61980c9864a1a0c5fa88cd01920dd42ab8bf0819323341ba8a1717e2350c5f740b38192003c0598167048608d41158e8d06fe2ccc746837f02ce3f121dbc781051f1b2c221422b819202cc0078749048e187c30688730c5633dc0078167045502ce0648749039e003c191824104861834601813d0eee0f2405984250c3e18d431788730bfe15dc14740b3827a073c00782410eee0f2460180c90e92090c1238a3b0c3e0c8c3068b27144e150430f8873161618ac2ff83b70aee02cc2df8e9121423d0479d829d1dc528ee064861f09d604f40e7800f04821ddc60187490646090c12382350c1a28ec593c62701ae0a3a51dc8730c5617fc2bb8eae934f33cc562837d0ba503260078243048e03244d38153021e41341bf8363046a318c5978b271476293e5248cc909f6347a3bfc77f149d318e11a8fc517d3056c4a281e4966f33047188d0496672cbc593c363147619be56f8a49199234341be866e948b291451dcdf1128a28ea54fcc9f1a5634bc6fb8cce948b326407d8ade9477343c56c4a25877e333a4d3c00f048e073c12083a1027a1ddc28183dd1f3222367c9886a8193003c1238241039e1d2443986350f72090c1918e39111a0322452d15f03c91c76219900e84570d8c121840114c21b1461c40c990e63e640a9802f0c6a18cc13480c90a8e13847c183e707da08ac0598ea10e3a1c5c680422b805e0d8c11a90a1083e177c45240c9805e08d406d80c91fa237342e389a7144a0f9c1fa8ff109c2275474a822a944b41b42258e9507da3fc24d3c02f06c606b4242841f081622964528e9f1d7216c435288ef188238d461c48ef82b6362c0f248a59d3a3a2a446c74910e6003c12081cf0c6a1ee412382431f3221cc319863502a600bc73c82351b9a1b2c27583f707fa171c225841f08163a74445c4331882459c61c47b9827a1ddc1e491188e93099c007472b836a0b422a4c541143a3cdc37d8f2e8a5f34347188cc885a70b4c6834417a32a362c5224401848635b432a819685a30e2c82641978f1616cc69c8432809339fc21984151f1e330a007c0490a920cac7cf877d001e01d42fe839d08060fec0cb8db91d0e0764423419790e61d2431a84248093222c6558f9f0be622343be81cf0a92183419585f70bf60c04007804900ea01e42fe839d0802) (ReplayFast.packedGroup 6 0x168474580030482073c03c83630486184407390091ad9039e530900e816f13f4421900c802f053409c80030c920e6c01082470482073c03c8153021e0c8c121848f03e240c416e82151c7e0034365902b005e38e4306801708fe0fd41d683b307da16f416280b701ce27ba05bc4e1000609040e7807906c6192411a80b70207287c1b28a99117d02de3088243027a233a00bc14d0272000c324839b0042091c12081cf00f2054c08783230486123c0f8903105ba085471f800d06fe040c01786cb1c7208d42b4863b0a4606b420f813f0816086473884bf0c1e3a2c0bc8e8f002e281c4a28a04802f005c20887931d2e02dc33181e103d22c4478e810b1e3505e64158e8f09fa210c758916718f5053600180210482073c03c81390c920e6c12381530646090c1b186cb2056044c71c860d09d6141c1fb85650ac2187c6bf8e710bfe168423b814d13de20ac2008c94829b000c01082470482073c03c864902720e6c0a983230486141c30f860d022640ac2ff84eb06c6175c09ec40114c104e61338020823710cc04ec415195a2af4658868518a101e62908b1b18062372010c0030c9218347cf877d073a17f42fb85f30bf60c046db8ddb041e33dc03a805305e20082029c77d0d9d00863068f9f0bf6000c2fe8301073a1df46db8ddb0be617dc1078cf700ea012c02982ef0042027417782e51b6e048410a820501c21ab4202846313ea01e206fc4fd140101e62218078813b13ac3be8003073a36dc7cf85fd0602376c10782ef004204842ae856507e236dc001821505de081407082e5013a16fc2378407099a0d8c2198eba813b11dc03cca6706c62a7c3b9819680433e7c2f985fd0efa085428385a707be0814070400f8a0e1f32003cb3f030e3b34785829d1e0d000e001800f1f6a001c0be802106fe01e4655809c815b121409f409d82ce144413480351f8a27ba03cc003064e00846ba8fb5001e090c4bb82470482123c2c3800702fa17f4187874910e618d403c851107ee2032010c0031f6a001c1938303001e090c4bb82470f1e35d412080211956099c0e381af0402083406f82930b7e046c288809d0159037e16d841b015b02b4410402180063ed4003817d064e003c12185fd1aea09041878e790516008412b8267035e01e625b81670a9209a401a40218006003c1218007064e3ed44bb85fd0a22366c2068267035d001e00183270606003c1218fb512ee091c3c78d7507ba001c71f80790be617f40ff881a800f003c1208243048e000c7da83271aea25dc3c783030f9a001c2f983dd0bf617f401082930b7e037c177811b84ba0b8a06fc3dd07ee08041068fe708460382010c5fb0042036c06f807982f23ad2010c28b0a5e3a5431d914504021972003c5f307ba17ec2fe80071c7e410c40d885c800f13ac1ee8235000e3abc21983f71fce101c0a440079cf20f741458e95038e0bdc7cc823b021213a2001c00300f2003c001800702720534010851102ce0d441c7817b01c502761e38781027e44ec1ed809d0885038e1bf854119b23f145138f171e3e099c12e826903c23cf479781bf1d49008609e800f0482091c001800701c60e34121848f071e0dfc30e814d06460484306902b0042046c2fc857b00560f741d584570a5a04fc23887810d6a0a6c199877f22be293a199c8a519710a6e2df824306c608d43d18b2f0eee0a6c370413f84d2101208dc021001e038c12082470006001c815837f029a0c8c11a860d0366046c5f48a4f131225cc30b91a282370904123902b048605341918121046a04fa010c00f01c609041238003000e04e41c6902b0486123c1bf814d0646048411a860d02fe035405986330b6e046c01082170efe293c47c84730457185c2e1421789fe13e43e8417f8e1e06ca09ec00f0482091c00180070272038c1c68243071e18740a68323024208d4815813d02fd07be7c88546827f183435e81b3090e1c3c09f891d10b623941ba866c827f34e43c283251cea129c489413d89d6123c1bf860d09a61354267811b211e15ec2df802b027a08343c08eac827b0d8c7e28a9f027e2cba08dc0d5016618cc2db80210236247447c89491fc225ca08dc6110c461e143c1878d0e9a0c947aa86831ada08ac2ab847311d9038e001861d001e0c8c12e833a816715dc2b38f910b8d001e00782430006001c13983231c7202cc071816702360cfc30783fe8237097400740e3867a003a003c007000601e61c38e8c800f000c059800f0646183422480071f8217c42fa85f904ba1b4a003c449027a000c059800f048e090c1208235016207bc2f885ed0bde085c2cf837f071e0e34247811b066a0ccc315863b09663a5400385410c76003c121860d061e099c21086b3075a038c03c84b1143a3cc437d863f1e6a3c243768f1c8c5710941dd83c900661c3c478862b08661d544b9462b928a04122cfc13d001e393c45083c9084a06bc12c894e8a5f106c3ad41ef83de003a224c4eb042f04f400180b3001e090c10b860f06a20ffe2a0837f046a3e6438b83e1144e10cc735900e87c3188c3c2874d119e0e965308d8b14c50d46222833d84ba0ce210bc00f000602cc0f7c32303de0e3c0bd817e83df111419e40b38006003c191861d016638e40bfc25d067d02ce001800f048e090428184911f3202cc1c78217019303142a384568167))) (q (q (ReplayFast.packedGroup 6 0x65c03c867105be0eec30884cd1d1e292c2038a6114c60ee42be90aa80430f74010402b86c600ac4218eb909f22c02015c5b51eaa3f9200bc0030412000c543800f002e090c11a83630a1213ac0cb8eaf0caa10cc5138c411c6a1c8468c401780060674195400f80062a1c015800f06c60e7411a86a3018e35d48b08d3305fe01ac1bf838b07120844196875106e21074137806d002e18441b18053013a25146f885c30f4e28dc2e284f915cd02766d9809d09922d4204ec0fb06fa323c7208c7880a7014c04e80fb14461fe204ed1b9054d014e64884f918f900ae029802b001e35d40018d3300f6060c187854100d61b2c3a08a271dbe3a941a686fe80db0f1c1db406b85fe0dac1b6828700d9014e007800305fe1a8c06383dd02de00bc6ba91611a66050c0de837106da0b6402983c70cb60eda029c00f05fe000c8b086a3018e00bc1ee816f037a0db41bf837104de2a1c1b1839d046a34cc00b8003001e458417f86a3018e00bc1ee816f037a1d041b6402b801e01ac6ba4017948a2cba007c003001e3ed409a877d04820bf40a18017005600cc12e844500a5019e47e891d12be13b4499402b802e003c3be82411f6a34c4015848f06a100ae001800f0efa005c0338267040600ac54383631f6a04d411a8fb71a62189403d860d013a071c108837f071a065407083db083a0734230840507761b34071860f016e10cc513900e816f282c1518d35165102762bb852f09723a541d783a918ae1012033c003001e06747da4053867e17bc38740178006003c3be824105fa18940a1860d0c3a14240b8820302fe17e48b2400f80060824001807b002e003c0c084eb002e003c0018a8706562eac1b18235032e19540888a2700ce362c61c400f864e17cc2fe832b0006050c0e787bd07ba142426f8267001e0e6c71f9042801f18cc00740178006050c0e787bd0aee00c403d80170486014c10882670736123c71f819d0a5e304c16283af210d014e00b80530646090c0018143039e1ef4312860d0c66099c16d861f1f0d014e0018143039e1ef401883dd074214240078267038e38fc446400f8486000c0a181cf0f7a15dc018807b00a60b6c32d83a9001d014e017803105de373c7404017800601ec00b82f10b7200d6186826c802f3e7c09080030286073c3de807b002e084402982e505de00d410180e100062a1c0a181cf0f7a15dc7cf83630bfa0f6c20e83b9077601e45ea85cd0ede1714530886f108501e673f811a80d7067400140358be617f41ee850900430b2427240179f3e17cc2fe800302861ef42bb80310c4a01ec30686331a6e196c1d783a9033a003e2028c57000f0a2c74a4003802e2eac00182150656091c7da8d75064e083c0548241039e01e4007817d046a0274010806b06fe123c59789ef006a09944fa8006804308d43248103004102762758235004201ac1bf80df165d01ae324903e8043184411a83e0802f000c107801700420c8c1218241046a000c10a86490c1a1b2c08580b702262a5c1b18e39004e039c1bf838f071a038435681390a4602746a5852d1bfa077c29e800908863eb4035860f0e3a040c757409d802e044c54b80270006192401083231c72039c1c6838f02721ab41bf83630482042c05b82430d9608d409084eb0a0e3abc2198b2f027a110c1dd809c827b0dfc20389a70ba6380a09cc01702262a5c01380030c9200841918e3901ce0e341c786ad042a03841bf83630482042c05b8243048e08d430681ad027204fc1ef84690ad23eb43178cf70c1e04f42198e20827b040c0884139800600841208017021602dc12185bd0c920c8c0898e3901ce16fc0048e648227000c0108241002e042c05b82430a4201e404681131afe16f41e6847f1d55044e815802282171a8c03c8272816f000c23b801700420c8c1218241042a192405b810b152e38e401381ad01ce0e3c1c6848f01c21ab409f846908d6118c5ac85688217000c01082430c92090411a807904ce0e6c1bf870f0bf219f40858973128a2602085c235021614b41fa8ab882173ee4806810b0f4d02de01082430006005c19182350c9213ac28583631c72039c1bf8111086602dc59741118c220f82085c74d0749039e1cd82590671005e001820f004209a400b40df88660d8c27580b7846219ba00bc003004209040e780790486005c449824702a6043c10a832306da1d4423b81ad06e20a1c16886ad0c4e00bc32486cb1c72183405b80e701be3a2a073c5a301ce044429e861e81bf184430680030042091c12081cf00f2054c01780170486224c087832306e211dc0d6821506da1d4432480b706c608d414382d10d5a09bc3658e3902420f8c2b0813f07be166c06f81030c461e143a683251ada2ad450280fb1371039e31d85a31ee2187c08840df9056090403c8243112611dc10a860d07c6158409f83df0b36037c31187850e9a0c946b68ab51d6237a464440b78b4a0f642b083e2802f053400180210482073c03c81390c920e6c12381530646090c0f88363042a38fc006837f022600bc71c8235002e14b42a5810b07aa0f9c23b85a70c1e1c741b1839b06fe02dc44491a301cd02de74d80b71d4d042e00182150c9204e41cd802104861b2c815860d002e3dbc71f81f10a96157c296814d048e09040e7807902a60c8c1bf81131c7204fc26c8e710bfe) (ReplayFast.packedGroup 6 0x278c1bd85d4831f063c31086490ab2203c3a687611cde0eec3f784d313a6271c8a689cc831f188432486030992277c0c7899313ba27a41bd8272831f15644e3818f0e9a203a023c2f10b722f5c0b980470b11135640f84fd08d1133e12386490e821e92252c9df0b322772210c421083d091e25284cf0426091a269c34509ee2dba123c0030e6613342698247099a180c2e285b10f4e1a941a989ab225e27a21a9ccaf12d6274a123c003099a1ccc29086490c06467c3f785a90a7e1b540908223077614b41a9900d06fe1d3c2f087550d0e26844dd82471455134e3018345032229ac572909916d5133e10980030d8a133617183451b05129600184a504261ccc17e84c913be180c4f4827313b913261a284fd16d9129610980030c221292258c2dd04d9129639986c505c60be41a284a516d502ee72f80ba895715dc29740618926018224cc4911541125e2488b828027004c162448f87ce1b7a031c04b00c50a36302828c886f181c21b402580960092246c25d0ee90da6044836882c3185c0b042df85be0a9a242c99106ee2712211c4231739107e537910116fd08de2468516813716e438c82cf0136021c050844f0ea223442fd80d5036e35ea00dc285046e006c00f80b90bf641f46bd40b98172234420f447781e61d121ffc74d07fd11be1bd8373153511a61bd83731329102e305840a88c7348464d851d1995113e14280d906de44542338834889315b42e58e1508e62e9220acba5082a273a221c74d0ab239bc2b787610b2e15643b08c5d168d10ee0c7842305862e92211cbd10a3a2eb2210c7610b2e1c342e2441589fa1292208cacd05862b5a205c6250b7224ea200cb99077e2ea21ffc3bf0a890f8634485c485930b245a741758c3a05d424c9164813303a404c43db990a13cc64743d5892214143ff43b984a6250a1dbc55906f62b8456882c315550ece1d586c4823b148484d8205023a40dc48390648763189c182838721ce0ebc2f78712875f0c141c38d930a2605ba1d5ca510e220dec52a43a58922141430e817122c90e8630886031c410e2e5d0914f17490db635d82be86cb2dac1a68b7286c72ba41ba8b7e817702ec578434d8c22188c6e082c2867f024c578433d95de0df453a433384ee29ca195ca7122022e02193c37b06e62a0a191c37b06f2294a186c50d0ffd0c0e17c84f906030b7c53b42fd85c613f417cc2f906f60de452c42f995d60df453842638262098a16dc2db14dd0b8e171837b06f2263a171c9a906fa264216fc37d06f62bc216dc37d06f62ba2168c4f521f9035e31280d685971e0422542c989f22cb207bc2d501ee1012126c24d1e650b162828d5882f705ec194429b992a341c2048d2881b7437c06d811c8527267427f8ab284bf097c4fb42798c0609e211dc23b192509061208c108517422c66142418482307a139c3bf11810996246885e84bf13fc27989f2849f420465b424d849a13fc27989b2849b26dc27b8b38848f1dac0e8809313e1090e1618a0e848313b4618423b89da321a032c0651cb508c665d83bf192507a6295898283c30a1459541cf8c0a1bda0e6c25304aa001a0e0ca25193d06fe6788cc909da347a0d8c989104a239442d88f911be25220cdc5831b9215b469641978be2097a0c3ccc309f634620c0cb6511222d720bfc4bd081615dc20f417d80660e8408684e282f708dc02582ce82f3188c3c283250e9a46546c58ced192e3f64662416f92d20db203bc07701c1054e2f88800829b18543098ce4829315b42c6414388da177a048c091088104f6626844082732fac5f8413596f213bc27c8c54823734a464a8d271e4a341a089c96b22561e9a088ce3109560efc645410b879a204a06dc0db218d040e1d88f9122d1038e3f589450fc9037e2b6858b1b021602065c5f10bde0ee2063c5b3082a383432a8e60816f032c06685c6813b0ebc1ed85de80f306c415c406d808e2f3a035ca49128a290a02dc47f0b6e3dda029c5f90e1e19aa024c56d002d00ae31286f8802f181483c400f982604fa001c0030426000c00b800f1a661a8c53680c7073a20ec01782ff037a1aba010cb5b00b5005e00b80210056289c2a0800f0efa34c4748800303060c3c2df8f3b04ba1bec798402b8042000c00b877d046a003c6988fb7150e00aa010c003049a005e0018a870412003c01082350486222c3088e8f0056005c1bf804914c22514531404986c616d42d98f550caa01246f891408093459c7048d8b1b8d00ae1b186111d1e2ca45ea8a0b05461964413806a802f000c0e7800f0042090c0a187bd046a2a1c03d801704120f7424b8049064e067c2f984df0a5a3dac20283bb00a618440158e8e80930484001800f0286073c3de85bf092e0f74010824300620a4c11a8a87002e0824133825d05c608440ca886b03be3fc42968fe707760124015805388663e3c61c40218006050c0e787bd006201ec0108587072609b2010cf9f0656000c0a181cf0f7a00c4007802105e2066c74382e921a10086001807b001e050c0e787bd002e3e7c2fd85f305f217f41958121150e08240c180210a8200c414985bf005e07041b1805317aa01ac2198a270cf23cac0a48e191e763d147908ea9089e0b2c0f1803b01da093a035ca0b054618445948eb910960a7c3d38fe5087606a44ab848b10bd014e2a085bf06c6)) (q (ReplayFast.packedGroup 6 0x13ac04a86030b621a9418a80fb16aa2d4412ac6030b8a1dbc2e4867b0b961d542e8842f03a103ee03d85b10d4a3ebc11c916b1fba0aac07d80171b160eec172826f0ad6177413683211a3630ac12a812118963a5218ac345136e08e46c58a3485b7011c123809500060c5416f8cd705b613fc23982e3062e0b94447876d1eaa462419e431780f6000c2688dba862b000c30886030b6a194418b84ff06ce2e744e38315031f01ec001826d031e2e621b3c31709e6000c30185c50ede0d9c20a82c315ed105600186030b8a1dbc20a85b50ca2024c20f82e5111e2eec5ef86030b621a942e4867b1fde0eec162812103a1107e03d826d04961844161800302922f7a20ac003058629fa1b3c4ff00060b0c4eb43178006011c30185c90cf616d43288611172a0a9c5788bd101260b244e782d5062b0b9413c42d580f6000c136818f17990b260c881d0848f1b1404a80471a721e2c3c1865f1eaa091c1bd8379054e107c1bd837905920bc469c87830f0a1d34308860305aa0d3457083670ade0c5471a826f07760c5c15b82b90b5a18ec24382e908190d9e69c87850ec22b842b7859d0607102456442d59a721e343418e5b06550b2669c878d0d06000c66b8e5b14ad091e69c87831eaa1e2c32f86c50006091c16d886510ce2e7414b8860848f34e43c686830f16197c3c286c50006011c12382f108860cac38c8e5b0e15091e0018cd705be11cc0d58dba84870d145014095812a090c0018047048e13ac151807b1b6a45d4174800b0d120b22005c2f104da211c15b800b038e0d9c84d42c9848e025402382c90006305430185e10b661a1c32f830309f20b546464303998228dc2e542d589f239145664247812a011c12386c506f62a9c69c8dc10821091e04a8047000610545e54095812a090c023824706060bc416a837b054e13e45528abb00f611cc2688ab685ab011c123830305e2090c30186110b661724338867f05aa10ec03d826d031e31e221dc61109f201ec136818f191d0b5632f86710caa011c123830305e20254121843b08920b0c178807b04da092c0238c0f1ea6331c877857504220b545eb8462889319c4308807b04da063c65a443b89f20efc70a82a70bb6248a181c2470006011c18182f909f20b7a181c095048e011c12186030b661954181843b163e08e46c58c78887713e459182391b16323a181c603008e16cc32a85e10d1a0c0c3fc82391b1616046058cb50bba13cc1908849194d0c0e30184f9077e09cc7ee8b50848f02540238003048e1b141bd82a7052e34e43c587830cbe3d54181841f955a2014401886086071e34341878507fe396c55d42478d8a0dec1bc82f90b32295a04ac003008e090c2118611012a0c0c178824712fa1d6433886a70e9a1eac3b885cb0c8211242a78b948607000c2118603060617143ac876f1c22091e001807b0c2209b44be818f8496052204ac6110006011c2118d390d8a02543c2878b0f06063c3a687610cbe3d5414b82f10e32156421d879f10ca2182121c047048e090c20f837b1179107e0ad86c48487091c023824306f60a4c1a289970b322662121c047048e180c1a286c50b6632e40b2865f03ca09cc12142478006011c1238bcb182a10565ec834d172d091e0018047048e108c20f841506cb000c0c782f10c2234e404a878b070e1bd41b2441f8006011c36284158c222ac43c884ff08290d960e381850ab10cae00184e2848f091c02380030e660d1449f84a4848f000c023893f06ca27b204ac6030c461e1419590b9083d011e10980470efa192412382f10f4a08541bf8387071a0e3c269847d012a0cce19983450666108623483a086670ccc5da89d109ee3f12199c6110c92180c1a98333157212148c543338c221924301835308162ae42ac852d0ade403419984f7221a0c543c2878b0cbe10821a9c6030a2e24141998d390f0a0c9419580bf083d025623e86490f4a0bc4283853d07be15a4270863b012a1c7c4234247808e1df41a9834505c6091c324860309de29042da85b31eaa197c2a28a3c8a93231451445458b9625ac238852d157113be023877d06a60d14171824709de180c36285b50b623d543288faf0d4a144c4d989bb0ada25ac26187ce8a2708e47ee80170776177485f8ca289d3291c89789be86a713bc023877d06a60eac17184d9060a4434077833c86a7011c3be84ef09d2144c4d4899110961e9c1a94513808e1df427786030b921b1433d84f703222e4c53990b715d9091e27780470efa091c1a282e30a2614be45f86c48a27011c3be84ef048e0d143be82e30a25091e48282470a2d063e0c782f88a2f241436244ef808e1df40be815509de1a247a78517068a29f40008215015d145e5d389d109fa1b12277c0470efa05f428b82f905fa0b8c2cc84ee8a2f011c3be817d0a0a0d14289c6030b621a9428b8513135e44bc5034517936244bc5094513877e09cc7ee89ba8a0b180c36285c90cf614144e389c904e6274a282c4fd03222bac5c890b714e113be1a282da89d327445da84f70d8905f628585210c9218743f7853f0daa25d41e48151005a009c086817d0fc214f447444e399ae285438644d995da0df453944d38e8a20da237c46f1011133e71f8744848f0be4344818f8b320b6a023c6490006091c10984cf0e6627b410a8047031e0d144c989eb13ba) (q (ReplayFast.packedGroup 6 0xf34195428f88fe0f3455c867d19460ed414743178c4a16ec29188b50f3a17ac2f38316865719247ad867c806b01ec1788034864f0cf41bd833d06f2297218bc285113e23446d18750812b0c9c04a43039b5e2dea17fcb0115fa2bfc27c88e685d3184446782f509fe05844f442c580060b120decaa92202311a017c2ff050a35ec05c90c5005e06f2162c30305d20b14009823517f22a141bd8bff1f460bd40b08bfc86070ba4162821313c903f607e8e3485d32dac162c2e9002608d4162830306f6459c00b856d18750c0e00982c50ab20c5c11a8e350e9a1dbc3a5865306062f341618bde862f004c11a8e350e9a1844324880f062d0c0e728840916e10b161748013046a180c162837b1f463e3c00b85b109d60eec1df85dd0ada3ebc19081210606302c6ac8c2b1bda3062181cca118150b16174830306560ddc1be8b77066e004c11a8d8b0caa1d343c58d3906ce16e400982351b1619543c58d390e9a1844122823f05e2014c6d88b7309fe13cc1628161177601ec3488475171a06bc06a828507123a521b3c30102c22bda19bc013046a0cdc5e6851d17510cde6c586550f16371469c432b802608d400b856d16ed0c0e181832b002636ec2dc8649042a0bc43d29097160e2ee4267432b8c92004c11a8a99062f084c4f64303802608d47d18f8f002e13ac1dd83bf0ada2ea429084b5125a014424a821302a10ba6009823505d229ac1a28a91132638d43a6876f04260a9c1618a9285d329ac1a2899305d20c8c19385b905e20a141088b0685d3004c11a80170ada2a3a172c2531f7d0b6e24787ee846f14e411b42558626005a123c7b31a71090e01e8070831f13cc5b741618f4e1dbc26d85ca81f70d14502409596d20ddc53540478e1613fc23484848037274427f8bca8027004c00180fb003605845cb837b154d006e02380030026063c344809509fe13cc121824706f6006c34c42478006006c5da424393a20dec4cf418f959a0dec5e541618026000c07d8689052e011c69c878b0f06197c7aa816111062f6443f886082c30dec20840fb802603ec4768047191a184404a88cf1bda13fc6418bfb05ca281207dc611008e004c04a80030c06091c14b88cf0b6a17147aa876f031e05846f6801b048624a449280fb19c9091e308804700260254001860307c2233c3b787a702c2063c27982c3048725b461b82e519d1063e0018611119e05842758d131be225ac1bf852d185242944b041618e3613fc1618a4081572bcc1a289b8803701ec248869300360bc4055873c803743bc174800a8027063c00982f104aa01ec136824b003605841bd8aa90632361a0b0c047012a004c178824704aa01ec136801b0c22092c0c784eb05b62ff418a83da8037004c178825500f609b41258243031e0c5c1b9837b02c211cc2688a9d00362b6c88d8ac682c30cac56e8ae10606058218bc04700260bc412a807b04da092c123824309e6063c30884eb012a180c2e2876f05b60b0c61e8cef062b080c1d242db8c0616c435285b50ca223043818d8b07760f5c189840510be121c21c8425066e0b5631d884684ab091c12184ff031e18443018255132e28241bd8e190a9e445a12ac013048e090c27f818f008e025412a837b08d2269400d847313460c6456a425585e2180c2e2876f0586180c2da8f5509fe235c52388c1077628bc88c887b1151090e0c78047054e0dec00982f1052e184412380950c0608bc03d826d0496090c647856d0b1a17143ac4243852e08bc153837b0c22180c2da8f5504860954615820319f20e9486b8cdc8487180c2d886a50b6a19441258c2f1a3a080c3818d8b06260e9442f84c119c108be153837b0c0616d42e283451eaa1dbc51a8a390fba1f6407d418f848e0254009822f09fe0bc4308800304862e744e38b9900f6063c26886710a9e1eac7f24243848e0254009822f09fe000c178861104860b1403d826d04960b5423984d114f60ddc5c5801b0ab2446c5e142d580060cac5ef855918ba0582162c9d708e61aac7d54243845e13cc27f829709d6180c2da85c51eaa1dbc12182c3058902ae10880aa858b0bc4001807b04da092c30185b50ca22eec5ef88c10aea1c0c1dd855907ae0b1407bc0f717ad090e00189d70f761efc07d89d2845f000c02382f1172a2f44121870b0036000c2ac82db0c220b5411742db8ade1d64353874d0ec21dc42cb8e6e845f189c275860b225a12445b98d9321b20e1c30e822f0af611640d783c90969090e001887d10f20a5c30185b50b8a3d543b78bcd01f7172c6f8896b1bae09e2009c003008e0b6c00982df06f60de466b8a5708e644442988a5c80270b6c0238247012a0d1407d8013048613cc30185b505563d5411c8b21164a2bec5658d728557180c2d880171f5e17742b6832117fa21241ed42438c0626bc2d882390d4a362c50340138486011c30185b10d4a3ebc2e48683048e03ec27982db09d602541558013160a2cf442782e58922187436f81710d260f7424b87ca802717143b788c107760b0c5848b4b10ae2d044fe861d0dbe2d8c2738012855708e47ee80171b160eec2ee8321024235646778dbd19a5090e07d82db068a180c2d886a50b8a1dbc16184e881f70b6c04a804701f62c8c1218bf904720aac64090fb191d0aae6b986df0a5a0f5c3278c8e81f7011c15382db048e) (ReplayFast.packedGroup 6 0xf441e485f90bfa125482f87970fce094c119826d0d9237d41e3401180220abc2dd8527079a43243a3861106660bc400189310186211c04780a5018a13ac201862304da1e14129869d101a32a4090810f21363574153870b03a103167e0890101f1030e2dd8527079a43243a3823f048a203433583510b560dfc27587a28023004c1348245047e0bc419980030206004430e850309220314212919f07ce030c0a840c58922140c0d7838f1f32032435940118666004c1348103046a000c3088931002213ac31191950f0a1e2c3c687870cbe1a0c3a686051b1616c41db86f5037a1c2c287870c80231504009826900221844081825d048a08fc11a80c5015a0eec2c2821906fe33ec1a884b6818b18440098245047e08d4178860b0c7606bc1bf838d071e0e1c7cc87150d660eb48c280c51caa19ac09f83bb1c0e15ac2c182198e963d54322413f800604fc21c82230431040e0098245047e0bc42868203074a0c3408b8053066a22c4478801304060e9418683bb0c2208d400181030b0a19543a6878b0c461c2c0b0870c866b19ac348405380a636c4348411785e2182c31d81af095a12cc1088387033e2c1c08b833502d2022c06b8e54861b1434122823f05e202b431d81af04220e1c583808b1caa1d14335830d0aee0274429410384060e942868013048a08fc11a83a11c1602b630584250be217d42fe8495092619ac0818f91018a02b21d0c2f1035e0dfc1d042af8b76149c1e690c900f61434475842500c204dc2fc85fd121a1f9c12983b904da0abc83643338006142c1e5820f04260bc432483d7023a05f41cd837f06650f6e2b7865687af142c29080030e8e0f347e080f9038637ac3bc43cb8a160fd423f867d0be217d42fc85fd0006083c109840b0026345408e848d23310f1e286814110650cf62db90e1067a063a1dac5b708360f1c77e433d8b6e0f2c20d8efc865714ac05188308287050c1d142e9883600ca148c0610a560f347e080f905d2052c14882830cd50ba611f824511561f9a127c003035507e60fc824e843b106c1e3857722c507de2408fbc8357025410782e9012a0cac39a82f103ee0cf429489ed035613fc1da84ff0f8a13cc27f809513c2126410e81611a8d0bfe3088d39119e353c3c283190bb6359a174c2e9041e0252174c09505fe0cac19e85290e6a27b40d584ff05d20ed689689d316d6446423983bb02290ba64d5837905d106ae4f687351a721e3434183b516d611cc0d58b76876b396c4f2433d8e6a365c1a289e50a3a277a195c20901290c0e2d890ed002d0bfe04a820f03ef0c0c195873505fe0cac39a86110c461e3434188e703ed0cae181917101290c0e04a820f012a08244f6893f065612fc18183379a721e2c32f86710f0a1d34308856d1b163fbc2e58fc50b1a162c0788ff708a10cae49f832392623f0a181cd4716ed0836106820105e2392413f80e1083211e402e42c5889e2ee214fc3f707fa147a12fcab109fa13fc5d2425599aa1d420b2c79102c9087604a86050e9a07844fd825f1fde0eec82b41e186e617120c7c33d0f6d02fe5d98ba5017e2e5209cc25510bd0256001829f03c204e41628095069e0c0c1958747031e0c8c2798c1b043a2a22191c1e1053e2a2c616821d86f608720c7c18f16e50c0e14f8302812b078414f82c50272149c3088605012a16c42e485b5119e1a9434084eb076a0c8c6128a91185a2fcc7a4874718350c8e302916706262ec214fc003058a04e43028323053e13ac1eb85b70a4e23ac1e68fc1219217f419b890c87af1814162813903c20a7c191809509d601842db8db707ae23ac01a823f0d290f5e1da86050b623ebc2e287a711d61d1c0908bed0b2206ec11c918915fd0ed65b98ded0e8e2dba195cc2f09e61d1c60e432383c204e416286050e6a0a7c17fc4ff09e61d1c4f0429f8d8a0f6c20a809483ef442c5b841e18c9204e416281e106560a3a0f0c2c50272182c2938649005504e609c829f03c2192400184c90c220f8410989ed1326277c1bd8e5883c304e414f8d390f1604e400182c507ae16ec10989ed030a0ed209cc2c50822107c2758139037224fc03d81f705e20a1438c8db1095609143f3875302d607840cf41f78006371430283230b8a16cc3a1865505fe08e46c581f6883f104409c82c5000634e43c18f55082a1b14193918905bd105617882850e3212ac12287410f85104609c82c5062e084c00189ed07ae132432483e1135608e454c89e887c3084c4e143d78d8a084c2664139858a16dc1eb83e10272000c04a893f006a08d400b856d03ed04e600183ab0c0a16cc32a85e10d1a0bd43a182ff027237147ee82390b22362c2518c0a87c3000c3088095119d0f5e16283d7000609e426483ab0c0a178434682130756270c4ef89db1356264c17d823902620c821ebc6490a4636dc2db86250f3a1e9410a85e71c7e00343a28daa84f334e43c283ab05e90876302916704f2234c10e8e18853f000c1818dd11b8a0a7c1eb837b105a2a2a14fc61106460a7c57e8e4116010c0e0018611058a181469c83db119e1e2c2dd8303030a15641bd8a9087b7000c3088d39119e1e141918a6b11762b921ebc2c50b76184430286c50b6637440c283d6853f184414f83d7985a390460643b5a23a15621b3c5270a1a245219ec2890f850cde1448b2a8657))))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc0568af4837b0d144da89b70a621b143d188ad135a0dfc238833d0029057606b800b02ba0e1c6c9909b002a06d419e88990f01057609280d702ba34e43c686830f0a002c3628a5f017605964738b8482bb34e43c1872d0f0a1d34308834504721d1c0de8d8b12621e8c1bf815d1441035e00580d71a721e143c6874d0d0607a45788aef15d214c40b241e9824a002c1a289b7135e396c27440d78a52182c00581e9060a426c00a81b71a721e143a681f90c3a124486c80d70ad6052c867857e83f3049419141e9801642f469c86c50f1a02ec1ba83630d062e14298850f162906a64d484ff15e106961a289ad112226f20b8cc350ab105962878af6824b000c0924141973631ca092c213024904d611c81de824b08240058165034a13ac092861d02e20d8410890ef00f6080c8b2817501c2301476e83df00261e04202412589d6049403d81ef213504961d586051652282c67f8135047216d42f085b30dc61a3432a82a9024a109c0a041a582ca08240058d390d8a0eac17c82df064e0c142a191871a15059610481e909d605941c3909b1da207bc19c825304b6246400941658016059410481e90c4218141d581a503522e1c88b41a58b8a1e9c0d282a7168a2c4c4628b38834b06947f241a98c0a08e40ef80170ba2176c0d482a719f2319c4628cdc835313cc62c81a919a635c456141ef9da20cb40cf41e98016059410481e9170e3f0a0f4cd390f0a1cc413c909b034242f4362837b05be0c9c8258a5a83bf181418141d9a146016a0abc6d51c760544016824902ad06f63a684c711023f720bcc30705c9059616d831482bf159c25c84670019055e3a380128187022c04382ba817f015c064409fa2e2030a03ac3c90fcd011e07082ed159d004623584048017000c14b80110016011c25f861d05e2083c10480750a56029c6dc8e49145a08fc122825d041a415472a8cdf02ae208203ac003013e34e43c280750846038c6c28337080101d63a68074813f000c310816504be079465c83450ada027c3ec8a0f0fba0efc1ff81150eb21dbc3d3858d0b9a25ac6f882cd02bd027e0f2860508e6058470c874d063223ba023c00b0022000c02382f1041e18440b38d390f0a1d3404f852b1b7228b411a820d232a15641a28416813f000c0b38d390f1a1a0c3c18f550f0a0c943a6809f084602fc72d80ad1731027e0b38075868a1b1418c831b1b160bfc50940478412002e0088047013e002c05284bf00ea05e2052c5bb042a192428380a482f3000c12f8d390d8a1e143c187611eaa05e43868bdf060a1bd46cf855882f334e43c18f550f16197c19b8003052e10c4443886081c72eb419b8ba880eb16ec0ec84eb00ea085432480a58a4611fc3d2856917ca0e3429e80e280eb0d14302829303ca32e41bd85c502f20584507400b8016097403a400b86c243bc0b882f1040601ec30e800b04da021c052871504a60f3a0d9c38d01c1027e0088047013e06cc32487a5070e0dfc0018605037a3f120ecc61103b106f6308890509aa38820d9c2f10b76000c30881670c461e3434187831eaa1e143b083250d8a06cc0ef81e9046a0ae4137838b037a08844eb8e29177506f689b85590dea02b438541b3863206f204fc04704260bc4101807b030618442dd84270022000c14b86050366188c3c2878b0f1a1d34338868303b20d1c36e86db0c52179421f81df046a027c15c826d05ae092c22681e90ada3fbc2c7804507861cfc11e8489043e1dea0f4cbcd21fa2eda0efc6230f0a1d346c582f5232a29ec1bb85590dea2e2a0ecc6230f0a06f418c88ce837b0c943a68d8b0b020bd42ed837b0636129c55b41b3808e084c2dd84270022282c7a9800319fe0dec30285b10b6616d42e48faf0d4a0614371867b03f21bd409a82a9024a08d418e90a3108d04962c28d8b0b0216442b885730946010c092890b0c9505e6309856d06f61d5400b83130939038e0ef87151f0902b68a78336808f004400182970c0a004c11a823f048a099c12e80ad0c3a01d482a8047042a19243d28e6906fe0e341c781531016038c1a288630ffa0d6443b41538a0e03843e3853d07be115c7dd85fd0365011e0bc8003008e054c3864179802608d40018fa305ea079465c825f02c208ba056c003015a084c32487a506fe0e1c1a98345084102b63088013046a06f40b381791f461bd405641bd8c22004c11a8003028202b437a817914160dec67f40ad80061c34056815386ca207c18d82fe8283000c7d18cff0556005c7c7856d077e32d46f68ca6815b1c2c50584f304ed01d630e800321de22dc8204011802214a403a85bb053e0f3403090c9052207a203ac01100ae0ccc06182f100ea13ac1fb84030a0634e4308878d0d0602b4136813f04a614a4406814103b2074c84d848c828307645eb40ad85e208d48ca80ad1b622504497912112a902b611f8529000620341a8837f12621e8a03ac3330022015c29480750c3a415c248919f07f60f9c1e4813b09be13940fe80ad03b2002a056c23f03dd01d600882f10186015c2948075015a032409fc08b10a102b6129810302a609b203ac3330022184417880c300ae14a4001823f019202b46d8905f077624c447883511fde0dfc10c40578142091403a83d10296015a081c02d060e094c71640c992de1b0a061c52900f6444c28685af0282) (ReplayFast.packedGroup 6 0x80c108817501c23b741ef901f007e1012029c00b00a5012611c804880a718142d886a500a62f4c5ab912f1a3d014e3028053177a43dc5f040538c0a16c4393813900a6031c1de83c10c0a16c435280bb0b02362c0938573086225ec2ca4139999232b45d78cbb166a15b48a78239200e1602063c605018e06fc081c56d039d03de3028273173d03be2b6813880a708e418e80528163401c7f7409d802e0c7433640738a66445a038cbd30ff62eba00fc6050b6616c432a87271fde007a029cd891685007e664902517c1001e10980070016060c1a5862d0cd2082400f82af05e204dc0a2818300a616fc03d815d144e15047a080731d51014e10187f302b216e41d2850d00f60f2404e830d01ed007e0058183069618b43348053003e060c2df874700f60f3451385411e8e090c754401f8412001c0a280b100a604dc0058183069618b433485bf00f605745138541003d014e003820900a616dc2938137028a000c3a3850d00f63f041e68ca9027a17c42fe825308f2120419d816d0365014e1048007028a02c400587f3026e04840c1834b0c5a19a4302850d00f6057451381ef0a82426c21985b51f6203bc03880530206094c0e6863b0d21040e001810304d9014e286807b03de426c3f980530c7607341c9816480e304840018493095e0f6405d802b008a01c473e842d1d4505960ca833880a710cc28681650849001e003800b03060d2c316866900a60bc40c1807b21de16fc2a08a271d523d042e08f0280a723ac003800b03060d2c3168669041201ec8778541144e0f942df801f9d521d5c771400791d6082400382f10b72143403d90ef033e08440b9801f048a0c3408b8052803f0bc45eb826d0d760cc40d784b4800f0824005850d00f607bc84d820304220f94219850d00f6067c0b4800302e2001c12480d50062089400f83bb096a0f64587401f800600aa003c07b0a1a007400f869319a201541ec85f90c7609741d1800705c233ea0b8c92701aa059425a86750c760f642ef83a30b3611842024165800602b20aec1790dbe0f740194159826e051434a87e709ae258a0abc23f12c504963028f8f11820c745f04103846a02ea048c52701223a12077cc87192631245578f491915038e44881710301035e4488f8f1182156411c8b5e817718142d986551b16077c5f040ad877600ae302802b11822d8202fcbbd231a2f22015c605186a23045f0400b815a002c015800300be022484d882f0d8a02ec3e084fd10d902ee005802b00be000c05d8089213620bc05686c5068a035a056c0ad0056002c001805f041e022484d860502ae038c1a287fd10c621dc462887081c71f543eb87c9118a1ed2056c00b0056017c0018089213620bc05686c5042e1f7c12f40ad801600ac02f80030112426c41780190052092401380ad02a2004c36284eb01f102b60158087011214a405681dc81771bbc41440ad8056022402f80032136002c417801901a6033c0138547015a124436284eb1cba0f9c33b40ad8056000c02f80892136002c41789311f8613ac89681a50499017e109802b0032000c01380bb015a23f4104805e815b00ac00580ac817700ac00580030112426c41780190052092430282090026149c3a380ad09d602ec43881a5107102ee27988d51272231440a40ad8112426c001882f0d89017e0ac90ee8057000c05d800b00560494056820f05fa181402f8345032213f45758a71174617241ac867b170243cc4c5405f815a02ec275820f0056049400582fd0c9218140718347132227344e489050db6122c28286eb0a4611fc2b48be5042a14b429e80e1201a017c6b882c103c60e12071c0ad0176083c015812500160bf431086050b9216c433f80d7136a3bfc4d8848b03be12a4189857d0d51035e30285b30caa08e461a81df1b16128c50940bb8056049400580bb02ba0d1406b84bf0d8a0be466b8327066e0fbc12340d79a721b1426c832707560c1407740bb841e02b2015c125015a002c015820f0c9213ac05d83cd018a03e4025805b051d02ee0ab84eb0a42004c6688249005a040c0a88196805702b4092800b041e055c1d985210c16192418283e3070e0ec40b781c70056096400940ad8006035c092800b015a097c74f83790472077c2e881e4815b002c0d480ad177e34e436280bb060a03bc5e6833717a102b606b81a9001634e43c2878d0d061b140de837502ca426c0d087831eaa1cc40fc84bf01c6384c5e180ad178d06f64738aee8353035c092800b068a42f44d889b50d8a0c6c12341a5847230d486681de81af0494005860501ae06940d4912d037a0c0453b89cf0b9219ec3a382c9067e2e520dec60509fe0b8c2d887470d4a004c11a8d8b13a506a60d280d7024a002c302834505c606a412685b10d4a1d1c0098811137506a61a284eb047230d40ef83bb024217446ac89cb1469069606b8125001606940de81a916922bba0dec3010d8906a606b800b024a069469c86c50f060df47aa8a7f015a29ea0d2c34502bb0b8c36240d7824a002c29480d709d60574126849112ea1094483813b03520eec092800b049a0f243f883b10349057606b8125001605742758529225a12444ba8425120e04ec1dd83c90fe20ec42ac889106ea02ec27f89c482bb13ac1bc8239186a2c640ef40d7824a002c06b815d1a721e0c7aa81bd15e2)) (q (ReplayFast.packedGroup 6 0x4163825b0db200e4741406585e2071c6348c7118de31b402fc61702262b5472980df0a6614c4239840e808f2f9c1158be08043002c01083490db610fc001800517ce2f4c00f86f502b208345f08b9f0ada185c2398065058604547d586d70e5d0086005801f0dea00141b98c7118d20c640018159041a31b462485631b15007e00280070006002c81c8127060a0e1c84d81a1003e2f4c5f38a8115f22f840db81b506822f2412591591b0e1db48bb401fa1360684005837906322d5c5b08d8b169a45643a54005800a083c0028649000e000c0058605003e1e941bf838700421ea40b285c50b6a1e9c371804701322e3c02f81a71791026609489ff1462069c1ae4047a20a2b12010c00b000a007c3248205042a011c22687a5070e0dfc2a680030c0a00842e485b10b8a16d433d8faf0f4e1b8c056809906922a0432186db06b2072c0d186190a76191a056cc6f1546174c0e586470a2a319204cc2f10b221c9411a826f056e023c0e88df115bd0086001860500422a045c78359179100860108235013202764a28c6c8133181420940218b720bc43028bd70572023c137802118422a8a010c60506b5007e003800300161814010809d0b6a194c0788109003e04a45518ae304e229a200fc00b0006001c0028021013a007c30285b11f5e059c2e4867b0a9a038c05683c114d22d945b38e19114602640e840ad8c0a16d432981350ab209c45c7409da14e18741d740218016001c002802100061ea409080ad19450086002864900420e1c1cd802b000e0c14130816e8057187446d40218016000c002801f0c0a16c47d781670c0a172433d802b017605a41dd8b530916008407b81d91501008630b80ee803f001c00281650006002c285811d0c0a16c42e286a50d4e1e9c00f8be11b1637c45ad86b10291007e30285b10d4a3ebc2898b4d14d22c744628b42800b002c09286050b8a1e9c2d886a5000a0bc401080070006044400f83bb013a031c6c9909b04fa074c2aa80f2813b000c04e8baf093e3322088ca4f0222229c6c540c78c0a16c47d785c50ede1e9c09e8003003e0efc05d82351b72070435b88b311ee23d40638c48827b000c3028baf122e246c6678c511992031e70c896b0b9a04f46f84005824a001401080070006002c00a80c6821315645c7827115f103c652689ff04e22702063c6050b8a1e9c2d886a70d4a031c0788a0d0c2e37c46c58109029103c606386050b623ebc2e4867f032e362430285c50f4e16c435380bb00562d4c2be86170b1637c429a81490e7e3fdc0784167975e31444228b34824b002c0038021000a049400181550c0a16fc3d485b10b8a02ec35287a70222007c78083f1080607040228e190a223bec74184bf074d04960108007000a002c09286050b8a1e9c2d985bb00061ea40aa85bf02ce3c043bf8a4f12d638640c2854f1a45059e30285c90d0616cc2dd82f109d6247c0ba4125800a0084003800300161ea40aa86050b7e16c42e286a50d4e1e9c0928f01149e3a7c6c58df10ada185c2c682390d610496005800700061ea4288861d214e05ca002c021000e000c0058605000a16c42e286a50f4e044400f80f30d6e127c45941118c0a1dfc5278fef12d608c42a78e1881e718142e287a70b9219fc00f81110d6e08c487a8cb0800b00840058007000618142e48683000a027450c8cb119760644473409d941a15b430285c90d06049425184a1013a2f4c4738bc8800b00840b380f30016000c003820d02e602b484d81b51b260a2414383870a5616dc10e80050595042618e86b081e7008400381670016000c3d4861d11b605cc2dc82f1017608d45eb82b91cf23e6423b87a50c6216e43128003017608d45eb80f31ede04242ad8d6a82e7031c30285b11f5e065c2e4867f017605a471887f704723a7a0b3c021000e002c0b38a270c0a0692010c007001605cc01041759a4624dc2a940218c0a17143d380210352140c248817503e605da0bac5030922000c0ca8175126a467a0b9c00b0c0a17143d380210c3a1244281817301920c1c129833b03530dfc68141a58b8a1c843d3896b1a3d065e5e98b5704722f8a0cac1af1f3220f20c0c50302e603220abc30702ad05e620c8efc82e7052c1e8916c82e310741e4917282cb000c0b2416d8b6e033420c847b13a905a65e48d0d18ca2d342b685ce82cb083c0be413d8b220e041c18239124104e630290f681fb01843cb83d3029612d2003c0030016001c07e88b104122f7447240fd800e022484d800b11ca2604001889d0c0a03f410490ef104a04841ac894881fb24cc17d89490c360992003c213000d014e11c80fc800f001c001800b00a600fc09e83871b2609bc09c82f10dea08240e3815d17a62ef42ac8c750e11057618c837b10aa2b8a09cd09b0342002c09c815d177a25e45e4415d86f20c6c5ab8723168504f6001800b027a05745c7820917b9057618c8373062231b462d8489051905665ee8b8f06f62a8a09ecbaf06e63142093c12715f20dd45c7412786f20dcc58e40c799922ebc0248b3480a7001c01f800b0006031c0298bd319c6347c244861b01dd014e001800b03060d2c36e805300f60bc40058605024e18142da86510ada005c11a826d04962d6c2c6412799e206fc84440c7801618146648cad21ee32ea01fc07b00060d8410490ef0a12) (q (ReplayFast.packedGroup 6 0x29aa06bc0d71871046e13e838906dd03ee07d8bd8815341b405490750121045e1bf86be822b012c08781d702a1044e245843c8143028415d41118002301a084c1f121fd03963ab80e50ec901c667f8070820b000c0ed8f9902aa0314609400b8ade029c1738471001503ee00081aa81ef227c142911501b212ac1b784671ee60da2079c5b9050a445406c8467016e3dcc58340f18b761e0419587b081df1d440c740e7800230fa071ca950262304206bc0010e65033e22f88fa818f00748a84077907a01da021c04315f102fe0a5866a808f011c81c8a80800f13ec003405d80ba24fc60884fb186102f611d8c7e817718cc13d4087810e023422340b18002093a056ca27049e2582055c22500060922052c0b112d5027e304837b0b65027611c809980062df203ec50b01f1019623f8da680bf0004618405d927e27ba002c60501ad0006001805d04260004044909b000a221446c896512e60dcc02f8001000a25cc4a689650c260194720890880cb033c1d2405f800200144a6892b09e63b2c6c6878280bb000c00280010fca22141a28972807f0a6c629400180060002010c39300373514583400780be239a000c007041e008400380010c920bc4102821507360e3400d803f0026425c11f82450d16054a01fc001014a008200dc021000e000410981650f520bc4324839b070e24440028ad918d60d646834007804200fc02e80050c0600040c580bb05e21844032807d08e6027404c82c30b8638643b787710eda0dfc3b087871eaa06bc31184eb02b6006c27f800706e628f46cf89f8813b001405d806500fa00040ab86f5013a11bc1a684eb017e056a04ec6c501562c5a04cc6d1147d0196010800501761d1c0ad8d390f1a1a0c032405f9f6638c202ec00500ba346464a800117b612ec02f8d292236341a02fc0051a321bd4635837301390176010803f000a008468c87471486061c84182d28043008410980050132017468b8d2b17aa18445e28d5c80bb026402e8021000a017c6758cdb190633941518e9880bf001402f8bcb1a3232cc15180bc80bf001402f82a309da330a02fc209000a206402f40998042000404f805d0042000400280ad0026026469540ad8a1a01ec11f8245061a045c19a4099818e346202ec02104260084104802100020abc002805d19d632945da8ac105460dec131405d800a0174151805e80bb1864002805f000a188c3c18f5500b9017e68c8bdb15b2330c098872280bb258402f805c8043008400080050c921e94107820506fe0e341c386ad08de038c0738f4f015a33ac5ed80991485039e237864908162ae4296900d0235038e00286490f4a0e1c10783d71e9e02b46758a43198613c434f40df88e6014a063d083192a33ac23985331f5502ee5e58a33068a3462056c005115e354c0634021800a00840828d390f061e347aa8683020a24c4032805d92d6344a010cd1919d6290c69382d112fe453a000c05d0426017410780210176017400990a10c92001434486c5015a05f406381551e9e13f453e8000815b180c00288af015a2afc27b8549133d02ee06f802100ba083c002849b0c061a247a780bb0d8a22bc27e861d133e28a446d835913f1037e010805d000a031c10780050176059445740c791862e9a05dc0050d12192425f852f005711fc291850b15720a3c5f2816d0a95008602e8021041e001425d8bdb15b202ec661802b18d6341c09883588177084c0b240ada1360e1c0fa80e68043001467584bb00ba00842da8f551a4e0a544b5405d80ba02b40028bcb068a28cc01f805d000a02b45e58b4f06f2001468986130c06258488b40ab8c061374362405d815a02ec01f80050156017400d8fc30a622f0202ec6110c060d141bc8a411c8228443a3805d018311cc70c40bb815a001405d80c706f20302063c8f3176903060a68603119e17146f68ce902c2339205dc8f3167502b60028d19015a00145ed403f862a00fa056c00516ba0de4304809d800a420c88b85311a0d026644a8cc280fb01745cb406580ca0d144738bc080cb239c514405f92c2357202ec0fb1929014e299855112fe25aa023d03921d1010e59a813114d1006628f805d0776101c7c44017880e3d92005c64d018223fa003c5fd060e0c2448384b701920542002c00b0006001c00280890032009c3fa889d2136239400b820f104a0544094804305e204fc6d8823507b62622021c0870032022c014808922a6216c1248eeb1dce279c1ab83931ddd005e001800b000a22740448007213623941b987f512be010c4c4856f008e0bc409f8235002d011e2b7889d22a6216c32b8053024204b441289031239010e02182f11b61010e001889d0fea454c42d898d06e61ebc03e8605098a30d40f081df002e010c3a18191024615c42b98e5b0c9500e62bb81b701aa1f9c05082ce803f362c4a28d870e961d341668f550ede25ac2e585cd0a6e2482002c0050006002c00f864900421e94107838702b1008681c820f21d22a0200fc0030016007c178802100722f4c2ac806506fe2f9c02f80470b7611cc5cf40658006002c17881c700bf2f9c5f0912b00be1d643d385750d6237c201cc005003e0084005831906e600e41bf8387013900e61bd831b06e60c641788297000e002c03283051b26426c13781ed0b7e05740db81d303aa0d0477b8ef91de2) (ReplayFast.packedGroup 6 0x1b603f80830c1a182c44d891b12e2017c36387e2805f014c01a840b1236017c373806b11c60c5c47b88230102021403f89470f361ce434386c1113600bc0bd856b046a25c41df843480d7014c41180350c92020403f8083069e0ddc154835f11360dfc463877d1f6a23841cd82b5055a3b3a02fc081010a1a043cd894680bb23442dc828504a9015e03f808310e9014e107803592ba251c04080851ac61a043d6853112d610c2013c00303910096001801a8047000c44d40218a5616dc77e844b0146063200dc02100360d14073402180360d140008c3900420474094837b03be02740c1801b068a000461c802300420474094837b03be08d417880250012304402e8dff180209d41aa826d08060fcc0c0402580360d14011805f004204741bd8001187204e460f40218002006c1a281831886008c02f8c391192061c0ab82f1004a009c0108057183e032427a823f1b72037c093402785e230e42b688c90306304402e812d13b230046dc820d1c9208d4620826f10a9009600d834500be0004621856d09d60a7c0938473004a140c0ad8c10804b13ac000805f00a6307a011c023041e0472011c00100360d1462181c500463044012898506f619240008c430c1205f2012c18300360d143f7874700120fec10a80928047006c1bd86490c2e396200dc18302460262007c08b011a03440698e248013006c8cf80030012003c1e8802102a2043c0008035049e039c30b83c90776008c3a7837f1c8e093c073874b1fdd008e0738fef02b212ec7c6401b804600840008035049e039c007800307a20f241dd8025046a006c0198185004d009631d8021001e1d1c178836c8037003c25985210c76008c0108001006a093c073800307920eec2818747092208d4178802500021d1c0078035049e008431d852105e208d41dd819b0e96194c073801b04de45ec0354025804a009e0ac8102804b0a1405c811f160e0094066817e80470084001800f07a200240138e1d02a2467a010c4910a06081c09d800f07a20f243a3806d004600843cb406d800200d41278747001e083c07386170922140c103813b07920eec00483e71fde1d7c3a585f30bde04bc32881610fce0524125823304de419c035c937014900d600480030002035a014d061057d00962f7902d09be02dc1ef82ed160d003e88c82f11b52003c0289057001208d424887ef0a061d1c00182230cee043409181af02120094082837f07b201ac4158126801f0bc488c863b20ae1d1c00082b900da0afa004c009223218ec17880c30e8e140c6d4800f005204dc2488f130d263e2c00080350fce3e741ee80cb09c900a68ad84e7121d003e3a3800f004700c4011400f8012446470e83d5001236a488c8e1d0fe605a41ee87ef0a061d1c0078009223236a431d84910fde1a4c7c5874700020af403c87f304fe0a0c1ea83dd22c60d54095807b04da0bcc06e40238b7215e403a40218b7200a404580d10166062a004c00900463e2c3a380010b721aec0f8839300422ee413f83908013008c2dc83c909221a4c7c580090e8e182c35d8e0f233e1d7409b8db10de20afc112803280eb0a0c0c540238e8e3e2c03a81630002008c0098a8702b244d41378c3911a631020b1c74700ea008c1e484910d2644943a787c305020cd435c82d480eb008c1e484910d26000437e80750f860894707833480eb000400480230dfa0f2424886930a06182c03a822900661a540b58189033d01d67c5807502d604dc83981ed108101d600080230dfa01d2081c103187104be47c89731292058c4c440239f16140c3a3800107ce07ec09781911c7e008a0c8c3c90a060f9c0fd812f032606441e48f8b19f9064e24886931f161d1c000919f0c760af403c8799065e0b641c882811f5200ca097c50307ce07ec1e484910d263e2c00083fb025e065471d854701a638fc23a8192832b04bc28183e703f60f2424886931f1600040cb8e3f0329065e09b8c451f2206561098546825f140c1f3849120a6137c2f9816b079212443498f8b0002065409787e6832b3c8c0c9c18500650646178813e80473f246c787950e520ada004c0010c4e18943a3862f223243e40118e3f1bc200220c6c08d05d1062e25e8869097106261f483f912b506067bd818109c1042608481ae830f0de402441578246055a0c2c227044a41f47d3418183e643fa0bece210b8a2b4a0bbcb7502622a320bac17102e7084c09a4171800205c4279816e82e300041278c1682df30c41278c2882db2c0c1278b0a827b000461c412b80f6142420240e58a62452201bc03701c903a6791813c800f04ac003409781d2025a0b4c49302e103f629480fc82cf182c49d40fb81f62f9a06dc5fd01b5059601d878920f503de0b28bca81e703dc0794113864a1cc4089416581622f4a0b0c491030102ee30490c280570f343a3847f00561b2c05d415d80022fc20adc12d13b1055e0008b0a813b02745854155800227ba0a9c0e316f905360008c40827b1d441b5409d813a30e2078c27d01e1002e29585bb001502660008098826b000c091412589ea14cc8bf41238002093c39940af89da181c844409380022c2c324811d015e049c0498123024a38ec29f818d03261c14739412780023002092c6490002048c71d85010a7e1c1473d81891d99048e3d48d08823b000454a83450006)))) (q (q (ReplayFast.packedGroup 6 0x2d40fb8527219200c400b906d003b00dc0774017814e075c0418014802700441e6911308aa01f423f881700b604ec0108115010500461e680170a1601f4009867d00c216ec0e18c45092a004403140178e8e005c2dd801d016205d436280030d11007600b85bb0e8e0004513803b02aa00ac302803f007a13ac00e80f8807f000c023403d8b8a1d0c3d385531c79007600b85b700760f342dd8527084a17f406d8b2b003a031c029839c80771d1c5138001130a005c2dd801b079a149c28688eb028a051c21280610976011c24385c90b6a1a047aa851903421d3c1bf8644802f1d1c01d8a27000612ec00b80348023053c29390c91196004462280a8802f149c1e690c900361434475814506ce10946228487008e005c048403b8e8e184405886030a4e0f3486481750c461e1c001813511d60d9c62286890b6100ae68c812519d5006e00d8001049e308a00dc02b0006006c1048154806f11e40bc402b800200ac613402d944e445a015c0951845004e015807c802300b4144830b20fa020a006c00b143500160388013001a01dc0028343030641c4334862d0c6200141cd837f0426004405880010c1636d47e2401183060d2a006c0111a7a01dc0098d5f006e355401d8d5b085218dc31c84411ad20014318860b000201044b3821104260e6c25f800d0e6e01e40428d651ac2132c0cc8d40802301dc00980371ad20014318800112ce08441cd800d033a004201dcd69000a18c472b839a806f004c31c8637007a00ec22380011a7600dc00286371ad2412415d8d4d053a05b201dc03b00ee004c6af860b07ce0fdc6b0803d1a76001431886370c1a04040d68fd70fa60aec6ad842b0422084c1cd82030e5201e46b4846d133500f603b803b00aa019c158804f0c6e179c25c85bf1ad100ee01d8044806f00dc1048076806f00dc00980051aa200ec1a1803f007a198c34b860b0c1a09b40289041107e04346e181071b5900de03b8013000a388c6a8803b1bde0d0c01f804d006e3654306800100be016404a8176806f00146be803d0cca404433386390c1607140ee821b0d4200dc04b82971c36109c70f83a9020229940998e2b00ae114c0358da11c2d017e10480010c16017c04a8c0880bf00043058c10809b00146ca860b0c1a01dc000804d0412054a02cc60b000218340a9404d8412004c002803b0c62182c000804104da025425f804d00ce1e94109837f00b23f1201ec60d007900ee12e800106aa00ec0028637057205b201dc25d00020d5402f803a80cf0824857405f800a18dc1aa82b90c6216241cd801d04a207c47cd805e807b006c838403b800a015c6be8d77053235e2009c3fd0bc617a4009845d08c2117c23e84df007605d45138e6c8077004c2308e66802701bc03d803d0c7218dc0098de507ea00ec6fd8075219201fa01dc00502ca389a009c3ed00f600f4002860b002600ec033826d00ff0b7407f81f101c100ee009807b03f6304c1fa807b007a001431c8637219212c43c04013807a01ec38b80050bce18dc241803b03fe1ca425e80130962033a01dc48300de01ec00285e70c6e1d1425e803b01d638ba037c07b07da01bc38b8d6880df355c6b085e70bc618dc2f4845b08c2117c23c847d1ab60e8c6b284df02e2130c5984045800a09b201dc5bf007a0fd41f683fd007601bc331843f1c9a399c72186d71cd9004e2f58f23000a04fc30586370c1a01fc0408013036100ee01d8d55008a352203dc0050c620e6a01ec03d07ea00040028e4312ce01ea01ec25d00ee084c000808b007a117422f899b015a39b201ec00500ee18c4104800112ce183400d80ff073611c403a8751084e0fb400286010c1a38bc6b48e011c9a03ac01e82eb073e0f1412781591c31022e1dd86390c6e118403a90c900f70014318866080eb01dc1098c12807f183400d403b807a00ec6ef4005807e0012038c07b00ed0166151828a800b01dc002860b0c1a0e4c101821304120004038805900f6099c1788d49013a02540dc807480b3000430580050c1a098413382ef05e220f44c2844d00b202740dd809503721fb46ae405980ee060c6ee8da51ba6079c39d82cd00b203b46bb8de30f0203d2038c00104260014305860d033211142a080ad1cc63674038831d04ce379a043ca270162258201fc0010bd600fa03bc60d00d3006c0918154800b18340028123000a0bdc17882ef04c2099c31c85e30bd618dc2f48fbf0a12080c043807707be137c104806908ca275400940878bd63c8c6db400584c217ac0438fbf000a00fe791893c800b099c130826b05de0bc417b80870a12080c31c85e70bc618dc30685e900ee084c1ef84df041201a4232804713aa10140a183bb000a00fa043c60d006902166ab846b1ad1006627d85310031020e1858a78810314941058a2c80ff148c23f808680f3050405e40758d12292a011c46f119d007e011801e80db008c490406b80461e8202fc25706aa08b4818405780ae0a841528e0480af375414e8dd880a70acc055403580360552017c30f0131006608980190e863182011c0230002093c45c402780120442011c971004e00bc4c380350f3e1da43b3868f00462164035805f11c6246c31381668047015c011402f80460c3c0e4802f10b201b43128053104600d43248081010a01fc31e8521128e246c3cd869b0d81) (ReplayFast.packedGroup 5 0x45bc013400d80020034011801585e20062006c5310342005406c84071ac61a043d6800c802b022400a805c802f0804002811b07320e5c3c08df280270a142dc8627014e14ac724801700250086000805e803f084c00e4019811200a200ac0890071004e89282c4800f03ec029801b002601d410780f70a62001c02d847322be01da009c00700b6006c0408055003e0144586802c800f006c2dd8013003e00b4003801501ed004e00d80750042004c07b801100a20064104807a80ab016c040801f005a15bc0048061046e006a029c4bb0b8a1e9c3b780810b621a9c14b806b00ee185c2b68e190b1a37c44b585cd059a07ac03640338a6200364b58076801703641bf8df100ed001e029808300a214c4040848b2236016c488800700aa35c40058032800f020c02880812236016c2c9800d060a00cc0038387213601ec42681a112f20182041d11b0022016a00fc0fb003e0bc438c8235010201dc6e580f2803f0a5c0358081041e026c07b8235003e01da01fc239010100ae19082fb007d008e0158022810300ac09e407f8056309a03ec02b048101ee0158154808700ac02140798056038a03bc02b01cd011e015804680eb00ac0ac4071805608c2037c02b21c501ae015889680cf00ac6564065805633d2031c02b19c501860158bbc80bf00ac600405b80562e7a02cc02b190d015e0158c9280ab00ac5c7405380562df2028c02b175d013e0158c10809b00ac59a404b80562d5a022c02b189101060158b1c807f00ac5fb403d8056314201dc02b188500de0158aa2806b00ac5a1403380562a02018c02b158900be0158a94805b00ac0a640158a460052015c003005602c40008b7506f618440b98c29005a00447208c08805b000401580b102e630a461b8b7517f611cc6df809e8057000401580b1151900ae1048134805306d40db80a70b76392401480f08047310488d8c0080430bc481d401d800601a2009c5bb0a46004a002c0050a35005e0028394802b00141f14013800a1e72008c013002204d2009c02f006a00464758147002a004c00880010e8e005c058861102ea008a00bc4bb130a05640164015802e084c00a40178c6616ec2db828e802b01f429380650096142c00980030189004e65583cd222601a2008c0110026005c1e680b503ee149c864840d0e0217e424a8021101a00ac053801d002900ae864906d031e0a240af40218a4e0f3420685fd0e0202d40fb832b014611e483681dd100e0a1c07440178a4e0f340088013016a432409d814b002e03f405f80330042029c00a841b076a03541f540218022149c1e68013016a432400b80fd07fa042a00bc14b079a)) (q (ReplayFast.packedGroup 4 0x13c0058407129601fa017c01b0c1217143d385b30ce616d4298802d01ca456485a8d98804b00ac00f80210c120c3c023804b002e1fa4012402b807e0a5c00b8379003e1824015811100ce43dc03b402b80420a5c00b802b0062007c1538379015d00ae14b801706f2007c30481310176196433f8faf000201f46fc4029804e008400986090b623ebc000802a804f009c000804e804f0004010802f000204c473b807e804b0084187804d0086362401a402382ba11cc0224021861e08240344005800200140174017801e005a00cc0010075005e0008019002e0c3c023860902da16c47d7807f007e0c8401285d900f6445c298821302dd006600b800900f1005e001801f008e006c07b8009122216d47aa80328013007c0018009002a020403b80110002003401d8015097616cc32f82c3004100560078046802700dc098803c801f082400e400d8096012407b4005841e006c006800f0b76001400983990186005a007c00d0102003c016801500ae10248848b471146018c3b180090d4a1c9c0388111207a41ac11a8121063e0ca40034015805a0204298911b002a09bc7a6811700bd00561b883050045003e00685b9050a35ec007836f0bf60172006c08103420034178801500ae006401685b9050a2ee405086b8803315bc08c840900de) (q (ReplayFast.packedGroup 3 0x445c0018001003e003c03b861700220024003837b0009002625d808100ee011c00580730019000600f8001001201dc30b80030976082400d807500de445a008c0110001004e0008009010d002e000800900b2018c06080648003000c00580150006004c00f800100c21864488807301ed004e00b800b8002000c00340018056009c00080410016008401b8013061e01d430480290bc208d434390a317ad002e01580270002010400f8019007a0c3c01080750c1200b42d9867305e20204014917b046a09bc15b8275011e01140118436800300041bd800500490006000801f02de00bc30485b51f6217143d380250002) (ReplayFast.packedGroup 0 0xe801f00ee000c30b84bb0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32762 : (runProg 6 (evenMask 217) (s32762,get4 s32762 0) p32762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h55 h63 h64 h80 h84 h94 h96 h100 h109 h116 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32762 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4064 u27 27),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u80 Z787 80) 96),Z4849,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5462 u27 27) u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2965,(R Z6446 u55 55),Z2965,Z2965⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4290 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R Z4950 u124 124),Z1054,Z1054⟩,⟨(R u100 Z2069 100),Z5718,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3386,Z6744,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z370 71),Z4563,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R Z5215 u27 27),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2269,(R (R (R Z5823 u109 109) u114 114) u115 115),Z2269,Z2269⟩,⟨Z3649,(R Z7169 u55 55),Z3649,Z3649⟩⟩,⟨⟨Z545,(R (R Z4704 u115 115) u124 124),Z545,Z545⟩,⟨(R u63 Z1568 63),Z5330,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6068,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4114 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4871 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u109 109),(R (R Z5481 u27 27) u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u28 Z3081 28),Z6512,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z290,(R Z4314 u27 27),Z290,Z290⟩,⟨Z1082,(R Z4976 u120 120),Z1082,Z1082⟩,⟨Z2145,(R Z5753 u109 109),Z2145,Z2145⟩,⟨Z3455,Z6869,Z3455,Z3455⟩⟩,⟨⟨Z440,Z4594,Z440,Z440⟩,⟨Z1313,Z5259,Z1313,Z1313⟩,⟨(R u126 Z2386 126),(R Z5847 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3696,(R Z7396 u55 55),Z3696,Z3696⟩⟩,⟨⟨Z599,(R Z4746 u115 115),Z599,Z599⟩,⟨(R u1 Z1666 1),Z5373,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2751,(R Z6168 u55 55),Z2751,Z2751⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4224 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),(R (R Z4891 u114 114) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1971,(R (R Z5504 u27 27) u124 124),Z1971,Z1971⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6612,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4356 u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5023 u114 114),Z1129,Z1129⟩,⟨Z2191,(R (R Z5776 u114 114) u120 120),Z2191,Z2191⟩,⟨Z3527,Z6897,Z3527,Z3527⟩⟩,⟨⟨Z479,(R Z4636 u109 109),Z479,Z479⟩,⟨(R Z1392 u92 92),(R Z5282 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5962,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3758,(R Z7731 u55 55),Z3758,Z3758⟩⟩,⟨⟨(R Z650 u109 109),(R Z4782 u124 124),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1732,(R (R Z5391 u109 109) u114 114),Z1732,Z1732⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),Z6248,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4258,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4931 u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2013 71),(R Z5562 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3341,(R Z6688 u55 55),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z333 71),(R Z4414 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R Z5051 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2237,(R Z5799 u120 120),Z2237,Z2237⟩,⟨Z3586,(R Z7033 u55 55),Z3586,Z3586⟩⟩,⟨⟨Z515,(R (R Z4674 u114 114) u115 115),Z515,Z515⟩,⟨(R Z1472 u61 61),(R (R Z5305 u115 115) u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u80 Z2493 80),Z6014,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3803⟩,⟨⟨(R u7 Z716 7),(R Z4804 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u115 115),(R (R Z5410 u115 115) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6380,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4083,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 (R u80 Z796 80) 96),(R Z4856 u120 120),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨Z1879,(R (R Z5467 u27 27) u114 114),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6460,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4294 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,(R Z4957 u27 27),Z1067,Z1067⟩,⟨(R u57 Z2086 57),(R (R Z5726 u109 109) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,Z6752,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z404 1),(R Z4568 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),(R (R Z5219 u27 27) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2277 100),(R (R Z5828 u109 109) u115 115),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3665,Z7235,Z3665,Z3665⟩⟩,⟨⟨(R u28 Z554 28),(R Z4716 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1581 96),(R Z5334 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2633,Z6084,Z2633,Z2633⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4192,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R (R Z4877 u109 109) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R (R Z5488 u27 27) u114 114),Z1925,Z1925⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6520,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z294,(R Z4332 u27 27),Z294,Z294⟩,⟨(R Z1101 u54 54),(R Z5007 u115 115),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2161 u46 46),Z5757,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3489,(R Z6882 u55 55),Z3489,Z3489⟩⟩,⟨⟨Z452,(R Z4599 u114 114),Z452,Z452⟩,⟨(R Z1339 u94 94),Z5268,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2393 126),(R (R Z5858 u114 114) u124 124),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3712,(R Z7563 u55 55),Z3712,Z3712⟩⟩,⟨⟨Z615,Z4768,Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z5377 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2758,Z6184,Z2758,Z2758⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4232 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u114 114),(R (R Z4896 u115 115) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1975,(R Z5540 u124 124),Z1975,Z1975⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6636,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4364 u27 27) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R (R Z5033 u109 109) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,(R (R Z5781 u115 115) u124 124),Z2200,Z2200⟩,⟨Z3534,Z6911,Z3534,Z3534⟩⟩,⟨⟨Z483,(R (R Z4644 u109 109) u124 124),Z483,Z483⟩,⟨(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),(R Z5288 u109 109),(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32)⟩,⟨(R Z2452 u127 127),Z5974,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3763,(R Z7831 u55 55),Z3763,Z3763⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4789,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u100 Z1740 100),(R (R Z5395 u109 109) u124 124),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2877 u115 115) u127 127),Z6268,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,Z3996⟩⟩,⟨⟨⟨Z141,Z4274,Z141,Z141⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4935 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2021 71),(R Z5570 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,(R Z6700 u55 55),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z338 7),(R Z4530 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5197,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2241,(R (R Z5804 u114 114) u120 120),Z2241,Z2241⟩,⟨Z3596,Z7064,Z3596,Z3596⟩⟩,⟨⟨Z522,(R (R Z4682 u114 114) u120 120),Z522,Z522⟩,⟨Z1490,(R Z5313 u27 27),Z1490,Z1490⟩,⟨Z2501,(R Z6026 u55 55),Z2501,Z2501⟩,Z3809⟩,⟨⟨(R u7 Z723 7),(R (R Z4808 u27 27) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1848 100),(R Z5420 u27 27),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2952 121),(R Z6398 u55 55),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4031 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4094,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 (R u80 Z801 80) 96),(R Z4862 u114 114),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1894,(R (R Z5471 u27 27) u124 124),Z1894,Z1894⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6480,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z259,Z4299,Z259,Z259⟩,⟨Z1073,(R Z4962 u27 27),Z1073,Z1073⟩,⟨(R u121 Z2112 121),(R Z5735 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3428,Z6760,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z421 65),Z4575,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1289 28),(R Z5227 u109 109),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2291 u124 124),(R (R (R Z5835 u109 109) u120 120) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3672,Z7275,Z3672,Z3672⟩⟩,⟨⟨(R u28 Z562 28),Z4735,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1605 u127 127),Z5363,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2638 u52 52) u55 55),Z6108,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z4881 u109 109) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5492 u27 27) u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z3200 126),(R Z6532 u55 55),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z298,(R (R Z4340 u27 27) u109 109),Z298,Z298⟩,⟨Z1108,Z5012,Z1108,Z1108⟩,⟨Z2177,(R (R Z5766 u109 109) u124 124),Z2177,Z2177⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩,⟨⟨Z459,(R Z4614 u124 124),Z459,Z459⟩,⟨Z1384,Z5273,Z1384,Z1384⟩,⟨(R u63 Z2404 63),Z5874,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3735,(R Z7631 u55 55),Z3735,Z3735⟩⟩,⟨⟨Z624,Z4774,Z624,Z624⟩,⟨(R u65 Z1700 65),(R Z5382 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2769,Z6200,Z2769,Z2769⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4239,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z944 84),Z4921,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1984 7),(R Z5549 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3320,Z6656,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z325 71),(R Z4392 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5038,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2220,(R (R Z5790 u109 109) u114 114),Z2220,Z2220⟩,⟨Z3563,Z6926,Z3563,Z3563⟩⟩,⟨⟨Z487,(R Z4656 u115 115),Z487,Z487⟩,⟨Z1449,(R Z5293 u115 115),Z1449,Z1449⟩,⟨(R (R Z2475 u46 46) u64 64),Z5986,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3780⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4793 u114 114),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u100 Z1753 100),(R Z5400 u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2933 57),(R Z6292 u55 55),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4012⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4280,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1032,Z4942,Z1032,Z1032⟩,⟨Z2030,(R (R Z5584 u120 120) u124 124),Z2030,Z2030⟩,⟨Z3373,Z6713,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z361 71),(R Z4536 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5201,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2246,(R (R Z5809 u115 115) u124 124),Z2246,Z2246⟩,⟨Z3611,(R Z7094 u55 55),Z3611,Z3611⟩⟩,⟨⟨Z529,(R (R Z4687 u114 114) u124 124),Z529,Z529⟩,⟨(R Z1498 u94 94),(R (R Z5319 u27 27) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2515 57),Z6032,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3828⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4815,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5424 u27 27),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u121 Z2956 121),Z6408,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4099 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R Z4866 u124 124),Z811,Z811⟩,⟨Z1900,(R (R Z5476 u27 27) u115 115),Z1900,Z1900⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6500,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z270,(R Z4306 u124 124),Z270,Z270⟩,⟨Z1077,Z4972,Z1077,Z1077⟩,⟨(R u121 Z2125 121),(R (R Z5745 u115 115) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3447,Z6814,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z428 65),(R Z4582 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1299 28),Z5231,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5841 u114 114) u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3679,(R Z7289 u55 55),Z3679,Z3679⟩⟩,⟨⟨(R u80 Z579 80),Z4741,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z5368 u115 115),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6136,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4220,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R Z4886 u120 120),Z882,Z882⟩,⟨Z1951,(R (R (R Z5497 u27 27) u114 114) u124 124),Z1951,Z1951⟩,⟨(R u126 Z3205 126),Z6586,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4347 u27 27) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1124 u94 94),Z5017,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,(R Z5771 u120 120),Z2186,Z2186⟩,⟨Z3519,Z6893,Z3519,Z3519⟩⟩,⟨⟨Z472,(R Z4624 u109 109),Z472,Z472⟩,⟨(R Z1388 u92 92),Z5278,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2413 63),(R Z5950 u55 55),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3741,(R Z7684 u55 55),Z3741,Z3741⟩⟩,⟨⟨Z637,(R Z4778 u114 114),Z637,Z637⟩,⟨Z1706,Z5386,Z1706,Z1706⟩,⟨(R u126 Z2807 126),Z6224,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4247 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z4927,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),(R Z5554 u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,(R Z6672 u55 55),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z329 71),(R Z4400 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z5045 u114 114) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2232,(R (R Z5794 u109 109) u124 124),Z2232,Z2232⟩,⟨Z3570,Z6978,Z3570,Z3570⟩⟩,⟨⟨Z491,(R Z4664 u120 120),Z491,Z491⟩,⟨Z1464,(R (R Z5298 u114 114) u115 115),Z1464,Z1464⟩,⟨(R u80 Z2484 80),Z6004,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3786⟩,⟨⟨(R u80 Z689 80),(R Z4797 u124 124),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1787 u36 36),(R (R Z5405 u114 114) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2941 57),Z6358,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4021⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4285,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1047,(R Z4946 u114 114),Z1047,Z1047⟩,⟨(R u100 Z2057 100),(R Z5712 u115 115),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3380,Z6726,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4548 u124 124),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1235,(R Z5206 u124 124),Z1235,Z1235⟩,⟨Z2254,(R (R Z5818 u109 109) u115 115),Z2254,Z2254⟩,⟨Z3633,(R Z7144 u55 55),Z3633,Z3633⟩⟩,⟨⟨Z540,(R (R Z4699 u115 115) u120 120),Z540,Z540⟩,⟨(R u62 Z1518 62),(R Z5323 u27 27),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 Z2551 121),Z6054,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3833⟩,⟨⟨(R u71 Z746 71),(R Z4820 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1859 100),(R Z5457 u27 27),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2961 121),Z6432,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4077,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u80 Z790 80) 96),Z4852,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5464 u27 27),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6448 u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4291 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R Z4952 u27 27),Z1056,Z1056⟩,⟨(R u100 Z2074 100),(R Z5719 u114 114),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3388,(R Z6747 u55 55),Z3388,Z3388⟩⟩,⟨⟨Z387,Z4564,Z387,Z387⟩,⟨(R u121 Z1271 121),(R (R Z5216 u27 27) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2270 100),(R (R Z5824 u109 109) u114 114),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3651,(R Z7171 u55 55),Z3651,Z3651⟩⟩,⟨⟨Z546,(R Z4711 u120 120),Z546,Z546⟩,⟨(R u63 Z1569 63),Z5331,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2585 u54 54),Z6072,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4115 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z4873 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u109 109),(R (R (R Z5482 u27 27) u109 109) u114 114),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6514,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z291,(R Z4316 u27 27),Z291,Z291⟩,⟨Z1087,(R Z4977 u124 124),Z1087,Z1087⟩,⟨Z2151,Z5754,Z2151,Z2151⟩,⟨Z3456,Z6871,Z3456,Z3456⟩⟩,⟨⟨Z443,Z4596,Z443,Z443⟩,⟨Z1322,Z5261,Z1322,Z1322⟩,⟨(R u126 Z2388 126),(R Z5848 u124 124),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3707,Z7508,Z3707,Z3707⟩⟩,⟨⟨Z602,Z4747,Z602,Z602⟩,⟨(R u1 Z1668 1),(R Z5374 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2752,Z6172,Z2752,Z2752⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4227,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R (R Z4892 u114 114) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1972,(R (R (R Z5506 u27 27) u120 120) u124 124),Z1972,Z1972⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6626 u55 55),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4358 u27 27) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5024 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,(R (R Z5777 u114 114) u124 124),Z2194,Z2194⟩,⟨Z3530,Z6898,Z3530,Z3530⟩⟩,⟨⟨Z480,(R (R Z4639 u109 109) u120 120),Z480,Z480⟩,⟨Z1393,(R Z5283 u124 124),Z1393,Z1393⟩,⟨(R Z2449 u109 109),Z5964,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3759,(R Z7793 u55 55),Z3759,Z3759⟩⟩,⟨⟨(R Z651 u109 109),(R Z4784 u27 27),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1734 u36 36),(R (R Z5392 u109 109) u115 115),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2874 u115 115) u120 120),Z6250,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩,(R Z3990 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4260,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4932 u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2016 71),(R (R Z5563 u109 109) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,Z6690,Z3351,Z3351⟩⟩,⟨⟨Z334,(R Z4415 u124 124),Z334,Z334⟩,⟨Z1177,(R Z5052 u124 124),Z1177,Z1177⟩,⟨Z2238,(R Z5800 u124 124),Z2238,Z2238⟩,⟨Z3589,(R Z7035 u55 55),Z3589,Z3589⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4675 u114 114) u115 115),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1484,(R Z5307 u120 120),Z1484,Z1484⟩,⟨(R u80 Z2495 80),Z6016,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3805⟩,⟨⟨(R u7 Z719 7),(R (R Z4805 u27 27) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1845 100),(R Z5412 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2949 121),Z6382,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4027 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4084,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z797 80),(R Z4857 u124 124),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1885,(R (R Z5468 u27 27) u115 115),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6468,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4295 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z4959 u27 27),Z1070,Z1070⟩,⟨(R u57 Z2089 57),(R (R Z5730 u109 109) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,Z6753,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z405 1),(R Z4569 u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R (R Z5220 u27 27) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2279 100),(R (R (R Z5829 u109 109) u115 115) u120 120),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3666,Z7244,Z3666,Z3666⟩⟩,⟨⟨Z555,(R (R Z4722 u120 120) u124 124),Z555,Z555⟩,⟨(R u96 Z1582 96),(R Z5335 u115 115),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6092,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4194 u27 27),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z4878 u109 109) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R (R Z5489 u27 27) u115 115),Z1928,Z1928⟩,⟨(R u126 Z3195 126),Z6522,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z295,(R Z4334 u27 27),Z295,Z295⟩,⟨(R Z1102 u54 54),Z5008,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2162 u46 46),(R Z5758 u120 120),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3498,Z6884,Z3498,Z3498⟩⟩,⟨⟨Z453,(R Z4600 u114 114),Z453,Z453⟩,⟨(R (R Z1340 u92 92) u94 94),Z5270,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2394 126),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3713,(R Z7565 u55 55),Z3713,Z3713⟩⟩,⟨⟨Z620,(R Z4769 u27 27),Z620,Z620⟩,⟨(R u65 Z1694 65),Z5378,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,Z6188,Z2761,Z2761⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4234 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z4898 u120 120),Z917,Z917⟩,⟨Z1976,Z5542,Z1976,Z1976⟩,⟨Z3317,Z6644,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z321 71),Z4382,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R (R Z5034 u109 109) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,(R Z5783 u120 120),Z2207,Z2207⟩,⟨Z3545,Z6912,Z3545,Z3545⟩⟩,⟨⟨Z484,(R Z4651 u114 114),Z484,Z484⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R Z5289 u109 109) u120 120),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5980,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3775,(R Z7850 u55 55),Z3775,Z3775⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4790,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1743,(R Z5397 u114 114),Z1743,Z1743⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z6272,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,Z4006⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4275,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4937 u27 27),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2022 71),(R (R Z5575 u114 114) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,(R Z6705 u55 55),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z340 7),(R Z4531 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5198,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2242,(R (R Z5805 u114 114) u124 124),Z2242,Z2242⟩,⟨Z3606,Z7083,Z3606,Z3606⟩⟩,⟨⟨Z523,(R (R Z4683 u114 114) u120 120),Z523,Z523⟩,⟨(R Z1495 u94 94),(R Z5316 u27 27),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2507,(R Z6028 u55 55),Z2507,Z2507⟩,Z3823⟩,⟨⟨(R u7 Z725 7),(R Z4809 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1849 100),(R Z5421 u27 27),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2953 121),(R Z6400 u55 55),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4032 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4095,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 (R u80 Z803 80) 96),(R Z4863 u115 115),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1895,(R (R Z5473 u27 27) u109 109),Z1895,Z1895⟩,⟨(R u57 Z3020 57),Z6484,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z267,Z4300,Z267,Z267⟩,⟨Z1074,(R (R Z4963 u27 27) u120 120),Z1074,Z1074⟩,⟨(R u121 Z2117 121),(R Z5736 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,Z6761,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z422 65),Z4576,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1290 28),Z5228,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2306,(R (R Z5838 u114 114) u115 115),Z2306,Z2306⟩,⟨Z3674,(R Z7277 u55 55),Z3674,Z3674⟩⟩,⟨⟨(R u28 Z566 28),(R Z4736 u27 27),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5364,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2719,Z6124,Z2719,Z2719⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4214,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R Z4883 u114 114),Z859,Z859⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5494 u27 27) u114 114) u115 115),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z3201 126),Z6576,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4342 u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1109,Z5014,Z1109,Z1109⟩,⟨Z2180,(R Z5768 u114 114),Z2180,Z2180⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩,⟨⟨Z461,(R Z4616 u124 124),Z461,Z461⟩,⟨Z1385,(R Z5274 u120 120),Z1385,Z1385⟩,⟨(R u63 Z2407 63),Z5890,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3737,Z7639,Z3737,Z3737⟩⟩,⟨⟨Z625,Z4775,Z625,Z625⟩,⟨(R u65 Z1701 65),Z5383,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2770,Z6212,Z2770,Z2770⟩,Z3975⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4240,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),(R Z4922 u27 27),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),(R Z5551 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3322,Z6660,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z326 71),Z4394,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5039 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2222,(R (R Z5791 u109 109) u115 115),Z2222,Z2222⟩,⟨Z3564,Z6928,Z3564,Z3564⟩⟩,⟨⟨Z488,Z4659,Z488,Z488⟩,⟨Z1455,Z5294,Z1455,Z1455⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5996,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R u80 Z679 80),(R Z4794 u115 115),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1756,(R Z5401 u124 124),Z1756,Z1756⟩,⟨(R u57 Z2935 57),Z6350,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4014⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4282 u109 109),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1038,Z4943,Z1038,Z1038⟩,⟨Z2044,Z5708,Z2044,Z2044⟩,⟨Z3375,Z6714,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4539,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1220 84),(R Z5202 u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2248,(R Z5812 u124 124),Z2248,Z2248⟩,⟨Z3613,Z7114,Z3613,Z3613⟩⟩,⟨⟨Z532,(R (R Z4688 u114 114) u124 124),Z532,Z532⟩,⟨(R u62 Z1507 62),(R Z5320 u27 27),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2516 57),Z6036,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3829⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4817,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5427 u27 27),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2957 121),Z6416,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4102 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4868 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,(R Z5477 u27 27),Z1903,Z1903⟩,⟨(R u57 Z3032 57),Z6502,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z287,(R Z4307 u124 124),Z287,Z287⟩,⟨Z1078,(R Z4973 u114 114),Z1078,Z1078⟩,⟨Z2136,(R Z5747 u120 120),Z2136,Z2136⟩,⟨Z3451,Z6857,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z430 65),(R Z4583 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1300 28),(R Z5232 u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5843 u115 115),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3689,Z7329,Z3689,Z3689⟩⟩,⟨⟨(R u80 Z583 80),Z4742,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5369,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6148,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4221 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,(R Z4887 u124 124),Z884,Z884⟩,⟨Z1954,(R (R Z5499 u27 27) u115 115),Z1954,Z1954⟩,⟨(R u126 Z3207 126),Z6592,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4348 u27 27) u114 114),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1126 u94 94),(R Z5018 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,(R Z5772 u124 124),Z2187,Z2187⟩,⟨Z3521,Z6894,Z3521,Z3521⟩⟩,⟨⟨Z473,(R (R Z4631 u109 109) u115 115),Z473,Z473⟩,⟨(R Z1389 u92 92),(R Z5279 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2423,Z5954,Z2423,Z2423⟩,⟨Z3750,(R Z7686 u55 55),Z3750,Z3750⟩⟩,⟨⟨Z646,(R Z4779 u115 115),Z646,Z646⟩,⟨Z1712,(R Z5387 u120 120),Z1712,Z1712⟩,⟨(R u126 Z2818 126),(R Z6232 u55 55),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),Z4928,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),(R Z5557 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3328,Z6674,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z330 71),(R Z4402 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5047 u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2233,(R Z5796 u114 114),Z2233,Z2233⟩,⟨Z3581,Z6987,Z3581,Z3581⟩⟩,⟨⟨Z492,(R Z4666 u124 124),Z492,Z492⟩,⟨(R Z1469 u61 61),(R Z5299 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2485,Z6006,Z2485,Z2485⟩,Z3787⟩,⟨⟨(R u80 Z691 80),(R Z4799 u27 27),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1792 100),(R (R Z5406 u114 114) u124 124),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2945 57),Z6360,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4022⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4286,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1049,(R Z4947 u115 115),Z1049,Z1049⟩,⟨Z2058,Z5713,Z2058,Z2058⟩,⟨Z3382,Z6727,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z366 71),Z4554,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5211 u27 27),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,(R Z5819 u109 109),Z2255,Z2255⟩,⟨Z3642,(R Z7157 u55 55),Z3642,Z3642⟩⟩,⟨⟨Z541,(R (R Z4701 u115 115) u124 124),Z541,Z541⟩,⟨(R u62 Z1519 62),(R (R Z5324 u27 27) u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6056,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3835⟩,⟨⟨(R u71 Z748 71),(R Z4821 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5458 u27 27) u114 114),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2962 121),Z6434,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4079,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 (R u80 Z794 80) 96),(R Z4853 u114 114),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u100 Z1866 100),(R (R Z5465 u27 27) u109 109),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6450,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4292 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,(R Z4955 u27 27),Z1058,Z1058⟩,⟨(R Z2080 u120 120),(R Z5720 u115 115),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3390,Z6748,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),(R Z4566 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R (R Z5217 u27 27) u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2272,(R (R (R Z5825 u109 109) u114 114) u120 120),Z2272,Z2272⟩,⟨Z3661,Z7185,Z3661,Z3661⟩⟩,⟨⟨Z548,(R Z4714 u124 124),Z548,Z548⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5332 u109 109),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6076,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4116 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z4874 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u109 109),(R (R Z5484 u27 27) u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6516,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z292,(R Z4328 u27 27),Z292,Z292⟩,⟨Z1088,Z5002,Z1088,Z1088⟩,⟨(R Z2157 u46 46),(R Z5755 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3458,Z6878,Z3458,Z3458⟩⟩,⟨⟨Z446,(R Z4597 u114 114),Z446,Z446⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5263 u115 115),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2390 126),(R (R Z5850 u120 120) u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3708,Z7518,Z3708,Z3708⟩⟩,⟨⟨Z606,(R Z4748 u120 120),Z606,Z606⟩,⟨(R u1 Z1672 1),Z5375,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2755,Z6178,Z2755,Z2755⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4230 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z4894 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1973,Z5532,Z1973,Z1973⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6628 u55 55),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4362 u27 27) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5027 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,(R Z5779 u115 115),Z2196,Z2196⟩,⟨Z3531,(R Z6900 u55 55),Z3531,Z3531⟩⟩,⟨⟨Z481,(R (R Z4642 u109 109) u124 124),Z481,Z481⟩,⟨(R u28 Z1410 28),(R Z5285 u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5966,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3760,(R Z7795 u55 55),Z3760,Z3760⟩⟩,⟨⟨Z652,Z4785,Z652,Z652⟩,⟨(R Z1735 u36 36),(R Z5393 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6252,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R Z3992 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4269,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),Z4933,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2018 71),(R (R Z5564 u109 109) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,Z6692,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z335 7),(R Z4416 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5193 u27 27),Z1182,Z1182⟩,⟨Z2239,(R (R Z5802 u114 114) u115 115),Z2239,Z2239⟩,⟨Z3591,Z7049,Z3591,Z3591⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4676 u114 114) u115 115),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1485,(R Z5308 u124 124),Z1485,Z1485⟩,⟨(R u80 Z2498 80),Z6018,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3806⟩,⟨⟨(R u7 Z720 7),(R Z4806 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1846 100),(R Z5413 u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2950 121),Z6386,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4028 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4086,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 (R u80 Z798 80) 96),Z4859,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1888,(R Z5469 u27 27),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6472,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4297,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1071,(R (R Z4960 u27 27) u114 114),Z1071,Z1071⟩,⟨(R u57 Z2095 57),(R Z5732 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,Z6756,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z415 65),(R Z4570 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5225,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2283 100),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3670,Z7266,Z3670,Z3670⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4724 u120 120) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1584 96),(R Z5337 u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6100 u55 55),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4196 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4879 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R Z5490 u27 27),Z1931,Z1931⟩,⟨(R u126 Z3197 126),Z6524,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z296,(R Z4336 u27 27),Z296,Z296⟩,⟨Z1103,(R Z5009 u120 120),Z1103,Z1103⟩,⟨Z2167,(R Z5759 u124 124),Z2167,Z2167⟩,⟨Z3500,Z6885,Z3500,Z3500⟩⟩,⟨⟨Z456,(R Z4603 u115 115),Z456,Z456⟩,⟨Z1378,(R Z5271 u114 114),Z1378,Z1378⟩,⟨Z2401,(R (R Z5864 u115 115) u124 124),Z2401,Z2401⟩,⟨Z3716,Z7615,Z3716,Z3716⟩⟩,⟨⟨Z621,Z4770,Z621,Z621⟩,⟨(R u65 Z1695 65),(R Z5379 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2766,Z6190,Z2766,Z2766⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4235 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4899 u124 124),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1977,Z5544,Z1977,Z1977⟩,⟨Z3318,(R Z6650 u55 55),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z322 71),Z4386,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5036 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,(R Z5784 u124 124),Z2212,Z2212⟩,⟨Z3546,Z6913,Z3546,Z3546⟩⟩,⟨⟨Z485,(R Z4652 u114 114),Z485,Z485⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R Z5290 u109 109) u124 124),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2454,Z5982,Z2454,Z2454⟩,Z3776⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4791 u109 109),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u100 Z1749 100),(R Z5398 u115 115),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6276,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,Z4010⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4276,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4938,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2023 71),(R (R Z5579 u115 115) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3359,(R Z6706 u55 55),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z341 7),(R Z4532 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1210 96),Z5199,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2243,(R Z5807 u115 115),Z2243,Z2243⟩,⟨Z3609,Z7084,Z3609,Z3609⟩⟩,⟨⟨Z525,(R (R Z4684 u114 114) u120 120),Z525,Z525⟩,⟨(R Z1496 u94 94),(R Z5317 u27 27),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2509 57),Z6029,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3826⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4810 u27 27) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5422 u27 27),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u121 Z2954 121),Z6404,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4096,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 (R u80 Z804 80) 96),Z4864,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1897,(R Z5474 u27 27),Z1897,Z1897⟩,⟨(R u57 Z3021 57),(R Z6492 u55 55),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z268,(R Z4303 u120 120),Z268,Z268⟩,⟨Z1075,(R (R Z4964 u27 27) u124 124),Z1075,Z1075⟩,⟨(R u121 Z2119 121),(R (R Z5741 u114 114) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,Z6767,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z424 65),(R Z4579 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1291 28),(R Z5229 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2310,(R Z5839 u114 114),Z2310,Z2310⟩,⟨Z3675,Z7278,Z3675,Z3675⟩⟩,⟨⟨(R u80 Z573 80),Z4737,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u96 Z1641 96),Z5366,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2738,Z6126,Z2738,Z2738⟩,Z3873⟩⟩,⟨⟨⟨Z35,Z4215,Z35,Z35⟩,⟨Z864,(R Z4884 u115 115),Z864,Z864⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5495 u27 27) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3202 126),Z6580,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4344 u27 27),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,(R Z5015 u114 114),Z1114,Z1114⟩,⟨Z2183,(R Z5769 u115 115),Z2183,Z2183⟩,⟨Z3506,Z6890,Z3506,Z3506⟩⟩,⟨⟨Z469,(R Z4622 u109 109),Z469,Z469⟩,⟨Z1386,(R Z5275 u124 124),Z1386,Z1386⟩,⟨(R u63 Z2409 63),Z5910,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3738,Z7664,Z3738,Z3738⟩⟩,⟨⟨Z628,(R Z4776 u109 109),Z628,Z628⟩,⟨(R u65 Z1703 65),(R Z5384 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2771,Z6216,Z2771,Z2771⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4243 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),Z4923,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1990 7),Z5552,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3323,Z6664,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z327 71),Z4396,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5040 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2224,(R Z5792 u109 109),Z2224,Z2224⟩,⟨Z3566,Z6955,Z3566,Z3566⟩⟩,⟨⟨Z489,Z4660,Z489,Z489⟩,⟨Z1458,(R Z5295 u120 120),Z1458,Z1458⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5998,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3783⟩,⟨⟨(R u80 Z680 80),Z4795,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1763 u114 114),(R (R Z5403 u114 114) u115 115),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2939 57),Z6354,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4016⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4283 u109 109),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1044,(R Z4944 u109 109),Z1044,Z1044⟩,⟨Z2050,Z5710,Z2050,Z2050⟩,⟨Z3376,Z6723,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z363 71),(R Z4545 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1222 96),(R Z5203 u115 115),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2249,(R (R Z5814 u120 120) u124 124),Z2249,Z2249⟩,⟨Z3620,Z7124,Z3620,Z3620⟩⟩,⟨⟨Z535,(R Z4695 u115 115),Z535,Z535⟩,⟨(R u62 Z1509 62),(R (R Z5321 u27 27) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2518 57),Z6040,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨(R u71 Z742 71),(R Z4818 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5428 u27 27) u120 120),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2959 121),Z6424,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4103 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4869,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1909,(R (R Z5478 u27 27) u120 120),Z1909,Z1909⟩,⟨(R u121 Z3060 121),Z6508,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z288,(R Z4308 u124 124),Z288,Z288⟩,⟨Z1079,(R Z4974 u115 115),Z1079,Z1079⟩,⟨Z2138,(R Z5748 u124 124),Z2138,Z2138⟩,⟨Z3452,Z6858,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z431 65),(R Z4584 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1302 28),(R Z5233 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5844 u115 115) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3690,Z7340,Z3690,Z3690⟩⟩,⟨⟨(R u80 Z585 80),Z4744,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1659,(R Z5370 u120 120),Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),Z6158,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4222 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R (R Z4889 u114 114) u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1957,(R (R (R Z5500 u27 27) u115 115) u120 120),Z1957,Z1957⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6600 u55 55),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4350 u27 27) u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R Z5019 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,(R (R Z5774 u114 114) u115 115),Z2188,Z2188⟩,⟨Z3522,Z6895,Z3522,Z3522⟩⟩,⟨⟨Z476,(R (R Z4632 u109 109) u115 115),Z476,Z476⟩,⟨(R Z1390 u92 92),(R Z5280 u115 115),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2432,Z5958,Z2432,Z2432⟩,⟨Z3752,Z7727,Z3752,Z3752⟩⟩,⟨⟨(R Z647 u109 109),Z4780,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1720,(R Z5388 u124 124),Z1720,Z1720⟩,⟨(R (R Z2821 u114 114) u120 120),Z6240,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4254 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4929 u109 109),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2010 71),(R Z5559 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3333,Z6676,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z331 71),(R Z4403 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R Z5048 u115 115) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2235,(R Z5797 u115 115),Z2235,Z2235⟩,⟨Z3582,Z6988,Z3582,Z3582⟩⟩,⟨⟨Z493,(R Z4667 u124 124),Z493,Z493⟩,⟨(R Z1470 u61 61),(R (R Z5301 u114 114) u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u80 Z2487 80),Z6008,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3789⟩,⟨⟨(R Z703 u94 94),(R Z4802 u27 27),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1793 100),(R Z5408 u115 115),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2946 57),Z6366,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4023⟩⟩,⟨⟨⟨Z194,Z4287,Z194,Z194⟩,⟨Z1051,Z4948,Z1051,Z1051⟩,⟨(R u100 Z2061 100),(R Z5714 u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3384,Z6728,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4556,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1265 121),(R Z5212 u27 27),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2258,(R (R Z5820 u109 109) u120 120),Z2258,Z2258⟩,⟨Z3644,Z7158,Z3644,Z3644⟩⟩,⟨⟨Z543,(R (R Z4702 u115 115) u124 124),Z543,Z543⟩,⟨(R u62 Z1520 62),(R (R Z5325 u27 27) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2570,Z6058,Z2570,Z2570⟩,Z3837⟩,⟨⟨(R u71 Z749 71),Z4822,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5459 u27 27) u115 115),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2963 121),Z6436,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4082,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z795 80),(R Z4854 u115 115),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1871,(R Z5466 u27 27),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6452,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4293 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,(R Z4956 u27 27),Z1064,Z1064⟩,⟨Z2083,(R Z5723 u124 124),Z2083,Z2083⟩,⟨Z3413,Z6751,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z398 1),(R Z4567 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5218 u27 27),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2273 100),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3663,Z7234,Z3663,Z3663⟩⟩,⟨⟨(R u28 Z549 28),(R Z4715 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1580 96),Z5333,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2629,Z6080,Z2629,Z2629⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4191,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4876 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R (R Z5486 u27 27) u109 109) u124 124),Z1924,Z1924⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6518,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z293,(R Z4330 u27 27),Z293,Z293⟩,⟨(R Z1098 u54 54),(R Z5006 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2159 u46 46),(R Z5756 u115 115),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3488,(R Z6880 u55 55),Z3488,Z3488⟩⟩,⟨⟨Z450,(R Z4598 u114 114),Z450,Z450⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5266 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2391 126),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3710,Z7561,Z3710,Z3710⟩⟩,⟨⟨Z609,(R Z4749 u124 124),Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z5376 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2757,Z6180,Z2757,Z2757⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4231 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R (R Z4895 u115 115) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1974,(R Z5537 u115 115),Z1974,Z1974⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6632,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4363 u27 27) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5031 u109 109) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,(R (R Z5780 u115 115) u120 120),Z2198,Z2198⟩,⟨Z3533,Z6909,Z3533,Z3533⟩⟩,⟨⟨Z482,(R (R Z4643 u109 109) u124 124),Z482,Z482⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R Z5286 u109 109) u114 114),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5968,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3762,(R Z7816 u55 55),Z3762,Z3762⟩⟩,⟨⟨Z657,Z4788,Z657,Z657⟩,⟨(R u100 Z1739 100),(R (R Z5394 u109 109) u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z6260,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4271,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4934 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2019 71),(R Z5567 u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,(R Z6698 u55 55),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z337 7),(R Z4524 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1186,Z5194,Z1186,Z1186⟩,⟨Z2240,(R Z5803 u114 114),Z2240,Z2240⟩,⟨Z3595,Z7054,Z3595,Z3595⟩⟩,⟨⟨(R Z519 u27 27),(R Z4679 u114 114),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1487,(R (R Z5310 u120 120) u124 124),Z1487,Z1487⟩,⟨(R u80 Z2500 80),Z6020,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3808⟩,⟨⟨(R u7 Z722 7),(R (R Z4807 u27 27) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5415 u120 120) u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u121 Z2951 121),Z6390,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4030 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4093,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 (R u80 Z800 80) 96),Z4861,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1893,(R (R Z5470 u27 27) u120 120),Z1893,Z1893⟩,⟨Z3018,Z6476,Z3018,Z3018⟩⟩,⟨⟨Z247,Z4298,Z247,Z247⟩,⟨Z1072,(R (R Z4961 u27 27) u115 115),Z1072,Z1072⟩,⟨(R u57 Z2102 57),(R Z5733 u115 115),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3427,Z6757,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z418 65),(R Z4571 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5226,Z1288,Z1288⟩,⟨(R u100 Z2286 100),(R (R Z5833 u109 109) u124 124),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3671,Z7267,Z3671,Z3671⟩⟩,⟨⟨(R u28 Z560 28),Z4734,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1585 96),(R Z5338 u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2637 u52 52),Z6104,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4200,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R Z4880 u109 109) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R (R Z5491 u27 27) u120 120),Z1937,Z1937⟩,⟨(R u126 Z3198 126),(R Z6530 u55 55),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z297,(R (R Z4338 u27 27) u109 109),Z297,Z297⟩,⟨Z1105,(R Z5010 u124 124),Z1105,Z1105⟩,⟨Z2171,(R Z5761 u109 109),Z2171,Z2171⟩,⟨Z3501,Z6887,Z3501,Z3501⟩⟩,⟨⟨Z458,Z4608,Z458,Z458⟩,⟨Z1379,(R Z5272 u115 115),Z1379,Z1379⟩,⟨Z2402,(R (R (R Z5866 u115 115) u120 120) u124 124),Z2402,Z2402⟩,⟨Z3733,Z7627,Z3733,Z3733⟩⟩,⟨⟨Z623,Z4773,Z623,Z623⟩,⟨(R u65 Z1698 65),(R Z5380 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2767,Z6192,Z2767,Z2767⟩,(R Z3966 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4236 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R (R Z4901 u120 120) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5545 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,(R Z6652 u55 55),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z324 71),(R Z4390 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5037 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2219,(R (R Z5786 u120 120) u124 124),Z2219,Z2219⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩,⟨⟨Z486,(R Z4655 u115 115),Z486,Z486⟩,⟨Z1447,(R Z5292 u114 114),Z1447,Z1447⟩,⟨Z2459,Z5984,Z2459,Z2459⟩,Z3778⟩,⟨⟨(R Z677 u46 46),Z4792,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u100 Z1751 100),Z5399,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6284,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4011⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4278,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,Z4941,Z1023,Z1023⟩,⟨Z2024,(R Z5582 u124 124),Z2024,Z2024⟩,⟨Z3372,(R Z6708 u55 55),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z344 7),(R Z4535 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5200 u109 109),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2245,(R (R Z5808 u115 115) u120 120),Z2245,Z2245⟩,⟨Z3610,Z7086,Z3610,Z3610⟩⟩,⟨⟨Z526,(R (R Z4686 u114 114) u124 124),Z526,Z526⟩,⟨(R Z1497 u94 94),(R Z5318 u27 27),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2512 57),Z6030,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3827⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4811 u27 27) u124 124),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1851 100),(R (R Z5423 u27 27) u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2955 121),Z6406,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4098 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z806 80),(R Z4865 u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1898,(R (R Z5475 u27 27) u114 114),Z1898,Z1898⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6498,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z269,(R Z4305 u124 124),Z269,Z269⟩,⟨Z1076,Z4969,Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z5743 u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3446,Z6775,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z427 65),(R Z4581 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1293,(R Z5230 u115 115),Z1293,Z1293⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5840 u114 114) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3677,Z7287,Z3677,Z3677⟩⟩,⟨⟨(R u80 Z577 80),Z4740,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5367 u114 114),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6128,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4218,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,Z4885,Z873,Z873⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5496 u27 27) u114 114) u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z3204 126),Z6584,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4346 u27 27) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),(R Z5016 u115 115),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,Z5770,Z2185,Z2185⟩,⟨Z3517,Z6892,Z3517,Z3517⟩⟩,⟨⟨Z470,(R Z4623 u109 109),Z470,Z470⟩,⟨Z1387,(R Z5277 u109 109),Z1387,Z1387⟩,⟨(R u63 Z2411 63),Z5926,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3739,Z7682,Z3739,Z3739⟩⟩,⟨⟨Z631,Z4777,Z631,Z631⟩,⟨(R u65 Z1704 65),(R Z5385 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2806 126),Z6218,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3982⟩⟩,⟨⟨⟨Z87,(R Z4244 u120 120),Z87,Z87⟩,⟨(R Z969 u115 115),Z4926,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1992 7),(R Z5553 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3324,(R Z6670 u55 55),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z328 71),(R Z4398 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z5044 u114 114) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2225,(R (R Z5793 u109 109) u120 120),Z2225,Z2225⟩,⟨Z3568,Z6976,Z3568,Z3568⟩⟩,⟨⟨Z490,(R Z4663 u120 120),Z490,Z490⟩,⟨Z1461,(R Z5296 u124 124),Z1461,Z1461⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6002,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3784⟩,⟨⟨Z683,(R Z4796 u120 120),Z683,Z683⟩,⟨Z1765,(R Z5404 u114 114),Z1765,Z1765⟩,⟨(R u57 Z2940 57),Z6356,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4020 u109 109)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4284 u109 109),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1046,Z4945,Z1046,Z1046⟩,⟨(R Z2052 u36 36),(R Z5711 u114 114),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3378,Z6725,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z364 71),(R Z4547 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5205 u120 120),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2252,(R (R Z5817 u109 109) u114 114),Z2252,Z2252⟩,⟨Z3632,(R Z7127 u55 55),Z3632,Z3632⟩⟩,⟨⟨Z538,(R Z4696 u115 115),Z538,Z538⟩,⟨(R u62 Z1510 62),(R (R Z5322 u27 27) u115 115),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2550 121),Z6046,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3831⟩,⟨⟨(R u71 Z745 71),Z4819,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5429 u27 27) u124 124),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u121 Z2960 121),Z6428,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z819 1),(R Z4870 u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1919 u109 109),(R (R Z5479 u27 27) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z6510,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z289,(R Z4313 u27 27),Z289,Z289⟩,⟨Z1081,Z4975,Z1081,Z1081⟩,⟨Z2140,(R (R Z5750 u120 120) u124 124),Z2140,Z2140⟩,⟨Z3454,Z6866,Z3454,Z3454⟩⟩,⟨⟨Z436,(R Z4590 u109 109),Z436,Z436⟩,⟨Z1305,Z5258,Z1305,Z1305⟩,⟨(R Z2321 u61 61),(R (R Z5845 u115 115) u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3691,Z7392,Z3691,Z3691⟩⟩,⟨⟨(R Z596 u92 92),(R Z4745 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1663 1),(R Z5371 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2749,Z6160,Z2749,Z2749⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4223 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z4890 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1963,(R (R (R Z5501 u27 27) u115 115) u124 124),Z1963,Z1963⟩,⟨(R u63 Z3230 63),Z6604,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4352 u27 27) u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),Z5022,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R Z5775 u114 114),Z2189,Z2189⟩,⟨Z3524,Z6896,Z3524,Z3524⟩⟩,⟨⟨Z478,(R Z4635 u109 109),Z478,Z478⟩,⟨(R Z1391 u92 92),Z5281,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2434,Z5960,Z2434,Z2434⟩,⟨Z3756,(R Z7729 u55 55),Z3756,Z3756⟩⟩,⟨⟨(R Z649 u109 109),(R Z4781 u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1729,(R Z5390 u109 109),Z1729,Z1729⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z6245,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩,Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4256 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),Z4930,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2012 71),(R (R Z5561 u109 109) u115 115),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3335,Z6680,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z332 71),Z4408,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z5049 u115 115) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2236,Z5798,Z2236,Z2236⟩,⟨Z3585,Z7031,Z3585,Z3585⟩⟩,⟨⟨(R Z514 u27 27),(R Z4668 u124 124),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1471 u61 61),(R Z5303 u115 115),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u80 Z2489 80),Z6010,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3801⟩,⟨⟨Z705,(R Z4803 u27 27),Z705,Z705⟩,⟨(R u100 Z1796 100),(R (R Z5409 u115 115) u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2947 57),Z6370,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4289 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R Z4949 u120 120),Z1053,Z1053⟩,⟨(R u100 Z2067 100),(R Z5715 u124 124),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3385,Z6731,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4562,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1268 121),(R (R Z5214 u27 27) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2261,(R (R Z5821 u109 109) u124 124),Z2261,Z2261⟩,⟨Z3645,Z7160,Z3645,Z3645⟩⟩,⟨⟨Z544,(R (R Z4703 u115 115) u124 124),Z544,Z544⟩,⟨Z1553,Z5329,Z1553,Z1553⟩,⟨(R (R Z2581 u52 52) u54 54),Z6060,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3840⟩,⟨⟨(R u71 Z751 71),(R Z4824 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1862 100),(R (R Z5461 u27 27) u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2964 121),Z6440,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4062 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32762 ok32762)
