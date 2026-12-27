import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s39220 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277119) (lf 8781695105466144456742) (lf 90117)) (node (lf 1318945) (lf 1117018059967332363) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1053942375477067830) (lf 13356277955) (lf 13356277955)) (node (lf 1099005867797004484) (lf 7453178234893030866952) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 13490069641) (lf 3162479) (lf 13490069641) (lf 13490069641)) (node (lf 57727112241161) (lf 8634031075386093895708) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416009) (lf 8412697198885266473044) (lf 5436416009) (lf 5436416009)) (node (lf 61030076801099) (lf 7305577262904345001996) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 9731940489) (lf 109960491499560) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 119852807929896) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 1103469879568367636) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 8191237155624174780436) (lf 958549) (lf 958549))) (node (node (lf 101165808386184) (lf 954868683179196480) (lf 101165808386184) (lf 101165808386184)) (node (lf 9076653869361651925158) (lf 100061329932340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 1103492970789290026) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 855785095008075808) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3227975) (lf 1071964475802632260) (lf 1138823)) (node (lf 15235063971) (lf 1053928081825529884) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853827) (lf 8486403099391829803072) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608643271) (lf 6272640657369000624136) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95117487743109) (lf 3473785) (lf 95117487743109) (lf 95117487743109)) (node (lf 129204361732267) (lf 9150638988642703196188) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328519692063694858) (lf 1117018059967332438) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7315742821) (lf 828750301761896460) (lf 7315742821) (lf 7315742821))) (node (node (lf 14161191059) (lf 136348770959400) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681310224) (lf 954857684640104492) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098999269653364884) (lf 134702523662358) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 738672807629848598) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 109960223178824) (lf 1286173) (lf 1286173)) (node (lf 12819259547) (lf 981894675969933364) (lf 12819259547) (lf 12819259547)) (node (lf 778271) (lf 134705074077790) (lf 778271) (lf 778271)) (node (lf 3195163) (lf 7305658340891777351716) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 8191246189211708604484) (lf 1409392645)) (node (lf 125905692565667) (lf 85767678754844) (lf 125905692565667) (lf 125905692565667)) (node (lf 43435608825923) (lf 8634058116775067467840) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870068535266394278) (lf 891813890416492552) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647179) (lf 3473791) (lf 647179) (lf 647179)) (node (lf 59926403915789) (lf 119852807651368) (lf 59926403915789) (lf 59926403915789)) (node (lf 13557596300) (lf 1103466580228128776) (lf 13557596300) (lf 13557596300)) (node (lf 131407411994831) (lf 891789697402585100) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117108525670547) (lf 109960223064116) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 864785692227010604) (lf 12282388627) (lf 12282388627)) (node (lf 8120885333) (lf 1103475377931894816) (lf 8120885333) (lf 8120885333)) (node (lf 7449862207) (lf 7305631313796454940698) (lf 7449862207) (lf 7449862207))) (node (node (lf 103914654638229) (lf 981901273039798283) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362592303) (lf 1026940568519524404) (lf 4362592303) (lf 4362592303)) (node (lf 761889) (lf 1103509465343000646) (lf 761889) (lf 761889)) (node (lf 3309863) (lf 1044936279626416164) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3424613) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 864776896133988380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1035937872303800392) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 8560181037701221892104) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1695879) (lf 1026906483658555403) (lf 1695879) (lf 1695879)) (node (lf 846773498580123812) (lf 981890277923356712) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972619) (lf 1103464381473275916) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 7305631310497920057364) (lf 679987) (lf 679987))) (node (node (lf 819742003734659206) (lf 136348770959412) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 8634031084182186917932) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765561280206010400794) (lf 134701180911652) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3449251) (lf 7010501426313609642016) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 126452897726550) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 9150449851752004452406) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442787) (lf 7305577260705321746440) (lf 15772442787) (lf 15772442787)) (node (lf 3211569) (lf 8560081975002093977638) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 999892582073499690) (lf 155659)) (node (lf 10805813393) (lf 1117019160754192486) (lf 10805813393) (lf 10805813393)) (node (lf 13624729795) (lf 8634058111277509328950) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867796758692) (lf 6125039683181291503624) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 57727649128457) (lf 1035913683047989276) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 8486529211176512684116) (lf 128106595147973) (lf 128106595147973)) (node (lf 13355938164705535475754) (lf 8559955859918876213260) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 11879456905) (lf 9060401192) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 136347495612456) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1103478675661520916) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 999880487445594132) (lf 2007253) (lf 2007253))) (node (node (lf 85232590831888008332066826) (lf 105562445103168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 1053942375476805684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 134702523875376) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 8191210140623480274976) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3424585) (lf 1071965575314260038) (lf 1204363)) (node (lf 12013887651) (lf 7084324429206577840156) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 8043735284817523802176) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777063) (lf 747672310303211528) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11611021453) (lf 3219847) (lf 11611021453) (lf 11611021453)) (node (lf 11745452195) (lf 900814488306286632) (lf 11745452195) (lf 11745452195)) (node (lf 15772278987) (lf 8486529214475047567450) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 828752500785184780) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 900814488306286599) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 1053936877918650412) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151175) (lf 1103503964563554326) (lf 5839151175) (lf 5839151175)) (node (lf 1693419988264583272) (lf 101165136740374) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888187405) (lf 1026930672914726919) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222563482) (lf 1117002666804314164) (lf 104466222563482) (lf 104466222563482)) (node (lf 14967062734) (lf 1103490773108179006) (lf 14967062734) (lf 14967062734)) (node (lf 3326235) (lf 828755800930730020) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 999907975236288582) (lf 4630814725)) (node (lf 1026915284114751620) (lf 1053928081825628188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 9150611986836148224064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 1044936277747367944) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647215) (lf 125353386082315) (lf 647215) (lf 647215)) (node (lf 11068532857727317475340) (lf 136347495333928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 1103475376321282056) (lf 1695823) (lf 1695823)) (node (lf 1949928) (lf 675621313334919188) (lf 1949928) (lf 1949928))) (node (node (lf 117108525670533) (lf 9060401204) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387172460461703204) (lf 8633941012189639344172) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 696393) (lf 1103490771094913056) (lf 696393) (lf 696393)) (node (lf 210014103650366) (lf 7453223280784909303834) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6936696433977169445004) (lf 1035944469373550603) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732417495893667069982) (lf 1035953265466703924) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 1103512764146368586) (lf 6913040483) (lf 6913040483)) (node (lf 3522857) (lf 882795692287361060) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122439) (lf 3408231) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 8633941003393546321948) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 8634058121173113978952) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 1044909887320621064) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7600842271574581133446) (lf 1116978477548142603) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846773498580074636) (lf 1116998268757737512) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040845519) (lf 1103473177566429196) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 7231862348601457147924) (lf 2007251) (lf 2007251))) (node (node (lf 10805764233) (lf 900819990360948790) (lf 10805764233) (lf 10805764233)) (node (lf 135802505339063) (lf 1035922479141011500) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733373595) (lf 1103475378334548006) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 8191093047033168429088) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 136348770959446) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 8412616117599299239990) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930430971941) (lf 6272568599774962565128) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375413) (lf 909828290939273254) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 855780691592855600) (lf 548883)) (node (lf 864779649745649808) (lf 85765396955164) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235375299) (lf 9150611981338590085174) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 8191075019440519381000) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 3424627) (lf 1269899) (lf 1269899)) (node (lf 10920940892388331913224) (lf 8486484144393913319452) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 127556839325892) (lf 9150621005030519259220) (lf 127556839325892) (lf 127556839325892)) (node (lf 131407411962059) (lf 6272586616372495335436) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1543675923) (lf 125351036780551) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 1053967664244621352) (lf 16040452263) (lf 16040452263)) (node (lf 51132995624981) (lf 1103490770289606676) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 8191048005539336503318) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671595675) (lf 1035933474257109003) (lf 10671595675) (lf 10671595675)) (node (lf 16711688377) (lf 105558888153140) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 134701986218032) (lf 14832803997) (lf 14832803997)) (node (lf 3326229) (lf 891800692518862880) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3260747) (lf 1044957171689521246) (lf 1597587)) (node (lf 55528894275619) (lf 8412490002516081475612) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377215173) (lf 9150539929242110165056) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 7453250292487068925960) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11611119757) (lf 3441021) (lf 11611119757) (lf 11611119757)) (node (lf 8633859947400709554314) (lf 1035922479140667432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 9150639022727563657306) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927759) (lf 8781388846397831544844) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801122323) (lf 981879282806915083) (lf 46732801122323) (lf 46732801122323)) (node (lf 864788446912544912) (lf 819749695953223724) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7986667591) (lf 1103473178505953306) (lf 7986667591) (lf 7986667591)) (node (lf 1121531563521933496) (lf 891795194960723990) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164982626875817996) (lf 1035937872303685643) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581245) (lf 1035944469373550644) (lf 1581245) (lf 1581245)) (node (lf 14966964382) (lf 1103509464806129726) (lf 14966964382) (lf 14966964382)) (node (lf 3473693) (lf 828759099465662500) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 819740899860201500) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 954873077937373256) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498665) (lf 855758701360300040) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1302673) (lf 85765396856843) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 981884780365135912) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 1103489669972656136) (lf 7449747535) (lf 7449747535)) (node (lf 1900720) (lf 7305604288900155785236) (lf 1900720) (lf 1900720))) (node (node (lf 10256777031044682629126) (lf 125351036878859) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 8412616112101741101100) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1103473179177041956) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 828755800259641370) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 1117009263874179079) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 1117019159478976564) (lf 12819292335) (lf 12819292335)) (node (lf 15504023779) (lf 1103509466953613406) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 8781541981979301953572) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 8412616103305648078876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528713) (lf 9150611991234194735176) (lf 4899528713) (lf 4899528713)) (node (lf 16712016101) (lf 5903624713299868942348) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288473613) (lf 9060122664) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 1035937872303685672) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1103489670241091596) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603))) (node (node (lf 12416458901) (lf 100064618528822) (lf 12416458901) (lf 12416458901)) (node (lf 105015642841255) (lf 9150566939844758159404) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867210) (lf 1103490771497566246) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 7305658338692754096160) (lf 3326217) (lf 3326217))) (node (node (lf 14966595743) (lf 1035947770391609434) (lf 14966595743) (lf 14966595743)) (node (lf 869299194305052832) (lf 954863182332723254) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 107598678076773038304280612) (lf 7453160220494521352200) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506485) (lf 1071957877524906022) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 104465953325118) (lf 1138821)) (node (lf 2886000675) (lf 85767678656540) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021381) (lf 7822320312737077985344) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798886) (lf 828752500516749320) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 24740957921293) (lf 3375481) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 8634103132980131954716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127556839309448) (lf 1053962166686400598) (lf 127556839309448) (lf 127556839309448)) (node (lf 130857656139946) (lf 7453178237092054122508) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5570224147) (lf 126453166161960) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605713) (lf 1117021358502264872) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726246480931749908) (lf 1103469879702585366) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974903) (lf 720658409120333846) (lf 974903) (lf 974903))) (node (node (lf 14698127515) (lf 1116998268757737483) (lf 14698127515) (lf 14698127515)) (node (lf 12685041835) (lf 1053947873035026484) (lf 12685041835) (lf 12685041835)) (node (lf 778331) (lf 134703329247300) (lf 778331) (lf 778331)) (node (lf 3277079) (lf 8781650066171335786528) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3211601) (lf 891817185193279550) (lf 872488965)) (node (lf 29140078338053) (lf 819740897712701468) (lf 29140078338053) (lf 29140078338053)) (node (lf 14295801989) (lf 1053947873035206720) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941351) (lf 7305703361494888349704) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 105557411659816) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624713357) (lf 9150639029324633423974) (lf 13624713357) (lf 13624713357)) (node (lf 16040943823) (lf 8191120057635816423436) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981059645553156114) (lf 1035922481624170540) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3557187603) (lf 8633895976193365557292) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 1103490770692259866) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 8560289131788860375062) (lf 2007261) (lf 2007261))) (node (node (lf 88521223397517) (lf 116554004594695) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559197) (lf 125351037157428) (lf 12953559197) (lf 12953559197)) (node (lf 778321) (lf 1103509465208782916) (lf 778321) (lf 778321)) (node (lf 3162407) (lf 855785095276511268) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 56628540153895) (lf 8633895967397272535068) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 8634031099575349706824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 882780299124572168) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433739) (lf 954848888546885643) (lf 1433739) (lf 1433739)) (node (lf 103915728511141) (lf 1116992771199516712) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 1103503963624030216) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 6125039689778361270292) (lf 974931) (lf 974931))) (node (node (lf 10671546515) (lf 126453166161972) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503578662) (lf 954857684774584364) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 1103486373316771876) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 8191210137324945391642) (lf 3285391) (lf 3285391))) (node (node (lf 2214846487) (lf 119855827861590) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 864791189785149494) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 828739306377019400) (lf 15772475619) (lf 15772475619)) (node (lf 3391789) (lf 8560289139485441769508) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760605864921497911300) (lf 3441003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 954848888681562140) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028805) (lf 1026937269984608340) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425608) (lf 6493920523659648335884) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5435957257) (lf 100064886702120) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 1026937269984591912) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1103509461450686476) (lf 6107619411) (lf 6107619411)) (node (lf 1108019663920054450) (lf 792714903646765076) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 87970997764232) (lf 1035927979182309430) (lf 87970997764232) (lf 87970997764232)) (node (lf 135802505322663) (lf 9150638997438796218412) (lf 135802505322663) (lf 135802505322663)) (node (lf 999919527894007962) (lf 1103478677137915946) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 828759099197227040) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 1035953265466703883) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 8634031089679745056822) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 6272586614173472079880) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424567) (lf 8191246172719034187814) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 999900283755282474) (lf 155653)) (node (lf 35736342749213) (lf 1117018061242564708) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 1116992771199778870) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867797004452) (lf 693629114774667272) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 900799099506311300) (lf 3244399) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786647049) (lf 9150539909450900865052) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 8486484175180238897236) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 7453151215494289850380) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 116553870016523) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 125351037157416) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1103472078591655956) (lf 14295916739) (lf 14295916739)) (node (lf 958517) (lf 891794095449096212) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 954868679756480523) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 981884780365135924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761941) (lf 134701583564842) (lf 761941) (lf 761941)) (node (lf 3244303) (lf 101165807829024) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3260743) (lf 108863999836230) (lf 1204359)) (node (lf 11476983971) (lf 1116978477548240924) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 8633977051981774651456) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643239) (lf 828753600028393480) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9731940485) (lf 3506553) (lf 9731940485) (lf 9731940485)) (node (lf 11611234467) (lf 94561490010152) (lf 11611234467) (lf 11611234467)) (node (lf 99740291233317385788735498) (lf 1053968763756265558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 7305631306099873546252) (lf 7315742765) (lf 7315742765))) (node (node (lf 10403111059) (lf 94561490010123) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 94563771777068) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098995421161226388) (lf 1103489670912180246) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130743) (lf 828753600967917590) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 109956934729739) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819194011) (lf 1026930672914726964) (lf 12819194011) (lf 12819194011)) (node (lf 6376087639) (lf 134705745166440) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 747687703466000420) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 999906875724660804) (lf 2483134469)) (node (lf 125905692565637) (lf 981870486713958428) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 9150566950839874437184) (lf 56630151028807) (lf 56630151028807)) (node (lf 8781695141208057757862) (lf 909828288926007304) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385031) (lf 3506559) (lf 385031) (lf 385031)) (node (lf 11068262641749675245580) (lf 125351036878888) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14765605004) (lf 1103469878763061256) (lf 14765605004) (lf 14765605004)) (node (lf 131407411994799) (lf 8560199054298754662412) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10537312389) (lf 109960491499572) (lf 10537312389) (lf 10537312389)) (node (lf 1466531) (lf 8043645201829859950636) (lf 1466531) (lf 1466531)) (node (lf 712777) (lf 134702523744288) (lf 712777) (lf 712777)) (node (lf 210014640652382) (lf 720660608143589402) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 103914654638221) (lf 1026937269984591879) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592287) (lf 1035947767908483124) (lf 4362592287) (lf 4362592287)) (node (lf 663585) (lf 1103512763877933126) (lf 663585) (lf 663585)) (node (lf 3326247) (lf 1071957877390688292) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 88859811120682653817520134) (lf 8043645193033766928412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 1053952271081717832) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757367775272) (lf 8781541966586139164680) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1433759) (lf 1035913683047514123) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 1026926274868150312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 1103466580496564236) (lf 16040714443) (lf 16040714443)) (node (lf 13651122103079349665842) (lf 720657309608706068) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805764245) (lf 864791188308672523) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957911) (lf 9150539918246993887276) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 1103503965503078436) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 7231862355198526914592) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 126450683002891) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 7822320307239519846454) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 666607517010395144) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244337) (lf 855785095410728998) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 101166881570864) (lf 286731)) (node (lf 12953329821) (lf 1117021358502264843) (lf 12953329821) (lf 12953329821)) (node (lf 14161600707) (lf 9150566945342316298294) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 828750301493461000) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 10920688686960707141640) (lf 1053928081825906716) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 110514274869385) (lf 8634103163766457532500) (lf 110514274869385) (lf 110514274869385)) (node (lf 13355938164705535279146) (lf 8781316788803793485836) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 11879587985) (lf 5771689995) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 1053962166686400552) (lf 12819226795) (lf 12819226795)) (node (lf 981901281160872082) (lf 134702523645972) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023543) (lf 1044916484390387732) (lf 2023543) (lf 2023543))) (node (node (lf 10404368998033204142090) (lf 981890277923356683) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12953526455) (lf 1116992771199516724) (lf 12953526455) (lf 12953526455)) (node (lf 1810651) (lf 1103489672657010736) (lf 1810651) (lf 1810651)) (node (lf 3178773) (lf 7305793446681575456800) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3162443) (lf 122058139484240) (lf 1335435)) (node (lf 15235113123) (lf 7379472334386467536924) (lf 15235113123) (lf 15235113123)) (node (lf 14295834821) (lf 8412670166292385923136) (lf 14295834821) (lf 14295834821)) (node (lf 135805324288199) (lf 8191102041038283653128) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361715875) (lf 954857684640038952) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698504387) (lf 8634103167064992415834) (lf 14698504387) (lf 14698504387)) (node (lf 7449960551) (lf 7010501415318493364236) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161240211) (lf 900814488306286603) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 1116987273641361452) (lf 12953460909) (lf 12953460909)) (node (lf 5839151127) (lf 1103509462121775126) (lf 5839151127) (lf 5839151127)) (node (lf 136905775456441) (lf 999900282413105174) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129505521685) (lf 1026930672914726923) (lf 51129505521685) (lf 51129505521685)) (node (lf 104466222497946) (lf 116554004594740) (lf 104466222497946) (lf 104466222497946)) (node (lf 122610177917086) (lf 1103492972131467326) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375389) (lf 7010528450110397169700) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 1044943972181082182) (lf 9463472261)) (node (lf 125355399856260) (lf 1116978477548339228) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 8634112159970596012096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1071957875511640072) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590002182) (lf 128651921014795) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068532859376786243596) (lf 900819985864507432) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465227) (lf 1103478674856214536) (lf 5436465227) (lf 5436465227)) (node (lf 15973810352) (lf 8191029990041315360788) (lf 15973810352) (lf 15973810352))) (node (node (lf 954848892909928580) (lf 5771788299) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387172460461703188) (lf 9150449846254446313516) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 991317) (lf 134700912476192) (lf 991317) (lf 991317)) (node (lf 1720439936224313406) (lf 6272640667264605274138) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 8117288054694580748428) (lf 1053958868151468039) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575607) (lf 1053967664244621364) (lf 12953575607) (lf 12953575607)) (node (lf 7181475939) (lf 134705073340496) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 8191237164420267802660) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 9150449837458353291292) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 9150566955237920948296) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016103) (lf 8560289124092278980616) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187857) (lf 1116978478823964700) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 954873077803057192) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 1103475376589717516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007219) (lf 7305649324896429572116) (lf 2007219) (lf 2007219))) (node (node (lf 12416458903) (lf 954863182198259719) (lf 12416458903) (lf 12416458903)) (node (lf 101717107859607) (lf 1053936877918928940) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 1103478676869480486) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 8560027928508030550048) (lf 3227913) (lf 3227913))) (node (node (lf 10805829787) (lf 1026940568519524363) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 8486403093894271664182) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 828744803935240200) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 101166210482214) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 891809488611885104) (lf 548899)) (node (lf 1335331) (lf 864776894657396764) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8634112154473037873206) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 8560009900915381501960) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1400971) (lf 3473779) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 8634058096983858167836) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 9150639019429028773972) (lf 110514207752328) (lf 110514207752328)) (node (lf 131407411962027) (lf 828747003226963980) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812111379) (lf 125351036780555) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 1117018059967332392) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 134700107169812) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 6125039690877872898070) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194837147) (lf 1035933476740448320) (lf 120407194837147) (lf 120407194837147)) (node (lf 136352328261814) (lf 981890277923356724) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810589) (lf 1103503966308384816) (lf 1810589) (lf 1810589)) (node (lf 3162391) (lf 8191246169420499304480) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3293515) (lf 1071984267011932264) (lf 1597603)) (node (lf 29140078370853) (lf 8486276978811053899804) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 981890277923536960) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 8191120055436793167880) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1053936877918584872) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 8634112179761805312100) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449927727) (lf 828753600296828940) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465157) (lf 1026915279751708683) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 8043600165833586163756) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 1103478676064174106) (lf 5839052823) (lf 5839052823)) (node (lf 136905574121656) (lf 8191246163922941165590) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10478164980977407000588) (lf 1117002666804314119) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548461) (lf 1053958868151468084) (lf 1548461) (lf 1548461)) (node (lf 122610177917086) (lf 1103490773510832196) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490077) (lf 7010555471708161441828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (node (lf 56627600613411) (lf 8043600157037493141532) (lf 56627600613411) (lf 56627600613411)) (node (lf 127007486189767) (lf 8043735289215570313288) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 8191210127429340741640) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 819740903148535836) (lf 1433745) (lf 1433745)) (node (lf 103915460059301) (lf 1026920777309929512) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 1103490769484300296) (lf 5302214727) (lf 5302214727)) (node (lf 958563) (lf 7453178241490100633620) (lf 958563) (lf 958563))) (node (node (lf 10256777044238822162438) (lf 125353654517812) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 30239992635415) (lf 8486403088396713525292) (lf 30239992635415) (lf 30239992635415)) (node (lf 52233044189267) (lf 1103475378200330276) (lf 52233044189267) (lf 52233044189267)) (node (lf 3227907) (lf 7453250302382673575962) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615890572) (lf 1117009264881107028) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292319) (lf 1117021358502264884) (lf 12819292319) (lf 12819292319)) (node (lf 15772459235) (lf 5460866824533992112136) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 999889283538616356) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3228009) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035927981531652230) (lf 8486403079600620503068) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 9150620998433449492552) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 6051198665889813790732) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957261) (lf 3489988619) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1117002666804314152) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1103490769752735756) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 747678907372978196) (lf 1859795) (lf 1859795))) (node (node (lf 12416360585) (lf 981884780365135883) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841239) (lf 8634103141776224976940) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867162) (lf 134701315129382) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 747685504442744864) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 1053962166686400523) (lf 10671579287) (lf 10671579287)) (node (lf 869298094524989600) (lf 8043735279319965663286) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 107598678058756990325784612) (lf 675614716265152520) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522869) (lf 855775194034716710) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 891820490707484740) (lf 1204357)) (node (lf 11208532131) (lf 981870486713860124) (lf 11208532131) (lf 11208532131)) (node (lf 11953868501719538221060) (lf 900825484362317888) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214755541699262988326) (lf 7305649318299359805448) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994736874783114616842) (lf 9150611967044938924060) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1663051) (lf 1117012562409111638) (lf 1663051) (lf 1663051)) (node (lf 130857655943338) (lf 693631313797922828) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10134659219) (lf 128649974317067) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 819749693805723692) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 1103472078725873686) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 8191075027137100775446) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698143899) (lf 1116998270033264704) (lf 14698143899) (lf 14698143899)) (node (lf 12685041819) (lf 1116998268757737524) (lf 12685041819) (lf 12685041819)) (node (lf 778327) (lf 134703463465030) (lf 778327) (lf 778327)) (node (lf 3293463) (lf 6494001601647080685604) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 999903577189777470) (lf 1409359877)) (node (lf 55528894341157) (lf 864776894657495068) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 1116998268757917760) (lf 15369543813) (lf 15369543813)) (node (lf 131407143297191) (lf 792708306576998408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 109955995041832) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832722061) (lf 1103458883646619656) (lf 14832722061) (lf 14832722061)) (node (lf 16040943791) (lf 828759097855049740) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981059645083369476) (lf 1116987273641295883) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691405331) (lf 9150404810258172526636) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038389123694614) (lf 134700509823002) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007229) (lf 6125039693076896153626) (lf 2007229) (lf 2007229))) (node (node (lf 121506840682651) (lf 116557292945492) (lf 121506840682651) (lf 121506840682651)) (node (lf 12684992669) (lf 126450683002932) (lf 12684992669) (lf 12684992669)) (node (lf 778273) (lf 1103492972668338246) (lf 778273) (lf 778273)) (node (lf 3211559) (lf 882806693040783396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 56628540137507) (lf 9150404801462079504412) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035937878814244998) (lf 9150539933640156676168) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738601) (lf 8560172030501967134728) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695883) (lf 954848892238331932) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 900825483422728232) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1103509461182251016) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 828750302298767380) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 128649974415371) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 8043735273822407524396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287955625001034) (lf 1103489671851704356) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3318163) (lf 999883785980477466) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 119856096297046) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 8043645207327418089526) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 7305541231908302716936) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 828755801064947750) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205152082650513412) (lf 3457387) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57727112241189) (lf 8043735265026314502172) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899512329) (lf 1035944469373567060) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 828743704692031500) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 105557411561483) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 1035944469373550632) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 1103512759985618956) (lf 5839151171) (lf 5839151171)) (node (lf 2007157) (lf 855785094202769428) (lf 2007157) (lf 2007157))) (node (node (lf 101165808402580) (lf 1116992771199516683) (lf 101165808402580) (lf 101165808402580)) (node (lf 135802505322647) (lf 864791188308672564) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810525) (lf 134702523826218) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 7305703374689027883040) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 1035953267949748324) (lf 14966579351) (lf 14966579351)) (node (lf 5570601027) (lf 9150539923744552026166) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425509) (lf 828747002958528520) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473719) (lf 999890383050244134) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 7453367404769078444074) (lf 286725)) (node (lf 4362346525) (lf 1053968765970890854) (lf 4362346525) (lf 4362346525)) (node (lf 14161584323) (lf 8412697182392592056374) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 8191047997842755108872) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 981870486714236956) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047028745) (lf 8634058127770183745620) (lf 7047028745) (lf 7047028745)) (node (lf 58830516477995) (lf 666609716033650700) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879456909) (lf 116557561364520) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 126450683002920) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1103473178103300116) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 8191246162823429537812) (lf 2040053) (lf 2040053))) (node (node (lf 50029859676187) (lf 105558888153095) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076626847213796245654) (lf 1026920777309929524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761885) (lf 1103509463463952426) (lf 761885) (lf 761885)) (node (lf 3260687) (lf 999900283084193824) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3293511) (lf 999907981276201030) (lf 1335431)) (node (lf 12013854883) (lf 774704901304713244) (lf 12013854883) (lf 12013854883)) (node (lf 14295802051) (lf 9150485886046581620800) (lf 14295802051) (lf 14295802051)) (node (lf 135805726957799) (lf 7305658325498614562824) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 819749693805658152) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198019) (lf 1117019159478976598) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 720652911562194956) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013723795) (lf 819749693805658123) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 1026915279751774252) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 1103490770423824406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 8191102048734865047574) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 109960491614280) (lf 18143888236557) (lf 18143888236557)) (node (lf 12013887643) (lf 1035937872303685684) (lf 12013887643) (lf 12013887643)) (node (lf 6376087631) (lf 134706147819630) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 8191102056431446442020) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 1044942872669454404) (lf 4630618117)) (node (lf 94569074278532) (lf 1026906483658752028) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630687899719) (lf 8486529200181396406336) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 101164197216264) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385055) (lf 3539327) (lf 385055) (lf 385055)) (node (lf 11068532859376786292772) (lf 126450682724392) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 120959836651660) (lf 1103472077786349576) (lf 120959836651660) (lf 120959836651660)) (node (lf 1076488969238724782) (lf 999876089399083020) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295474325) (lf 116557292929076) (lf 14295474325) (lf 14295474325)) (node (lf 1466515) (lf 8412580083304722071596) (lf 1466515) (lf 1466515)) (node (lf 991319) (lf 1103486373048336416) (lf 991319) (lf 991319)) (node (lf 210014640652350) (lf 828752501724708890) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 103914386137229) (lf 1026937272333533268) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 1053962166686400564) (lf 4228309039) (lf 4228309039)) (node (lf 1585318752055590944) (lf 134703731048522) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3408169) (lf 7305766427282834440228) (lf 3408169) (lf 3408169)))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 8412580074508629049372) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 1117002666804428872) (lf 4899528773) (lf 4899528773)) (node (lf 15638257893) (lf 8191264170624869285896) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695903) (lf 1053928081825431563) (lf 1695903) (lf 1695903)) (node (lf 846773498580123788) (lf 1035933474257109032) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972615) (lf 1103469879031496716) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 8191075026037589147668) (lf 2023669) (lf 2023669))) (node (node (lf 10134659209) (lf 900819985864507399) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091751) (lf 981879282807259180) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350219) (lf 1103509463061299236) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 7305649331493499338784) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 136348502523990) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 900819986804178998) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 8191020976244990836744) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 882806693175001126) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 999900284157935664) (lf 548875)) (node (lf 106113677893777) (lf 1117021359777448042) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 8486529194683838267446) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 7305631303900850290696) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 3359091) (lf 614411) (lf 614411)) (node (lf 10920940892388331929636) (lf 1116978477548617756) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128106595147913) (lf 9150611997831264501844) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355929156955920744490) (lf 6051225687487578062860) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 792721505079361672) (lf 119852807553035) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452267) (lf 1117012562409111592) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 1103486372243030036) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 6272586621870053474326) (lf 991351) (lf 991351))) (node (node (lf 10404368996933625331722) (lf 1026926274868150283) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 136902151184567) (lf 900825483422728244) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 1103490772168654896) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 882793493264105504) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3195211) (lf 127555697705040) (lf 1597579)) (node (lf 8338730055520019054755) (lf 7822194192156302082076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369576645) (lf 8486457142587358347328) (lf 15369576645) (lf 15369576645)) (node (lf 135805324288167) (lf 8781397851398063046664) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10537246853) (lf 3391869) (lf 10537246853) (lf 10537246853)) (node (lf 15772016811) (lf 94563771711528) (lf 15772016811) (lf 15772016811)) (node (lf 15772246211) (lf 9150612001129799385178) (lf 15772246211) (lf 15772246211)) (node (lf 7449960527) (lf 7305649320498383061004) (lf 7449960527) (lf 7449960527))) (node (node (lf 7748434236364146507923) (lf 954857688062918700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 7379517379178834346028) (lf 11879686289) (lf 11879686289)) (node (lf 6376054855) (lf 1103469879971020826) (lf 6376054855) (lf 6376054855)) (node (lf 136905708437736) (lf 855766397941694486) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 51129505521677) (lf 1026930675532202056) (lf 51129505521677) (lf 51129505521677)) (node (lf 103366039781530) (lf 981901273039798324) (lf 103366039781530) (lf 103366039781530)) (node (lf 14967062686) (lf 134702925742142) (lf 14967062686) (lf 14967062686)) (node (lf 3391773) (lf 7305676355290286866468) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 7379517370382741323804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 9150620994035402981440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 7305766411889671651336) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 85764591550475) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 954863182198259752) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 134702523547656) (lf 5436465223) (lf 5436465223)) (node (lf 1949872) (lf 6125012668180596998164) (lf 1949872) (lf 1949872))) (node (node (lf 1237015) (lf 9328836660) (lf 1237015) (lf 1237015)) (node (lf 11363716796102272647188) (lf 7822320301741961707564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120868937) (lf 1103503965234642976) (lf 8120868937) (lf 8120868937)) (node (lf 3162371) (lf 828753601236353050) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 1053958870097805396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575599) (lf 1117018059967332404) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 134705744511056) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 891802891542118436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 7822320292945868685340) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 8486529204579442917448) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 5534689831825006821388) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140957193) (lf 94560953106443) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 109956934729768) (lf 3288719403) (lf 3288719403)) (node (lf 1513254010252492816) (lf 134702523580428) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023651) (lf 738671708118220820) (lf 2023651) (lf 2023651))) (node (node (lf 12416376969) (lf 954863182198259723) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669479) (lf 1116987273641639980) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 101166210785318) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 6494001599448057430048) (lf 3260681) (lf 3260681))) (node (node (lf 10805829783) (lf 1026940571136852058) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305118384) (lf 8633977046484216512566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162274341) (lf 7010438362724686807048) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424565) (lf 999900283486847014) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 999895880608383024) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 900805692213231644) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 9150620988537844842550) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 6125057697579801018376) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3539315) (lf 1663115) (lf 1663115)) (node (lf 58826892337187) (lf 9150566931048665137180) (lf 58826892337187) (lf 58826892337187)) (node (lf 1044945627757707400) (lf 1026940568519524438) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407411765419) (lf 7231817308207136849932) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5570207763) (lf 125353654517800) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 1053968763756265512) (lf 1450033) (lf 1450033)) (node (lf 6241820693) (lf 1103503964429336596) (lf 6241820693) (lf 6241820693)) (node (lf 974951) (lf 828750302432985110) (lf 974951) (lf 974951))) (node (node (lf 10537361555) (lf 1053947873035026443) (lf 10537361555) (lf 10537361555)) (node (lf 12819341483) (lf 1026926274868150324) (lf 12819341483) (lf 12819341483)) (node (lf 1826911) (lf 1103509463866605616) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 999887084515360800) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7305793463174249873470) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 8633850931400998748188) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907571875973) (lf 1026926274868330560) (lf 125907571875973) (lf 125907571875973)) (node (lf 127008828350631) (lf 8781415865796572561416) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 139275) (lf 3506557) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 1116987273641295912) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 9150621013826612281444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503516619794991923246) (lf 7453232280287582666764) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801187861) (lf 1026915282369413164) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 8412535047308448284716) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 134702523695130) (lf 52232641470487) (lf 52232641470487)) (node (lf 893021) (lf 8560181045397803286550) (lf 893021) (lf 893021))) (node (node (lf 10478164982626875768844) (lf 1117002667811340360) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1548445) (lf 1117009263874179124) (lf 1548445) (lf 1548445)) (node (lf 778333) (lf 1103492972534120516) (lf 778333) (lf 778333)) (node (lf 3522845) (lf 7305703376888051138596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 8412535038512355262492) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486173379) (lf 8412670170690432434248) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500754985) (lf 7305793433487435923464) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695889) (lf 819740897712504843) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 1035927976698888232) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1103492968507588616) (lf 6375989323) (lf 6375989323)) (node (lf 958547) (lf 693635711844433940) (lf 958547) (lf 958547))) (node (node (lf 10256777044239291965446) (lf 126450682724359) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 8633977040986658373676) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 1103478676735262756) (lf 51133398212635) (lf 51133398212635)) (node (lf 3252619) (lf 8191120065332397817882) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 1117009263874179083) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 7379562420672666271798) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 5534653800828964536328) (lf 15369789635) (lf 15369789635)) (node (lf 3326251) (lf 1044925280483409956) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740061023700435124228) (lf 3359083) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486322024707295297670) (lf 8633977032190565351452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 9150639012831959007304) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 6124985642184786214924) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731785) (lf 9328558120) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 116554004594728) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 134699570298892) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 7453250299084138692628) (lf 1859763) (lf 1859763))) (node (node (lf 12416458889) (lf 1026920777309929483) (lf 12416458889) (lf 12416458889)) (node (lf 100617327796375) (lf 9150611975841031946284) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253801626) (lf 1103503965637296166) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 8560036935707285307424) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 1117012562409111563) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 8412670160794827784246) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 8191029983444245594120) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 8191210143922015158310) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 107764488208452) (lf 1335429)) (node (lf 11476967587) (lf 1026906483658653724) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 8043681241621995257920) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118569510) (lf 738665111048454152) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 8634112140179386712092) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12175256455500754599946) (lf 1035953265466703958) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129207784521898) (lf 8191048000041778364428) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10403094675) (lf 128652189450280) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 864785690750517292) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 1103473178237517846) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 828752501456273430) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 954873081225707592) (lf 14698111123) (lf 14698111123)) (node (lf 12684976283) (lf 954873077803057204) (lf 12684976283) (lf 12684976283)) (node (lf 6376054815) (lf 134703731900490) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 828753601907441700) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 1044939574134571070) (lf 2483101701)) (node (lf 55528894275589) (lf 900805692213329948) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670170696942895236) (lf 8412697187890150195264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805189808295) (lf 855785093397463048) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253963) (lf 3408255) (lf 253963) (lf 253963)) (node (lf 59926672416805) (lf 116553870114856) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832672909) (lf 1103463281693196296) (lf 14832672909) (lf 14832672909)) (node (lf 16040911055) (lf 792710505600253964) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312403) (lf 105557411659787) (lf 10537312403) (lf 10537312403)) (node (lf 1499315) (lf 7379562415175108132908) (lf 1499315) (lf 1499315)) (node (lf 712789) (lf 1103472079396962336) (lf 712789) (lf 712789)) (node (lf 1810621) (lf 6272613645666841002010) (lf 1810621) (lf 1810621))) (node (node (lf 86322065875085) (lf 116554004594699) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 128649974693940) (lf 1564735) (lf 1564735)) (node (lf 6376005665) (lf 134703462613062) (lf 6376005665) (lf 6376005665)) (node (lf 3227943) (lf 891813892295540772) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 7379562406379015110684) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177416278150) (lf 981894675970048072) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 57731139051561) (lf 891787498379329544) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302663) (lf 85770967367708) (lf 1302663) (lf 1302663)) (node (lf 103915728511117) (lf 954868679756480552) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 1103512759717183496) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7010483405318030360596) (lf 811091) (lf 811091))) (node (node (lf 12282224791) (lf 136348502523956) (lf 12282224791) (lf 12282224791)) (node (lf 11437512780695877238806) (lf 8412670155297269645356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765570287955625000986) (lf 1103490771363348516) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326211) (lf 6125057710773940551712) (lf 3326211) (lf 3326211))) (node (node (lf 6375612447) (lf 125353386082390) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 8412580088802280210486) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 8190984947447971807240) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 828759099599880230) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205152083120300038) (lf 3506539) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26940786663433) (lf 8412670146501176623132) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 1053958868151484500) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030211084387) (lf 7010429357724455305228) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 5436088337) (lf 105562444922920) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1053958868151468072) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 1103464382010146836) (lf 6107586627) (lf 6107586627)) (node (lf 991349) (lf 999900282278887444) (lf 991349) (lf 991349))) (node (node (lf 101165137297544) (lf 1116992772475125814) (lf 101165137297544) (lf 101165137297544)) (node (lf 135801968320663) (lf 900819985864507444) (lf 135801968320663) (lf 135801968320663)) (node (lf 761947) (lf 1103489672254357546) (lf 761947) (lf 761947)) (node (lf 3326221) (lf 792721500716531744) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 1053967666459263076) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 1026920777310191670) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 7010456377123196321800) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 1044926379995037734) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 909820588586516522) (lf 548869)) (node (lf 10805829789) (lf 1117019159478976523) (lf 10805829789) (lf 10805829789)) (node (lf 15235326147) (lf 8486484158687564480566) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 6051252706886319079432) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 57727112224777) (lf 1026906483659030556) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754491495030974873608) (lf 9150566961834990714964) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13355938164705535475786) (lf 8191020978444014092300) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10805715081) (lf 5771689991) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 128649974693928) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1103475377126588436) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 8191264177221939052564) (lf 2007269) (lf 2007269))) (node (node (lf 10404098780955983101962) (lf 105562176667712) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651826838) (lf 1035927976698888244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 1103512761998884906) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 855771895499833376) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3342663) (lf 1044943977549987910) (lf 1597575)) (node (lf 15235080355) (lf 6715389547731715719196) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 954868679890862144) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777095) (lf 7453232278088559411208) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10537279629) (lf 3187075) (lf 10537279629) (lf 10537279629)) (node (lf 15772000427) (lf 864785690750451752) (lf 15772000427) (lf 15772000427)) (node (lf 14698537163) (lf 1117021358502264918) (lf 14698537163) (lf 14698537163)) (node (lf 1639370194860933164) (lf 6272631652368769122316) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161207443) (lf 864785690750451723) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 1035922479140732972) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653250196) (lf 134700241387542) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2039929) (lf 792716003158392854) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 981894679258415176) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222563498) (lf 1053952271081603124) (lf 104466222563498) (lf 104466222563498)) (node (lf 6376054863) (lf 1103489673596534846) (lf 6376054863) (lf 6376054863)) (node (lf 3293467) (lf 6494019616045590200356) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 8781650085962545086532) (lf 4630683653)) (node (lf 125355869642914) (lf 1035913683047710748) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630687948871) (lf 8634103152771341254720) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266164902) (lf 999900281473581064) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647199) (lf 9060024331) (lf 647199) (lf 647199)) (node (lf 11068532859376786292748) (lf 128649974415400) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14765555852) (lf 1103473177297993736) (lf 14765555852) (lf 14765555852)) (node (lf 16040927409) (lf 828744804740546580) (lf 16040927409) (lf 16040927409))) (node (node (lf 14295408773) (lf 116553870114827) (lf 14295408773) (lf 14295408773)) (node (lf 29140480991253) (lf 8486367059599694495788) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120885321) (lf 1103489671583268896) (lf 8120885321) (lf 8120885321)) (node (lf 210014640521278) (lf 7305649328194964455450) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 121506572181645) (lf 1026937269984591883) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 1117012562409111604) (lf 4228309023) (lf 4228309023)) (node (lf 1859683) (lf 1103509465611436106) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 855774094523088932) (lf 3457321) (lf 3457321)))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 8486367050803601473564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8412697192288196706376) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835916005) (lf 999873890375827464) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695919) (lf 1116978478555529244) (lf 1695919) (lf 1695919)) (node (lf 846771849111306380) (lf 1053947873035026472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714439) (lf 1103472078054785036) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 828752501322055700) (lf 2007267) (lf 2007267))) (node (node (lf 12416376981) (lf 900819990092513334) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091735) (lf 1026915279752052780) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 1103512761596231716) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 738678305187987488) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 136347495612427) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 8043681236124437119030) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930162520101) (lf 5682272789415183171592) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326257) (lf 891813892429758502) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 1044936280431722544) (lf 286739)) (node (lf 12953329809) (lf 774704900767809564) (lf 12953329809) (lf 12953329809)) (node (lf 14161633475) (lf 8634103147273783115830) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 720650712538939400) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 10920940888539839889416) (lf 8412697168098940895260) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128106595131529) (lf 8634112170965712289876) (lf 128106595131529) (lf 128106595131529)) (node (lf 13355938164155175485482) (lf 6125012663782550487052) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1204243) (lf 119856096297000) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 1035953265466703912) (lf 12819226791) (lf 12819226791)) (node (lf 51132995625029) (lf 1103489670777962516) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 7010456384819777716246) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404368998033136959498) (lf 1026926277485690944) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622839) (lf 954868679756480564) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 1103492971191943216) (lf 1810645) (lf 1810645)) (node (lf 3227925) (lf 8191237162221244547104) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3244363) (lf 130854232637520) (lf 1335443)) (node (lf 1351717) (lf 8043555121041219354652) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 8634031095177303195712) (lf 13490495621) (lf 13490495621)) (node (lf 128108608413863) (lf 7305676339897124077576) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11610988677) (lf 3416479) (lf 11610988677) (lf 11610988677)) (node (lf 15771984035) (lf 1026915279751708712) (lf 15771984035) (lf 15771984035)) (node (lf 15772377291) (lf 9150621008329054142554) (lf 15772377291) (lf 15772377291)) (node (lf 7449960495) (lf 7453223273088327909388) (lf 7449960495) (lf 7449960495))) (node (node (lf 1220629) (lf 954857684640038923) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 7822239236948668891180) (lf 12953460881) (lf 12953460881)) (node (lf 6376054807) (lf 1103472078994309146) (lf 6376054807) (lf 6376054807)) (node (lf 136905708437688) (lf 8191210135125922136086) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10478164982626875818004) (lf 1035937874518523976) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 104465551409306) (lf 1026937269984591924) (lf 104465551409306) (lf 104465551409306)) (node (lf 122610177917086) (lf 1103503967247908926) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440925) (lf 7453250307880231714852) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 11074084997) (lf 11074084997)) (node (lf 125355869642884) (lf 7822239228152575868956) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217821735768159698950) (lf 9150639008433912496192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 7453340364479616499720) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 774704900767711243) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 100061329932328) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 1103486371437723656) (lf 6376005711) (lf 6376005711)) (node (lf 15973810352) (lf 828747003763834900) (lf 15973810352) (lf 15973810352))) (node (node (lf 10256632915856606773254) (lf 119852807651339) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461588500) (lf 900814489246040108) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 991305) (lf 1103509462792863776) (lf 991305) (lf 991305)) (node (lf 3187075) (lf 6494019610548032061466) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 1053958868151468043) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575583) (lf 1053968763756265524) (lf 12953575583) (lf 12953575583)) (node (lf 6913024035) (lf 134706147213392) (lf 6913024035) (lf 6913024035)) (node (lf 3244331) (lf 8191246171619522560036) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1630343) (lf 3539303) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 900805693153017884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 8634103157169387765832) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 5682263784414951669772) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731789) (lf 94567328481320) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 1026930672914726952) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1103486371706159116) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 8191093040436098662420) (lf 2023635) (lf 2023635))) (node (node (lf 10805747849) (lf 954863185889493046) (lf 10805747849) (lf 10805747849)) (node (lf 135802102669463) (lf 8412697176895033917484) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 134702523793446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 828753601639006240) (lf 3293449) (lf 3293449))) (node (node (lf 12819112095) (lf 1035947767908483083) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305118368) (lf 9150485880549023481910) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 107598678076773038304280644) (lf 7305586267904576503816) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 1044936279760633894) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 882809992917844030) (lf 1106053)) (node (lf 2885984291) (lf 954848888546983964) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 9150639002936354357302) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 6493992579054663139336) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 10994466657705893576714) (lf 8486529180390187106332) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127556839325832) (lf 1035947767908483158) (lf 127556839325832) (lf 127556839325832)) (node (lf 130857656139978) (lf 7305604284502109274124) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1812127763) (lf 126452897726504) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 1117019159478976552) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704818709) (lf 1103509461987557396) (lf 5704818709) (lf 5704818709)) (node (lf 974935) (lf 7305631311597431685142) (lf 974935) (lf 974935))) (node (node (lf 120407060603027) (lf 1116998269764829248) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819341467) (lf 1035933474257109044) (lf 12819341467) (lf 12819341467)) (node (lf 6376087639) (lf 134702926594110) (lf 6376087639) (lf 6376087639)) (node (lf 3227927) (lf 1044923081460154400) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3178833) (lf 882809985938522174) (lf 1089541)) (node (lf 55528894308389) (lf 9150359765465805717532) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369674949) (lf 1035933474257289280) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941383) (lf 828759097586614280) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 3539325) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 100059182432296) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832722117) (lf 9150639028225121796196) (lf 14832722117) (lf 14832722117)) (node (lf 16040943847) (lf 7453250294686092181516) (lf 16040943847) (lf 16040943847))) (node (node (lf 10182981046450943836164) (lf 1035922479140667403) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557187619) (lf 8486322023603420708908) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 1103489671180615706) (lf 47834326425623) (lf 47834326425623)) (node (lf 208914994790492) (lf 999881586957221910) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 88521223397525) (lf 1117002668079775816) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559213) (lf 119852807929908) (lf 12953559213) (lf 12953559213)) (node (lf 6376103969) (lf 134703328395332) (lf 6376103969) (lf 6376103969)) (node (lf 3195173) (lf 792723699739787300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 56628003282983) (lf 8486322014807327686684) (lf 56628003282983) (lf 56628003282983)) (node (lf 927851487757353094) (lf 8486457146985404858440) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273269289) (lf 7453367386077380771848) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302667) (lf 864776894657298443) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 1053942375476805672) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 134699301863432) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 6051252713483388846100) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 126450682724363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 9150485875051465343020) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909840411) (lf 134702523777060) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 855768596964950042) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 1117009265149542484) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 5682227753418909384712) (lf 15369789603) (lf 15369789603)) (node (lf 3375405) (lf 1071946878650286116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205138888510980100) (lf 3391851) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26940786663461) (lf 9150485866255372320796) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 981901273039814740) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016073) (lf 6272559594774731063308) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288473609) (lf 100059182333963) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 981901273039798312) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 1103503963892465676) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 8191120062033862934548) (lf 1728691) (lf 1728691))) (node (node (lf 828750302433935496) (lf 1035927976698888203) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642742935) (lf 9150620983040286703660) (lf 105015642742935) (lf 105015642742935)) (node (lf 990912328639266970) (lf 1103512761730449446) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 828755800662294560) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 1117012563684425818) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 8486457137089800208438) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304034852) (lf 6125012661583527231496) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408183) (lf 891803991053746214) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 999906881764573252) (lf 1597573)) (node (lf 12013838499) (lf 1035913683047612444) (lf 12013838499) (lf 12013838499)) (node (lf 13490495683) (lf 8412616123096857378880) (lf 13490495683) (lf 13490495683)) (node (lf 131407277777123) (lf 8191093033839028895752) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 9150620974244193681436) (lf 11745468587) (lf 11745468587)) (node (lf 12175328513094792527882) (lf 1053967664244621398) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1071985919098699946) (lf 6125039685380314759180) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013707411) (lf 136347495235595) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 900814488306352172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653364932) (lf 1103478675795738646) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 7305649325995941199894) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043492070650799079562) (lf 109956934729735) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819259563) (lf 109956934729780) (lf 12819259563) (lf 12819259563)) (node (lf 778319) (lf 16443179088) (lf 778319) (lf 778319)) (node (lf 3162395) (lf 7231871364596804927524) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 891820483728162884) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 954848888547082268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8486484164185122619456) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 882806691161735176) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385035) (lf 3441023) (lf 385035) (lf 385035)) (node (lf 59926672416781) (lf 5771788328) (lf 59926672416781) (lf 59926672416781)) (node (lf 14765605060) (lf 1103464381204840456) (lf 14765605060) (lf 14765605060)) (node (lf 16040911023) (lf 101164465651724) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 105562444922932) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 7822284272944942678060) (lf 12282388643) (lf 12282388643)) (node (lf 5839167561) (lf 1103473178908606496) (lf 5839167561) (lf 5839167561)) (node (lf 16376365244) (lf 828750302701420570) (lf 16376365244) (lf 16376365244))) (node (node (lf 88521223348365) (lf 116557561380948) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592311) (lf 136347495612468) (lf 4362592311) (lf 4362592311)) (node (lf 761937) (lf 1103503967784779846) (lf 761937) (lf 761937)) (node (lf 3260711) (lf 999900283352629284) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 7822284264148849655836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035941177349128326) (lf 1026930672914841672) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500509225) (lf 8191246156226359771144) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433735) (lf 981870486713761803) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 105558888153128) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 1103463281961631756) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7231844334202947633172) (lf 811059) (lf 811059))) (node (node (lf 100615985488019) (lf 136347495333899) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503480342) (lf 8486457131592242069548) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765570287955624935450) (lf 1103492970386636836) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3350935) (lf 828752502127362080) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 125351037157387) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8486367065097252634678) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442819) (lf 828743704423596040) (lf 15772442819) (lf 15772442819)) (node (lf 3178801) (lf 7305703377987562766374) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490004101) (lf 3195245) (lf 13490004101) (lf 13490004101)) (node (lf 57727649128487) (lf 8486457122796149047324) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047094345) (lf 1117009263874195540) (lf 7047094345) (lf 7047094345)) (node (lf 59930564976683) (lf 7231790286609372577804) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5436219409) (lf 109960223064104) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 1117009263874179112) (lf 7449600047) (lf 7449600047)) (node (lf 6107586579) (lf 1103466581033435156) (lf 6107586579) (lf 6107586579)) (node (lf 958565) (lf 882786896194338836) (lf 958565) (lf 958565))) (node (node (lf 101165808402568) (lf 900825483422728203) (lf 101165808402568) (lf 101165808402568)) (node (lf 7010591510958326464662) (lf 954863182198259764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 1103490771766001706) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 8560081971703559094304) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 1117018060974129252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570617411) (lf 1035927976699150390) (lf 5570617411) (lf 5570617411)) (node (lf 128108474179749) (lf 7305604282303086018568) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244351) (lf 8560289140584953397286) (lf 3244351) (lf 3244351)))))))
set_option maxRecDepth 524288 in
private def p39220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c1aa916aa393472425a51d58072027a8e9c38902d60e028e8c3030d99473e18086cca397132c03083fd2395473603091cb88da112a87bc0cb21ee1dfa8e3d1c70195472601380e8a38f1e0c8b68078a38b001c03b47898f12032a8e1c06102a14706332824aa37f1a0c25151bd86a209b240ed0f7103946ee8b6883a8eab01843aa51b98efe032a127c24f04c1223e457888f0dc546de0308279007a01d28dac32b07e146ce8b687e2a27344e403e51b181ea09f41779126a29f0f64190512780c2221442a87c104be003c0029126910b01843b7879b229d20064428800a35f451c3d147d390aa1f4a8d6c3070d89206644b8818a357091c12591a9843a0b92413c805104d469e42a87a6a283450406551a5843a09123c0c7810195468e18386c8a343462c1f0519f86560b9289bc21b226d467603080ed013601dc8cdd16d0eed466608b814e8b2f15f427c85970ab944460369110a32f02c4173429781160a5a8cad185051a1f1c45051858dfa46128c9c31707c1464644287d0a31f20f4402877c8ef71f4c42a877aa31b041416d8330a2c7023c08282db22c5462e44e880aa3130c0c13651878e521cdc44d88af11591f1e44587c6a233032c88c8076a2230c0c88851858e1a1ca28c1c3130d99460645e884b915e212a8bfc5a3177945f665885a3194d45ee18a91798c9645de35486ca913b227c44e47878f0e032a41fc8af107d45d638b859b0e8d45ce326906c917322ec45c90fc8f1b1e344548768a2e30c54368475f82021d7a88bc0d101ae445a896c3150d991f36065912d0f991f2e45387caa2df086430a82668f7b225c3de516d912e1daa8b3c06504fa459a8b5c063019645140ab51698e060d2487d8728a2971f348a5831ca2cf00ec03a477591521dd23efc7df063941be371873720de22323b2c7650e8d459637e876521f9458e02a80b2a2ab022c032821922aa0a648b0c7bb22bf22a43e6515d80ca45528a0c77f114e1dca3dcc0f105760c723afc08f009602ca3adc82701961d7c3c4474f8f721f043a7875b0ece20948a0515b8f06032a3aac0cb0efe1e0c3a787550ece20848a0d14100f1456644b8820a2af1f0442a8824a2ab0864130515387fa14e42275151822e1d628a7c0750006053a8a6c775229722a43f05149a28a032a3acc7590195451e44b8796a28b1e5c44b87828eb31d643c2514381961e1c18f87e58eb61f928a0c007089544fe3558b268f27229c3c9513d80c600f407a913b80ea44e60659119a2321d9a89bc30f00da0d941364799910a1e923acc7590f32053a891d1230f7144d60ef814ea267229c3dc47a191521e82898c4e10b6544be453881ca25b22a43c0512b81a20cc2894c799110a1efa893c14f00ea44963c99123914e1d9a890c8a90f19424604a9090a23f1d6c3e0511d917a21de4578876849f1f04065875b0f0d091e123801d049d446e10c825e8fbf032c3ef9119914e1dfa88bc0530165445632586caa22701b41879111843609b2887c06f0802116a886c01f00660912885c71522131d143b2c8b90eca22ae4558736a0c71c3483151078c961b223fec7090856163c28f47638ec61ff2882c225044e1be285ec3b90b2642f2881c70507221cba880c7090e7d43fe05384c6a1fb1c343a350fb91361fae45787ea8ec322743b0880b07b543e618a83daa1ef1d3c41b84eca1eb1c8c382838f0e5d437e39b85c521be22b2879c7230e0a0e3439750cf8e0a433a878d095006943be02a8248a1db1c643a350eb900e1fd645d87f4a1d3039c2d85073876a41ca873c3b521cb1c1483950e38cee1b22870c58d0e7d437e4578856a1bb08141ee47ed8fda0f743b0880aa1b722e445d87e8a1b30d2c84bc737212e1fb286bc58b0e7d435619a825906b1224644886e29083227c4204849909222ec3d550d391762122868c84911762262867c66b0e5943360858330a1971c1433b872ca1931d843fc835aa18f0ea41d58343056143163d790c3913e1fb2860c32f064e03a285fc22b061a0ac285ec20d014e073a83ac6e720e942ee18482b0a173163c21b84be89ff13cc27f841b002a2054453874ca16f162c25784be8c031c1c30050b58e320efc1ac50b3843e08741d650b187520eb4049821d06160ac2857c4e5211142b604a84df081212d2855ce611cd211bc72e50a9863a1ee445387dea14f0ecc1d650a581a203542d550a3876e1cfa730c47f08d2398222bc06f08ad4286411909f910a1e6284ec4590c57188431586f8a137036c0708034a1331cdc4309097913e22c284ac21f04421be2849c06f09be115a848c4e10969423e037872d0e42117a846c6c90da20c1c845c4e901d13c16090850a9d973b2c2998f04a11307c42d550878b321712842c0cf01ba0842399c7050e65420e0718210a10301a408480828b5b01a424780828b5316b407285a8a0ff1cdc1ed88ad115e202283ec6e920f7164c83cc3bb0e7d41de3749075877241ce2c9873ea0e31cdc424906f917622aa836c6fd0e5217c4835c89b10bf22bc42f5069858a1cdc3ed888b1165419e31d9058a0cb15f42ae50638e521d1444c9061917622e282fc12b033d417637986ef0c8a18fc188826ca0b7140c2828034a0b3088c1848274a0af15f42cb905589f2156a829c5450a9e306a828c5450a9e2f92827cc3b0a863092826c2590519) (ReplayFast.packedGroup 6 0x1f328ccd12304c10b761aa91992252097a0e2c2dd038a1d7a946c30502160fa4198528ba166092a944c215236e448c12f528789121162942d09706994a0e03581f901d14a061f28330a4ff069c04e527d8ba61802936c3d5076a49b293dc57d111949e626890f6a3ff01ac8ff52778b9217d293ac117030d49ce17b879f0f9649c4007829ca4e307840c3526f87aa49b619e83aca4d70f3c074526983fa422a933c6b901d1499608d8160a4c7101c21e526186f60dcc37c525f89ca117a845c31321154976272845ca4b7174c34e52598f1e1dda92bc40124ab139422b52538b1e1482928c0330495493e1a4924d8fd620241ed524b8912115a924c62708bd491e0a89245a13e1d5a16fc2df0e7d490e2008456a47f216c3c48767104e48fa920c48100f948fe03c8007089148f6382873ea47705443c9878aa47314e40ab52378a2e04da91ac1fd0b5548ce200845ea4631f94190522f8c16117a916c58f0e7d48ae8b68078a4531d743f4519da33a1f3a913c3f70895489627380e8a4471ef441d52218802122421e41c3838602ca90fc31307a9487684c85f4a437026c3bb916d00e94866200843ca42f026c3bd8298a42b1cdc901c81107b9101e20384050df147de03a91252269475e0f78210a3ab134427651cd8692470e1ac91bf8fea1fa28a5c2ed056a085c8a58298a3731da48d8c775013946763de911aa2df164c8abc1c30e7d455688d87bb22a7457c14e4387a2361efc84f913486ff0dfc3788386a29f455c225478380da1e0a2d2c1e90b491e5e0438796849f019412744ff89fa13fa84ec06f21391d6e269875a8e9f019c3a7513d83b244f28a0c2f1229d42ae04691bea11f0bec8eb504f80ce45ba730c4d522a522ee043919c916f1c1484748b58c9642aa459d053209d22c60ec9202915f01a48fb478580d21e12454c06f2281229e0ec91c2913f07648d84897899a473244ac08723a9224617a91549117016412248898902398203cc06100f101d6030807480f7018403d407780c201da03ec06100f917ce37f85f28beb1bfc2fa41878112061a12fc06504bd027e043809e8533022c14c4189811206220c7c089031d112e033844a8137021c04d449f811a127a224c0670891113e033844e889b019c226418b8112062a131c06504c5099e032826684c30194130426580ca09920abc06302ad0546031815082a7018c0a9415580c605520a7c063029d1276046849c89430234250409d810e02721a6c70306990d2e381834a869f1c0c1a745198e0214621a4c70306910a76045829c8947023425147298dfa1ca214dc08b05350636044818c8bef1bfc2fb45ef8dfe17ba2f8c6ff0be1221e44f889090d7227c4354829913e20a23fcc89f0ff1218644f8860910322bc44a47d9915e1f623d6c8af0f591d4e44b875290e7225c439478f912e1e3a42dc8a723711d36453874c9057229c4404813914e20aa408c81310211fce40987f28fbb204c3ee47c990261f223dac8130f69216642d885890a3216c428484390b6210a3d9c85b0f6521ee445887a90db222c43648639116218a3aec8bb0eb921d645d887490cf22ec4334805900a222241ec8051079206e402881a90ab215444346a791521a9a3a8c8a90ea1205e45488168f6f22a43db4737916e1cda456c8b50e6d22564568736912722cc39b488d91621cda371c8950dc521fe44986e28ebb223437146a790fe1a9a00ac75d00291d5e3ab80148ea71d4c00a47518ea200523a6c74d0029484e0f082f70791446e032911aa26b045c0319134a423075c908518980da462285fc093217d42ee04990ba8c071c1c301506780da419a136c06d04d909d6036827484e301b4138426f80da09ba139c06d04e50ac604982b08e5b1c1439645218e12148222cc06f08b1058603581608167023c05946098e0e1822302c7070c09181e38386068a4f1c2429345238e12148a28fc7090a3d14963848524810701a404147318e0a1cc2397c7050e5d417e048905e833f02440cf445b80de116a22ec06f08b9433e39090cea12710248495081809e420282cc06d20b1484604481130346061a907c5df006948363f787db91161f6a3b5c76b112e1f8c8a7516781ee459a0e5c3b705c107260e5873d0391482e17880fb07b20c6a904c277063946660f0806506aa46622d2c5a30b4a45aa22fc06f08bd469e0f885b0a3230ecc1d547a5a3221e92401c85510051f068d387c0a40f1cf41f652058b362d9241ac80510691e7e453879ea40704440a75201846e41b28ffc1ed01d147f610d824aa3f7086c12447cd8f9a0a728fcc30d0d891566034804f010515562ac855520dd47de02587858cda020a065c785019547d60b68388a37b0424012801d228312340414797a282027a3c1c061019601843c188970f2e46f40a751f385660c728f8c08b22d547be2cd8c96a3db03a4082810b03a547ae89787668eb70184046875b239547a63d0881ea3cf023c04a84c2a37f0ff48df4c998b363262831c6fd20c5446e17a911aa3cb207c416c8a91059478e049830101d11dfe03080cb0efe229c3b38079000a093a8f0c32d01d1477e8b184c2a3bb01848ee5145819645140a8482181961dfc3c188a7112e1d9c41091dd80ee001c22444b5812a12d28edc06d060603a28ebc1e10112475a8e2c061238947661aa9126a3af)) (q (ReplayFast.packedGroup 6 0x1de40c38003001e1dea3bcc7a70f321f4c3bc8297000a026a9f5c557031d1dee176877aa7d3018c0f38786a7cf040c0dc80b2a7cb104437c53e385ea099a9f0c12702c14f7e0f28156a7bb040404147d585321f5440286b4a7234e4435a53db912621ec34353d990f6213a4f1c3b113c54f5e036826f005603a29eac55d109206c29e9c3b10e7d4f469cc834aa79f1b7c1a653cd882e4f2e2e585eea7931b6c39453c783de4cf29e2c6dd0a2617d29e1c4af09894eb62e893ac8543174c1508698a78315f42cc855aa77f217443a8686886b0eec05882e48847108c21a8034a77b1a9411a831705954eee1df83dc88cf4084725846720514ee643287c905194ede7ed8fe90d063fc29dac0390f2d4ece44690c3069146668cc8078a74b025404993a4a763025404793af8b1e130a9d6c6690c014eae11a85f69eb309647ac49db8b32276a9d4c02b04d94e9e2c984c2a74b1bb434e53a38d521d129d0c42d0c013b6e76d8ecf034a39ea9cfc08f0032024c015824b05cd4e76047809305c94e6e2f8939990c61fba8cfc3b7233d4e5e19a834aa72b023c0488591028a07429c9c12f03a14e4642a8786a71f44b4162538da71a24543268918a71b195432d89faa63b4c7439b538b8e0e1cfa9c4d389046608ec48a538991ea08d44a953878b9617c29c2c095012216249c248458fe621129c2c5010aed4e0e00c802b04893cee06b802902c1187e30f86f89d1f023c0488f3b1d9a06a47475381a5420b9a9bfc87b0d114ab626992aca6fb0b9c9bdc0190056092a969d2d30d11467e0478093233d432686488bea6e31fcc9b853798b3215728cdc03900ee466c44a537784160fba9bac1a903463a6a9b9c887117d4dc64528728a6df0c24111826ea6db44940a7536b86064d92160c7030fd62204160834ea2171a8c355910aa6d308a411586f8a6cf022c1768786a6cb086c137528788024a1a9b1c10b07d60cc29b0c61508994d7e08b914489ab023426a885aa6bb0bec0f4915aa6b716ec2e18e66a6b303dc07c8fb6a6af16e42e18f8ea6ab1c543a25353821607bc074535182164d3e0f880e8a69b139c22e534b86021a5c15848b991722262835d06b0e514d262e585f4a68f4cf4074809107594d162e485cd181d4a6694c8448a68746042ae435f82063a121abc3570db60d7a8a5c68322951dee15b809b0ef60a5a93ac1df24e946ee8dd84eca6832044429533f81f2132c8a25237808e48da99ec093061603a299dc69921594ce6187826c8f1b11ec28b878d00ed4cde08881171cdd1e363c68136a28b018c8a2533583be061c8d78150a6670adc10c8296a66301742ff824aa65f017401a532d842e0ae414b532b8bb64ca639286f886530ca41db932781520b92992c4db0c1a112a98fc0e701aa09bc00e8082a63307cc0918160a5eb137c98f514983b245240aa52dd8d124afe1de8293074d281e36b874293df430c40549e387960cf41d349c98b2602c40e94991a0c21d0a4bbc5c90be1255e433885c926f1c8c338873091c725dc3d98089010e24dc4718957036604bc428808d257e4b7c4e4930f13dd25de461899125ea4b74503873313c645d496e8a0707220e3c4bb52f5a5ba19dc50352bf92ae24dc95f88e293f30ef48ba4957a5ea24de49b89c90a7a278a49bc08d01124c644f7857d25be434c2c889570e064c944fc893711554c964c892dd140e10c433a851f20f31bcc30049378d4a41e449b53238a021ff2990c30b07a94c661da858d26314c7e2048458a63b1ed40d9531b90c221e283cd2dd140e1c1496c49b18e0a41e24c8c99113614c6696e923d140d4c5e338872d0dda180a98ac671259d4c4e19a87f306914c4638283b50e7d26462a189e292ef26444bb530f8b121404290530d8d424b1a880c3b322014c2e0cc92b0a613168c2b153078a021492982c6730c014c0e05884c6a57f022404392bf03654c062c580b10332074297fc501086e149297ec335077e0d6a97dc89325f321ec34647d790ea1f5a97bc4370c0d4bd62c288e2a5e70a9c85352f18ba61a5a4c8c3bf13214bbe1de83a8a5db162c2578570a5cf163497352eb8f6622b2974c4130a3d4b9e0cc8572a5cb175c01a52e38e864b8635486c8a5bf16642af52c38b0a4b0a96ec54513c54b6e2808570a3c30c948f052d987661cfa95dc57f25754b5e0a28520a5ab04d40d952d390f6224a968c2a70d314b3e2e98602a59b0a9c1d352cb86561b32964c21d05614b1e046808b25794b1610083f0a587022404392c1840a06c295fc13512ad4af62e5868ca57713cc2b052b980ca20948ac911f22b6002c13052b7811e040c07452b580360912959c73d097d4ac62c585769eb3186443fc86d10fd3c4602c824a9e1f3c3c0ef92b09e1f3c4478781e71eb13c460f281e103d23c42958c1e303c23cba957c775103d4ab61fe84732557112c8f58078a553018c29c8e612142055a953c04100c603bc95288b10f261dca952c1a901354a8e17883d907914a86383824aa53f00fc07b828908fa01e294ec5d90d2d4a6e01f846708964a668f580768adb15b482f52978c1a1ad294ac1090b5b01442d652938df2425401a85d504994a460f28355029d485e17a8219242d4a3e0798045013d46c68d887baa41f178490746378aa216aa318c6310c6e1be2206c40d08161be23e6c08b05ee) (q (ReplayFast.packedGroup 6 0x2784795451d9016143644e9184813f079c29c815081371474035809b00d204bc0be409ba8b6026c0378db3013e1204809409f88c2517ca1e945b0a3a026c01d806f019e009c00b80f71e62044404f8ec11e6609f417791670ed21dbc89087b70fca4964a1b8215097a143421e85e5047e0acc8ab80b28a1b033c00b850d026e0684a2e4ec180de412a04fc06f209603dc01d806f1e66459c3b387690f261dd492c809f09023b0204fc06f013a027c0d3935b056e3f147a383a31f593cc6037806b09023cc27e2c06f00d63c7c7e281112521517e04d806f28c536ce230806f1b66517aa31c48108f640faa2fc3eb01be0374067945f0e7e4d8c1dd8210a8c31bcc34c545f81ba033c2c982109b6750f46d9545da3e602caa2dc51d025e5166035806902f1515e2c584c2a47709e47da516f80de005c01292a11ab9026e034806f0a3a39042a1809a9bff06a4077809c81371524034806f025e516404d8ddb19a6033c00b8dff01664b640378069097a397423a8e549bff01a4037806b0136376c097817900d201bc669916e813701a4037806b1bde044404d8dff03be48eca2b409b808201a4037806b1bde04440368e2501be0374011819f034204dc3c5878f0f261ddc94881511c9a02dc0ec83a30136383471782b3056e4d8c71c5459a61e26eaa2bc041034e04daa2ac1370f1e1e8a7a0c04101de3d02a29c60128a31bcc2924de1886e3782a27c5930a4950261aa889ea6b70aec04f4de18ba21802484c3b5033d095607a825491171fcc1a74255822e095228ec88b281251146f0817112124d6c230806f00d63cbc23d8481207e3cc428e852f1375242623080691e5e11c4234852d08ca26ec28e8e589117502444594451bc22424a27806908d205c4a28544f80de01a42dc8e5c921301bc03584711e66120479890130a5e242287dc72921f60d2aa1fc0f704fa0bbc42d91450ece000c03a54358ece01d2484c27d1211222e4458de180de378423884811e0537860378069286a3782445d40900d20094a1f9445111605c4a27935b08d251462dd8e0ea89f11c40378f33286e09e4795544580de5114a26c4710902408aa25c06f00d211c445a84691cd150fe230806f0e7e50f4a1f84711b6736f423b8db2a6b71654037806926b63832a24c219049d4cb617a932ca88f1a9411d834f273217da8aec2f522b9222e16c888aa51309e494448b991724612a22c06f00d2510e72084691c89510615d87dea87f01bc0348cd308ca3342a01c277280550f601380170e121c1c21e543b83320cf41d454398db60d2a799c06f00da3ccc7fb543789023f32825c481090a412a12ac1a504a950d62348de2a867208c8ac909f22b600240a854318fde1f1c147542f8b961a842f8542d91ce08144cb542b8b9217baa10c2fb23b1191e3f5834e8c87191c3768642a8130d4ca1052598bfe502212ac087007202743bb877322da451c42d807504aa053a7a0c1a924b13a8ea158f41034e3a8aa15c1a903463a5aa14c70d0e85509e2578696a843153c2a189e4a81f479424e53ab87fa12729afc1df26bd4abe839819ea5571fac1a4529b84761a942fb5259813a496409b524f80260014955481786621b4220ec03f00ee107440b87689fbf1a949d54f398afa1d92789d2af013923fe391838d0e610d4e037806906a624242a18f3911fd0d4e87a806f00d23ce41a94967866a493a1a9cf1306a601bc034896708d21204a128e5e9e273c4c03780691e723cba7d0c3f725353c4e03780691e263ce633b84969e4b3e841418fde9e270d4c79980e101ba01bc036899d0b863c4c7f38ff91e723dc2789c0e101ba01b403589a10a663c8c7928f131e7316ac0b8930e9e6701bc036806908d212047124f2f8a7a15244d04f2b8a8624224f0c9e1219e150ca1349e1a19e432ca074353a84a0d4a4d7d39906910d4e1a989e11e5601bc036806b1e5e3c947998471071e3ce447f896792ce433c4d74f3980d601bc799806d1e4a278433b8f390c220a0486789169feb205c20d4f2f80de0d4c299904893c301bc03580691bea14cc72f43539e56037c06e8ff506a60e441c783d5284225c21a9cf2b1fea0d4c1c6890912e2096486789e086a701ac79580df01ba261c1a9838f07aa25c41df8f2e86a7261c7958ff5071e24244b8894904fa09e41aa8353249d3fd606f80dd00da0e441c7898707aa25c41df8ff49e5701a4a128e47284a01ac037806d204a3cac7f684710a66268486587210e46509e4f0897104b22422a12c0e101ba16c2a11c2672252055aa10c06b00d237d41aa8e52a83f0ecc2bd873ea83b0efc876941b87b6506640888c49eff0eec05882e893930eec4e44e1784fe385a7b6c06d00d23db47bf8e129edb01b40348f6d1c1209ec7034f6d85020a247b65417859a0cc2a0ac3b107e1504e7d182811c39504613e82791f61503e4b389af84b226baa06c2791cd1502e2e88644a813005ca03c02504955016338824aa7031cec9c051dd8eda208c23691dca547076c951540385de093a3a7c74f04c1500637986f704594ffe15893fd867a4fee1d983a8a7f30fdc2328448a7ef151454353f5842a4fce17e8260a45748ac41d48198996127420d8819105d4fc62738458a7df18bc9b24f7f9efe09f47ba53ed81aa034c362477ba20a09b23bcc49f0d6a21544194187856e) (ReplayFast.packedGroup 6 0xc400f814b1f1a324c5408c2f19162bf4102865b23170f848c58728aa4b29a46238c4115ce166409a82371ddd5466018801f0296100c24d94d72a32548e7c68bb2aa4312d4018801f0296104420787050df21c848fc86c9297719dca5d551f985e4d5c615550f80be0a8c1d9950f05d23cbca8ed5110969546e861884c9e0329a46238c2f1882308c09a8599082e3c02a8cd357179a545e2a28bb8aa2b2ed4a89c5451755544600f824aaa1f017c25a8031033e07ac0f980d107460e9400f814b2a060ecc25d950aaa1b299461595051879542e36686d10e7e47e438286e50f0a18a4a84c3892a0f0e4c0bb50d1a1a21ca2a82d2df10924b529ead4d727a94be62e592f9109d4f56a8294ad26ae2f045ca93d5148954165d98bc514922e649eac4f3040a16649ea550387660a7c1959501096a009c018801f2a065414174832b05463cbc12555058656540404a80a9097603a485183cf0dd64feaa81c3a3033e07ac1f8550189c61b3202fd07d00bd4996932817ea9ff4c6c346507d8b16066483e8572a9fb4d5c63c54fb888a185aa7cc6710c0553de2e686ab0d1d53d610e8606a9e719dc368405f80be53c62c585730dd24b62a77c05d098d53b62a4853d18c553ae21784c6a9d314f461c54e78a7a3282a72d4cf29c7324ca70c54518f9537e4609174a9bb10ec1218606a9b719cc2168494a9b31b7c1a554d78dfa1c045da54d58c961ca2a69c1eb01d15346440889b230945260319148a99f152ca66c53d194d250604d8940a99715242a58a76a99315242a58c74a98f1c3483654c59502322c57e8c93040a08dc32d8f6a933b026c4ce54c38e064d5aa60c205035d52fe53a8bed297b04d410283bf1db952ee04181789f3308147cc54b98a9214f45cf54b7861a1b2aa5ac259232952ce08e814aa96315242a5853d18c94ed61c9817a9e5f1b34368830d0cca1b1268ac1eb0421333e33691f885af0bec3cb405f85ae162c25384ab012a0acc1d9819d074a0e8c151873f00be271401a88d3898e017419682e880bf1b9400b806b00da052c1c4806f00da01ac034805f0e0a131ca1e84611e5e52c468a88d3026a459c4e948d380da01ac03488bb11a6333c6638355197d345668a8d131a1a341465e84cf01e607a417d93b4a96333bc65d8cdf19e633d467b8ce119d207a407c84d9022214e417d91449e5f1c14a54894485af162c25384ab097202bc05482d6938b0a7c0cd80e885af0b5c79789c4a95f16e42e18d4ca95b2ebc5d989cd8dfe4d5a4e2c293012a126c0ce82a3006a27344a2870326ae4e2c4e253578d424d5a797c2d705a2067479754a58dc20d2a797c14b1e5d4d5e2e592fa9e5f0254797531d8e0204d498e4f2f87461b44366830d0d8a19b4797819b04223e32797c3f103d63cbc0745043861a1b327c6cf8d0b72170c9ab85171dc93e36a5290430b763e32a55cbcd0d422f4aa54c54b0a7a2efaa53c5490a962ea2a52c5171e1216ec77153d58b024f523bcc4d70ef1061e17881868f9b07843e651dd81f2477240cc3f9103151de07f8320a6bb01949ae52a983ce4aa294bc4db252d0b7617d82dc8eb703e43ad50bf8dea42fa9adc10b28ed422e047908a8087010c9ad53eb83c64faa9e6c6a127994f0e2c593c2a6c3136c9b054a381e602729a9c30526a54cd608b9334a54b0104952530989f24c2296fc57d25bd4c061da9300a9430bdc14b514181f64502855c4d32155413e17c904e9cc3019c73048bb807222ea843c57d210d52562c69494a8cf1624a335479844a51e2a34c05d28d1517e265945ea93f07dca2d4f3383ee3cca6ffc0411bfd4c0e2c99302a6931a849a4549d877e43b290fc1fd243d22be08088ae9163018c458549b821222a244ac0ed11294f7602593dc8adb07dc2b652c7a936021c04589cf125e4b1c4e3549b925e08ec4e354998c2a1d3aa4bc6dd0ac152560cc8574a9270664a48c5730dee0eb2a47c4e9291b0c3407450c5a18a0d2aa45c23b05915226097834ea90f227439454678332519aa42c21b04d94b1e16487d7258d520e19e8380a903194411a86a512ed51fe1818272a8fb217c3e2547b805e006c1254821904200040069298a17f0ea41d783b3217d4746139831123a1070e08181c2a8f30d84138547787d60842a3ac21b04e1493e9278262a8e71bd4322547181ee1d3a932d2650301482e15a920a8e9f493c3a7523589d248d29f1c21927c551be02c814aa0971c942e8863e916b412c45a546d875a0b348584889a0962224734546b9746315409a8a70a09711c4825521b8072486a845c0690202422a894d12902a951a616685ff043a0922a33c5010ae5519607984d10f2d518e37c84070bba00d2a2fc3f9093951761ea83b1075948ee31393f0a177088c85d521b81da486a792cf2504fa48eaa2dc4e10ade16baa25c5df095a1a5aa22d4452896289411b8a30a89708cc11a8a44a88b283c50e823b142150de0fc83d4a8070a9c17053f3860609ba948c1170b3616649ef91afa35e063a92cc0570165459e2a585451375455e19a906e93c318549f9409b81362784238806b00d211a46f94fc58b26074a7d6c21528053d1e16783309e6715bc0cf4f3183b203ec8a24f2b848a181a760c58b033d36ce1f283d493c32784238809a93c3026c036806908d214cca258e290a9e51144f2838f0e56)))) (q (q (ReplayFast.packedGroup 6 0x529e27184b508064c0aa4bc209039d3bee77d94878b260eec9c5543981c212d277dc3bb0b260a4c24d94ad0e023bec9ab923d27b3152c5e64efb8776164c91e8efa8dab50e436986d50d1a4f642b0543991564bec86994968a1b143445f53ad885a4eb2a02c383268307cc091819ea5f31fb49cb52918a822ef28d0d00d196145f6a438878a1a34be476f50c59102223444d90c328721ca2838c6670ba23f22823c205036940368388ede9f974f6476f4fc98e4218fa77ec1351df93e16861834e9ec71fa41a44edda0163de42de900c993316642cd8c7685af017c149849b2a060b5c06a80e5094a138c45a8739096e1b343648211062a0b343258c991dba2c2c3398ed7a9623b5c772c5450a9e3142585c70316163b949ab8f63191a3e1453e4f638e064d5c7b18205151e3b1c54d4f639ec63e3e65684f307c24d049e04ee5a98630ac2a58c4896173b947c78b0a9f33191c44d4f8f9f1e13cc9e0884d10a62274408918507c208145504f8f952632c47c2c2051ec746848c24ee5989e30bc7638c409dbb192c76e8ee50ce63d86a538f01973a150c5d54ee5a9ae52b49ab8bc11d8e2f3276fc4f327813b765d98bc517a63b1e27993c10e1a434264cc64b059a039406a821109c60a8c8568293093619ac33b86710bc632643818ec71dba4d5c76f8c5514fa32046448f0129f93b7e149870326ae152462f8c6d14e2166c3558f989dbb1c0ca8f8edd1f1a0cf43918f050df13b1e76394ed16153b1e6178c4715ce3d8c6114c99a95a1c0476f8ec71dca32645e08a4517722f24780c599040a11147c94edf97262e645ca8b8d172e166420b86ab208d22d627184a501ca035407088b499331a842e594ff279922d636683b3247a540c149849b04223b7c7808c9927163d82444c8b511113d8638193571eb354bc29e854b1941326610882d1098e0ecc9c582cd076648f464c94cf298a30ba64cc34500360ecc91e864b252a32649fd94b3024605e2780c3b3247a0a4c9c5952a9df7152c5e94edf85a2131ca8182a3215a025401a819f0876016c2178051053e3b7a772d35717453b7e1d9923d0e7e1b2437586e50dce19e49fd864907aa0d941bb81769daf316c2a18c7e9d970d149fd94b30246542264cc3bd1932538a763cbc514922f2c5d38599040a105c7c74c99a99a22e42cc8c989957166445c4b0b990a2a046458afd040a166411b8f6885af017ca818293012a126c25a80270062007c20784110806052ca878f85062a0b4419682cd23c2181ca98873919563b7c38182d7077a0e7c1e993c70df21c2c585929126ae3e347724b0ba18a0f6c4058807113a41843a287470d521b24325872922f90b5e38181d5096a00c400f814b08060a8c14f90ad0526126c15993ff04da0e4c16b8b0b03da3bec9ab8ecb280a3232585c70325224d5c76b8ee485af0a8c14f93ff04da075425a8403215a0acc86282d703da3b1ca7142d79ec22c2c76b82d7046e2a4c2cc8fbe9dbf0a4c24d952a995712d42018411059a181c013809523c20cb418a8031003e052c207829f1eb254cc38184b50062007c0a5840305460a7c856829309364fec9ff83330de2432c6558edf26ae547c772cc811f922fd276fc7030526126c7c681ed1dba4d5c765cedf2a52080409a8ee517fa16647654ee5a72e27bc1f04edf980a32542cd941c9dbb1c0c9ab8a65187a2f7461a8135272e546c82b4ed785ae54a454742d7826a081476e8ed71dbe39c47728ee31dc23b6402480f3099e019c16b4cab9e0232ac5fc8fc9190932ae655820116160f8440590c306920d2c11b813515312c2e56b8fc9161532aea5f94bd1ec632ac6078fc98b3250727b1c417046e3f2c7b185bd1f9152f651094bd15ad3d6625a840f0822100c1668607065a00c400f814b004e0a8c14f90ad0526025424d94ad2a463d64a99c39f25061be439091f90d9219dc3958083278e05da7acc2a3053e0a4c9fd93ff06661bc41368f590d9219148fc4f598e02192c33593570e022b0c5e08bc9170a13cc2e687150d563d62a91c49b052652b425a8031003e052c2018027012a2f145cc952309e616649a993c127fe21445c488c3293954c625a840305a2131aa92d2832a0d3e1679782a300be12d400f824b1f0950162a294fc9f0b126c02f9503096a009c2018031003e052ca8783b3054650141748095053e02a47c280e8a5231c0c7c6951ea18b30bc2a58c4e9f0b07541d982e90152025c151829f05263e1410093c703da4fec9ff8333072654ac38190c52a62538a862cec70e064d5c86293f71535431609a90c503693bee381935718923b3e2a28c349d8f54947638135154215145454ec79dfa3b1c7678efb077e4a42a95d4a92959549e5e9854517793e16149952b03fe0ef41e983932a4e1c0c7c6951f1f0a324c6428c8b2a662bf2a9ac0ff21ed549e1499526aa67166432d88b8aa570a8c14f829303f24ffc1c995270e063e34a8f8f611f0b4d5c53e8c81040a16647c24f6197f22a046458afd077e081411b8f60aa4f3e34a565405a47a12ec17494050da1543e02f84b50062100c208840f2a060a4c24d83a5033e03440f981eb2a1e0b4416686072a425466a8c87030c0e0a4c26387390df2549ca959531a6ae54be646952d8a8a31e2a95c031003e052c7c655298b32507452a52018cb64802a93c70b062a) (q (ReplayFast.packedGroup 6 0xc54367554d8cda1b22aa5c10906612a76380888d10c217d42e490cf1539552611d953b866a0d22a49c58d076a524a9f2c40f27c9222e4458736aa7354145bb5537912621eca8255318ce21b22a90c66524f2190c367904b222154765a28b752a330ec491e550d84760d3a795c033003e3caaa85c0e720fb035483e55058b9a1aac34354f1876a06642b994cf8dd21cfa989d3130e6d53161d8833d07960ea283ec3312a013cae20884031e55234e469857b076648f483e94c50b0a29e653c8a82a98b160c4694a798a8a29e298ec335263952ee1029214a8b30efc90a54078d421cda9edc6ab172d4be61df92f8a7ab1ed440882050766429c1d38183077a4b041ef8097062a0b92995c6ab10f9178e20885e2a64f1fd41ac531d845e0d2293cc5d10cca180a937c509033a15ca901c23712ed3e1611b8f84a307529428c4fc98cd63f22851c33d26553a6e5e689cd17a534ce2488051092d234e1d9858b00be524c05e48cb89c61b1245aca65082e297205ec3b300be22d416f88cb1a6612ec25b82e505ce090c8c180bd01ca3a5474d81f9096a00c4208814b0c0219c433990a2817b017c1d988b505be232c69984b709760b94173824323060904192832d0e0e009c04a88d3017a084425286c9006a19cc2fd83452102429c82f94b302461be41ea836902ed460e1d383ab0dea0cf41a29539296618040cf86710ce607cc851c393210205da699cd33119502f604a84e3062602f277dd0fd24062312465c05f116a0b7c1d988cb09760b94173832528f63bec79780e503ea12d485995109e5f067c9374efb874e0eac1a1952b04953b2e1df8bf28abf060c2af4e9d975a2ebc5c78b7f176a2ecc2cc86a1077e459274dc1eb03de0eaa74ac33d07a60e9a465c8cb0766017c74a81f51d353a561d98e95074d232e1d9805f11963a6e1d68e958dd64b62465c3b3247a017c45a82df030654ac0cf8345074e0ef4465951529c61c0c74a8e9b0d4254b274dcc9922c93a566438c8d18fe166438b8e9a9197126c02f94a90e0200bca678e9d1d2a0c5412582e7012e232c83f83db0d422024547884b25753a76380824b05ce025ca8686a1115a4c7442892bb14c53a6e35087649197081496088cb07bd3a5e38b87649d2b51ec17042df87660cac17082e52a0212ec16f84b50dd600c48538d39874e07d40cf48b58b1622d4699c70725b1232e3d68808916b017c2c583b3292222d4465801729664214a2c48cb812a017c253858b076652440cd819d0956478446582e1043e234c1d34b0b8b961a844add0990be1234e8f091830179232e8f08035119302bc17248b58b16129c1d9809521460cac19486e90dd60b841728573074e02bc0cd83cd280e03a243ec5cb0d424f6a05ed1e1264e03a202fc0bd290e232405e805f0526126c77d88b524f221f42a594c5138d22d6a6689ce8183022404389f312b62394a8289ce817b02f446490ad00be030445a40bd919254ac46583a3017a540ca9c88b5096e234c07284e3033e1b3436482cd0cca19c4339860701064dbc3768eca91a722d425b88c9017a12d42088607059a3cba45ac0bd119222d425a8411080654ea05ec8d3119242b402f80bd018302d400680c10112021c25d84b71d2e3a6c74e8e9508c613b441d89c5a2b214b422440bd91a62324856805f016a003406080bd017e022445a9531096a100c26382d50d9a1b4496c91f90c5234dc69c8d3b1a5e34cc3058d3108c609dc95c844a91a7232446588c92a5652cc469953900be02240438293093627140188123096a138c36686c9062a0b3432594bb16164f524e2c9c50976234c46495392a560e9401382a3012a067c01a80e503e653c416695210822103c25b84bb0526126ca8c54f181ca0a8c1d9951d05d12716464952b2966234ca9c83a3074a009c1d9829f012a22d425a80e9080607cc26382d12a15234e464950291970344a9b48c98766162c9c594f1033a162c25384ab05460ecc02f8293012a126c4648035138a02bc46948c99192273446555478cbe194c5875545812a416c28f85210806050401a55438e2e168c3b2554181ca0f52a9fc6d90e8d54f62a18ca6aa77181c16a84c6aa7307ac1089537833e035401884b4aa67166c64a552b8036007ca94c19f01ca12d2a91c4030a3d547e1db923caa371bf437f8bccaa1f163c8805509813626d2a7fc439098d53f607384b4a9cf04bc1a55439866a0d324e5c0b10776164c4e481cf025e060c1a586e10ac1009e013943885af0c541f0405f80be0b5c77d82930936521c4e5927910fa152ca9694c58e060a4c9ab487d8776164c91e8703093621f49ab8c8c90fb126c43e94c5257b1a8495e54c58776164c91e94e6a4f3521c3818293093649e42a593571901529ea5392caa4f30eec2c9923d0e06126c9ab8cac9397017c16b94a70b260eec0589487247a3bec149849b298a533464992cb19161c0c2c9951f0e1a272c2cc94fd25be4f040c186e103a2073c097820106961fa43f887eb20c22164404908707c2153c07f9278a9fb213444e918529db196c57e54cd8a960eec2c9923d299949e63a3874305fe0f0c93c54c58b260eec91e8c850a9632c243ec4f301620eec2c9849b10f221f442088512576060c0e8812f0a32530e2099302a97f1c641df8744a97b1c4c39454ad840e03a2868d0d11799) (ReplayFast.packedGroup 6 0x1a8c3818af9047621f49a486a9082655a436749458936234c1ef858b0782129c04a894517662ebc5c794d727a61614374887d0ae61aa4ab243c1aa2a16141e049c3a7320d3a1e0d4e30e0653cc0d0858b0d464b1c44988630782323411d8b0b2692192c20984792526316a1e0cee50e061a8c446889d0e1a1ca4325889310f6541445590610e6e2044230820507ba0f848c983c107860c5418c86cf0d5221f4a1489c30cc2167c439915aa9e72d8ca74c54516b1468e16b86ce979f468c36843df87be129c5e794b18ce2433ca9891ada35a1b425e7c8d307be4f1c04a858b24de2a745e794caa78f0ed42c584a70332524c2b986f30dee42c41d48607061612e415881cf108200949e34a9d8b1610b43398a9d0c0218241da81990dea42c25e7c8d30b160f7c38393d3012a49bc0d08a9d0a9653cc5e794b12aee162c38393d3093604d42c394972af20cd4a7487010d461cdc44987f310f60d3429e9505045e49e461b55798a7a2f62abbc549184952c6469858b0e0e4f4c29e8b40979f53cc1ef813511a6162c04a926f03422a7424d820525f255dca5886710a921cb43788723179e2fb2abbc5490a7a2d3aab5c54916ad53ce469858b012a49bc1ef81a1153a52e2a4bc38f126d2a762168673098e18043af86f529b601bc54e5293898e1d7c24c4a9d8e0e10b433984c70c02182437986ed00aa4a4a519d5050d0e291c45ac6a92abd0f7e2a583df0b16234c5199497116a53c454e48b58b1653c42c594970d421c04253849b29e655ac11d95770e0a4f4c2c1887d11261aa443190e3116a4d22abbc701012a126c4738a6b27a6160c374887d161615cc35495718c96066c86086caaad728dca8c8a28a9e7292ca8c8a3aa92f53c45329519153528ce2a583df0e02162c4698a33292e2a741da8199247a15cc6538b790dee1c5c2cd86a50b0655aa54ec701149228d4550858304761a9454e87370826105c3ee8a7529e655a62638315012e0b2aa4bccb726222a62519c54b07be162c469849b2ad2525c519556da2ea2efa519c58b093655b451985832ae155d62e58701066a1c64a9d87ef0fd2218c3ae850f269155ce42e88752a0955c611d86a10e025472ab7c7232ab128ce35087010b0621f444986a90d56218c51993cd0cba283aab6c6a10e02292c2c1887d11261aa443190e3147a4f3432e8a10aad31c04ab483b5033248f42b98ca116ea1bdc38b859b0b061a8cab5c3a9077a1d92ab4c701148a2a6c4708a310b061a8c39b8893115620443f9876310f64184a828a970cd61c84398838f14aa0cd438c83bf277652fc1ad834b07b645d435786ad02223cc2ab0c23b0fad28ce515954d146554e685d955caa3b224c43187d6a92f524c149858313991f5e2e586a1269217c4209864b098e1b2436880970d520c5434387d705952106053949687bf234c1ef88410a9604d42c387010b1654e4ab0951d16f254645a45561996e54646235539826a161c38092c527b2547611d86a511154f6629e8b6aa58b2dcc1028b110466464c4f7834ea22b42eca41484191a60f7c09a85870e02126c2a58841222a1a8443e888d11261aa4861886110f65434948c135158e4e5c3509505219e2cda88ac841026a161c380858b09364454351888d1126430c43d913fa72e3044a8290cf1819445659a951d13ff081497c4841826a161c380849b13fe1a849ab887d111a0a4c35490c310c2278c420950d1696438c5538b3d0cba4f32420c7010b0e1a84449887b111a210443090c310fa1aa419e8135179e2b1c871834f069608dc3708aa9082e1462563c6a12a72553489f8b5693ff04d42c387010b16129c04a8ac72a3a1a8c446873721861ed488a83b1298a0f2c91e8183033627fc0d790c1258944565718233069d2b1e19e849b158e2f3e38085870d461cdc3da888d218604d41a7834b0dbe4bec14982b9056a4b5483f8183077a0eba563cb750e4615248658b5087bf161c380858b07be2ca45e586a5110222f45638b890a962f4c38293d3173252fc35490e3174e14fc5de4ac797961a942c38701111a21849488bd30e462b1ca40955b179d257610083e087bf126c9ec83df2ac21a842c387010b16129c04a849b0a964d5c43e888d05261aa443095692a9a55ac1d8923d292225745d4819b279a430488a556b971a14fc5c85569aac61c149e993daaacb066c86086ccaac3126c1ef85870e02162c5928b85172a1a8c38c83b127a648f43758bcd1102224c45e887b2a0a2f24ab086a90d164afc3a25561aa9a15345d143dfaac2161c380935710fa152c38085870d421cdc408888d10c21aa41ef954d2aca19ac36583152acf08141f055658e02161c350888d10c22ea489fd10727990f7e354913f040a558c87186ab170e2e941df841707be0ad49a455638d562f42ab0c5870e022c945c283bf0d46442c4408bc9117a52fc354954d174615345e6955f8cd61b22aaec38b29054f6624d93d90a961a842c3870110fa223435488612aba441caa6870116164f34aaf82351575557e59590e3163d557635486ab17a2438c5d293cd0cba2b129ecc5870e02126c59286a3112621eca828bc90e4a4f645e6955b8cd655661c78730a7b31c9c9ec53bf8d524efaaabc6a90d0d555620987031102226caa9918508f23162aa9c7031102226c8c2864b0921554635486ccaa9f))) (q (ReplayFast.packedGroup 6 0x2f2962ca3729be2a6a948ca2f29be2a3a8b9c861101540362e582370be1156e06083c10ab61c1c8068f2b096a138c9df93d30d92164c33994caa27f1a8c456500da01a156a868c6ab0e2a1d0a806c583158f521c05e455b81821c041e090ad0936156c89f8ac70a9643448b9857f201945ce3808b71152a08ec2c1887d16161aa4355864b20ea164c65793d30dca18fa868ccad0afe555a563c3b10e02126c1ef854b179a2f1c86885cb09e63b7c2cc8293109a21444f188c3171643b438c83bd158e221a89fc55b01820f0424d9173227e15fc380854b2aae4036350900ca3434f14837513f8936160c380854b16e2555c54a823b076a44fa8b9c58322e60f7c380900ca2e7152c5e34f8f8db60d222adc55b0656160c02fc0bd00be10d22adc55b0a960ecc38083c10936160c05e805f016210d41738315045e3e3c350900d227f1a846218b0b1156192c43a95609f1f31246568f8f1dbe080442689c921865222563c333074d156e1d983c10936160c05e805f0a9602c45e68bc705ce3b7c117884d10c2530c9a440c187822b1c89f80c11e5612d427195310d9219cca6440c1a27e2b1c1e080c10b0e1c0424d855b026a45cc1c691a127b21a9411d888d1156430c869834d066a3b7c60451a18a7a327a777c6a520193ba68698ede81830684563858709360f04060913f0ab6542c25a80330062007c126814b2a1612d420183f5026a161c856917f27b21c04352823b111a3bb47758ee91dde430c267806708320d3419c83370ea214b440f93f8a2ff4b1462351738b0e2f16380849b0a962de465b86a52341156e2c3870109362f145e58b2909e61a9445590d322fe156a89fc587034202f2563d1730b0e068438083c1215a126c05e8ac70a9644fc79584b509c6548436495310ce655ac35188ab10ea5414639c54918e544fe2c3870109364a4489f887d04761aa48838b0aa27f126c94886a30b0e1c044558875111a430c09a9557071a44faa6cc18307554a462c387010936557c43e86a90936161c38093570526278c35088ab10ea223443090c325212b1e2c381a1017a0f049df854b0b0e068405e9173078204d42c3870109365364350887d111a22ac35486ab2186218443a950d215a126c563950b21c612d42088fc90a922d4aa6cc701215a126caab950b096a1044aaf86a3111a22ac86188752a0a559435494d90d0d55968718fc90a9231b2aafc53d16cd555e3808b75195a53c6351900ca9bf08ec58553cd820602ca9e3c6a3168945ce2c381a10782152c05e94df22e61c0424d888d10fa218435486c90d521aac9e648cb979e232a8b9c3c10a96161c0d080bd29be1c04856849b1156434c43a91731e5612d42719531278d537e35183df165652c67958671096a524e27186c8a79b192c9e694930cd655345d4549397a2438c5d253c7aa4254145e84f2f833e3cba8b9c587178213cc8b9855aa77f3caca8584b4a2e7168c5dc4f2f9e5e0eaa772c5391d0d2a7638193b2933b19dc399438d867a278c1e58723071a42ec1c049818b361d0a496c8671131234e2e4870f22e51f5e19a871d0eb90f7e35086a316490f062c5926f11a602541ef83c10fae2a749e38a6d125a153c541492d894e52c23ebc3c107be162c469849b125a2604a788a2d150229f4351823b0fae172c325866b0be255cc53f498187be0f042c594f114f124b65d98a3f175e0ed40cc94930ae62eac14986f7257a0ea443d83bd29bd1b4e2e686ab29f50f061ef858b07821c1c9e9809511a649bc54e84ab09364efc33886d3171e30bc59f89810b0a1c0c35192e50e6e224c11787f310f654c435483490dbe1a1a369c6d30956025449682050ce22674972822f0da20c541f088090fd654eca4b8bf8925b126c369892d012a12ac338899d25ca08bc2c286a30e061cdc44987f31dca21ec1a483150dbe555c365492d812a12ac1028671125a4b9411786d1062a0f8440487eb2a76525c59746d389362c845d986a30b0a081433895310da21aa418a83e1101221dc44086d30d0d4efe2c583c10e0e4f4c1ef809511a649bc54e93bf1862538e2a78c18a77f162c1e083df012a234c9378a9d277e1c0ca71955f19261a8c2c282050e6e20448c98afeaabf234c2c5809524de2a74a71955f0a9e3162aafc09511a6162c9378a9d0e0612ac351955f133a4b9411787030da20c5477285850e6d3b9640887dd0fe60f8477282caa5cb1824301843b25c95586381873710221fcc1a486df06664bec34382930d520e9c36790f9877a43e2aafc70d0c961ca444d951d8b0a2202a71cb632923153c5a653bf8b160f041ef809511a649bc54e8bb52657153c5ce52c78c961b424a2c23715550f061ef858b11a6126c1e0870527a625145c78c2f18562cfc38186a504761614a8e4ee583520d3a4a2c9450b0a3b92949cb5d26562d7a3ebc5cb0fae4efc3644ee58e063b945b08c8b0d4a081439b881123262bf2772c7031dca1a8c449886310f65414ab0873710223224335820522e20f82772cb5d10fa1aa4355955f16bd25165d98baf0dfe161443e86a90d56557c5d843c18936234c1ef83c1128a1614381858b094e025424d94f31dca4a4c6494ee58b16126ca7087030d461cdc44987dd10c654b411d8b0b0c96196c7725293991a274c618823b26ae21f41d88b0b05261aa4ab894909dcb) (q (ReplayFast.packedGroup 6 0x17ca338a310a0216243fe86fd111a2184948851f082651149a452918a9e29c2518c6a10d4628c2806c5010ffa403494892af0dfa1624280888d10c2147c20993cb2692196411d8b3ca55f153c60f52918d424f1a806d29120194a4e1e088ad0f665302948c6a10d46153c5a84a458dfa28d402f85010b12519c1ef9291148a172c44688610ffa28f432c92e90bdd4a4651a83df00be140480687fd0a9e2e32806c6fd1dd322b43d985010b1215cc0c183c129813216209812f0a49320e9cd834e96bb16145254ac7867a0f441d34a35aa1e017a36ac0fb1f59157e1df85c10b6a0f74a0c90ec878304bc29040c1840a4eea05ec05d00b2149202fc3c10182157c02f80bd0daa52c464946d58782017c05e8f2b096a138c073855f01822d849ec8c8f0e0e2ecc36a93d32a021b2425b83150c963f2c57e89e30466465412c8bf88dab0f0402f80bd277d10462cc884d117e4b7c1c6d0fd05bf060c97740bd80be0f04060855f190a15f4563405f8182157c5d9870307823214645805f0e0a41cc5408581017a2d8411d86a505be0e3451a42df8e06542c25a840f08221b5451a405f8182157c645805f1766324c1e08b610d4a08ec64290ad0afa1c0c44690c310c20d2436f95550be9017e060855f19260f04642857d0182157c386805f29da1ca202fc8a51022226c42587eb0182157c5d983c105be30bc642849b00bd2d363819312946b4c4c5fc48b5877e41fa2afc3c10abe3ba4a588ee90abe03041e08027215a025445a8b4d146a19ac3648bcf09c612d40198411201928d61d8923d0af6126c51a84e30d8a12d40188c82946b1b243258703146a1a8c9494b4d916a3ba42af80c1078242b4a8584b50066103c20886d5169a19ac3908fc90c8a1afc1364b4d8e0a41cc74e950b096a103c20886d50e06126c5a686a916b9442e35190ff862e41fa5aec87d185632245fa8b5d077e442a5a6c70520e6438c381849b1d3a4a4c3518b4c9dd34f142af48b58abe1c1483980c10782126c5d68baf147e1bfc2c080bd1dd222d443e4b4d946a2d346448afb0cba315a5a6c7032a6d28d638195370e063224a6f8b5e8dab1c1419e87230df1157e06083c10936157c1d886d50e0e4f4c2bd82df096e4f6479584b501ce138ca8086c9062a192c3398ee91f96278c5a690ff190e2d8c51a8c90969b1c0c11786070dea0e9c1de8b4d0466442c57d4b4d969a150c5ac50ff8e0643fc351888d2986430ca9d50ff95562cbca5a8b5e9f973f2c1584ee9975a2c845d88a358d46522236ac55f01820f0424d92910e061b546438c8d0d4243fa36ac3c105be030401390ad012a1b5427184b5006600c42088403146a320e1d880e3079a0c341d383ab0dd64aba51ac6c50562278c8068ee90af63a749e98a350dd6320a806c2b113c61b44197918919061bc43224ee98e06192c7744c83876203a415883cf074d1b561e082df07620304856849b0d9a1b2418a83270c961b5439a857b1d3a4f4c83a86eb0dca403464183a707d20f946a185b71b414af62be8bf299070a4c85d8c830c92226ca5e94c2a01b278c1e5953896b715f45ad46d58e061b54774d4c90e261ca444d885f1dd21a8c4404ee996ba2aac350900c990721dc3ec92bd16ba2be4351823305891b56856849b13c6531414982b12176060c0178033045612d4072819f20e61b943248c831dd21a8c36a42dfa94e540c16f529181820f0424d8bad176a2ebc35085cb0b323b1c9488bb10d52553499554c98e062fd4a6f8b2e9dd32d747748b5e990732047748c82a9872fdc5f994898b323b1a74ec57d0b0a29ea4e5d07f11020c5444d94d50d9d1d863b087288abf0f04060855f1396126c9ec8e9d190e32442be8599158e3b1c3518b62a7b342b42e886652a421804271842709693a7606083c109363a742be8735190616d47634e9d8e0603041e0849b158e4f6435188ab10ea541474e53d996be2d6c2cc90d1117a212c82b8b58a2fb1aa48964ee98e1a1a84326917d2a09272e060855f07823ba44e552918d0e4474a144ee98d421c0c24d8ee9190e43fe2be88ad10a2415c63f50a3867a0eba774cee9093615f48514967877e259a851c6a10e0621f4381888d113a1aa4777d10723093ba63508eef0b0a29ec38685cb0d42428c2098ee920d71a8483593caa1474c0c5ad823b1dd241b2777c70d0e06223444e87291dd3196c57b4e9d8a8a31ea4e5c0c12a5d017e05e805f1396257618a895c8abf0f040608bad0afa42b424d85990abe2b1c7958b21096a1a8c27195211d8e2ec22afc0c107822eb42cc8bb50e1a15f4a6b849b175e1a843b293571d3a22b41de8293067a21442af83ae9d8f541488e90d0978b1a944404a93847608dc5534a358b2643fa2add099279503065e283c10b06030456394b081830f042ad8bc50e0a030424d8ec720e6160c3808a93146a3bbc54c4ec7a78a2f162ad80c10782126c7748bc50e0e3cac25a84e320e61b245498aa10c963b1a7e5c5d729e92f162c18bc49f1f1fcc7c74ee98ab60304a66854b1541156e2ad80c107824f64a58870520e6126ca4485cb0d421c148568fcb1dd21b245e784e30d8a12d43908033081e1044851826d0c893ba62e586a10e02192ca2285f10b06217477492909f97290c7e58a32a9131c045478a310b0653c29ecc55b278b1c1496c857b0b26) (ReplayFast.packedGroup 6 0x223444990c30fb60d34164809727254ba6119953aa5af2204937c80907c144564f183cb222945fe15d834ea0db4614836889b0dbe4aaa7c2c6db135d2f2e33b8490946316643b245ef80be28c42f74b298b1e4b5a545c1450a4d28c602f85890a0215cc0c19467004e1c246548a3125b22a2c5cc8a4916522f2c2c286a50dfe4c3a545c05f0a02519c0138a311f0a1ff453a854315153e1665485890a0215cc38492d903064ba48bf86a524de2d245b387af1f0a2aca8bfd26f22fd4ba62c28703111a430c43093130b121404623926f169208ec1a686df25d217d2989c5850e064c3e45687b316ce49be097930e9d8f1c0c9754b678b0a5302519c9dd2a7a31d24eec5450a9e318a4e1c6a52625009e02f80270bdd25062cc95328bdf1c242c785ef096a103ca9145efa7a64b64a85402780be162428087090ffa4b6451880270d421a8c5a885e38a862d9a013c05f0a0216242b98709004e1cfc1cd87fd24de02542f185ef0e42147c21c894128c517be02f85e3004e519c51884a7093617bc20990570c96270c37f85cb2796217443188751126161451949c397923b1c5dc45ef91ce017a2f1c70300be14042c485730e12009c39f839b0936270c449887b0bc619ac39086f90b8e4b8434345e380be009c2c487031386224c43d888d10c2220445e85010ae628c4253926f0bc61bb439189dd0b96239c20985ef277f192c82b49dd8e121cfc1ce839b25b2548c04a89dd0a3e10e401a824723a208b22f1c7090e7e0e6c1cb8ca909361be42f182270a3e104c82b864b27964efc9e3c38f29054efea828c45193a30348d6c3bf22e9415e8d686c89387017c013850128ce162493785730e121cfc1cd8a3111ce10e482b841325b216144e1930ea0af1404384809513ba415c3909462a0af126c82b49dd86a6166c4ee50578b0a2a5c5438ec78b363b1a43ecb712a92302a15cd0c3279d009e02f858f0e124b64013887d05722cac351805f19522f1c2be849b277e546c45590d320ae2efa43ec05f0e1241cc43e53c58b325272989c23b16992f062be8cac90fb017c01382b91782543c9488ca90e06126c43e86a92626140c25a80e701aa0cc4366531389364a44381887d0d521a8444688612626104c9a4932b847608dc55a53138b1e149426386cd25df014c08280b29783017ca878bc0a52315f42c28a949783017c6548703004e0ae424d93bf195a2dd42be86a31156434c82b8ca0804f017c2c7870925b2017c2088026939742ec1d344118e1241ca1efc6f30dde4bba013c2b9004e00cc25a84e301aa007402f8ca90822163c37e849b277e480405983df111a131c5e088610826172c948402780be543c02f82b90b1e009c4e595452527163c05694fea0fb0eb41d4830b0561272e02f8ca908220ae437e8027012a126c9df83df24022f0443e89cd0d520a4c83e89cb0dee140c949905b096a54ac07380e528b9272e02f8ca90dfa48043fe88b320a21c341df89caa0fb126c02f8ca908220ae490093bf07be2f044e682930dfa21f42e593130a064a4c25a83d120f94c4e35486fd24022234430858f0a3e104c948d1070bdd2f0637e92011156434c5e09057177148062be85851485104602f841119531c242c793d296971b849e044118822017c15c8b4b0e1241cc6544eef8cb22b6a654ceef0b961a8438692010afa286a208c05f2a1e0ae45a5932b1952017c9e2841108562dbe2a2854f18bd10461da858f0dfa42b424d93130dee4a4444d889d110210443518b6ea78b0ed42c78437098e147c37986f725ee4f14858532b80be163c38492d9277e4fda957c57d14c532a602f950f255e15f465484370856153c6334ca98afa1cd42c790ad09364cac85d93c70a3e1bbc3798503096a3254271859b0c923b1c65453c79e5653f47e5532b876a163c99586f7075a131c9e2c1bd0a4d4cae2c79313828a1492977c26b0c914abe9df857d151d2d2e9578b4aa58b0ef41d552af8b0a3bbe24d86fd10fa1aa4350888d113a3bba949c6f70a061414a9483ae96970ae45a5518b840a462a5a5c05f0e12163c96c8b4aa523461432585450a9e124462f4ee9a8f63cba642c6f5074d2d2e02f8585215a126c9df8b4b16bb1a8c2a28b6696972d2c215955296971bf445688510a9e319c82b8c5e8573017c384858927a60ae2522c12f272d28d621b851e85730ae402f8a31886e239e28085890a3d21e62e886650c010ae602f85010b1215cca338a3514620ae45a5873516ba3ba4a33849b0b12140451b823b0b96239c3438a4510f1239e255809528ce1aac54f8a37047629ac2c4926f0a02321445e88e70e122a342cd949d14b60cf439286f90bba00d4806c439028e1492774c58516953a6e849864296bb519c2c28a9a9697017ca338a350a0216242b98a3105721c0c5ae87fd169629dc962865d14452d2e35087031d362d2c612823b111a537c430847926913a6e2c485010ae6060c74d4a45a18621845224e9b8d421c0c9494b5d80be519c51a85010b1215cc51882b916ea1a8c624946715361c0c77442b98306126c5958b5d14962f345cd94ab2a3622344568e9b040a21843d981af036204bc15c852508264d22518ca3100be16fc2e085b5261e3e540b8902a990b16242808c84938704bca2289c32691321642f87eb148b4d24642834e946328d402f8a45201a))))) (q (q (q (ReplayFast.packedGroup 6 0x32343808cb716ea1a8c2c183b5110222f43448cad258a281c340855519411a261da819907520ef48ba8ca087bf55d45a642a9a1ce564c9d986ff07be0aa45958b790b96567c8738b790b060ed43448b7109e61664420818326f22134427885110f6230c96e8b7710e22cec1e5838b0e4a272a438c3350e32221a420d4c507522cec1de83350e324dcc8764689a1ce160c1da8199298a2ceca818b6d09de166cac342a9ab3e0f7c9d9858321ce564c37f83b505521a246588599110222ac45e90d326f2060ca6283a9182e0ef48764689a1ce564c0d085cb1082278c14990bb10e253140c189e30526160c5e39379109e21ec34495630e4a529a420c5cb21ce564c2c186ff076a0684420823b0e6e22ac44987f321a6218c43882932962302c19a871923420d32438c23b0dfe160c44988632692106420a8417115621d486987370fe61f742e593570d12522c16286ad01e202743b9877d0f3e204c41e849d09da16649bc90df24220d3a420d0e729510aa61da8199075a42ec83e90b129e206641da83ad04560ea41e7858d217a0aa425385770cc71ba483943dfa1ce564c37f83b507be198c5bc8b710b964b142aa8b6c8cc70f7c87393b30b06564c37f87370fe6198c199833d2b32160c43e86ff1156434c9bc818309e60ed42e5906f0b264b1450387190d064c3c5c54663a1ce564c37f93b30b0622ac86987370fe6220445e83df076a198c5e98cb12a9216649bc8c17030654a2331c3b521ce4eccac983df0dfe160c4558875110222f496e889310c6434c39b87dd034221040c19379178e310c11d94df2692105c20c866305260e9c1de91751935198e11d958929160b1433180f1013a1dd44384841a1ce4ecc1ef95930dfe160c1da83ad0526220445e83a9077a45d42c98c9b0b321d9436d930f2ad90f7e87393b30b06564c37f83b503321d241d483df077a220445e917516d91d2637b950287bf439c37f95932766160c39b87dd03320ed41d6829307be2f4c627958916310f7e9d9858321ce564c1da94f103320ea41d6829320fa009411590bb077a42c42c686ff1082431c1e982a9094e4ac4a4a859524d213943a483df0d563a5c65250c7876a53c42c681992642431c0138574ab3b1f6440455938d4a1a845bc558d8b0616649bc918121d94ece37f90e727b2564c5b18c932b3a2ed411d93b317f6278ca62829321760664643857d29be1cdc1238aff0fba41cc162827f1aa14ece11d8c930dfe0cd4ac693b3190d56362e586ff076a0664ac683a92b3f1bac839558d8332274c4eb83bd079e0f3485e80e9094e4ac463f84ef2b1a22fc8ba559da1ce324c2e595930dfe0ed4ace8c87258a155463f559da1ce2ed46188c930b96274c5b189d72b260ed40cc858d2b3a2fec19e83a9075a41f41de83d3052642ec1158841267a129c95894950dde165493484e50e9219243558c90ab3b08ec37f9549066a1c64ac287e90eba165427792e6ab3703fc276559997a6552460b487d8d4a1bfc5e3909710f9565e07f82f30fbd4ece2be93b2ab2b4d2428b834eab271a943508b60a9071c843358730908b211428c5229a4520d324e5c33d1396520aac8c71709f2168c9a18746ab1f02b47e251c9812a4722ac3c881117a1c64876906f077a561aac6c3350e3e221aac5c677297944761c893768e93560c88e8748ab1308ec18b82c48aab15f445590d3110222f438b91750b2e56242aa555b8e42556aac4c3bd0306561e19983a8a96316642be83a7075a0ef40c187650db31b648324a078b321c0444094b1117a281aa58c5990afa220445588bd21a621d43a493790d120ef4a5845f5882617d2987c23b261d4af62c192bc96b7160c5ad52058b324812ac2d49d21b7436ca9d55838b961a22ac0c237270d017e02f8574aaff1f74432550383320ed495892e7094e540c2d8557d8b0615f4640557b8b0615f45d65387aa764e649c35579935e4e1aa3ed47d05214dfe44985cb26fd55de12c8618aae710ac54553e589c64f9425a522580de4892ab8c40d08bd55ae37f8b0aaad30c443bd55658c02017412255619012464aaaec88125c722f49715557a1a61572971c7170b364b8aaaac05703a1108e2118600aaa753642bb5321875a4c841d455458e2a3182a9ec317283954e610d8644aa6f03542d85533910254be45e8742aa570cd486c552996f20cf41d483bd0e8e1b6c1a4823316314ca638385d126514de62799378aa435484329865515d54f269e48348aa47109c303552198ae197c57d550d84664ecaa85c54917dd541618b83daaa07035c86354ff81220084a6454fda9860e9a154c025045a0aa407454f58afa321aa78c091005641f2a76d4ed0a9e150c5df54ed9752539e2a28b9ea9b313842d854d58b3616645db54cd83de0732a64c3a90756024ca61503b8122024c1d54f89a99240ec2e18f88a99316ec2dc8f86a9870d0c1a28034a67f023499f50d98e064362a60c301056152f61c88732a2a3018c8a854b5a94a157296ec5cd0d564b749aa54b185265362545c59115154f3e27786e1279d52ae0c183a8a837506c3a254a787965572a44c2330691519e322864127ef139c22b50c781c607f486353d98e0e41ca962c57d1156434c449887b0b324b7c9e081830dba1b64346876505264b129e7d4e70a494e4e84a8244a62704d45b3530f8e06) (q (ReplayFast.packedGroup 6 0x25c44ec85bb0e4e261c37280df019e01ac0348023002e0094097814b02fe239c2c4872b0136580c218824b25b20cc47b692f911e10386b0380e0932f2ca48b340e1936a1bbc0708997285903864da95e7210a279407080dd00de01acaff85b11e3614cc7c955e78dde265e4f28b292bcd261e4cb83530b36261ab08c1992c1f0ed41d4514f89b608548a7560d89361a5a4dad6071369582e2c58572ac0f1514b035609826a4e5ab03c09b13421bbc3fe9166936b26d4b0395e713c9581e1a989d90dca162c9e949d98b3616644ec56058136580a4dac9b506a6166c372859913b216249e956038b3626824dac09b136a1bbc3fe560188624c12affc59b13c925c62cd8970abfb52fc96290b4abf7388c30a8e40abf3255c30d55f78d42217c43b89772beb560c117829305c157ce19586d0abe30cac36555ef8e4a55b437a8388abdb0ecc9665451a8a2181aaf5d2d1054e3212af4d16d00ed579e8b3853d13a557969e9921ea7ff0c349b493feabc718eca5551dd899a4772a3bc2f328ed468605891a08d0f1a8434355838d42560a331c58f0cc53a762c18e9ca7971a849e5508b83fa422aa01c3b32805010e0788042a54b03bc95241978b1a065aa8dc7032a35455e381915684ab018c12a475980c61d62a19c0632865453e30a914f13c14d7e0ec95aea53311dc01f8076914f4774236909f114e00440019298a2ff02249af42c1809e43c215fd17f057e0b04937517f9102223440490c322fe0f825e2c6ff178957861839350abbf166487655dd811e025426255db812202542bb55d986d21be2aebc15b0709575637786f1025953fe1da80910126035c06c926d29fd10a62ea84290c01061e0788186984730843558c22aba71e843b455d18e1a2de2ae7c6390df155b63928644a68755b49a155cd8bae0904301412182420742ae5c61115e1572601a81952991571e35d95b70d99571621485030a49570e21b8878ab4b1adc34c50218526569280fc09101260eb280bd017203e1d0481055c1a7da1b3aad8c0952b6156fe2d7949f2b7b07f41d455bb8bfe131a74bc0cd01b20cc20cbc1971d2d56e62d88574ab67039cad955b786020c1c34c54e38ba6180ca7195b580ba1802a90c54b2a4144ae071912aab67035419854a3808a528aab2c6f5043e559295ac02f256956c62018034ab5f04440a855ad86560ba2ad5c5990b36326aad4d12d07b555b62a7956cab4f0c5c58647ed8fda0d22ad2c6a90d31535e38194d696f31c5c5bc55a3861e09baad0c3130d89567e2728458a5fb1c6497e55998a724d7aacac10529e1562642787db0585561e25584beaaff54ec8df92fcaaeb18547d0556d97c6152c5f7556395e6152457f55578e4a52b437c4e37807601da70cce371c3250447ce5543846654a618b82c2aa1708cc1465503a95a0e02a78d3ed0d99538e2e9869d234a180aa56c33f2959537e5ab94b98a922d8aa58c1fb02fd52561c9815b02f138dea4a8e36a95b0d0401a54ab862209baa1fc065287d529e2d481930b614f6e9ed8b98a92b0a0c13b8e228327064c10381cc9c933924a48d00f04fa3fba780d4b91e0150262c8905b006a050429053b38b2a14329abc0b1274d4d0ea858bfaa61f152ca714b018b3616645804e379fba504471b482180ce2082962c7f9117d49ae08f81210df1082610494ac993f327c7ee82811c6d46862c984c4a1b70e3c1c050c7a1b652fa85ec25921691f3610c87cc9f0b11148124efb814a073a74bc5090ae5327e13f82891c45320e5c883bf17011436286942898ef0f349354c4f8476320a624c4e5092d3046a48854d0a822d3a5e0c23b20d91a36149868c96f31c54652468d89361a325b5c0d301a20f52343c5cb0d0d2d7670c8f1d1f3a3ec47dc94091ebd28c618283d4940f0efc1ed494584762512371c8bf297d154e11d86ff0e322d34aa49585066a1fcc2a986e29397555c4554749aafe0b2a340c66f0e590aa638b85a309f24d0c3a1405f80be439c9ec82a9196e151464f42a98552017c9ec8b5d0e921a042c882a90dfa017c9ec83b50a8a3254962849b0a9e198c62f47498552017c9ec855d8a9654b2154c2a91952017c87393d916ea2f3438186a31892157419e8c110e320efc3a48cad178228c22aec05f21ce4f645ba8bcd0e061a8c15483b50d0232b45e085990aba32824d7d0c107e521f626882f90195017eacf805e8d133e142f84663885612fa2aec4f9115a550c42883bd295615722e0c6a10dfe08ec44690c310c256522dac4250a49017e1da868900be15f42e085450b6a16645b5870d0dfe1a9443e45b58d12170402f857d076a16644d7854f0a8a198c2da49af8e1a1a8437f887d84761d9444688ad077a430c42883a90692060c370855c8cc755cc5a745f58d4a17d21c6c89b1132212c830838d0ab9170687385c12ae653b22e0c68921ce21f202fc05f19521a2433185c09187160c57b46638cc6540a43ec545109b52a45d5405f80be1a0434485450a9e55cc62e405f8d12017c2e0c5450a9631da02fc689076a06641d483bd00be16d62a2854b16b1017e02f85830a8a17042da8efb184d017e352858d03321c3437f87650b2a017a420c9af269117d637f823b111a2184861834f069204bc36f85f50a491a2620882a88d031404a81455587aa0c4c18786428553567c15490e727b2) (ReplayFast.packedGroup 6 0x68400a816b02d2333401d878d00ee00447fa8768a997323411b8afea6e31c4c9b8953aa59b05f46cc848f1b45005696680150e0a52a2928c05d24a210f2966c015259a152c6e352cd825e005438387050a962c2465082371392532a6a7c6df06910056097801502f206040c987091a9e59945f887070dd61cec382870906ce31fc63c89b90d122f043508b59259a31f2b32c7091755353e3848bab0e0a1c246a78c7ea997091c922cd610b8634f26a7c1930e261ca444d87eb137254ea00ac193002a145c6a792450326005428b8d4f2996123c2e18db6a99704bc39c873b27ba074c38287091ec204d4a654d4f8e0a1c246a78d47091e3b5a00ac01513731c1c3848af518f208dc5d54015832600544dc85c31ac126e60c989b9248b170c6e649b9a01e1c1c027824b043a084c12396631371403e383804f04960874123873b27ba420417249b9891e26e40b689bd8b86367a4dcc709137226f42e18db71b7a349c02383f70222491480740158e0e1c143848d431a9e34f40b68247009e34646a5824b00c60444109821d1a82022cb318d491dae123c6a38047210a0fdc00a56638e761234a4d93dd05c947ae8f589d8acc30a9c4f154a780ba36fa9fcc47b090236da789c2ef04c137fe3ba8dfe9b5302a41744cd5a95e352c2dd85c31b952a6e38387051b522a6a0e8c1a119763c4c0e88cd49e2703cc78989d883a31cec39c949f03a14f9e0f295aea67f368c2448d98a3db03e494c4dc78e0a371a6e4c7050e12316c5d4813514ed156e350855a9b8f2efc382870918fe04d45464dc380a248626dfc7070e1248626ddc0e5211936ae0a6817c9b531c1c384854b14f9364eaf086c883271c146c981930a962c220c9c64b025e1ce4383873b0e0a152c5df89e91942279409a8651151a32946d48bcf0d921b4435e94a71b5652bc0c995ab1b95364e38287091b2631fa6dacabb026a28526d5c7390e7647b26d4cbcf0d921af41044d938e0e1c2463c865b15e920860be8cd907ce4d6c6d78d9303ca03dc41049bb83e243a40f882111b861c243828ed708c2237408880e9099213a42708dbb0b5215444dd81e502a21e7484f882727f211344ec8db51b8a37248ee860d19aa123c6e349bb9b560ff4a0789d8930f011c4c3494991ba36fc6a481f11b862524ad781e51b5226ec10892691b7526ee0f8953692931c243828ed708c2451c84f876d129203ac0838e3719a525260f88dc311ba25244dd82109b871ce437480db2bb616aa4ddc1f101d2132427484e11b7a26ec6d48dbb87d21b324ddcdbb011a370c38487051dae044403187390dd2079417f915b267e16a407980ff19a615dc6798d8d00fe0cac9f3494983e243a246ec7091376237409a8948acbf1c246138b91026a2982b2ec5330a5e36fab2dc725071159662c7923caaef1c74abb5657a0da51fc365565590ce1fa2b29c58721b1594611a942eac9f0c3c3bd564d881e15ac25a564ba4d600d2b24c2a3214d0dc61b8826cac8f0c3c1b2877aac8b08dc3444a358b1e28d2af0c4e92bc156f627484e125393f5e0fb95bc9fa33f5c7e884d11f993f5e26684db1fad590e019802b004a00741da94fcac835894141831a97831c343528bc0ac771c242c4873ea8531664a1455a58e7a0b9279fc5d92b493a4eb1d8f3f1d2542a615d80f1215158fe3f1831cac7b1adc94e563b83523a4ab1cc2fb04c958de3089616a933136ca4c500f8a664d7a7e0d6351f82403c13b8feeac6b58d4142827b1fb958d67d8827f1f391b662cc906121a61b643a156338b1e149aa0cd41927753b86380858711013b467688e809d9b3b3473a4ed9803e020a768cee1034a3b42766cecd034a3b62749cea103463a4a79fc1a71e7d58c65898ac904762ad25e6c233046a2f32b17d62f170a08cc59a562f846e08d458d5393809e4e4a9d4d3a901d1589601e9624ac5b0a2403e562b807a01da788c11702a11b0e84a8f1085571b0c1558698ac530ee40e751b38aa2067a18dd1b30635589e31186f8ac4b0a0c03a562387fa134c2255621807201da748c08b01123a423bec81b0ef9587e027860104955876111830904d9586e644854b1969586626f840908bd585e95c844b2c2b0034009824eac27018c032835c89f7451c3a984fb2b5d581e25792b0a0db0c441394689a0da1b5c3445603899613b28dfd1bf2a7557fe1358244a6e74dcc3a355f58b1e131a43fc87f0c2d579ea8086b90d2d574e43688c0ab63172c431887b2bea17c28dac3b7236955fe02e95b0a6ff1bfc9bf549180e2327ca48550980d653240918034a8f31c64abf50278c2a183c813547185de51c2864c719219243b2a16c2ad053e017a3bcc3fd0c1a1de200ac8270029471e03091c6a84b441413852f98c5e4a1a0c4c03b0226068c07a81892ba601da91cd47908be55c4019836d04e1459e0f3852f2b5d4216266853327f13e4e20490ad26763db62ec845e93b3134c1fe844893a7048c799478d80761e324dac1df02a10f8e1f1873e9343079c91c498787ee119428b841a92e3174c34c48f181ee01e204dc5d925a1005e00b809b00de01a42a2916711e2268200bc0170b3614f41a989d32a1201bc03488f18856124a00bc09b002e268486589e481c3066437b83a8802f03841a989d90dde509497389b500d601a48428179136a4214070872306a6))) (q (ReplayFast.packedGroup 6 0x35c049809103160dc4378872528b90dc624e818b1bb6036406b80930122192c1b886f528ba556429989e886e3062c06c802b0c9619141b8864b0c8a062c71787311062398c4fb85991c8d20c60c580950122192c9c292cd0af21bbc37986f70c8a38bc39889e90a7a275a24ec0db01ae16c40c5809501260244325849d1bf238c46f48e330aae20ca24ec8310316035c014849d02c202541b38e429067035c0148161012a0244392836706ee55b437985790e6227da24ecddb0c1612740c5860b1bb6035c014809113b6209488f883302c1276e1fe84d30c16035c014844f02c20d9c2cd8e4690670d441bb93e31bee155c715449d87fa134c24e882f22b211bc22548318c16376c04a80911bce37d46f8855709b20ff424e882f22b214b4227418b9bb6019c04a808f010a024c0488e3d22fe3cec6f692cd1e1e276c6f38dd51bd237d46f8855709b20ff424e82f70aae20cc41888350fa61e643c493eb0316026400794a093b745fc8c88f3b1bda07943058067012a023c04280930122276c7328ddd1c0a38cc26982f71bae207c8ac87a122b649d407781a71c2205c46f24dd7812a39941fe84d30a66113a4edc60b012a00b400c84d90a72375c6fe844f089a0fdc2308e57087a4e144ed4dfd8122025470081171046427c04f4dd78c16023c0488e61103e1e847018dfd1bae045c9f54e03812602446fc81171f3137f63058e6122b213640f28067010a024417b91e922b603cc7014ded8c1602540488e4f1bfa4b346f691e91ca54b3606d80d70b6147a61fe84d30aae503c73051918e42192c398517f8e42459e32595589c7b38f40488093214538f671e9089072538f60498091214625f471e9089133538f61df8e3ca113024c0489088a2c3024c0489190a1130ec41d54f99812602446fc8de91c6637be73091e927d5376e6f78ddb22fd398e06d80d70b6538be06c80d7012602441b2945c9bb7192c3908731071e182c06c802b04da389400c8f99012638bc13d8ddb22c245726edc0931c5e023c9968dda9bdf192c8b392cd1cc6422432880d901ae00a4015826f1c4a0e3c0b088f91bde0d5472694bd07a9422606c80190056422448a52cd94064abe3288920a2ff036c06b85b11cbe166c4f44e638c961cc406d80d900564e9439186c504ea398c3078e24a2cf246406c8019005642261378e2504f63e661258e1a9b8f036c06c90cf0d8936c6a18834c9b5f1cf42168673098e18248b186d09b4f196c11b8d959f3246126c6d2f50985362e2c7843728a13626350958094bf161452f4d3b87660b4418283ad03ea03a268fc5831505329e39a8b0b8cb659124f2c5850b0629f24ddc585255d26e61d98997054653f24cbc035033a53224a4c4250956131246ec093012a496a426c5d704824bda410c7070e12362c9108d8c8263336c0988dcc8f1b0c4c34c46fb88fa120c2398db7294e36f218dc46d1ab90746254869683271bac39d901e826311b46e0401583a200540c9812f0e721c1c18d8ff5026205f46908da3259a041c247848d0a2e367c6cd89b90b72355c2638da1048e02c44dd41d18e0a1ba446e899713c904c600a813107d60c5410081930e0a1c240e886fb18fe26e461383e11012202c3f5889d27911bee0e8801502620fac18a820103261c1c38285170a96328461d8b09046e0f84404851590be0f9e95586df0be507463828709109904c63828709109a04c40c981d10a2a1c1c382854b19422c2411b87070e0a328437386fb1616579c65341d18e0e1b9c382870918fe31e44dc86890d42579c63e4131802a1bac39d813103d607bc1d441319b2a00540ba8ff50f1a0c6c0c987050e12074401d8db100ee1d9c3c983e7091204c463f882122ce4f9c45c48218e122bd424487391a3e09f425f8d1d0c5e58621f3c78d007636c403b87670f2644bc18d882107ce16e42d88d2887cf005410087050222459c9f3815306a20e4c105820f07ce25244dd8dae90431e3418d80151b7a349c4ec8111013e26d46e28dcb1a7616fe2b7908885571ce42634131802a1c1428b81311a46054c9f383511b12369a0e8c7391996335c07f82ab098e335c18d8cbf1fea1e342448cd3197601046658015032604bc383873b0e121bec2df85b919b207444dd8dc7041e152cb2f8af518f226e418b8cc516162d6402e824b18fa0a9417242ab99ae0c6c65f8ff50f1a00540978103256e0bac155848919a613348bf8cc1037234544dd85b910410aae66b81930e0e1b9c38486fb0926334428b8c79137233142df8055049600cc22f82ab161631f26d8c0f901ee36426cac01502ea1e3418d81930e0a336c6958d950076044407b80770ece1e4c9f381531b620d446c4c3e707251e3638287090f1926fe088815284c7085413c826286371c14384831b0f1b118476b431b802a1e34107816b02d2333401d81ed00d61c1c3848d9f1b12104c28b85b91b423fd424984e5137e26e40748d570636091a7fac7050e123b5a6c4c01502d605a4666803b1b3e03e403b8771107a064c7fa431b85d60f5c39d82b306460fb46c4830f01ee35bc03b827d06351e3638487051dae118400a816b02d2333401d81ed03261c1c6cf80f900ee1da43b88775107a3fd428b8bab18fe31e44dc878d04221a2408186a5251e33b27facd9f0e121c1476b8461267e366c26684ec8f1b) (q (ReplayFast.packedGroup 6 0x331a64fc9f102b632fc0118029005e1b943758ff50cda09bc1c4838526a605c42498cbd09ca00542978cd8979f170c66149f18e0a0e4c66649ed804600a437586e9211a07ec0fb812c9337463c27646fb9b6a2baa098c32d08c204c44cd86fb1b9a36dc6de84730d0a335a37dcbcf004227c44cd813108c21ce439d832d064a1b2466b8db70df6269c17389ed09852f3e0988dcc9407137489e49fd8e0a0e4c6d149fb8066007c9c049f78eea22524f8c13108c20cb404180511b6e266e09884791b9904c623a846113364f7409889a71b72120c66849a780ae36fa098c13108d6120c669499b8d92118439c86eb0e760cb44cd893909860b9c34a943d09c6269c8f149ed8d2a1bac39d806f09ce03a44d3cfd70bdd266e23f8db892731ce4383870900ba130c201843c926b4514a1980110891245685381f5074d243e64f8e48920b559412349019eba0a0470348ef850e09ec70448db8dea1a4ca2e46538b06161450b45af95722a4c5714353ab6e1aec365402d805a42dc2d4424d8e2e5512016c6c90d722f3c3688353005a16bc0fb80e9020a527c12645af8b52162c36485a9095e1ae45e786d10ca648f2126d4570b5d00b600c802d11ba093421e473182121a1602880828ca715dc2d886ef0de60344398869d07223d1a2e0c01d006610f21a9d60506a50086325802b0032033406c80210e4e170446e86530d0a236c159833111de2464137899b048a0e4cb1a48ef91b617041598019005627c246dc68511b6036406b883307aa458246dc0190056091449c4685a33e192c2e08019005627ec4ed4653804219542e086530d0a24022e0c02111b6196c47a802111b6196c04989f71e7e247448a88ef0cb2280c487857d012a17043318904922b023c00c80930056092c4be48db92a60084049891513ee197c79f89ad134e27f48cf89350d461bf402f89db11b60ccca8649a7812627dc79f89fd0042245432f89ad0dfa02444c789a71066017c851893511b60ef488549a78042245400c802b04961c9c06c80cd011e024c325826d07263f04198897d87660b9a487c97d004237544f68685134e197c4874dd58042196c4874dc7812a024c04883ab075e1cf437b8576941b04d4b2948db812a198c2c2858311b528162c784372bb924e601088ef0cb6195449a92791271280e01089ad0cb624024fbd38d004127c6122927893af5064a4e4021a7620082342c095011e10b4260402180421a1406d802d1eda1272342c9f10d0a25f62c588eb81b6035c04a80912b711a1650680db01ae27dc2d789d709e616645028dc71baa23ac4eb8701012a00a400c80930122280c1d583ad12c2052c4be83bd066604d438c93730d0a3c1a6eac8eb011e00a400c809301223d5475c81a702963bda6e3c095011e4e9a502c095011e1cf426149f18042036c01690cf08bd27a617b875893b70ec480f49b78de21bd431f418b8b0a52ea010c0210316248639191668317062c06c80d70c960f540498091075e1bc43964553805a0064a7f424d81b6035c9c285aa8317035c06c864b11fe024c048908928ba1bc44f84021831624841438289050203640668019012600ac04885530042428c4198331048a3e6c1b28fb08043062c4908281050e154c06d80d901ae0084066864b27520e4ca48833113b609348b0455392c20244a62908912fa0ef419a871923990a2e10292d6839303b48cd418b81b200ac325818b13d20a2c2a9826f292e28244908657136e28140e48fc1011e0064049802b048a0b941dd8dae940b062c4f4828b292e2824490865729b626da501c33d203d266e06d80930122428cad086ca9067024c04888328aa727a406c80cd012602442a9833110670cf485341c9811e02440ba8173039223ac41986111d1e3b340d181a71d3d154e4f4809129890a2e0c58019005649e4122818b24f208bc4f4864b0ba255b42a9831504a2024c048919f22fe24844cd828b0f8e20341ed83bd2145154e93c8553270527a632592c713d2036c06c80d700420334501916127520932501ce97005642248c4824c93f7091437a860293d3062c46e80db277d276e047809312fa282449089610e3a096419a916107660ef41738359045e46fa419cea31da1154e04780931065093606c80d70126024440b945c8317062c126855290670ecc17245538aa6280c9578a0901b6036406b8021019a024c048864b275220c440bc6f128e5154e06680190c96020c86593a51b8e1b221b8ce730bd639fa126c64b2ade0244325824d298a266a126c0d9019a024c04883d7067a429c40b418b86e2062c6ed80d90032024c0158091067a429c12685530c2220cc49a938904de3852419cddb0c220064015824d0316194406c802b04de23d4477823b1c29154e00c802b0126024419e90a7049a278c06c80cd13f6256449c823b04de24641988e171c290dc60c58ddb01b2035c32589db06e218444fd8a0912f227a46ea8a050d42172c41986f70aa60f544f8c3910e61154e4ac809301220eac8b090890e7a24e44c995db0aa627c26eac09501261a6a4f4c0d901b6035c049809113d10dc606c80db01ae024c048837113d31b1424e86f510610dc606c802b04ea0254713809306e238b4306869b1409276e378883381b2035c0498091106351741d7449d812a024c34e43719c421a0c716418b81b2) (ReplayFast.packedGroup 6 0x4d4245dc18906361bec3b980f90e0e1c2402e824b043633a445d8cfb0d92134491084ed19e620ec30a915922da471444b48bb83120c6c383805d0496086c67486fb0e72130c01280f926f6054c19683250d8e138c67c91ff02b24d4c1408ce103aa508467747738df60acc07c919a8df71dcc37d48958566466a3b9c31b03120b7237dc189092b33d415981c8863706241598ce701da466c0c48ce701da021c39d82e700c21ce43838705065a0acc23081310cf21b1c6b08d6708da13446ae916f0c5e130c6a8889509be0bf43b991e303aa216a0c4c2db063612540c4846108ee269c6ad4189815e1254037831b03120b6c1688d530116054c03087390e0e1c2419286fb1aca1b1c9108d67097e134417c84df21ee075495b46fb892a01bc18d818905b6023c0a980490c9624e436484cf2bc2358a24ac31b03120b6c03880490e12357423688bb0d8e3594671849519d61bec6818d0f80a6052a37dc7070e123724a35865b0df533ae0a982d10dd606e48534ce388da133416d805712731c2405884ed029620ec681916d1c6d22ee18d82db1aba11b4266818905a2354c6b388bb0972357c34183fd127213b245dc2db05a2354c6b382f90dce1a6418d8d5d08da13340c4808b011e054c1928d5b007e0fdc4fd8d5f117601b4aba8d50917722ec270935093f7580c3418939907220b424f48bb9ac622ec6ac93530bde13aa45dc06103d2446218dc2db1ac1062616d80f91ac1054e192832b02a603d40768d3d231a33920a9c1530312118445d82db1ab635844d3831a9177118439c82dd1ac211b426190931ab90b7623087391272131a0c4c32506560acc0c48d61231a466c67a418982a6012438482b305ba348c0c48d4719e222ec0d081a928de343a0c4c7390566130c0c4919b19c90626383805d0496086c10980250e120b344fd8049056634dca37919b19d633a466f82f5007601dc3b387710f9620f414c85bd09da34bc33d8cf7018e338c8488551031134de38387090e721cec382832b056606840e788bb19d633a4697883b22da1ef403e828119f233b43639221072633ec6798351209d34be2de84ed19ee13240fb81589a471c2469e8d5b19ce22ec0d081a91a061e7e02d814a85bb054c16d8d5b0972054c16d8d5b00ae01243848d5f055601dc01d8d030162052a155c4cb2375054e192832b0566104c01f815305560b6c6b0847700ee45b441d82dd2c06357a16ec2db00ee1d9c3cf8d6100921c242de8d63260602bc0a58f331a06484469742ab88260aaa0a9c03f1a7a352c8c6847719ca054c94741598e0e1cec19691e123c6023c9be4153abd21dda024c70728f6056416e8171248a056416e81710092377438487071a46006c018843d02b21c1419582dd02e211841c983510236012408781529a470124195870505ba0e4c1a8815902e2047408d8ddd1bb634dc6919135213e1db49fc962a9bbb03e407a8d4a9bb70cac38282dd07260d440ac817102360124087847b02a758ac3b387931a22054c68c8dd58b86349a16ec15902360124195832d05ba3754038817e9bab04f410842dd81ca056408d811d1a6a1c1ca3d8d57009201c40118029005e0c9416e935302fd0b7669086e50dd60e0c6cb826d1ade09e410a82dc9a2b46ec03b415980920cb419582b300e21c143848ed708c20564383947b0dd61ba468a812d02d636de6ab8c9f1a15345668a81a1037222ec66f8ce7193f344400a41598e0e51ec3828c9f1a2252546ab40498e0e51ec00d802f065a0c94024808308c20564363949b0cda4a541378dd51b6e27b26eac70728f605cc0ba816d1ba3327c6888d1b0a663572688c7050e1234446dfc53d0a8a2ed2688c7070e0a1c2429e85452995327e00a8d130b8634024f6c7071aae36646d28d211b3635bc1fb85330c2a453c5dd823719390566196801b0092020c195870728f6008c01486e70dca1c1438483250d92327c35e80e902b236fc4f686451a22122c1c98d571b3235bc2f5827b15f22c4c2a08b0293db1b240ac86bd005e1b9437591891ba20e0c0b9817513da33526e8c023005249a49a98cd49b7f07543058461021e37344fe8d2b06a2053c3ce88271a2218ec6e084cd0a661132688c6e50dd61ba4b2d838503ea05cc0964c9f86560c9419680490d92008c014802f0dca1bac1378c9f13fa056c1c483851a5649a40b98dd11a2e14bc00a4c9f86560c94017826f193e0cb40248dd51bae1b2401180290dca1bac6df8389070a49a40b98d110c2234746828d258a660052688cd251a22597400a4dd78e0a0e4c6cd86111add375636480311b69327e3648031193e36d6273845e993f1c1ca3d8c9f1aba012438287092c3636fc68d85331975327e192802f04de012438287091b7e327c6da8d709b7f05b46dbc169137a350a64fcc9f0e0a1c2465d85331a3a36d613d8afb0a962c5a65dcca50cb62c1264fc7070e0a1c24b0d40498092335a5e7c54118bd0126195801b13e2056c65f8031005e1c1c37286eb0e120c945e78049087a327c910866d19a609bc1c2853302e2005465e4c9f979e008c01486c92bc216e466c4049979e0cac4f8815b197e018c1a8870728f633140878023005200bc19282b319a2012464f8cdb0d9217acaf08cd903ce053c3ca87750f6e4a3c65d82d11992022c10b8751047e0fdc13d8cd32bc6)))) (q (q (ReplayFast.packedGroup 6 0x39cc1448dd31cf605d4738827f1cea44dc73e81db01fe0bcc18f82b3099a019c412915910aa456c94b808b0cf642ec73b43f787ee0a2413f82851ba639ec73a8e7302ea44dc73883d91cf90fde306846b099a0fdc330c44b22b219821fbc46b099a0fdc330c83b2b350fde1fb8e7f0026001c17980ff0fce0c74159860d08d613348b687bd10e601e413086611ba639d42f2805123f639cc15a8e77217619ec94b882b905620dcacd47e788d613343f3883d2b35225673d887d82da11c46e947b7899a3a123d2c16b1ce2075c3b9d3191cdd1bee0b68e7a8c3f189430f4649891248ea2f5d50513de522224ac5c30b723da21c3ce931db50b7678c85b91e350a661d98914840f30c45358135173505662c984be82a7054c7d382f11f55054e17682f71f6504c607c922b2c0501260a980490262330c103817102d632f465f80150a6614bc6698cd900de0562103c153199a04c61958705040e0e4c0248d4302d234840988d0b00d20054299852f1b3636840acc1f102b1081e098806900921b94375820702ea05b46808d1905320054299852f071235246a681fd02b1081e0988d0b0092350c034801502d201246a186e50dd634841c185330a5e07bc6cd8da102b313940ac41bf9a3635746928d02826301240b9816f1a850126195870500920d441c989bc809306fc1038131009205947fa807f04c636da024c201037e081c09880490e1205ec026814b0162098c39c86e50dd61cec17381cf2c3a0e8c1c141bf82a606fc0988201053305cc195870507260dac38287091dae01fc1318dd10313062411fc4e7047d098e38391fc847f578c31d803308bd04c60a986e50dd61c1419582b30262331c6b7839302e605b41c48d051a3a005495385330a5e33a46b88d7527ba422c0c4c48d0d9104c6103813102ca05b46858131065605940b68153064a080439c873b062a0acc64f8d57231a0b340e98ced1af603bc0d492a50082485c54d87770f7a446c9f1865128fa50ba098c20702620acc0c481731379081e0a981bf8b86335a0c4c5c319ea344c9538d268263062409889bd0dd61b9c16d82d1045a1b94382832b07260e24364832d02a60b6c0df806f05a20124273815903ea081c65f8cc919b6330413d8386840f01bc047873900964f742458035081212fa0dfc06f011e331468d81731a061b2400a852f24d2358a098c18902621bac37382db05a208b4100815300921b94382832b0d9206fc1c98389040e08fc13d8cc52116335211fc23f197e332466b8cd303b20bd407e84cd2c6d08fe047806900964f7401a841f0921081e66d8d851a5637346e0817301160bd40ec80fd099a081c68b41bf8dca1b9c32286eb070a27f46eb8d5704f62b520c4c2db05a2054c363823f031206fc662423f8d8e0b6c16881530dca1bac195838513e24f744579295047e11844f641898402062416886c705ba0b6c0a98263037f4a5411f81be84c732fc6648cd7011603f42688d11229108fe0259662837f080438386e70dca1c143248679037e3742103c1110eb106fe0b9849283131b1c16d82d102a6337402593dd115e598c94a846113da05cc6e8415380921c14195815303120b440df839306a2081c1b28367053203d411f86c704c64a2416ec2f505fa361a131c0f500c235a468e82dd1ae635dc04581d9213e21f211fc29901ea06fc19587050726081c1b3836506a206241688153007a012415981312c561d9c3b4879322661edc16e928904c60bf413c860b042a446c11f8d850c2217ac6c38d7f1afa139c91942dd8e12347445891351a0a34c40de8d0e853306fc19587050726081c1b282dd06a2062416881531a8234fc17a928901f2352a103c2dd03120b441038d410b86360a103c18900e21c1419581bf05ba054c1688393040e12540bc87090092343c0de83510566085c37d8d451a320a6469646fb83121c1419581bf05ba054c1688393040e125437d85c31b590a6614c91348df737540ed8153042e0cac38281bf07260d441598d110532055224ac35102ce0dac6808d071a1a341407a82f725110c6e04589e885bb06fc382832b02d605c41c9835103120b440a982b3040e341c67e8d11042e0b740d081b9266a33fa16ed35b03aa07bc0aa8d0d05331e548af94a0840f327c0a941bf8e1201240c48299037e0b440a9832506560acc6bd82171a160b740d081b9040e34d4089926d1b2e52843d2927085bb0a64196832b05ba07b410842dd8e1201240c48299037e01c40be41bf837e343a14ccd4301ea054c0c482d11af6085c03082dd050e09e46d18d6f0d8e01b46cf8da509a20a643b3962b25321184236831b1b310a6617c808b05661f2c42d829903aa077434181591b4213846ce42dd9a8603d40a9818905a235ec10b803d056601d43b487710f6e20f411f82dd1b3212e46ce8d9f099613b4230846d0637269c6cd42dd8bd6368c3638d9f1b4a11dc8ea418982a600f4195818905ba03e403b87670f261254676831b193e337a18dc70507260d440b3817119c20c6c672449585ba03e40c48894863734440ec815485bb12540c4c1530e0e1c14159846102621b1c33c860b090233d46e781891ae618bc2388dbc831309e49fa89f70f75054e0c4831b05ba1bec07c818906361c1c9bd8153064a1dcc45d8cf125321dc441e84ed0992133c2668cf722de) (q (ReplayFast.packedGroup 6 0x3a1205cc0b903aa374c04481ff1d02183426d84730eaa36dc143821b1ce507fe100814d030607fc04480b901ca1aa46e98cdf1b9200cc113821b044639cc22f82870c7a44f488284d71abe3a0a6e4c0b91ba627a46dbc1170112075407187828173038c6e980b905f20bfc1798e771cfa39e411181f903ea39b47378a031ce600f414391f719e70d441364a0387a64442457c24f10b60014a1a460580de0084074830522f639e22d0c2fd0502139426f8e871d0a3a0c24180f90b4222ba1b8c1ef03fa39c45018e8685c7088c10d830f0bba00ac00e8cc3010636dc740862f08a6122c74492830c0a0dc40bd82e3250233ca6dbc01d010611841118e771d160be4135802f0c16136c6db844d1b9234547364dc9998639c40ec94331b8303f47424db7805e345469f4d5f8d32593269fc5331cd933b61118e77043639cc01580251a7e18ec6af8ced1d0134fe1118e77043639cc019802b004a36d474085391d0e13a49348d3f234e04326d6c63b1b6934560fc816099cb339473b431b86a201c403384cd01f20c6c3b3916d225e44cc68a8db71cda370473a836526de39f46d68e769b8311cc1408611249d36de038831b0ece44bc68a84730c9610fc1b58e75092e0a04ae5431b88da03e4b16807d2c5639e41408e731cea086c888836b063639b268ac4cd1ba603e4305846d112e001c68a431b81f20c0c235802100da13341a8836506da0d841378e7d0c1607947d08e7f063639ccb158767225e1e4c44b8011029d0c6e0f28cdf1a0a0174122810f059a0c6c73b4dad83ca0d8a6d2ccc31ab5367608591fe8a1701b41ba86f9080e049c82d850a88fb118423e8459080239fa68bcd171cf1361e3058d859d0a0c2473b808b060639e41888e8b00c60bac07380e301fe13443c48781100a1e8435a86830e823a0c74385b30aa215bc7379337031d35f60f2806306aa35f48ad916b0f7a003c1334d7d8012002ca114d7b861e32fc73a4d7785062aa26bace6d06ee39f26afcd5f1ba6041c6ad4d5f8c763a043148e8901d600f4239828700f21dbc6af87e51cf2359e17682b50639357e0858d5b9a4639c26a4c21705ea09e41304d3f9d0a351c07581091ba63a140858e711a7e39d40698d5b1d0235241374d5b821639c40848dd31d0a03ac06a80d1114e14e46a6c5b11d0d352601980d508bd351e26584cd1a8b3a0cb0c8e809a7f022c0ec82f504f24a2489e942106a2133c2688e7b1cfa3a1c7458d3787ca487a69ac2ed056a0a5a698c53919ed13560f381dd1cda39c40b484d51ba534be8978ce320ce4164740860b0c5211342398e889a5b07f42d84d2b9cf644dc7394d25821212343684d238b863a1268bc6c71d113436034810901d10d8e04582f722b501fe03f836306df05ac73d407f9d0a05b403584cd099613447408e831d160254204961921263434392863b00fe540a1b1c4c919be374c0c0836b06de0d8c73a8d1705023a1474484cd09a23a0474586272ae134761af8d19899a133c74088731d0d345e6e983510176132466f818106de0d8c1b38e7d1d0a13342408e8100fa55c43b3860b226658e2687c25f224601f2686c4c9012a133426784d11d023a1c745840908ae02049344d0784f239ec1b58e749a0b101c9974d019cf60dac7364cff8d8e3a2a67dc5bd1ce11dce22586111d11135623480671cf203fc141803d00f21d9c8998cfb1cea0bbc10a89f704be3a2c1a884e909c63a1c74184d503ce078c3b98e6c99f711a473c80ff050600f403c876f0fca1d9c8978cfb0c1633f474584e909c63a1c741852d13b133f673c828301fe0bcc9b7831d056a39da67dd1cb1d06138c2ce8e8a99f3041c1af8dd308d20a0c01e8cea99ef05847364cf58b7a3a1a678c4e70d910b8e111821b05c646f467a4189843600747398cf10312020a67ac23f0d9133ce73b8e731cf20b8c15a8cf299e3089c1118e77045e03540848e7905c60ad4678848d09163a24302837119e70a145574cf18066115a677c45701aa020a676d2691dc933ae07c807891070ad490447e7997e39d410d80ff1106456442a84db00ce1674305936f26ca39dc18793671cfa079473682710cc30dac73d459d88da136c44b91cb089a1f9c741859d0cc23a1a670c46108d633823eac2f90fa933a6270964c99cb5874671c3651cf533868498e8099bb44d47374cdb89161a1266cc0650f12093c41a8013094533360459448998705d473d4cc19d0a32fe4fb8cbd9ba639ec0ba8a9b8b8639c24fec61509b645643de844b002627824fbc0ff05fa09f44f8c46d2931224613b82b5112127b62b790ac93d3134474249bd8c1e09fc1cf89398116022473b8915874639ba45dc67b0d690e7e1778065049e1e1c3ef8213043221541598e770d6a0e541d1867b073e41f2458c00100164662457c08d09961dfa439c1f109ca16c241cc07d1ba520ae8ec8e6c818b337c0628e7d03c207947378e6d20e6274a062c4e1016e0314ad0867b0d2a13b473b915310711986266882b05e6133435a867b0cc2075466f83f52122162c2b78e6f03c2075c0ef8e7d1ce239b418783e306ee0f5241dc7a51cf51f9e00682f301fe133403390f687ef4dbc73b431f85e603fc266806708d61f9c1fb9477051209fc1428dd31cf639d47398175226e39c473e81db063e4c9400690f6863f1f9c1fb9477050a) (ReplayFast.packedGroup 6 0x39dc744808b05f21e1c42d8855106e1ad43418e8319c213b23c9c02501ba084c015807305fa1e4c045808d1cee3a0c180821d09be39cc6868dd304f209848998767236d1e4e17e806309a20374109807322b61ef413383551cf639f41828db2804b00ac01281e703b207947438e711cfa13949a942f785ee39da1fbc1e500c603746728ced0ece45b48978793029e00240088a031d1608fc74084cd112e0d8c30583f699db037466f92991cfe101c03b846108da120c7408e890c5e116a672c1e500c603740008007000600f40a78e730f3a451c9b588270c16225c740863b1d16280e26882ff22b5076e73e81e51cda076c4dac16b1ce123c613e88f08f87139c03983071a1a0064010949b1d1101ee3e19133104e1d9c225800700f5221604582b50fbd0756a19844881fb49542048401098101ce07e8dd300e6118474280d10d0a11d473f40fd80e6120474240b9a53239fa039ce8500e6133c74381f1153501ce74280fd1ce201cc73e81fd19e901ce74280dd017203f4738807319da39b2039c0731cea019474280dd110a075417d915b0f7a0d54133800f0eb1221674280dd00e639d404480bf1cde07cc0fa81f71cda39f4743852f1af9057e200924a81fb3a1406e80731cea07540f681eb03de221473640dd81f203f406e40b99d0a32f40af80731cea0bec12e82571cfa280c05c415f8c16339474080731cea039468b8e7f250e3a2414089b50002057a68bce8500e639d403281d5007e4a640af876704b21e4c42d8089001239bc0a781f31cd933ee67d8e869a0f01dc003844a99cb3a146728e6d03da39c4676c1fb19e9221673e8e6f266e0bec1aa888499cb3a1426680731cea14cc6918e71198607ac0f78dd31cde39f407c908e99bb1bec6e94a03a24a01f24dac0731cea0a045018e87090a01f43b3916d0f264d7473e81f903ea39b4737852f266e26d20afc0731cea01940ea913b011239bc0f981f502bd280e0398e7503aa07ec0fe8e6d284239f20afc82b1cf9055607d80f701bb39c46618dd2817307e40fa8cdd1cd901ce05c80731ba619840aa407381ba02e40f68e7101ea01840fd8e8703f239f403981d500ea45b40af961d1cee0d8c306c4cf1d09057e33080b881bb02e407180dd01ae337c01e803f1ce639fc10d826f04da1c941ba815f1a0902e66d280b886e3338c73e41898c5e09ba05cce6d017239c40f78e7d03e23a1c0c48dc103ff1d0474541899ce207bc0f5822504460eba05ccdd300e603d40c48e8b1b82086c1118e731cee00f403a87670ede1e4c3f281ff1cfa02e49058d1683ff07540fa8ced266e05420c4cdd301ea01cc0ea89e903120dc40008003007a1d6473982f303fe280c73c437180e6062407a81d506e201d4004936c86e3018403981d501ea06248fb913b1cde0bfc0fa8e7c82ab038c136961d044a05540fe81f7075d05566618e710b763a1a039cda503aa038c6e9807326ca4dbc1398e7306e239dc1a88d071d16022c17c8e6d1cf60d943068e851ce2351c07c81eb266e1d62039cdcd1d1218a474580731cda07e40fd8dc91cf901ce6e68e890c523a2c3178e8109b6374c67280731d0e07f40f8815499cb373474480e304da086c7398e7b19ca19ac1c94ce59ba639ec1418e7907d60f940aac60d1ce101ce74085391d16182c0ea835102aa1e7441382e3089e01cc00680110eb20bfc17c8ce51cf937366e981d501c6337c6e6828705123a1c7398e7b1cf252149b2836b06ca0d841a8836d1cda39f405c8e7103d64d8c7379337059a44d479f87950f424fac0c787411d0615449f28e8a9b9b07ec0fe81f11cda02e47384dc181c609bc3148e892bc63a0413683510c160754237815d1cda14cc0aa879d104e1edc22643719ce60a1c1418d1685c714e422641898d520d4406880e304da5874139821b1cee39cc04582f903120dc41718dd283130d44b0e8e7705f2022c071826d043639cc00e827303aa03446e680830312118474084db0a66370449a4dcd9ba602e489e8e8909b618bc740460d81723a246e980f51cfa075407180610c1a0d44a42961d04e639cc73b862f0c523a0474584db06c645b4b15846d1d09183605c8e891ba603d473e80e519be07fc73982831cf239ec3638e8b0c1a3a0431792388c1b075417f84db0c1a14e474381f71cde4cdc442c0890eb11836a1991490116003473b844f0c164dba0ffc0b91d12374c07a80e304364fbc9b28e810c1618a474584db1f424cc473f40b99ba603d407180b91d1622146e682871ce652149b5860d06a2182c740847303fe3a1c0fb8e6f226a1e7484f88270eda01dc00388971d09373644280b91d16374c07a8e7d03aa0394071806119be37341a891111ce600f4836826d2c3a01d430586390c76084c73b876722da441474082f706c61f2c95684d91d063a1cb268dcf8cf60a726e6cdd301ea07546e68e73007a47dc03a8e6f0ece07dc3c98e870a5e05526e6c0b91d16374c07a860d1d0211cc0ff807d1d0e1d9c0fb879319b9221605c8e8b1ba603d473e81d501c639e417883d9051237341a89231110937366e982891cfa0f6417880f5290a39cc01e964105660ad473b822320ce41641588e810c161a549568e828173374c07a8e7d017239bc0fb8dc98e823a1a6dbd13d1abf58740458e768c1b038c31d936483ff03d429c84d9114e))) (q (ReplayFast.packedGroup 6 0xdc46e98cc3228239c21b8c1d700ca048c7378089017e456c17f80e700620dc4740889513f90dc622f84570c1611843bf41e381ce034c1858e77043227841b88e8083af0bfc07380d3024639bc0938125017e00c40118029016e078c0eb81e11d0e39c473e926919864d4c1878e8b1ba639e473a827d06e23a04238949886e301cc66f86051d1218ac22f42ff824e0494018802919be0ddc1b88e8b08963a0417f8e711b3a39e422f917b0c563a2217fc3711d1627a417f437d89423a0a17fc1231cde075c2258e8106fa3a0c17f84a18c16586217fc2ff1cea01940918e6f011202fc014802300e60ddc07480eb0f0e2154065879906fa3a0c1b88e8b021e00c40c78551117612d2225c3711d16112c014802300e60ddc07480eb05fe39d40918e6f017e185426d84a11ce2075c3d244a181d6330c1af846b88d252646e9437d86e23a2c26b8029004601cc1bb80e901d60bfc73a81231cde02fc08784a31a990dc6225807306e239f417f8e750246049c09280bf19be11ac33d837d0df21a4c46d8e7706a208648aa437d86ee337c0398123024a049c1b88e7d08d60df4741844b0052008c07480eb1cde02fc087837b07aa0f5c8608e7906421f843d093eb09410df6348869506fa1be2235c44b0052008c039837701d203ac1b88e7d05fe39d40938125024602fc0188cdf2b42182c318861f1d023a243d48e831a4612d42b295e51d0a0d44266846b09da488c13247a9889600a4011807306ee03a407582ff1cea048c73780bf09a61e940eb8e7119860d7c234874f1ba51e9644a96168947019404481e301961e649f5444b8052008c039837701d20dc473e82ff1cea049c092803119be1f34744844b1d0242742468dd304fa128a225c029004601cc1bb80e906e239f417f8e7508963a2c66084a39cf239ec1b383e516d5112e01482ff1cea0ddc3e68e890d8e39e4742827d19790df61bd945c86ef1e741b88e7d06ee39ec1b387a486ef132417f8e7500ca048c7378089017e032c3c3879910aa0ddc745837d09be13847408615117617ba1bec1231cde022405f84c905fe39d403280cb0f320ddc745915b22b2043c74193eb1d0e1394740861507fa22542254377821e0dda1b8c1231cde043c1be87a90f320dc41bbc4e909c60ddc74343718f521e641be879d024639bc0f083bd05fe39d40448127024a02fc014802f00e6337c251860b0c62187c7408e890f9a1f4473b83710b6219ec34a8e871d0613642ab8cd88fa3078405f810f00620864666915d031e134c3dd85511d06457c6e784b48f9b01cc13f82811cf234346e944a38f521e641be879d024639bc0f082ff1cea043c01887d11a8a128c74187cd212215440c744a380620df46a28db51d021e740918e6f011202fc0f082ff1cea01943e88789106a0ff436280730cf618dc2514d4586fa1e740918e6f05fe39d401881270fa21ea43cc810f1d0e0ddc73787cd1a47582c25a47cd80ca19ec34a87cd1ced341e6da8e808fa336d43db8e808f530df43ce81231cde078417f8e7500ca02240938125017e337c0658e85099a132c7408e830c6258621bec37d0f3b0374742437d9d160df46e486610062497c7408e7b05fe39d430a8065024639bc04480bf03c2456c8b6915902da21f46838dd28cc3136c26b8d4486fb3a2c305837d1d161d0474395bd0c7b01cc2d8437d824639bc0f083bd05fe39d40328125017e00bc1b88e7704320df4a508e7b056605b46e989e9199a09e495a8e7286fb022405f810f0fa2457c3cc8781031e136c26b85511d0242b47414371a7f60ac217fc66106f90bde31a863d0df102fe175802f017e09b417f8e8b06e23a0417b80bf0192043c0398cdf06a20d04691860b0c521b043d48e89024e142473685b31d0e26843ce882705c611ac7424d23817e0bac017826e85ff02fc175802f04da0bfc6918e7c8ee700c46d64371817e1dcc1b880bf00620bfc6d68e8a9a47338c05f4773817e0bac1bec02f04d90bde05f82eb005e0bdc1364377a7d63a0a17bc0bf05ee3a2c17f837082af0ddc0ab42f7817e0bac087802f0ee6139c27484e31d0a3a047438e831a4609d41a8846905ee39b429c89a106ef42844ec42f7805e02fc1758d2304ea337c091812706fa0ddc73e93ff05ed348e3b984e71d02138c74183fd09d23a1c74280bf0192043c018801b004600a466f860b0c523a24235844b103e1e84a6193eb0f5204ac7374d17a55239b23b9c02905d6008c05f8031003600bc66f94c30ee609bc3d4c6332b9d1dce01880bf05d6043c03981270a1204ac73684b51cde3a0c362860b0c763a046f787538b663a1a061d3fb21760eba05fc2eb004600a401780731cea0bbc17a8e791cee02fc06191e10561030e73a82fb1cfa02fc06184a19a5a3a1a061ce7505ea39dc17e8e8b0d2a3a0c33d82fb1cfa0e8c73780c9021e155c9f587a9106a128205fce7505fa3a2c2718e8309ce3a041fe84e91d0e008c74282f51cee0bbc73c82fb1cfa032406180bf021e00c400d802929860e8c1ca8e6f0aae4fac3d187a922b220d4251945f0cf639fca368e73042a1d4c01e8dd3252a11a43b94cf583d21e941b38e7c99cb079c0ee8e6d06de39c2670c03308be20de27287938b723a1a2d0c60f0b410be63418e76804b00bc0398cf709a203743058063004a1e4c73a82230c5e) (q (ReplayFast.packedGroup 6 0x22405f810f06a21e743ac40b9805e02e4096815527e639e2096c183017204b40178605019504b605b8e8103ae008c014802f00e6132426d84d91d163a1c188827501d20d040968509214902ee671826c81731e7405c8e890c4618a405d80b71d023a2c07ec4db0197075c736808903be043c05f8758817702dc7408e8b09b6075c73681df0112018c05f810f006200bc0398351089639e40aa826d2c3a1e0407387a1031e154434c84b51d064fac3a940b9816e3a043db81d7016e060c32580b906221e743198e6d03be02247408063017e043c018801b004600a4017807319be032c84f83c913423a1c27485b30a12555c13640b9abaa26dc31f86f3025902de07e8dd306ee182c05c81d71cda02fc018802300520bdc73a83551cfa02ec05b81e703b2077c7438e711cde13941d193531cee39e410c827d04c244cc3b383708177075c73680b905ee39d473d83551cfa03f46e980bb06ee182c1a880bf00e60bfc1cf8db31cf10e7e07e8dd301760ddc30580bf0062055413e839f09ce115c23088b10efd0e7e05f815501760ddc30580fd1ba609f46668e7703ae39b405c83551cfa3a2c1cf808912290bfe182830b1cf239dc0aa827d19990bde05c8351005e4624b0e826d1cf239dc187815505ee39f207ec3770c1602e41a881d71cda00bc6618e7103b20bfc07e8e7c85ff0bfc0eb8e6d198639c40ec80bb06ee008c014807308a612346928e851d1203a406e8313060a0c3c7458e79137a39d217fc031003633ba05dc2ff017639f217fc0c706ee182c05c835103ae39b401780fd86aa39d46c2826c817702ec6e984c9004600a403980fd01d20c4c17f40fd9a4a03f474284cf1d0d02ee05d84c906ee02e41a88029005e01cc2d280d309423a2414482811cf2476c73a45a584da39d41408e890943189c17f40bb894202ec264803106e1128603884c906ee02e41a881d71cda1d9c8998e8509a2133c68c8e8b1d0e12843138e751d120d5414085a51cfa39ec69b810c8b4b0ddc30580b903ae39b4011807306aa457473e933d1ced0dde018837708bd13b606e84ec8aaf0e8c73b437783ae39b405f810f0992139426f8e871d063a140f3808d01ba45140eb8e6d09ca14bc74340b98172139474381d71cda13240f38e8501ba043c05f84df1d0602343ac40b98062115c2308557213e1db46d28dd3017239d41bb8e791d0a055494c962d1cfe159697c8e88894313443b98e8a86ef00bc1bb8303094102e66d28dd30aae427c3b6879b223e118405f85a5017239e405d83768173118405f856505023a2424480b91d0915962b280788b4b09f44788565800a097a2abc1d71cda155c0f3863d1d0d155e0eb8e6d021e053a251c63b0d9d0dde0eb8e6d00c602fc018837706060c141808e751cfa39dc0f2808b09461e748ad437783ae39b405f810f0062008c014807319be03a468680eb02163a146e98e7103b2053c3ac909f011200043b68e6f00ee04a409584610906427474442f78116075c73680bf021e00bc0f282f71cf20ddc73a830308961d64250c9e91d1618ec137444b86060f260178cf286ef0ddc0eb8e6d06aa086417b8e7903ca022c03180bf006200a425187cf22b60a7433d86ad1d160c1c3e186c51ba6189c74487cd224d0bde0eb8e6d03ca022c03180bf00620f2474182f71cea0d541bb84a322b6132c74242f785ee0dde27284e703fe3a1a17bccdf06ee39bc094812b05ee12821e4c3771cde04ac094803119be137c1e4844b1ce90f2626f83771cde075c73681e50116018c05f810f006208641aa84a30f9e1ffc8ad829d052e0f2433d831713da446c74387bf0b4e427c9ef44a38f7a48bc9f14377821e075c73681e506ee063c05f808b0aa2155c2518e7506aa1694743803108be182c9f187bf10e620049518e708aaf139426f8e870aae3a0a251c0bf03ae39b40f280630526128c9b388550062159474584a10c1618d499d8e830d061ad2302c35104e1128e01884c90946159631d845e8947132474584d71f263a0a1bbc1d71cda07940458063017e1e6406581e31cea1324018845f0c760bfe4f48e8a83c71e9c40187d30f461ef410c83552942097c18b921283af00c40eb8e8b03c6341c17f81d71d160c1c73c83111cea0ddc1898e7d02aa02fc73d816d1ba621f40b5807d0ed639c21bbc27d19b9078e17f81d71d160c4473a830d1cee08641838e7902aa0c4c73e80e7024639bc0938125017e337c30586310c3e3a04744827f0fa21f0413041d783ae0bfc0918e6f0112049c09280bf19be078c73c8301060639dc73a83770f76128c305915d0df6374c1408e890aca18ac74045659cea019426d879d0f01128e1bb82ff03c639e41818e7500ca048c73781d7011202fc33087810df639ec6e980f513691286018845e86ef048c73782ff03c639e41808e77060639d410c81d701ce02fc087803122be1e8414e818f0cf61a0c2a884b51d05078e17f80e7024e04940188cdf03c639d41bb8e8108970bdc22f437783c639d40aa86fb1ba6136c0178125024e0ddc73d81231cde075c04480bf005e0dac138860b10fa1d521bbccdf05123a2473d836b04e218b4b1341e385fe034c00d81e304fa330413f8dd31d0222a4744437180fa118422b41e393d201940aa81d705fe048c7378089024e049405f80310f0e1f9488f81e31cfa) (ReplayFast.packedGroup 6 0x3a140128e890d8e3a2c03c8e750c2a3a04037807301be20dc8f140df81ba009474486c71d1601e473a86151d02182c17b92f51d0636946e98e7701be443c73f40df89ae037a17bc0251d121b1c74584891d0a39fc41b807300de478c73b860b2c323a1426880dd1b4a374c74180df87f21a0c24f882f22da4a6203cc60b01bd00966d28dd3004a182c03c83f681bf369407e8dd280f3009401080730c1e18447458e81060e4892012cda51ba600940368e750502245c01280790e4a01bc036864b102e01ac1c28e811b4a374c18d8e8480f339ec012807901be0bda03ccda51ba601b473a828100d61e7473e82fb017d00960108da51ba6008c0398cdf004a0a041438e751ce639ec8ed911104360db426483610f3a341473f80791f423a0203cc4df098100961bb8e8b1b4a374c03980251cea0f248f18e770f3a4574899876700fa36942428dd2804b0e7c1bb8e8b0042192c03991db004a3a044db8e851b4a374c23980210046337c06e80791ce6444410d87251a0a39fc17c803f104e1dc467540258992008c22a8e85089600dc84d826b0049112e6d28dd31d0a120c06e91bb19d50e7e6d28dd3073e0fde07e8e7485c7441413740799b4a374c239803d0992008c03992ad00f23a0c3b384e1225e3a1c22682e31a0234c21cfc3771d1636946e9807305fa0f248f18e770f3a4574899876707ee3a0426d839e87ef36946e9847d1b4a20e21e4c2fd1b4a374c264879d073e1684740439f88e61d3a1bbc0211b4a374c03983071d0a03a406e848309ce138c7408e832396209c3b8839f07924ab401e8e7326d60ddc73a43c99b4a374c14082871cea4dac739439f80423a146d28dd309c63a0c2738e812396209c3b884e91d0e120c06e83771cea18e403b8da51ba6008c66f8003007e00f473f8e732222086c682835106ea345a1bbcda51ba60a0403e437185e6456a184c48d0c5e4c7c22e42f9899a118c91340b99d0239d4177806701ba132465f8e8b09c613a47418e87011a0ff423480b9138a456a05cc1dd1ce2330c2968dd3017227620f4c3151d1613a4743806701ba132410d82231ce639dc17684d51109078e73c815509ce137c7458e8304de086c1118e731cee0a148a541d783ce07a46ba418999c20622096c4e508be120406e803307ea102474184cb26de52ac73b89fb1d1503f6a3f8e85019739ec1a8836b06ca0db41b08e6d07ee39f2062c27d02aa45b403e40bf9cda079441540bb8ba6181a05bc4010c91008e05b8e810f6e3a1401181e31ce1008e17c879d016e3a0466184691ba6008c05cc8270ee201f2011c0b71d0202e473a84690052008c0658e8b01fa3a1caf08e7905f2330c6e994710c16075c73680bf00c602ec3ce812d247e27642248e830026031217cc0cb1d1602e473a80fd1d0e008c01481e31ce2330caf08dd304fa39e20f1c0cb1d1604b43ce80bb03ae39b405f810f03b24512065c0fd1d0e078c3ce80bb016e3a040eb8e6d017e043c0148073061239e474280cb1ce207644538dd31a1a1384741808d2289032e06581e301fa3a1c01183091cf23a1405d81d71cda02e473a879d017e02dc74086151afa39f40148cc326a20fa42348dd309c256cc9b082791d0620947398855059a0be435a40cb9d0a02dc74080b91cea18543ce80bb03ae39b405f80cb03b239c4661846a861302dc74080b9198239d20f1c0bb017239d405b8e8103ae39b405f879d03c63a2c30a8d7d1cfa0c1473c8d7b1d09078e05d80b91cea075c73680bf021e0c4c1868e7d1cee07941aa91f08177075c73680b70a663a0205cc0fd1d0e02ec1848e7706223a2c04580bf060639e40aa81d71cda018c1878e7d03ca1e2441a80b901ce01cc2d540b9817239bc05b8e810aa215bc8558e82817702ec6d28dd28177075c736879d017e043c01781e30f06079473e802f01750bfe27491a683ff13842df41e381fa3a1c05c8e6f00e60234a2d8e8281fb00bc07e8e7503c60c3c67981e303ae39b40f380b71d0214e405c8e6f017e043c3ce916b0116155a0f1c79d1cfa02dc740810f03ae39b40f181e70a7202fc8b5812d03fd078e07e8e7506a2075c73681e7005e09c46c3826c81fb02dc74081e31d1618540eb8e6d0a7202e473780bf01fa022c05a8e771afa0e8c73e40fd8f3a03f20f1c1d71cda079c05b8e810a7202fc087879d228a04b605c8e6f0062022c0468e771d06138c34a819d096903f60eb8e6d017e079c05b8e810a72043c8a240cba572585422740b9816e3a040eb8e6d017e022405c8e7902aa032c74384d92b31032e05b8e810f6e00a405c8e790196008c0398155025a03a40eb8e6d03be022403180bf021e1e043d0818f0aa2429205cc0fd1d1602e473a81d71cda077c04480b71d0202fc087879d1d0a133473d95990eb23a1c1a883551a6e39f2096c0fd1d16075c73681df011202dc7408063017e132427184e90f123a0c7438e85104e0ff429c84690891032e0aa80fd1d1602e473a81d71cda077c05b8e81017e043c03980e706260c3473e8e7706aa078c065818f09b215443a940fd817239d405b8e8105fe04b405c8e7503ae39b41828e7d06aa1e7407e412d8f3a02dc74080b91cea04b417fccc11cf104b60eb8e6d017239d407e8e7b06aa39f409682f780e636ca07ec0b701fa3a02096c0b71d02136c0eb8e6d03be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39b473e8da51ba60a0c0118e7506aa23da011cd5f001339f40358e7500f201fc73f8e850046022c73b8223011a3a0c01280cf2afe39cc0048351006e39b40f280eb1b4a374c0378e79029e4494b12407f80f200240008351006e39b40f2802501d636946e98e8508ee4db403b4079806e39b40f2802501d6034c6d28dd300c2216c8ad876722b23a1403780791cf239fc05c929f05063a2473993ef26ca3a0430582f880f300dc73681e51b4a374c030802501d6216c3b380d5019e03340118cdf00de39e40868e7b06c20db40398e73007a0a0c67c91c71d02120c2b2407384363412037cda50196374a035c351006e39b473e81e5004a03ac06a8da51ba60184a109289050209f47398e891cf23a14007c06b10b6456c3ac87670f7a000c007929900ee099c73f846d0c164a1c740406b804a3a1401b8e6d01d636946e9808b001239dc0a79469213e39fc3b69298806f00dc742403f8a8a152c6134037807e00dc73c403f804a042c54d40379b4a009418a836f021900960358e81007e00942728ce51d0d00960358e811b4a374c01280371cea09f401f807f1cda079473e807300de4cf473b82ef02aa01e43b3876f22661f948ae831d1106182c1598e73221a117a03fce8500d63a0401280371cea0bbc6d28dd304fa008c039816106a201e43b3913304be0994002860b2c3248cc74180df1cfd01e6742806b1d0236946e98025006e39d413e8155017201f473f8461248500fe742807900d63a0401280371cea0bbc6d28dd304fa055403f8e7f007e11dc8e388b1011a0df203fc0c51cee024c03c806b1d0201bc01280371cea0bbc6d28dd304fa05540308073080201fc8ad808d1d06137c074830d1d1602fc30588b101bb118484940bf80d63a040468e8309be00dc73a928711c6183c744407f80d63a0405f8457017e01ac74084df1d06023422d860b00fd0316742807900d63a0401280371cea0bbc6d28dd304fa0554030808b043233349b3915b0c161f4c8b680b91cfe100405f92f527e23a0c7458683053902fe6d28dd3004a00dc73a8461018902e601f847719d501fe03c8025006e39d41778da51ba609f40aa8061115d01e6742860d1d0e009401b8e7505de05546d28dd304fa01e405f8e7d00d63a0403784d109963a2c741809524d101e6011807300fe0582035ce85087e009401b8e7505de36946e9827d02aa01cc4fb80b908da133474580791cee024c18680e900d639b409888c701b904c60f281311cf901e601b8e751b4a374c012827d05de13340aa846d0e9e182c4fb8e8b087e02e410c80791cfa5684062867b0f9e0a72098c02300e6337c0ef81e703b239bc7438e71072e1cfc0dd8567033d0376030913880f300dc73a8219011613346d28dd308da0094177827d02aa018489c8da51ba611b401280371cea0bbc13e81551a1e07941bb4037804a00dc188912c806f3a140368025062a36946e98073006e3a240108289090603a403c81e31d020c7c74581e909d2138c13a8e871d060d440eb8d010a72055c4ec8003104e1dc409840799d12009418a807909463a0203cc60b1b4a374c241802502aa0c7c74584e31d06472c41387712c5900de0128da51ba601cc66f80791d02133406e860b0c5218b43118e8b05e6062401b82831ce639ec3f39137290a0dac35a8e7d06c239b433d87410df20794743875b1d0613842b591c8806f05546d28dd3026200dc003803f007a225c73f8e73104a17fc10d87e523e609220c4cda51ba61d9c897859c81bb01e47408025062a36946e9807326ca39cc01e828302621dbc3f28cfd04de07a49eb40798c5e0622012cda51ba639e40128e8905b201e473a862f01f901e67428e7905b201bc039831b00f213442658e8b1d060c1c04a80e880f339e40128e8919fe39e403c824f1cee0bd474280dd1b4a374c03081db0116456c3de93e306a20c6c16c806f004601cc1808e83012a03a418282f71cf90c0673c8079049e39dc17a8e8501ba36946e980610602076e18d824f1cee086473d8e7905b201bc03c80251d1201cc06381db060a0f9407486c70662025474582b31d061a0c3ea431b849e39dc17a8da51ba639ec74280dd1cf20b6403c80610992139426f84e71d0e3a0c745830119ea079c73643018d06022c9c8424f9b4a374c1278e7b04f239cc7428e7905b201bc03991e3060213941f58cfa849f3a1406e8e7905b201bc03c80731cf60e7c8f1831b0992139426f84e71ce63a1c7418e8b042a02349fa82fd223e0fdc127439f9cf63a1406e8e7905b201bc03c80251d1236946e9806100e639dc04582f522ba1ef488f83c9073e03a426484e50f0e3a1c1fbccf527d239b21cfce77012a24641cf8e82879339dc04580dd1b4a374c0308307060a3a2c73e81db14050e7e31086270d3e3a2c341891c86373a1473c82d900de00947448da51ba601cc8f1946909be39fc741803f01bd0b6674080791b4a374c74280dd08da133416c831b1d050dde1a8883b1cd90bde1aa8cf685b30ddc039809523b639d47408da51ba6009474486c71d163a1417e82f704f239cc66f839f0e7e0b64add8246873f36946e984cd01ba01e425b8fa11cfd0c06180941686ef3a0403c84c91d0a0ddc74184e10f250dde6d28dd308da037418dc81d23950bde6d28dd301ba27c2098c46d19d5037e23b813080f3) (ReplayFast.packedGroup 6 0x162cac3463b876e56b231cc57f26f1009e33d80268c6b1964aa346318b363172316d093098518ae34b869d09ce5232311c3b12991188637e8703178d183602c90f08c0b077c78845bf81e251022d9c56f2121169e2d3847108d2119472c45a78b4e11ec23a8e5c8b4f40fc2408e5484471bb437a82228b4b0c3c13944ed89da549a2d0c675085a1804376872c8b3b1fe41ac456b8b36135a276cbbd0b3614f45d98543174e13b45cc8677219655bc3778b891652135c52443a5874a2324a6145678ce223fa2b2c6650d91155e3529099290113b62768bbc8a730cac8d595ac8a471264919849689db15142a18bd32b162e9a26dc58b25b109be1dc826e89af08144eb4433828e10cc29144d5a90245cc8c944c984d608b2251c6df06b1128637e94d089071c84881447d8b9255da039c3b700e511ce09a8587035d11ae016905688ab09dc85444538b9a1aac30c444f885a4c12226cd930da1112e2c7851e881b2aa458f90f5165a0cd40978929125610343f787e90f8e21b43fa844b0c9619c43358b5116a608dc2e482590e3a36c414695770c360d741ac82f101ee136c0f290bd2285112e20687e90fea52f458f90f5165a0cd459e90cf217a2d4a211c2af0459103658f90f5148a2cb2204c4d12a690e162c28a2a87070e0c1c2830f05c50fe6875835887ef161451643e58e260f2637e9186873f08dc1b6437d90d655da1bbc7031102459440485bb07b90dc6022841b0efa02721b6c70311261cdc43187f306d90dbe352823b10be1fac1b6cd4f0be10d8e2e386d727461a621b0c06b0de6581a1afc8c50e8d0d6e2c883b503a50c7e8608006863b483c34e431b899a229a183c6f506820cfc211403d8ba601ac05d93c3043a015416a803c860318a483642ff885a182217cc40d08ad0bde02b926285b3131c2c584b5098109be1c5937684cf19c42e986030c0201748d242658ce64b3a12fd1f92b420e9a127c3b72c75092608e819e844b04740f5819e8447103422d41e98d3a12e4173412d846e04b41a741e38bc201aa0edc7490be1075e153897c831319c498a805d24f9057e350937e82af055c0af8901031216f4a0941899f4a0a0470f415f91de0a1c13d8e2b0b7a38a20abc1571ed63f642de8fd482af055c0af82791eea16f47ff415f9c2616f47354157a81a3ff204dc6b70135055635d9266829f10e429141318d6e5532096d3990be503f648483a681bf0254270934e819f0ec41f7407386560fb2036c06d00e5032e161920d069103262159632818f10c429186f3260903163c78136817f425c974407d876a01f205cc35b0a5e43b203fc3bf2a0901f6973930b1fae536203cc2a70d3901be01a85e1055e01ae257869c807b02cc06990b7056100de2c28d1e804b160ca7a40238b2202b421c84c4801f1bd43768380801303ec1b8400787720fc2002c4c1215a162c263400389524a72000cd5b000200940858e7905e239f41768e7705e63a2c1778e75019200dc7368da51ba6000c74080050ece34bc29c82ff1d0d0016012810b1cf2000c740800105e239f41778e7519f234aa001c00105e239f41768e7705e63a2c1778e7519c6419a000c025000234746d28003021a0092001c00500021edc74080c7006e39b401280eb01aa034c0668da51ba627a47428e8b099e132c0018e871d0639d42048e7b1a6e39f40039420800b00043db8e81018e00dc736802501d6035406980cd1b4a374c1a880051cea3a1426884cb1d163a0c2049127000f1f349248e88800b3a14001c7b71d0236946e984cf09a23a1c745863b0259000600080051cea000c67180371cda009407580d31b4a374c13991131ce60a0c1438e791d12042c3178e851ce23a0469f88a68007000c00787670f9600dc73681df1cde00040028e751272002473c83a31cee34ac10b8d34800700040028e75127200dc736802501d636946e980612276000c01e87591ce60d440114005800e000449c8005001e1dc441e8025006e39b40ec8e7106be13b401280371cda0764738835f1b4a12046e9400f804a00dc73681d91ce20d7c0758da52482374a002c00f1cf2001c01b8e6d004a03ac06a8da51ba6018442d915b227650fc3b387bd000a01f41308461088a182c22e8e80801f001c0008939001300dc7368025021639c40ec8e8501d636946e9806110b61d9c9204007800200dc736802501d6035406980cd1b4a374c030827d0f9a39e4744810b1d0a39c40ec893910b6456c3b391592532002473f800700061d6412c889702be3a02004c02501d636946e9848100ed000601b8e6d004a03ac06a8da51ba6018473e81e5000239e474280091cea0d54a10828125123a240078e72801300dc7368da51ba600940008e79021639c40048e7d222239cc6db8da51ba64444739803d004a03f401b8e6d1d0a07940758061050e4624b0e8e89044a39dc316836322da33b2000c0091b4a374c000828304fa01bc739821b1ce9000601280eb1b4a374c01b8e6d1cfa079400094211ce900060048da51ba6000401e8e730047086c012800b81a609b2000c0371cda39f40f28da51ba6018401280eb2276002473e80371cda0094069808b0002002c73b80231ce60874037806b0ece44cc03a94851ce901d61aa825e80df00940698da51ba609f41368e7480d700940758da500ea374a011c009006e)) (q (ReplayFast.packedGroup 6 0x108413586331a3d114617c8d0f220e1af435f80210c9603a4040842b093110ce228823f2cb61bdc2198a449a47403401a4d1f8e1226d45b34d1d8d7a16c268cc3151039345e35b86c8870347d41c04cfd902233f2687c54b1a1a196ca964d0d8a8a2bd2682c3d107a603a217cc33d220e1af45e7872505f22f3c010864b1a0a55b41358d078b1e3404290851f084a1db2680c58f0a0634044da4d058042163c2ed42f98e120be2680c76d0872149a2edc5dd0bb533ee2d881f70aed176e37985db0eda1482675c58b28ae15c4051885a903b0b8440e82e485ef12fc17b84c2979f33ec675865b179d33fe024912a99fb45c41ed4cfb8cbe19642a68af899f30cf41e594052989033e1e580ce86830d04aeb4cf78a8a2c0a67ac18b183d33ce1d995ea940f52fc8be8a0694db160c2c28a6c99df06b41654ced8b320cd438986fd2bbe337c45c88bd0bd24aaa5e7cbcf18a933ae2a58aea99cb1a84ad846318b3218c2671c3bb19c302c42c981ce99bf166479c4cdd8b32275a66cd61d1d35333609a90fa99870b9484a881c99830cf40fd81f701860e2265fd3410711234e11a88d2997b0edc3f34c6d8caa31b243ac85d10ea560a65bc9b50a4132162c28a4c98ef034c8414bd397a62aea4aed53b272e08bc097895c97a708ec554495d939225747bf4bbd8776465a5d9c54518c114960fa94cc8a1708d4a40831710ca1f242854017802e1492400c0171001091600b824490e3005c438485b802e216a306c0170c191db600b876c8c47005c31147d3802e1f4a315c0170c55113600b844c874b005c1d2431d802e0c72183c017060d037e00b80de863f005c18f4155802e05525d3c0171a092e6600b957e9713005c69d49b9802e26e25b3c0172aad265e00b89969653005c6dd4a9b802e53f2348c0170d21082600b820894bf005ca044a49802e31da522c017295926be00b89ae945b005ca614a2b802e5322501c01725c927f600b946293f7005c8f149f7802e4cf24f8c017268d27a600b935293c3005c8f049c5802e4ada4dec01724d126de00b90c081d3005c0744035802e00d24dac01720b5268600b905c930321a4abb497d91de4b424a4c18325e524e611b85c9066a1f5c7b149358d4a1a845aa492b877243920e1c0570385247632d864d15e12406383891d0dde240248ec017095e174c34e82af2c0e245c85b839d0876109c4cb4917802e581c0ce92ed095e0e8c18e869b24d2028ca2b4915854e321403c40e1876a03849854901802e242446e85d321ae240401e4909876a4382480c06b08760abc1cc887080df005cb03819d00dd23fe47786f891e3162497f48ef802e483a46dc0a510050486151859301620484202840f0989048600b83b50d2200d41d1812091931094225476ba33a1daa463c277198d22ee7148e1d04ee38ea458c589260d22be1da943a91530eec17047a1866a1e82453c5c90259227e7de86151f85225ea1386f325d908361068efa912b0abc1d6488580b6555241dc6f50de21bdc3229569136d20de32595f2905710dc2c794528d0f1aa4863450b8ca241321bad31b0d0d0c26026808284c7098c0d381a51dc5098e00081a31d49091604894d281e303c475f80ff1d7503c607880f32015086e073845680d3013c10d882b0106034c06a936500d20c24921883a80d301a4027821b04c620ac0058083019a034c9b288370c66092c314883b0e4a0dd41228797084e52b401a87e12aae04ac0bd913727f50dd61ba88710a1520de027882b0106034c9b2821b001620dc027882b0106034c9b2821b2381075649a800d03a9220e0ec81e51f0d21f6043808d1d3120e60449150905f0ecc1d34525a0b61492415c82b105e086c41d821b107120ae339882a85bb16542dd82dc90e31be442dc5090a0e00d241dc04f04961744b0f4839a7e652ac36748378436412c1254835808249fa417c21b009e10b4125482b809e47f23cdc6750f35209628d8f0489c701e427192d0903b015412548178bc20a9434c480387660a9c17240fd81fa0eba03ac1e506aa44a403a48018126523a3ffc46d28e11ea62e482370f511f9e384922c8fcb0ec41d342258bde0892005c00b01051f86034804d2c951f5627486cc8fa752b4aec47d1883e18f23e7cad90a962b323e6c6fb23ca27623e1c6d1098604143dc47c1854e25c23dfcb670b0a4baa3ddc6a5062e08d40ed47b98986496425f47b7ab262dd43518cb68f5319442f947a7946a1bcc97b47a58e2a16643a343f987f20f722adc6ff0ab51e8638990fa839307241484043808645343dc479d8dfa43123cdc42d24f91e5e08385588f271c3c32a87288f0703cc3c1451d8a3a0f7200fc031003e052a3c3c7870cb6197c60f47879dde2b8a3c1c4cb0f2d06be2c081af0f5e1eac86190d329691dfe3808703171d1a0e11b86828efb160c52f47739e9e3cf47a58f0d113e37e23b7cc2d0d5630ba092c1251a291db609f81470069114e38a84528ed70bbc999407585f601d23aac71713011d4e2c489488e9f161c96a47498b0a4b020c3c1e1030d1bee26993aa84471b9c11145b58b1e16d2356c0ed2c41072e19581ca844b162496d41b7836e089234fc0871d210b0603482c08d271384adf4691876a5722341c6a12af11346268959684ab076412a46618d424e1a324c70310e118fe352948a8c7b) (q (ReplayFast.packedGroup 6 0x33be677848508f211fc72c4cef99de11ec23a8e6899df396c240904499b300c421e4ccd8d6e58f466c8f3e9917424c9a692f0990b321471144c58b1e1312642cfe708da3faa5e7d0930c4e4bc25cec6990d36025447742f585ea0bf471a4b7388f611c480d417f82fe0fba1bac375285d151e37986ef0a8d2d86a2694428aff161c2bf8a948c2340a47f88611206524b64968728909b362c50284370b1e57142638055002e213405980d5096a42e25a4ca1b0afe285a54ccbcf184d1f3e39a9193062e08cc6774027804e1f3c2a28c008f9f1f3c54c802716924f642ed47cf95321cd40138727169231bc4d08b0b0f9d2d262a7857d0b0a2d24529932319092d26ab9905095332a640138b509533009c54c90510ce6347254cc02702ba151425086a117f92a062c18cf4804f009c5408a9909da1c4c0ae8729066a43ec097889b0fd654ec117805f16924ba45b08b73004e2a0454c84ed0e260574394889b0fd654ec117833521f604bc5a492e914412dceb048afc96c3009c276833502ba1c4c87d812f15321ca444d87eb1abd2d262a58d8b16c12a660138a81169213b419a815d0e2643ec097937100be322c54c8b73173a462c15e83e4991705745e0854b16c203242a78b549693009c623802715022d240ae8bc109d92a06389802702ba333439488a51022226c3d684ed26e208bc6458a8121ba462c1de831507660ba404b80af0e92060c9fd8a2b0dea548a540c0271b3a322c51a854b1501333601384ed1b3a322c51a83350e2605746668a689917009c27683351b3a1c4c0ae872921f6226c3f5950f1b7604d46454dbb95321c4c0ae872911361fac2768db79af62882666cccd185d36ce9ee82e89b5b1b7428c4d9d804e1c4c0ae8d9d0e52226c45287eb102225742764da59b1610dc4268243002d36760138545187135162e5906b1a8a50ba6c9c5cd0d5655da6adc7130e52226c3f59397025e356c9b840278e26009c0ae8729114a204444c9061140d09260a283b3203e09243b64d878b0a5112680c585147928d6502884d1a0228d26c2d6190925009e829803f26461ff433185032122009a124c34305460eb414c82489917322c6bd8afc8c7b109c31e4d7d8fd613b46bdc2372a7535d684885ee9abf54ec6adc22f1b1534d6a9d8d35272d0bfe33982fe9a9b09645cb4d4780921cfa549ca930b5e08d458e4d45845e104c3464d3b8d46547269ac22f025e362a660c45b0816147a41ac3d3198108361db820c863703cc41a40f581ea0c6a48ac3b312292096202882496530354594487d8baa34d21b9c08910f904961b981248b6b140c2da40b98e2e02e227dc11909f50afe38182be88ab0bbc22a43df8d420f7a692c58527a90e961cd83a483b71a940ed440985e610225c4c08f1711265e6e389968faf1c0c3eb4d0fa07654225decc1129bd26e68b089b89653036c5944a9ba0762a6a346cbbd0d1a46822dfc0870b7d33d62c28a8098df160c5fa4bcf8b0e29825cec585153105fe0bf811b1a292d462a5854517e12cd62a595129343152c5bf49358b06161453f411b8302046c0bf491d877e2ada465c54b29c120ee0cd883b0aea1bdc7eb483b833615da41bc9e1059a0a62343c5ef0ae91966375883a8a8316648f745398a72086e326865b15c90576325821b0a820574465866282bb15040ae430780aa0c1a2edc5830b0a293a2aac555166a1a8459c45558d461a946074547aa7226822a0c21b275a086c3258d0f08a310ac33193231a49086e10d891d08a1086e10d952088a3086c2284269969e08cc576421b8a82086c2c891010cb1086e32580050a8219642a383b30042163c2ed821b0dde1bdc28185050a023404a3382a304d20a64797421b8b1e0ecc010864b0a3e148480684250eda28b415183a705320f5410d85548cb3192c2a08de10a9e197c02f85470d0e19623c3c8ab20c252741df85bb24291a1e37e8787077e1a1c32d818b14291a1e67a8a708cb300145f4865b0cb1197e49a8b510d4631ba16dc2db0d9d151e6548541979e001493c822f106e15042a38c1917c62e745758d3b066a35144b345478cbe151a2a0cbcf0c9620dc93c822f000a15342a086c9261e2f943438b9e9a8b09fc69fc7e90fea42d269dcbe32a762e7269bc57b27a520de41b8d368a8f151c57a4d37979e49e443c805d27b2192c38393d307624ad48d2956521621f941e78ec08cb30014565865915a534d621386009a671744a05840128cd34c62c18585147d34be21b86009a5741843aa4d25a15a1242686c0e325912bbe2a58d0c8703174c227415d8a96151463d865515e90016577800502b90c1e05991632b81001622786ed0de6192c216927d05fe4eb401083070e0e1264248806907024e4c00282db0d9e139cad04d1f9b6a1b2265dc6f51975347621b90791469232e46586c885b30b64a4984c0940718242138a02997755943014c6d82fa1e5c0bd4aef82ba1c9c76b891d8042192c415c429086e20ac30085d78bae1db231ac0d501ca0842319c5e90fd914e6622865515c505760ae86330a8a14e2319c5451606195464e45398e4e193465d44518c6a247431a8c6d15dd10ce068953685f30edc29c415d85f2057421981fd1a3a5532219c2f91a1e553435b85ef0cc509ae0bc83670301057617c8d0f0042192c883845102ba10cc69984912bde) (ReplayFast.packedGroup 6 0x164cb14832b236a0e8c21a431f846e13b2053c11b014e017a0e8d44b0d320abc01a410d895e4c2a053c11b041641d424e83b9063e0f3c0e880d5014e0cbc08689af02e63f120e8c3cf093a29240aa81d0863f164c1dc873f0dd6001cb07832f032241d424e815503a20c7a3e1c0332a2118ce4d086908a9b1a945a4437787c21024843421b8dfe1a9411d906882371534013821b0d6e441c08d421b8236196c32680210c961534013821b0c662b543e18a25066a0efc1bb4a2599da2a423e1ca471bba2f0a319c58b095e245c3e143778abe0814319837692d712a434d43e587660a9ca0181d70bbe023c0578a2d153637245c443a5874a0eaa08dc11b2a1e289408d870d0e522264452906107ca28a228ec1d71cc202bc51643e58a9a1c3439488a310b22264830889b0fd61eb41f28a630a3a152c10292c323160efc1e18dd1210e25ac731942894c72264830854b14f64f145274a398dea1f521f2c02707ca1664a148e55117128a62a685e51022009c15383b3145228e41028d2507c20d0c68c4a3994724f145214a298a962e3a512c54d0236361c01348eba97e375ca4e47d78b921f5a2f3c2a71ba90f966148bdb2c12298a08dc11b0b1e15343868729114a204444d884b0fd6226401386ff11d60f946d384a1144a28a42158663279e126c5609371066a179c3ae4ac1a7822cca514c54d0e5222944088a251b4e128444c86ff14521e849b88335025e179c3ae84ef24a528a62a78b2c944b2c6c57b8a2487cb163c1f2802691d7163c5e08bc524020f964758501216e581c7398439033a23ba08dcbbd0a9a1c3439488a51022226c3f583e502362b045148af72c12030459f4a29945228bc5128ced877e33b257bc0c11639046e013858b095e42dc26187b9020a040c08d86d093430abc54d411b8e4e0e4c08d48978b2a225a1f2c6a517820f922a6c54d0c9657cc654854d134215340ae864b095e162c368832f0f7126860ae865b0c96179468b8aaf15ee39221f2cd3107ca26826c3c58b11d6245a2a6d1850a9a361c1db8db71141395e1db8db78656396a2a6c54d09da36dc8c2889b0fd6395cb048d7b19522bf272bc54b19522fe26dbc54d14b213b48c2889b0fd636da3ead4290faa4f0248bc4af00f22454379891686530a9caf684e306522922608c5851821369e2be8585145d30462be8a529583152c597454d95821adc9658ac10d6e55342a68ca9178230422a6cac10bb21adca13954d230a226c9008bc5163e15346548b209583361c1db8da70fce0cac5608e5726e239d611794029caf0cac8c2889920c2395c73a4e779132418472b4e758a962fca560c3b71b4e0cac8c2889920c222844368e751cae17945e18ac10b9255dc35482a7102e207273ace571705369e86b86e90dce39ca6c3d18511361bfc2f28da7110239d46c386889ceb32a46984da7a30a226c3f585e50d4a39d46d393711af64e5ca22813519522aaa6d3cda7144d39d63528ca90a962c82739d42725da39c635493b29b4f2a9458d8da7026a32a4597451d840a1472737c59b150939b6354847c9cd7126c9e044238686108a734c2591791399619e8e609cc7153c2044e61abda43e4a0145ed826a0d3c2f691829c0b0c543b04dc1957e2c8ca408bba9b570cd49cb835d025e36aa480c1350f39232646e89008fff1724702447d8ca211f2211c5e10845177613e87fe867f177419f45df8bbe3702281c503119113ee03184fa99d7033467541218126048249cc703127120e60ef88388fff13343ff43a581220e925c4c105171139761c583cb00e5396e96586a919c9033e1c580ce9cb33f5c2d84e57aaa250a272ac3bd1ca71aa467946d78dae0f22727d399253539263268ac513862b52557caaf0c9a2ac2721c1730a4d2ef63938f6117822ef2003c20b000d38f61138698896312c42f74e39876226dc52483ec9c3f024404a85748fab1aa4b0644c99e4a387c70d437f93c653149b7934106fd0cfe19f84c883031f542d8411b891e060408d879e908b04d442296089c6f126c9784e358a9e539a0f4c3b3054e07a2719c18102fa07b40b04cbf997e4fea717d29529e21a12716c64b259e0572715d5a716e1389e0b784969c4b1aa40af4e21a5ea4fc434d4e1f9e4a389413b8e389c2f0b14ace95049c235864708487590ea50ba709c299033d38466da869a9c0f19b43674e058e3a096432895f92901329619286cc979f2d8c29e8b6c8cd319a45e74b49846a256a4c0c6510b9657dc4c048f197f614f4601471f8e3e300c38d8c148e3f1c7438f8ca4909b23c44264af7969216042c38af69c072bbc584853d15fd3806325927d02b92a862c28aa0989331242914dfd8dfe48726fccca50a7a32426fbd595016537d60aa86989be3025406687b89bd337a424e4def806a12cc18e47118e221c3c64e46d78dae256a6f6c5c90c3137a637995da9b0b361425f4de78dfa1e1e2af87869bcb434435595f7117937762cc84d69bb710acafa4dd78b2a1aa444b4dd5874e0f546e9c3a703ea0eb26e8cecb185109d60738274950714fc5414dcfa96249926e6c1990b1a141c25985769b93039caa04dc78b92185c4ab85f0856f0adc90d459d8e321d142ce88be8aff15fc64385811505256e37f895a9b8312b434e4dbb89c21a6a6ced5530ae5357e794901906aa3faa67ac3030ef5)))) (q (q (ReplayFast.packedGroup 6 0x195419593711b2608bc12b4269844a306c1108c5f0ce257ca133c22127b2317a112c22118be011463082250d521aac63189710f820a4c5a7826718ca4f645378aed04661e4c18b889b114a1f643f5881105860d3c0d4919284cf1f041338970844b08948638be5008a09341108c5f04d231949ec80050a1a29bc394889b0fd60d3c097813518a22134464863084d3088462f8225218e525c5f24225808a093411782250e8a506c462831510220f741348f7f040a29ba112c3bd077e2f9414a83d9045e088462f9317067a088462f8c6527b20014286918514de226c3d68225076609a2112c5950442317c1d481830c6211cc464822518a10a561df8be5008a09341108c5f292e31949ec8005231629ba12bd40318c50886022824d18c217241108c630d561a8457682370ca217c443a83751b8e2174432829313b2219c3e4881f104e364c30c915f0ee22f9412b825313c60a5c60d83170f761ab414842218bca0114630829518ca19345e08b4f054e0ecc126822118361ca4452881111361fac42f89a515da08dc3d48d7b22d2104c5f28333158e3a54730930328f6291a14acaed046e1c141108c1b052a2d3c1d987e721ae43946288c5d0c6229bcac28205026a2f940d7833d12910a560228c610ca2172435284d50f760e7c0d6857b262229ba121c3bd17850886576804518c219441108c65014e2f04b308b4e84430ec42f28703008a31844d2923d0af604842ab8b4e82430ec4153832b03962074110834306510116121812118be011435486b718c60a54632870d02ba3afc8318729077a226c43b95830526151e19e882e852b120c60d8b9f0242317c02286a915da08dc863955b17c9090e0908c5f008a1aa45a78b9f0476090c5f290c71836029c2418c648487090c576426d800a2f02121cb4f173e048462f86a51616556c63241218cca2e7c13687250ba21c1c4d28295169e180cae68601048634cc43e8de11c92280c628887116ce49ac09593fd214e0d940908a6f0c6216a477e429584da0acc731426d97ca011435b86bf0cca21e493c822f052a57345cf826d1a661c84632815d26e10a5602286b718c62d3c351927910f2017433286bd0ba21c1c4d2805f14de109c6f08a2d08ae31442c385470df21c847518c64808b0114b1e8f3f21260a543328e9b2096587214ac2950cb6011214ac0450bb258f48498fc8808b2bb45cf829518be318c2e586a1046e13fc0228c6489ff0574a634045aab6011214ac0450e4a174433292790c8208bc12886cf2a620c54632815d232901162b28b9f17ca0cd46318c5f1d7e1a8411b8c650e3219ac0228c1b12ce0efc3308b4d2b0a09fc702404598be3afc6328be50e322e7c11b8c630d42172c19a87031346267caf88b4f2a921fbc3f488410fb61d741d8954f058a0b2c14a804509fe317476ac58b247938162db83f88cb72bb46328c5f0cb63b545a7870d102e3b6c33c95f1183633cc15383b3077a381440e4edb9daa026c5a74ed58cb62f045cf4ba38dfe1c0c5d14ed1820e16b2766c3b3054e3cba120c243048200d2765ca2d075d241648283ae88d719c42354455842a115413b8f128b5f2a4c2d78b9504662d12760c66b19993afe05380269d7700140564ea382ba128274fd3d9048d3a662c18bfa8d1b26f4366455b8d421bfc2ad956b1126104c117887b0d193a5e97986f500f13a4e1d985d30f820a9ca6e85df153628b418985e69d2308ec93b488b8e06222a747c89b1132212c83087d48c4f189c9a64e17862e385a745d47f06021b3266cc01b19b13a26391872e9d0f03b48d84825904a124a742c00520c53a0e34a86c48c8b19b43224e81877a01ca73fc59b150d098e1318f4304c64dd476a4e7d938a0ba273dd36f2b460e9a737c5991cdd280eae680350486280a73cc58b2a3d1b4e2cd86d2958312bca7145d7a14a2b02205d25d2c32116c2058570818f19ccb0080c70852175a739c6ab0d4654ca731c72510f2199493c8d3300ba57fa369c71721a2574c369462b8446443c30044df89be18aa72dc59918cd3926213843b14892ebe3808703175d379e15395ed1a4a0ef446291749bbb324409a8a9e9baf1d7c6c24cf98b0a288a1bfc37f0e4a33e26e8c58315fd36de09a8afe96c72d8c09a8a3685731a9415c48c38afa230a6d3c2372ad5361e29e854915d922162c88149110a513a68cc583176933b62c18c30977b1a945de4bc3867a57b25dec23b12b52ecea548bb49713163c25f4b498146131a57bd2ed284e01acb03843303ee200224ac4951fa50ae611d82b887ef160c1fb4aef8b0a15f42a28a8485731bfc15c49af8b0626ba560d1310f712abe086805e952717945494a91a7ba131a53dc54f1765298e15196429493038c07286c4948f0ecc15389171e5d14e6ab584ec815b14e408d85e5145202c41dd8f7f015a46aa514c04920f514e605380271452192c010811b076a14e479f86b7199a50b4a2586cf144a44ac1ea86328a73029c32d864d0bca2abc29c8ad50d4a379a0acc3b5252605643194a298236029c013810d0e4e0e4c2d48a291b4241ca0acc425095a0562514d4d5178248122c9c051087902b62c980ad29dd28962c980ad29d526be2be8c28821b164c1da94cf02190ae644682b912b526860a4958e91ff26d447f43cf95de2c2c59a40a78236082c08d80a70162) (q (ReplayFast.packedGroup 6 0x266c04e455f9ede16f47f540f58a6603d216bc5c31fd50b2e2e18f6e82cb14cc0b28f22852310cc070420dac063fa2070cfeb006f16e47f64025804a0d4407082b3006e15ec1da8aaf05ae55f4056820c804b009401b80e105662abc95e4025804a157c01b40258ca600920edd1732901009646182cb004a076c4d780e1006e0684148957a8ca7439c01b42cb806e00148738024852308cc39a83170ca61ca43c986db29121fbc3e387db2a160a4416282cb27c600e47434653862e08cc39a889b114a1f643f587c90595160e9dc948083b700dc0ed855f81c20c8e1598aae83b7230c07082b303b6091c16bd3d9006d076e01b83b90af6076c106d23d0049076eabd80e104660acc01b87452afa38b49b88245257903860ed80e1004a00dc32994870e8a55f2070c037033215ec01b865301c20ee4670820d05ae157c191829f0869157e06f935685af038401b857b20ee15ca070c1db0ca6038401b83bb0abe160c330802519da1afc5fd8d19021a066498082d719251afe0ed86610ca633b435f855e8cc3076c329855f01c219823a2c7350ef1198601b83bb0af61d1439a868916690b5e670812f0cc208049cb822f0fd63dfc40482d68ef355ec58588c28e8b08bc6a38f7e8abf00dc9ec855d0e89038601b855f27b203843a2c583191903862af8ced01c21afe68c8025006e0eec0cc9301115e338409783bd04020f7440487eb069e08dc6e840e18abe00946768021006e0eec74c81992602338409782011a324e5c3f5880907ba0f841de83152c2203847bf86f70dd61bc41a284ab0c19157e01b857b02ba157c4d7865b816212bc261455f800a00dc9ec80ad0abe31ba329c037155e2d6a2edc00511710fde39190da83b71c1401b857b03b626c401b90e116b5076e1da80378af6076c3a289e5023600dc38285db25b20fda2edc1db0e8a279408d80371d3a1afc35485db0ca61df41df877911d62a0435589350cd61b2c18a83db10121facaa48d308ca7076c3a289e5023600dc2bd923d0cb6194c0ed874513ca046c01b86bf0d52438c53685db1af619743f78d8910c62a04a408ec112691afe0ed874513ca046c01b857b0d7e54643be46bf83b6176ca5f877907ee0ecc0ed874513ca046c35f80368ef3231440881db0bb601fc32947458e8a1c1c69b474583b63a743a280371192009a3a2c1db0bb61df41df8d31066a1afc32985eb0e891afe2bd923c83b71de44f2857b03b648f401b86bf1a611de62bd81db27151afe653865283b734c43a287790d7e24d43298317046620ac4f285c90ca252040ed88650fe61f26a44834f06721f22415c6bf126a194c420889b1055210635f89350ca61de411983170e6a1f643f582cb29120d3c19c87c9114a20ae3c99497006d1f2640891930b063d0235fc6bf0ef30ec43be46bf8d7e1d161d983f68d7f194c39286bf1a621cd44f28b0b006e248418b836f0f8a2024a8583db04a20ef49e346bf85664eb4731465b877234c22f6d2b12802216a15fd3fd077a062a132cdf92a1e099454f8585057d156e0298df6857f2f445bb85ed189a099454f855b1bba196c0dac2bf036a1ebc3d98ec72186203c1a782bd07c1196e1328a9f0bda0814626455b962e17b46268265153e2ddc2ad82052325156e5bb8bd1046620243f5834f025e163c5e28cb5086e149a132cbd10cb61afc2ad85ed189a1de45bb874505263a7c1328cb504360c5c58b47458ef22ddc3a28caf0b321c0c35f855b27b232d4352823b0f9222ac39b86a921a61fcc34d88278692126c5a547c98e061a9411d87371f1e54ca3bcc745195e16642ad83b50bda313450493d9054e32d458b82372b0a305474a87790d7205544f088da8ef3156c3a28caf0b3217b462693d9196a2c5c11b9585182a0cf497981951412196c512897c8d2748d4349869a8e8b04342ad46bf8ab615f40868cae8cb731cc32d455b80be32e42088c910b0641cc3838049196a172c21a855b0526192c8bb815e8cb71044648464d853e0b92320c19d1bdd18ae33995f28bdb32a46fc45d9908636b20ddc05f236a06ec9e943118c520c449b2456794b604d45fd45658dfe2eba258d02f1c9611b4814432f8aa216a2122c00f00bd083e5b18b2a819f083c122400fa98a278c156800f0d2a12c4366832f048a033a258c4a9001f0f2c13783b113c60abc19e963d1cf60f2c258838b001d12c61d889e3067a0ab44ed94c507961a5c35c837f033626dc1f889c528ad0dfe1e5838b06fd0fbe1c583ee80bb017426043ef87624e2c2e989e3055a0abc19e89db2cc253141e5920707de0cbc0f581bb02aa38e49a580df09620dfa1e2d631078a2f349958b2a878b2c4c5e68b7486eb515c852432997d225a429e882b17c50a560fe89f684d31cdc7c783c883d3174c0f480ba84cf1c641ac92c521d9095e18b823312cd09362e886670e42519ca4280e70622115c8384225907e1fac77082218b0e17b2022cb9f15da095c5a782251836088462f8045049a1c1c3818c6107624f4c2bd826718ca159c3388be50c56595c19a825925d21fa483090d30fea0d641e287e718a2162c31885a918ba3b7c73987431ff21de47ff4267844a306c12b8b4f0466099c537804518c21e4c44d87eb069e32a409a8c5084af089460d82571cba2f9212bc26918ca089460d8aed008a31843c988a110da) (ReplayFast.packedGroup 6 0x24c06a810501461b44366803505ee0abc66741e1a8ae1ba498592b1033a02a42c5870501261ee425f80d301aa041405186d103c258f4157820d0069078636886cd0e120ac40198ccf087902a62c583b303da078441d873f0092085c17482e101522004366421783c2162c1d9873f271607b410b82d528ad085e02486eb07664e7c172882f01521a32106c7d10cf107fe1bc82e283ef22e457941e183da0ecc2c5856f094e07dc39f83b30dd601247eb93fb075a27dc05481e083ef07b425584a70ade02541d9802f00360d144cb8fd7075a27dc4f080a905d2162c9c5947a83db162c70f89170bde162c1d994cf0ae107861d982e505d2131c1518b98834f126c85c418d83060ef49fe415b84b200da09dc131199904a639190ca82272a342228a76821f56cc89589fa81f3168c61e40838e1e24b430c404d8e6619dc041801b009a34540bd40f381560b92076d5fb1c9501e625b807881c321f412640bf8e0602fa06ec58d0cb5031618b83bf2835027e244910e813b2afc11a8b2280ef0db429c404b94460cd467c8a0d2a560f0457f404789ce124201dd0270c2100de0238e230022118407a8ef100763fac07c80770ee220f4009820c80233fac0098fe900223f940238e2323da1d9c3b488130096517c2cc8fec8023004420084571fd6139401b4047802203b47f5801100263fa407a8ef11fca011c23a8517103215443a240118022027c7f382d71ede004c7f480f51de23fac0b48e23190a00ec07c809c80233fac7f3809f05ae3dbc00881691c4611c407a8ef100760a440f682110a5214c40098fe907fa019c0468d6d018a03e47f280770a8a14f43b38769225e1dd4890962301ba058498c801b021e3d343a6813b0636173c19b8eb30eba223c25e93cd0fd21fdca8f8dab17f64f8492940dd9fce027c16b8f6f002205a4711847101ea3bc401d80f900ee1d9c3b48775102603147f2829103da08446b7815b01ba3acc25e8057279a0f8c03940dd85ae3dbc04f81ed1fce004c7f480f51de20c6c7a691b30df500460d080dd00223aca06ec0f505ae3dbc7f380dd1c4611c4778803b034206e47a681131fd603e403b8769224214f409b40dd85ae3dbc0b4809f9fce3c8c2998f2300263fa47f3809f01ba276206fc4e92b4103762348fea813f03d4778811100263fa41fe84d30522207c411882d213e127c04f860527ce3fb47a68fe3012226f41d193b6818b004c7f491ed01f20aaa025c82d065e517a018ccfb0b51004e07080c51d6603d477880310026145c0254031818a3acc07a8ef1008e012a009c0f51de2004c7a680c51d6603747b780f30f4645b43c78031009712e47f240318522037c01880f51de2004c7a68113018a3acc91b81a10096388c8f68fea80970254025875f053e12ac51690a681e707c414880df0062154407a8ef100263d34089818f031a07840d08fe3079a0842018c0131e9a031475980f51de20a4425c8fe5008e145c06e8f6f01be00c48568fe71fd6261c40a881b225e1dc484291ed1e4605a471140dd8226068ca2a9210806319ec07a8ef1018a3acc25c8fe50a2e011c0098f4d0226025414882eb055a3f6c01881370f161f2c93980f305363f8c1098217056626f47ce897121dd00c607a8ef10026031475981a1055a3f6c25c8fe50a2e025425d9633095a00c437a8a2d2b6e012c05780551fba3e7470c82b5155500c607192f30bad004e0628eb3012a0a441848fed09c207dc074801303423ccc017801b006204a405985b32bda0a7c1d989bd060a0a8440e40139fd6031475983091fda138425c8fe508ea03d47788517008e07dc148809501d203747918111246e1e2c3c887cb225e206c8428fe713da106c00980f38cf60bac156829d1fb503760628eb306123fb44e981b905ae3dba062c0f51de203740628f6e81db0a4466d40dd81ea3bc47f58011034e3d340ff8036818b06a4008409da3d601da008cfeb01e603d47788041013a3f9423a851729460dc43bb8011018902767f580f51de201041488653080203747f484cb013a1184240847f1c463fbc02887850b72567c7f640dd8ca6037414882cb01ea3bc402080ec8ca73fac07a8ef100823f9c23486528abf4d7c6ff87948597336c7114165966a2eca0b1cc370ca230d2076c6ad01da46e207acfeb0b863dbc0b18f231fd60c247f682cb1fca0594230855f1fce14cc330848f1c4603d48ee8551213e18147a6856f0f9a3fa2330c55f02ca3fac2e18e271edd157e7f585c31ede0c244398fec861316e47f542cb9fd600dc16b8f6f02de0b2c7f541c7838e48f20dbc3351a7e4e5a0b2c1651fca0a440db8feb06120b2e2d485511c4647b43b3881328be3fa427091a7296216c20dbcfed02ca3f942af816f02c6388c791847b0a5e01120b2c29100b60b2c7f381651fda14b43304165836e3b5c1658fe71fd611a402281650a663c8c0b18e891b9d198602284710d7d0b2e02d81b71ade4864165879f221e174493587211dad0b2e0db805b27b248620dbc2cb1fce06dc2008feb0cc216e492a8fec836f3fac1658fe711ce1d1207ad1dd01ea427c7b78605036e3d32165cfeb08d2198402285331e46058c16546618856239c7f586610e8a3f9a330c42b1fd610fc24985c30cc11d162e185b91ede42bc7f646bf8106388a330c16f1edd194e266809d81e6))) (q (ReplayFast.packedGroup 6 0x16146c38aeb05aa1d944ad83bd00e62f4a16ac6a5197a2aa2134c6fd04d10b2e1488af285571a846a242a1853a0a84325867127b22fbc8c2854b113622645f187eb109641843d3822f0bf617fc1a4834f11ce1b840978be70faa2132150c32900890a7615082ab14e20ed4b2c829c855700441558be919520b2c60f42ab855643d463842ab855632a460f89a9135a26ac3868005230a226445188a520c22164408801118ce15f4a148e5b09421aa43a3865f28960ef41e183770402081453883b5134218ca15ac2b504050b2e72d84d6856b1aec65242ab85560a72158d47b033d0aae1d9965905430a6c62a429d852231c214dc53d00890a462a2804484c320bc12fc2cd0da1024e6e483b304be407c049425591ba3a4a126c259045701cc2d28036845334145e14217804a2232070c66b01c249e210ac3bd0a8d080e1d985e683ff19ac68b41f78e36195ca7d41f18ca252044ab8d9283db004490041e387660c9432641e190fa280a0e1c005230906962c78da4834700446ba41878ba65802087c4311c0103b600885a881b3003c05340a988fa255ca1540a38d56364cae994be812720dc365406dab6a180a02bc6a31d45012e19e8cbe8077159c5c5401385a64692008c0a90b1600445578247256a1c1c9c588c91b5e004c70f85ef0d0e15c4959839b0dde17fc0368d33042d004e2c5801101522abc123938b00264acc2ff91df0da1004e2c5801101522abc123870727a623248868095094e16cc67480570cca19c400984330b6234340494013804e51d401d839304ca012c12c801280af015c6968904812734148514057843a0782008c0571192162c02b93d924f202a400880930bde085a049d2790ade028a025c02717c2305c5c58b3b14b61c0c18b82051a7649ba01dc02715b22c6455a8ac90d46012a008c58b00ae1c1c9e98093004e0bfc93c868703460e4c13280ed00e2004437986ed0baa061ca12959f006e00ec0d285f916322bcc3558466802349e42c5870727a6009c34381a304ca0e4c17f860325ee181c213843b2b3e043cab181a50022416413985a501b23b2a0d2c279113d043e03883010d8e00dca088b6115e503b602b92790126162c38393d3004e1a1c0d1826507264e2c17f80a9021e479c31e844d2b3e3a2c0d2860708763b440e180ed243e3b2ca2b84a723f1069638393d3030e17e454880ec8347162c38393d329f2061ca98410f8b161a1c02b870727a6024c01382ff27b249e41c98265021e102c0d280570b161c1c9e9809307260bfc93c81a30c0638bc30341a59c1637ec6ec8e41034a044a0d1c2ff24f2162c6c6870727a6009c13286f30dda061ca128037007617e4263410f80ae49e42c5870727a6009c13293d901521d7c0878dfa830f487c85f410f8152015c9ec875f1c16162c17f92790816390408981a30ab6377a049c58b00ae4f6493c80a9042e015c0c3843b0c7a162c8f38093067a0d449c5870727a60bfc93c80a9094e17bc97a85b309721654674905708d6192c2fc8e2f0df2043c1de839501be0da41bd8d050d9a00dc075928d03c607b47e88f451ebe3aa412a8f1c83db09e494481f705fa12c20f1ce411bd637ec72282f5099a20e2087cecb23f21b34219810e830f015c31e858b23ce4e2c93c92b30c0e131c25385ef0b661bb441a95951a0a03a485f91cf2145024e02b92790152024c0c341aba1a2574c229418780ae4f6493c80a90147162c10b4093a6de1c1c79585ef0b6633a485183d103fd01eeb178ab7154a08ec56940578126028c02b84a70bde16c42c580930146015c2f784ab0b6607b49e98ce9094e02a402f81ab01c607f40fd81f12256428c1d780270de21bd41a1877b0da21b34362866b07260f1403d875f16b901ee00981e300f651147a28fb91f523ec40c38ea880f70e1c03d87e116b9078e7c08f5f1eee3c547bc8ea106aa09dc3b540578152024c051805f00ae06ae2c58df0833b3ee43a08fbe8337511403dc2050b5d015e2c584c30152024c051805f0f72041436686d1042e18a402b8571280233aa02bc58b098612fc02b80930152028c02f87b9020a1b3436882170c5217b40ce866b0c4a19b430580b7020603ac209875f0b2a15b40f1873f03360ef41149445078a01ec3f3814a80f701ec6e28d911b06352c6898d73112206ac33f916480f7080c4108d8f1af235ac66584d304f211b403d8d488407080c6b48d71198e0ad42368d76840709dc10a82ef04c21ef43f183211ace35046648d7f1b02080c3ad42299ac233146aa8d5d0bba35420f1c73b073627f20cdc73f0dd60e9a051c58b095e37a41b081e30d3a1a6c320819b0de605542b880a306e9085e26195950f7108362818d2283db1cec37583ac8127085c1d883990e76024c257820d0bde07b405484a7045244ac2d84229895e129c67486cd0c3e47e210bc58b012612bc39f85ef094e1bac72c420d8ade17ba0f6c0a9012612bc2c584ab0bde33a42ca81e10452007485d84a709361b2482b86a903da36746968fd703f6188c39d965b26d2009c38587210f6e1ff401285652a6507b61158229015242ec14985b101522abc2ca8fd703fa07ec1d8965b28ce009c38587210f6e546c3a19533117a2a8443b868a83c30ac4a6094b68127515c2c580a903c224243dc81e10b161cfc1ce92b10a02142428386ef0732) (q (ReplayFast.packedGroup 6 0x224045869f1ea22714080810506ce0d943b9426da57621243a74245809a279c0268ca90a7a27520f6d2e9123d05663a7890280fb056403e845301b2029c0e1889b10be09b415985e507c5056603e80a70566091203ec70d0d4a01f408d800504da07b41e4407d9d760acc2338bc10aa6017c03e94d511720ef40ac407d876a14046e6819900fa221451644678e4e0594012826d13862d421f1d44507c5114e0d0811b000a2f0422982350a8a2afa229c1a10236001435285850dad114653b8bef09ae3092213ccc305c110368d482e887e700d45169648817b02f412543ed95d2062c51143b99c52170c704439194c6017a15cc5c90ca21532126c52700a232da10fce671ff609f480a421d843e087470990b2845716ec24a41f183e24952105c48924a901361c8804c83e3139492f866f116d05fe727954881eb22248878cee813b00944ad404d81ea1ccc33b817f0ce201345dc85c9157e43cc5c08259008a2534325872f0dda520c1058247164602746e081f10d4a1ffc42e886509da219c3ee95770d521a641499059058a0c542328e1907723e7a105c3b70656048427686ab13010136399867708d61ccc33b867102fe03d4325804d041608ac2e485431a02153458f422b8a860a72105c59b076e0cac9cf812109da1b4c6f2829c82ff1ccc338867701ea192ca4190f304160a741158451057209340bf42b9884e2c0a115c7330ce219dc105829d0e5e4e94090817f0a862c0a0bfc7330ce2091c33b820b053a05fc11985e282ff1ccc338867704160a741f980f502fe192c879822b066a09646d8847b1f7508ae14e854317f9082e39786ef07e6082c39986710cee03d40bf864b290643cc11593a50242091c1f682b9081a2cb42a18b30881b08dc233840d1dcd0fb633d86710c960ae422983ec845711b487994830e5e1ccc325817f01ea19dc37783f3041608ac381864b0572120c1db832b08a62c1c35086ab19ca224a241caad0da62aca236d0f329061cbc399864b02fe03d433b86ef07e6082c115823708ce0ae4ab58549167232f45fc4467846e0cd412c80371b6206745b9422b85aa369c5f68259057208ac5aa44278da62c421f9c733077219dc3388427053a520c1f9445197fa1b4c607442781ea1724209817f0e66192c09694830e6619dc1dc82d507e7443c5b043ed955a048458343b987620fca13ac3b707da0b343f2419d88b61174019827481eb1ccc338872f0dde03d410583b902fe520c39990f3033a0acc123864b0dda1bbc15c8c9d181a2c3c2cd8233017e3efc35185a915ee32ca105c57b0a3e00920ced4830e6606742298b04833b0ee4399864b290643cc0ce897917fe303459b82370242304ca17885d20c23a048ba419d8772109c11b87330c9605fc32388bd28721fbc431942f08a214f407a948322ea1d541de8073048e2d7c105819c88a31cbc378948316d2328c22690ed1cf21502226c3bd2bd9109ea418733193a150c33b829c8417239c2d440f58e66520c07a867704162da42a18b5284170ee439986712906192c0bf84130cee511c14e8543193903d61db94830e6643cc382820b07e632f4213844d1cf241ec2d485410f3e51ec07a8afb0a7a2c12226c427197a1ccc33b8733076e0fcc8798cd91c65109e338873281eb03d47df82791c8d0ee6213948307722ec439786ef0ffa150c5d24427a9062eea1dcd4830a7a2eea0bfc44d077205fca4187330cee14f42a18c56877305fc09794830772114463d43b9a90605fc5dd8135009a2a220bfc4270e5e1bc4a4190f302fe119c2268af504b20ee401b444d8e5e04bc22643f3a52a3b441f9446b8a860b52233c72f0de2109c879873329060ee401b825908a7150c33b82d4877341642d287e484171694a3f83ec82ff14f44ce85490089013687983b9041644740bf83f302120132213c12f0e6643cc33b842717022df4228853f16fd109e097872f0dde494c21344518e5e11363779252884f43cc226892b084e293a226c7330cee43cc09a892b14a214fc5264427a1e6109c21dcb7f0a7a2e02213d0f30e66192ca41813517ee00943388bf507322cbc4b78acd1b4e04845fc43cf937a0fc20e2c1c5079e15743938ed7085a4eb422786730922175468f43cf838a232c35083ce838b109c0e2843a884f10ec097842702ba277471a879d0d422dbc3d3822f1b290716991842b0a06163c33187e708a2376c25a866d1b0a0714a80443b8a9e1514064804488631cd43444427884e153c2a28aef008a4c8c0124427883655cc012441b8a9e0a42205c4511bb619b46eb43fd866a56141df941d04ee099a1f3c7371bfa1fcc6a743e389da0574a1743cd90fa1f0a1e0c02f0052341c66c43bb866a470c9cb439b995210dc93e8026873317245de43958e421a021c3c6db06f7001439443798b9235ec11b865127350dde3288317046a160a0edc1db2a090dd62c38371826a0d8611b834f025a17643f8433790be08dc1f3432984860f72190c6710637174c69740e18b42525c07040c58e320312079c3bb01e50c263528e90860312746fa42f7801e445208fc11f28dd069650281a485eb1c3438f40038d82000a16bc58710890b56165870520e60b2c16a90f515950b560228a1505aa15ac56d42d58596120c57883910e6619c414e85c90c9601148798acb0e322aec50a87030b36) (ReplayFast.packedGroup 6 0x2b44ba41e9811a022c7d783471de90696043808b1d4e0d1c0004083816200140658085005e108c2f0833f03a2094447186a90105029e05880dd11324184450886d10961fac0658085069604bc6c581a50de614144da81d1055e108c354825103d2001419f88e30e1e37b405341e9801a02c405694bf12e9069606e87eb069604bc929415d873a1f9a0acd2c311c1053e37b8333069604bc2da814f1459038600680dd114a20443f580cb010a0a9c2ef851d01960ecc0428917001a0384153822f069e0d24097833325e657b46e983bd07ba08044e482b081c307a4117834f025e069206ec7ad0196003404280e101ba245c0ac89c727b24b0c46c415981620374056800501c2229440889c1128e212c3f580b1011202340ae822f06921a2437087350ac10376070884b0f5a032c044808d010e4aec0ac80dd0e9e0a9c46f81bb945210d20aec0cb0162003473280ac82b3032c042891681c3038406c413b811a022442592bb045e1f64006808701160b0c18b8011121904363ec800d010e022c49782c3062e240a06cc7d9001a021c06c810d125e4ef4481410d81b21f6400680870116043431f93bd11e50436491808d0112212c95d89310f5a032c043874f021a233a070c7ad0112021c07087d9001a021c045813b128e550c481413b811a022442592bb0f5a00349ec80112586237a06cc84b011202344e392bb002227aa065c1c50161029e044808d002227ac98489de801b032c0ac80d90162029c00691850c96057409d88e30caa244a0acc159001a02c43c988e310f210b40a4415981621514485414981621c340e180b10e521e4c325815d199a238a06cc00d016b070c058400d8196003400880b51135033e4ba953b12a102d643b884b0162022404683b1016a4c3406c89f325761f9c4e740b58762022404689eb25761f9c4e3400d83764f6400883b10fce226c006884b0fd61eb406e8245263a02c438393d3114221b444d8877011a022c93c81e91c5a18ec47184bd2596181c35485c70d1e0522006c70727a60ec442587eb0f5a4f6400685d300221f9c06e82452a7608bc30392cf097a12dcae3869724b60dcc35c83a30d8e033ca0a400d8e0e4f4c05893d90436003485d815d0762212c3d68089011a021c00887e701ba02d47618eb50cca238c122825902b22332122c089010e23543a7896c816b12f47e58327208500362f280b5001a0234043808b1d6e1d7c71884bd200e401423b841c84373cac0d141bb879653141f78707037607b6008837e81bb022404680dc829355dc48d40e1924624bc3a793d9119d03764a392bb129d032e07080b1019626540ae80dd0292263206ed42f26364c32065c0cb11ae02c40a4898d015a01f4493833d01ba57b44c583bd0b32176a0a4c0cb27b2235a065c0b1127a032c0028011131609b44c1858f0292249c0f689951782070c4c6889b086e174c3f593cf1d1d07b60a48927127a0384008898b0b0202c406580050d4609a20a4c93d0022262c136950f13050386117893d01c2263411b88fa81c302c42a587a71305032e0d080b10236009c4c685d3089e153c4bf40b18162091447d80b1043607b4122893d0196258c07089270292021c04592e90fde1f6c31f898d0ce2347210dc245016224f4065896301c2249c1f187ae8163038410d892301c2086c47680e10436052405890f5124902c6070821b01624b0c3d790c3029254ec6bd822f262e24ca10dc0b12586086c06588f70f5e430c163822f2a7623ca163c7af2186086c06588f7029223ccaa493171225086e0588089010e022c18b832104360b1c39a81b10f66203c8c94321840a02c210dc7db101a464a065d0f5029102c607081490162022c467832111a2032c46a83c9071e009410d8466879302c412288d701c2233c18b88cc819702c4468824511ae038446788cd066a021c04583170466032a190c0b111a202c4190801111bd0c86058870301c2233c0a48089011a021c045857d25be213c42887db227e18fc472832111c109b6044808d010e09b20f6c0b1048a022404388d7127a1d3c4c140e183da052405882450116038446b88df0766166422988d5067a11ac47282a72bda1a4c1e4446b848a02c446b81ed11be114c46a8089011a4b7c427887b0292022ca7b955b11c503862c281ed02920224046808b08da4b0c3d887ab10f6434c96f846b13e62734a7b89eb01c2238a235c1ed0112023423692c30f56434c96f894f0f66203c10283b308d6270409a89ff065225ca236c3b303da0914044808d010e24f44c592df10a61ed43a7898308d759640a44467926e2382191c2a725e657b42b483bd27461a6a0f6c3b31daa05261228999016223a404492c30f56434c008832313e902c68738467141600444fa81ed12760ecc0a4897b010e022c19e8599054e2f0c34980b11d71119e873895f002227d42be870308d6214445686a108cd11ae04483238b2e279a0f6d0e712be439c19189f5048a2664044808d010e022c48f92df062e08ccac44149a1ce257c873808503da24ec23580250afa27d405893010ea606640a4814107e511ae873808d011611ac50589cd08cd11ae87382451332037422989f483db439c043808b03da1fbc3ed863f08cf4f645004453877e022404692df2302577a1f1d0c325d223ea1e4c38f2005041604280e906a2))))) (q (q (q (ReplayFast.packedGroup 6 0xa86338862b04d332f476b41f7861a540474140a785422df201ec03d18f6029c64e854b0a9209942d08044807b00f40538a351939029e0fb826904ca070c452881111361fac0538c371776179401e8b05161608dc350834919460ccc1d98011054e39840dd8ac71d2a3ba2134d0f503ed093ea5f949d09ba0efc19a88110fe61d8c1ed83dd2a7642d407d81dd04d107de5ff80ad04ca029c61b83bf17761bfc01e824f03ee527465185410d42162c0c589b11511093e0538c37007a22f446287eb102225740608a8883ef029c61b83bf11d6577c64b403d9776029c61b8b0516d200f464e824f03ee0dbc40483170d4a1bfc1f08205151243d45ff8d7b08221fcc0128736849f07dc5dd803d193a2da411d80a7186e0c5c32580a7186e55bc4b38bfe83ef2eec01e8c9d16d20994352833e807b2da40fb803d04c907de5b481f715121c1c0538c37160a0c5ca4b8bff283a24242a041f7960a07dca4b8bfe83ef029c61b820506822eea053c04d04ca0dec64e81f7049e2ffc17a8bbb1a6a1fcc45280a714f5093e0fb837b193a099412785410bb60ef41c580730705093e127838396d200f601e8bba83ef07dc132437b84ca2eec05681c31136217c0028b05046e50bc0078ca286834ba44f79192807b4f640fb84371c0200f46ad8bfe807b07dc2c7843715121c0c0e1889b0fd634ec9e78ca30ba600f47478c9683ef152c63d41ab871e0d02067c3b50c65015e11d80ce805b2b740088c29005a30c40d5838700ae174c59f837b185a1e4c44d8e8f0fd61b84a448b8e80af06ac59f802d1862009402b8c2e835706ac0168c3106f630b456e865511720ef42868e530edd00b656e802d18560e6c1c1402d83560dec616802d185e17343b78add21a222fc43585a1183207dc61341ab8b36309a016cadd005a525c5eb402da62a08bc1bd8c2d005a195c2d08c18805b0e0c615867106a20dec6168add2cae0964613859b03563ffc617879b00590e0e1bd8c2d0706194456e4383971e0dec61685c9004a0e0c5eb839d185e256c3528b3f2a761fbc3f4886d0fea2b7438e90d51caa55da1ced42f10c21a8437f821687070e0c61786a10dfe00941bd8c2d15ba2e3c84c806e87071bfc012837b185a2b741c18557167d0e0e1ce8c3106f61c8c382907b07660cf415392f300223a549a0905f071e0e0a1cec5e5070e070c44c906106f630b45e18011077a1e94614439b846e2e3a1c3cc2b167e1a941bd8c2d11a62b721bdc37b185e07fc01f8c3086f719ec5c7839b070e30ac2e590cf06f613fc618439b8d4230ac1c3d3ad219e3b5a1bdc23715b90dce3288da6810f0e4c043435f9a9a2dea1a3d0810e62182219fcb0b16090c9e11b8b7c86430ff4a3c853512710b2619e92d9076615ecab58a75054e435c14c8ac71d9900360069246858f003436a4009801a0022161c00d08110a2e00684fa84db00342684269801a3eb2122c00d1e6107a600693e8834b00343ac415d801a45220adc00d2289056600690f6829f00343ab4149801a1d420a0c00d0f1104ee0068780821f00348ad410d801a1f7a082c00d228503360668684810f021c13240e18e0e48b206ecdc91a590366363804681531a8435580a8819f1a941b640cb8d4a08ec9cd953a816b0d3c39a87ef10c601ba058c28b1885029e0878728811b0e44348408b802a342a044cdb71591021e601815b16110216352948104ca3cfc35b8293271d020e9b78e3d04e1010e38187370f6a222c8238237008501be328920280a757b415383bd1a4a0d7a00bc443088e0112006c0b1002e226c0e1805311ee005c45e8809140e0032029c0b1002e226c3c988e3019604c40a44017802e02c40e1806f045e014c065800d07ae0f92037c06f0106014c3f580cb001a0f5c05880851d26046c067406f81061fac9ec806e8107005c05a4053802e014c044808301b2043409d8086811308bc029801701b2021e0588e2d230a02c2041c0170fd602c4491953b06920e1c49240538f5a104400b80b100a601f4041808711c61c3c1bd87290c960e6a043c7ad082202c4029807d2b86020e0ac800c80df02c405680ce80a7003496188ce802f005c05885451295008e51688950069005e07080dd002e008c21b8246804703743f5800d002e08bc1a7812f06921b8407087d9010e022c4588e9f004624c4a94890c8047212c3ec8089011a021c04585610e6a160416488ce802f03742c780cb01c21c243f58017087202ec9e78023095e41cc42587d901120234043808b00dd008e2c787eb08724f3c42587d901120234043808b0046131402988b100df020c31f893100de233a041c089011a27ac470806f8b02158200bc0dd0196005c25684251711005e04287eb01ba02c40a7858f01c2212c42f80cb0112023404380a70dbe1b8419a8083055e26d40828d8b002e07a4209800500de050400083470be63abc74689eb0d2a0e8c2b18eb10e823aaa0a0c58f010a032c04182af002e0224046815d09723b4c1a38f48820b02140a78083010a032c157876c81070cd436f80cb010a06940a081050d3e0474477803525ee020c0f4414181960214044808d01163d4c34e811d11dd04160658085095212e405d81e9010600d40a0811d0166445c1d780d3020907a612280b0834b0cd436f858f016202146c581a503d212e400b8083048b) (q (ReplayFast.packedGroup 6 0x852090c00705aa009c14e8da714ea0ecc00887e718d231642cc82252a5d029e02280e10d560ecc3f3829b18b1021602280ab17da0dcc0534053800e1c1483d80e0808b001c0708045004e467c0904045800e009c14e82d50ca20114093822f01c20acc38292d907660a9c83d80110b1e2974a3d8b8d043a00b4a37824b103a089409a8055062a1f140e48000808b0b540228007004e0a7407080e700a608dc042405381ce2e32022c2d5008a001c013829d01c2014c11b83d7010b048c1f240538b361c54070814f16fa250c19e81d7010a014c51e414f87ae03841a88259077e099c1999403064a080a093c2d501c2053c09380450b360efc12c835107ae099c19982b4829f0ecc0704127800e009c14e871501c202ac0938007004e0b5414e86510e2a0384382907b000e009c14e822f28f60f5c38282c9000e009c14e87050fce435c0a78ba118a6089410288090651053e2cc812b867a014a093c0070e0a2df44b2907b0fce435c5268be317ce04d410282250b32202442b88bd0b8a06bc1f08743030a0b0a070c007004e02ac14e82d505722c7c055829d01c20b5415c89290ca20e7c12380fd024e2cb2091c0110246001a093c007046e0044091c38f0b5218c47df40fd846e1c5449c8259066a0efc07e947912ce0c841fc86b30d62046412240fd877e0cd438a85c90dfe4d5486388bd117e231411e82310bd21fac44787f910d6204430b9397022a4bf41ee83ff0a6e076400640ed8dfe1cdc3f98881117a1fdc38a85c922ae52fc9cb83bf25fa527490a88b5022a1acc35885350489038607080e7809a001a070c0ab167a035c14e82b905a9035e0138006815702ac2bd80070e0a4b6491e83b5070902ae055857b000e009c14e85c905aa194406b9519247a2e341da84d50f7606b451e40d785aa001c013829d290221943f9948906661f74408857b2a3248f41da80d701c229740ed8377077a09441fb40e18af6001ca8c87cf0b02004460e40d797aa1f3c52640ab85aa001c05580c3804e0a72055c57b0e6a001c1bc850b2a322e32052d15f052d021605280ab17860cf468292f309c6065447740078522001c04283cb04de001c0f68085800e30945d48703067a004463589b30afa021453b82050186035c14e859901c231d435082bf03161cdc45590df03060f0c40886d905860f82070c09b16f2014a06bc007067a0044635801f013657442cc805281872d5c612808514ee08140088c6b0afa2ea44d9859901860a7416a8233232620243f5884b29120d3c37081352782069c62d40c3840a1c0c352823b178a062c86f8a9d10120f0c36d83e1058654ca042c01118d615f40038ba90e060cf41da808516ae4f642cc829d0d4a08ec4568a9d10a21b8436d906505be337a042c08501270a9c0dd4085802231ac2be8ba90e0631d400f829d0d4216644568851010a126c9ab4085802231ac82a8044800f2ea404283b3000e1f9c62d400781260044635859905aa0214061832b17de0cd438c829d0dfe13cc49c8265013631d42e586a126e628341de800714ed030e5f7801118d6309416a859907f902165f78b57010a30941df8ba9066a17ac165408581260a745ab808518ea172c5d4823b17de0cd438c86ff002231ac654805f18b629dc279813524510216049829d175208ec5f7833505aa52243f788630fb60212049cbef002231ac0438b5701262ea419a80c30e32166416a94890fd241848698ca90e86316c3548e371dbd030e5d48b57002231ac2be8c750d4602fc1654093802231ac9ec859908a1021e1508255003d01e63cc814e80db009c63c404b86862252023c02d0a7a30ea01bc1110489009e02686712ade00dc01395b30ce2433c82b8671006e009c0c4912b14624b3c65d92b5234a2b0407e40378ce21b42013c70725b2009c2e9801e804f03843008079003f03b41d980e10542011c30186010096021c00f8d330de21c8439280270802115c9fb80e70d9e0b346ea4027872600dc01383b3203e08bc32186a90d7a20dc0368093121e09fc3cb8edc81272b6456490c715d101b681880112b55007e02380e10c06007c1e683b301c201b4301825f1535007e150801f01c2011c03686031b9256841e6809314621b3a049c0d7145a024a00fc04b01c2011c30086030e0e0cf4061812308521014203926106d24f6400f8c6c82470f4c19e883301c201b430183b305421c1c1208127214e06540958123023a1f4c0bb832d27da0b6c172412781c2097c30140c3867a038402382610c05021e07083b32b9a021c138833d1cf5021e070806d0c020eccae68087267258741d38a9b08021962043c0e10c0601a430095cd0e0e20cc19e872526522e9c935812b024e030c89b817c8097113c023c0e10dea011c417825f05fe521c37a8047105e0a7c2e885d50dda1bcc070870705c6012c396808680970a8401380110095021e15083b3203e0384ae681e104ca116c1d98d0f13720e24ad58393010e3e1422841e180360782023c70725b24f642c5836f01c209ac364804705fd09ae1b780e50542035410880e11b9255bc2ea86f50da20d1c13582491dad011e2fe804686df1744070905686bf1c1c26d40e18ce619c41d980e11dad0d061af8ab882ef15641088176867f00440d185ef094a3f5c2d5430d865a36a2150c2a12be50bd62a78549190d) (ReplayFast.packedGroup 6 0x1fa43fa906101621a8435280ff066a0efc38c949d297e4bf485a83dd07b6584c26e81e705fa03ec042810d01fa1ad207fc0b114a63024599820507ba0f841de831507660a9caf685df074903b607686a501fe294c5998121046e2b42090c015069e04d496c858f17e503fe0588d7b14362c0426b40ed81da294c6bd8a1a81db010c05885850e061cdc446881110c201ba06bc0ed014d01be0608ad1219e01bc60340b181ae2e4c3818043004e30f44dd80b118821a8439b87f321ea2b846bd8bda8163010c06b8027187a2e4c0ff8c3f01622f6c07f8ae11af624e43f784ef10c6112c20987a881ff035c01680d701fd02c600a80d7008607fc61f8027187a26ec3918ae105722d0c19e82a707664bcc74a8ac7033e417c17181aa8087035c0218c430a8a30ca021c1210086321c29e8c9a8087010c0588121030e001c2a18c9a8163010c0908a952522035c3108cb1003e2dc43518152808704849488bc7152a035c3108cad02b232c435080b103160bc40b48c87026a010a0b4c62102422a5406b8159195a32c435092910162543c7154159824232b40ac8b71152a05a4605856b193505a619e8de7193505660909291152a035c31086a502a7569c0584121838a053c09081c3113241840a98a8f00fa28bc5e189f91509054e0e188a5102243741de8bc30a8a325403e8b64829f07140a0c5d3089e106a093c01f043642e2090c0d70102046c60240ff8a7a30ca073c015283d035e1bf80e701ae01343108ca901fe2a546058cad0afe321c19a812116e20bd419a8007141a08943508869196204c49658b0d1cda0992090c1350d4a08ec94240ff9952039c08d854b1901039e654804d054202dc17a800681bf02dc20d40d7809a2f1c654854b175902de33982ff089e4eb4216887d0ba60c1c16c40ab8c3a186c3a084a281030d4408d80811d9d01ae2f0802f055e0d0c025806b1a71022e2f0802f003a0742042c80510aa05040f4806506ad02061df8085062a0204aa89062810b0efc38987610103192c36486a90c960efc38991712835012607d803183ba043200ac121010a00c400a817519a9005601880850e7600543838247009e4a840b98049081a05b4080937b02ea01a405586e50dd626f41c48080802b02dc055808b00621c1c382870901ae0054246848b1aca36e428b94cb1769005605b8015025e0214018816d1a2206fa06bc64b01cd02de042803102e6035c68140ab8062012439d80b71b6602aa05bd00f006102ae01893dd006202140b980ab000e022c39c873b0e0a1c240e980b701be03fc69e8ce703522a0c00a40ff81161c1c38283c481bf01246818d090576000205bc0070e0a1c24a5c40ab810a05d4018408b810a00c40ba808a810300c4040808502da012439d8705276a064c1e7408b883602140458cd50062012439d870502da02040558021000a26f41f893b4815739c466a408b82e600c2042c049010a1b440188d9f0116170c6a14085810a368c05586271b3502ae6cf80070156118c6cc40ab80621ce4383870900a210f420193dd09850216003808508de366a042c007010a11e46cc408580621c1c3848dc280c311d400340318e721ba403080ff00921b34274803080c3049c02486cd010a02dc37386e500c2191407f80ab095e037a055c0ff00921b3427480610b2a1b94375873b0e0a469c0c083f103f60e241c980aa824f16a407f412180921b32030c0b7010a118407f859500921cec36886cd0c9619b418886a923a24dbc1708121198a35846aa8d5d26b2354c6ab8061099a0bb41b583651a3635640f2815882431c1c382850d0789039e02486d0816f012436886cd0e0e1c143848123047e1f0c0908e02810b021400380b708e2039a05bc00700921b443668cd708d211d466980b719a1048e273924881ff012436686d10e0a1c240918ed708c219b470180d7024e355c6b18d550242079c29791d126de0d9411f81531ac2133c07f81d51ab9049e09187090e0a01243688ed71c0619b40b287071eb2192c36687c31b6a124cb2e8413007a005445341238246012436686d10e0e1c143848d271b96049c68980150a5a3b5c6de866d09ce117c64f87c31ac1049e0b38d9e824716e46948da102d652ba090c1210246331413e8d5082470a0c46341218092332c6aa82791ad502168498739010a18b2073c4811b7903862388006818712040034085934e12fa024c0850e0e012412380d72489021607080c3060a0c0c04286e50dd6474a045c169091a05bc6908d9b0a66022a070c3e907d61c1c37580d71aae09d412340d78e0e1c1438481651c06344411b855d1941030e02490cc81571bac39d8fd71b4102160248cff0e0a0e4c38382471aae16bc03d8a31077e365a022c10b0421001e02290f5000d011602290cf000d01160228beb01ce308406b829d174a021416a40a791021cdc45e824e810b0cd41df8045000e1c1411b85eb0fda2d4c102907b14e5014e37f86a521fd01160738053010a01142764053800e009c14e80a705aa19444348053015655ac6c98326814f001c013829d0dfe021402280ab11021a84276408585aa014c022860b000e021419a80a70fee21a485e8c2308fa030a053c053010a001c3f58d7b0185014e0298715008a03840558007004e0a745d182d50b921944053812109da1a8496991090526))) (q (ReplayFast.packedGroup 6 0x4411f955125a501160f7807300aa054c022407383de01541d9939d00e631dc10886350206074c1728803045e0a4c0dd801f000a172c350951b01ce256c8bc92d280e70ecc0dc830b07a2078c45480f3010e01ca0dcc3b3273a01541048dc9067a0ecc049833f26ad01ce0dc928a80ab09a403981bb054e01cc0dd83b7027e467c19582a105ca0b8402a84bb28f60c72039c01103960cac36684e700e60ef415080050da2192c72b86a904aa090c460871504821d2a039c3b7054246d4039813f02ea124c25e842f05f1072e19586cd04aa19ec8fc82a104aa0edc19586cd0cf656840e582e500aa1f0c54d42558cda57ca0ddd4e5024628ca0c6c18d031506d610281b4800b00140dd4251800a2f3a127c00511e1011e00280468077001401d4089800a0222124c00507d9083e002820e822700140894245800a159a121c00504c9090600295aa840f0014103423f800a4a42112c00512c108860028c7e843700146014215800a2efa0fdc005144507b60028a3683d300145cd41e1800a2e2a0ebc00517c107560028bfa83a3001459d41c5800a29aa0e1c00516d906b60028b2a832f00145254185800a2b220a7c00515b105060028a8c8263001457f40f9800a274206fc64f000d02b60cb8042811f1404021408182b216ecac2400581fe07140a080ad0262023c00280810a8a32745fe86550f42075c0c240818102003c0e24081838a020406f8bc3077a0ecc19e82a703862294408889920c2001409887111d0a176c3548817103a0c541ed8c3501f20c8c09f4081800a02042a28bfc815b037c0e28005015a053c4a98916815b06b405680de835b0014a8b40df83ae037c002855c830b2a1c09a8c7882630714098841a811f023c0c2835f011e0614056c01f008616643e086a90a1a192c2a780ac830b0614047854b0a9e001c09193d9142d06160d080df011d02b62e993a1000d023e67b8005800a106a03ec83301360a9c11481850bbe38840d6400583f601f40f681d1015a070c44d8005011e145420990b703aa010c73b81c280d70ecc153806b10390756168804303862264830889b10961faca1483490d521b84735869a811f07ec33d807d03da02bc04781e10246074405681c3114a204444d883f0fd600141178237042a0b4419585df148a07a40ea8e611425085603e8e7503f707ec0e880ad0386226c3f5800508620d2400886e1008602b419e807d0766070c1c681e10246074405681c3113620fc3f580051cde075464c41fb83c2048c0e880ad0386226c44e86fd046e07ec350821683f72bf41128a2083db01f40568e5d03f6074405681c31136212c3f580050e7a15ec2c5804303da14542098827098107b60f0812303a202b40e188a5102201f4117823705d20c540f68a172ace00b20f6c6fd015a070c44d81e103a22204350823711324184425807d044a07b42798a39144107a6452881103d107ee05680050386226c0e884c708261454117807d23ce10bc20f8a45066e217c9e581e10246229440881e903db08bc4528811113608945098e61144107a60168e6115f907860a9807c83a302b40f0807d048607420f0c0ad09da1a8400881c3113a078402141e582aa25aa0e8c1c3113241840028e8521fa32ac35481d083c31bf493d41db8ae2010a03ec54b03ae01f4a7441d78246106a0eac2210b0e24020e9c1ef13d239f20e8c8970085072629f8006837f13e43aa82a9117a060c4258e6b1d2d06ee650853d191a048c0d7c543000d058e404880710964184a9f9064829318e401641058b4e124c00340c78292207a01fc0c7023604145ec803f17222b7c0b1803d186a262415c8da7168230e40a9801107660a9c03585a90bbe384474a881d13c206b625486b909d500fe01f81052ab62f62082cb9115be046c0638c35130a35ec3f787e90fe6218c3e3886d0fea06b401e9481020906b637f803f03fe501c61c41058e3208dc328825908fa4354147828d05e61ac41e380f70209046e2be80110085031e013803f807e106c61d403f818e30ec01f8c351d762e443868bc1230a2d0444d885f10ee0aac0498c38818f30ec01f8c351d762e44530811b0386226c3f5883f024600b454c8221094100fe61d8989018e00fa0d5c413114d005600a84268353005467a41a7802a18320cfc0150d85065600a964e83270054b234191802a50920c4c0150581061e00a9570828f005484a413f802a1cfa091c0150856163c54580c9027e147c0a386ef0de61bdc0c4849d11fe376c25f81230d2a0a943af92ef1c0e3612091c1891bb603240a385030b1e10ac28f813f11ce2a2c5ce81870ebe209409184988313061c2158a8b0b1e102a0c3c42b0b1e147c37b85030192239c124418590662f0c1538229137a36ea0c0c669191505f62c5804281830304507417781f604320b7c3bf018a408470b40a38ca2028a0b4c1590b6e561206bc70301ad056619a83bf0fd9054e00a907a82430ed419e92be81ff005483940e9876a0cf468283a72c1e0ab40c880e880870054839804281fb09640db40b1882e001a037c01525b1010e0378043170602c4521856b176d010e87a804281db1524003406f8162010c013806f151e43d4602894109ad01be02190f500861c0c05880ed0fde1fa43f987eb10c6418440480fd0e6e3044a4e806f1cdd03f607687eb1012) (q (ReplayFast.packedGroup 6 0x10dc02a8127063602ec325822f0006222c02bc12f2c65001602a800f024622cc07c80ff000a015c0f6400581f203fc050800f01e616640088123000a06bc098405781fe0284007801102460014352823b00ae082411241318dfe070c3528057040a08a486f40f381fe003ca8780a1011e0044091858f000a06bc2fa81c2814303fc05040bd8f1e04e205bc00f024606bc0e140a1800a1bfc02a825f03d102260e98087811e099202acca9001d00ee11a8dfc803f038c874400f81fe007c02a800f010e083c1c5803b0112059401280a1017d021e00f8025001e02841c580871b7e007c02a8025014254ac05b4087810e0852007c1651c06007c02a800f046603cc134400f81fe007c02a8e03004a535c050888d1102224c44590c3117a21ec10792e929120ec41228333001e0bdc0dd872503a1026e38084f10e2e1d7200fc01f005a14f401f401f81fe535c050801f026204cc0798011013602f2099c197035a547410281468263007c00894d729e629e40508881101208148c981308143028400286a504a203e602a801e81eb07f431b40a1814206ec35180f500aa094207ac0a103761a8c00f825081e714f40e140a187023b5a04dc1350369021ea95821a808f03847c840359c1e0904706401faa1e007c04381bb006a03fc00880f501361bdc9fd818301e6001435086ff0e6e1ed40238221262600fa04dc01f010e026ca8780ff014203ce53c80bd8a7a0502050c0ff002200140dd8047007e06ec35086ff01fe004439b87b501ea172c06b8205014216542f781d7030611cc11040a1840a03fc00880f5006a437c0508135017a093a050c20501fe004439b87b5102203d415980f903aa0cf49fe80bd07c24854417818302660bc41e1829303621e0c97d4047800a1a8437f8737102222ac830859b0eaa43443548243008e3b5c102866d2345026ea87803501360cf4417829301fe004400f8005010e06ec35080a10306057c35786ff115a216439b87b51156434c1598149031229e407c815501e61d2410283c300825194843418981fe004400f8005010e06ec35080a103061bfc45590d30c71055653c87bf0059026e0508183003e001404381bb0d421bfc07f801101ea543c04d87370b321fcca5289ca8143543c07f8011003e001404381bb0d4200d49fe80f507660ea419986ff0e6e1fcc1a5809b802200ec06b8206810f00d48b080ff07660a9c5e195ed07561bdc378834501360f9404381eb03e6177c0c49506810f33cc35c916102aa278404388028137026c121803517861c54af6834519e61aa407a891522c20f9409786f106661bdc11781a7069a072c3f485991321021e153882f068a0ecc1d5891501a202848d981cb1459007e04380351786007a0e8d2dd0485053e0cc8042816f004401d81d1029e1a9400280b72685053e381888d2186053a137c17d03a612fa0a7c14f069d09ae19a871907f1053e0e88233029d07ee2d7807b033633720f2c0c31c81025604a81e2838b0ed4a1683ad07561bd43c6404b876a4e542c88199011e078c02588850396297a056c0ad008607141f940e5833206e40f240db81ca035406d84de815f17240578398811302240fd4269aa2a53cc119813084cb06cc0ed42258dfe0f9a0f0cacf0ca22ff20c2c08f03661482090c12101be0844569412195aa083460640e981c23c92001c1850006001433994ec800703d40d681e9062e047c11286ff046a0484a4085f11fbe090c2e384130d6e3cfc0b7829303c2385c83483bd0af60044a258003019e2d24074412181ea06b411a86ff03d20c5c08f886510c620443ee889300fe5414162801102420782130c1d30bdd097e07a81ad032e081408f951d028f20240a3425588c21122003c487000d09262208006848311a4003423f88ee001a115c47b000d08a623f8006843b11bc00342118cae001a106c65d000d082e2328006841311e40034201890a001a0f7c445000d010e2b9804283cb15d402141e38aee010a0ebc5790085074e2578042839712cc02141998332010a0e2c507008506e62c680428367162402140a98ca202a20d1c20104550636200820a801b018c006418b8b1e083208fc18b023e01540c6411f8316047c0c6c1ad0d4a00141c094ec828f464c0c2411f83d2062c08f814709ae078401a8bc2831706ec35180f50359051e0cb8147000a1a940a981ac828f4f640cb411f8b36085207ad50f02c902f60c687be815f1cd46274011802208fa04bd655069d01ce52a8a1d04b22a5a02ec0f5000d01160a380bc806b543c0a9804500e60ecc00f939f002251ec3e1821d034600d4057805c80e701140dd801f000a172c35083b300aa535c0088043004a01cc1de82e105ce0c5404b80f309e6047c0c5833320fe41bc38c81d683170c941d98dd4823f535c01283bd067a0eb439b907f03061ed40e282070365011676b8073076601541c0939f008a0c341f283d303ca08a2022c3b31dae0e049cf80730bbe011402a818b0dee1bc437a833d068a047c34c84e316d60624189952483170ecc1c080111ba60ac41d6407d87660c3403e83e480e70a9c0dd801f000a1a8402283a319c6004411f829300e6192c71286c880e70154153801f2a3600140398315077a092483f839f03d103ce016818b14f101ce15381bb07460a4c022801f000a546c35085cb19c6) (ReplayFast.packedGroup 6 0x14400582730cce1702049c08d221e000c02f866b1e1502360018eff0456082c6f18f0327ba433c97a84c080bf017c325808d08024fdc364408d843a3c0a02fc2091dfd01660018043004e2fd435286a1165e024c5fc403980720164009405b80da29f202cc04d005a1c0c02c87870102004402f823700b601e60368a1680bf0134001802d077e433c57c8c8907fa09642dd826a80b71a8411b894501262bf202cc003004a2b340218027219e2fd45fb86510572047c0498b2e808701b4527403980060e3c0784013800603c41c780128047013402c80028027004c0af804d0a7a320a010c0cf0721004e009801b957a14f455f40138006004c780867701e240f40c481751f12000c026801f207a008486790cb04e61bc47f9827f04f640447e3954b165220da009c01301e2008c1b3803902ba14f498c804d01e20d9c5b58dc903f227dc078816b03f20d9c0b08a41024a006c13190a7016500e602680f100460d9c5b5816b286e0c3c6e481f913ee28c40a683bd00260ed40b6803900b60eb40e686f7066606e409386372192010a02dc18303321664ac686370087087c55b4039809a03c4011836703f205b45b5816b286e0c3c6e489f7146205341de802d16fe2af40c085bb2a7a087c8648b2101ea0ccc0cc90a68047004c01180390086060c1de8025033256445d54043800601340fa83a303060ef4078853d071e37241ea819905d60c3c2cc80f52b1a058c7848f371ff640245bd8ab7137e541410c80a50f2900e6011801302ba14f4001804d03ea03c41c783d5061e2dac8eb8a3101da05e452080dd007e2afc7c68205091e3df47b9827f1f2d008e011815d0a7a013400180f1071e2dac8eb83bd0052290410283dd1e863c64407805b10b2421a011c003009a068400980f1071e3724011859901ea3c2479b8f5b02224cd493a853d017a1e8a011c04d00060e3c1da81b90a4a4c8437b81548027000c02680f100260e3c046803900f204f40a183b50aa606e408b80e5008602b4207802300bd045e02680dc80f300e4046801301e205c40b9816702ba14f408b81fd00f216ec16e805b1e85045e001804d01e20e3c1ea8a31061e290401f8abf040a060202dc1df00b500e6001804d011a004c078838f1b9205c40b385990072057429e80f500f3013479b8f951eb64cd4102803e807301340018599011a004c078838f1b922dac0b98167034200e414a8f371eb6433c99a81af0cee148a01cc003009a004c078838f0aa60ed40a18599011a05c40b98167075a1bdc3788a2d03260fd40e383b50342073c08e81fd1e6e399c7628f5b1ff640240318039022e49d410c8078823b01341ea8a31038a569402f408d8006013400980f1071e37245b58173072e0e841d181f513e228c4187808d034206640de85990c6e399c7629015043e0adc804408d8006013400980f1071e04741d08dc902e605743cf80ed020a1264395866f030d016e3028117235d01661068027172900a6026803e8027000c078838f00b2004c026891d1571004e00180f1071e01640af80ed02e605c433b804d0932125c02d84010026154c067808c8027000c24c84970802016c0a594b3005228ac765961d00260e54624815680b3000c078817102ce05cc1c78f2d1f0e062c0c4903d1e02000c0b2867500b2091c3e1824b26f6053a0c5c003009a03c41c78ab9157a2adc102853d14224cd47ab958d03310626728820105120a040b2901122223fca0c0cf731c1e09f47be41659ca2000c7e3828304f20a1c8088ff3207a19bca3f415f809a00b41df8b7e82bb01b451f411382262842078c003133a03c20aac04303c6138469640f18006433c078815d02aa39120aec00301e21ccc05b845b01aa3b62078d02301c239149ee8003009a087481680e11c8a082c80e9295201603c4013872f078216b4768872301a6034406a8f8316d609cc2d88161203240ac7948d5f05e21364297815c82ab08ac887901c829f28b4151882e8293000c0d9808f0a3e10841ca81f12c32021a0a3c99d0005012e025805e8253163c8878cc08227048c0d78003009a009c2c2858f007e2afc5dc8205025601bc591406d80da044c0d78025009a000c016856b040a2b34013867717ea1cb409586f10e422cbc6f38bf70ca2047a089c06d035e04a4001406d804a044c036414184821322036c06d000504e6001802715f1044e026802d040a044c57a8b5902572f14ab0411395ea01340018113005a08140958bf10e4631f486586a1041a0e7c5d5412b8dfe4eeca2c88090d4235f208fcbf91b4e2dfa089c00303fe04e4026802d17e2047c095811300dd04e6026802d040a4eec40487eb175635ec57a413380222c0a098c0b106c1049e2ca85990372053a08fc7150e2e00f2026c04d0005044e2cc817c81f3166c01e40f38a7a00f205dc66b000502de001866b08b902867e782411fa502568678002812328745718ad313fe2b0a02ec6770005006600e80190036062a02bd04901c2399a02ac0030e5a1c8402e4011804e000a007ca13046e2992001c0f900aa000c00781231165001604880948007000c002800f086e09bc0934003800a003c00184370246163c08f8735016e1a8c0dd95c327b20cbc2cc824315220044089805703690046002800f086e048c18d81812082397c11f9048800703fc0088005001e)))) (q (q (ReplayFast.packedGroup 6 0xa9c0de86f50531034e069801102a9034e069813281c30f7407083da81a70efc35886b30e2a0044488804925fa166c044c9d701c25072003c33500520efc35886b30e2a034c00386510c1e0d644838048800f00a438a83bf01a6172419a87030d561ac435980d500ca096412d804925fa001c4b3941d07b608f42ca81e710121fac447834b022a003458384f509fa022457a40078d6200a438a83bf01a61acc06a806504b2012497e80e113ae079c08680f7066a0f7440487eb06961c0c2e4888f022a0564136880b105208f430a825b0d5200341fd8193000d03860ec817680931d8c3fc88c510161d1c1ee804907b503562e48335077e1c54135835904ce07743fb87fb0ff21fac436880b1af6186c1ed806702ed034e2e483352a92032c3f4860f264d00ae0b3802a81a305b401540c182e600aa05bc1750055027e0b5802a811b05c4015403584823ed2013c035004d00c62e4808d0b3e08ec19a87190062019403396130ff621b430d85e9013d00c607d8031011b17241df83350e321c0cac2949d04ce43249b989d7046208ec11e808c80eb17241df83350e3208f411d82310e0608bca228075283a527413390c926e6275c046c8bd04ba076407d87eb272e0a2cb1f40758b920efc04683db07ba01d4350809f8b6e035a046c3350e321c0c404880b111e1fe497e8535143101d651083152805003e015800f030608dc52a8e7f07f90186015858f091e390a027c02901fa00f2020c53d17f900ce5c3813514ad00ae0a3802a805f15640278001049500ae0178095031203c4120802b0b5a027c21985b9204900ae1208061011a05940c4901b016e06c4015402f812a0624078802f0482027c0f2402f80c2030c71f402b8482406c27384e5202d0086849925d03b5007600e80c30482393200ece5101c240e2000c2130066034c06a80c100ae042400880950da211640d681a104e600840b9816d003a164c08180010b86010200ec057003a0254084802102e606b40d0803302020304068802f005606141ad91b3275e1b340fb8eca8043025402b810901a606b413980110202023437886ed0042163c9d786cd03ee05041164021818200bc06881ad02c205ec017801d02960684019802b003a0082020c061048206bc7c58f7b1e2e3dc403a805104ee3d92000c0570202030407582130002041c78c8f731d4a3e440d7888302220bec020815b04920032083c0570202042408581071d79042e00081af00ae04242af8f27020f03b41ec802c8207040c81c820b206d040e03082412069015e0d680d1012a03542d8802f02c200cc22c80c102f204bc00580570b7a00d60618034818300cc06a8457020e041406080110b81030600880c080af015c06182411cbd030604a810302160354069802f0fce4ebc36686c50d2a074c06092530dde02340c18095005e040c3f393af01a6035408586cd0d8a1a540e980c124a6163c1399401028301bc12340c181a2034c0b881c1011a46cc3788165106100e60a08038812301b453f404781c23f3201cc4c901c222ea013c0471c1d002e0608039004e03c4005817300aa072c078816b001605c401381730a36067c0488e1d1ece068c07092571f990246005851b004e06bc01480f102d602440b8818302e605140ca80e105060634809862f033906567078e3b04ee0f6471481951ca10516005851b004e06bc014814501e205ac048817102ce060c0b98315035206346f98e0f077208145288a41272e0d54926418d81c209e47b98ff70b7606347fd419f8bfe067a060c02701d90246013809101da06bc57a40918022009c078800b02e60244005814501e2060c2c7804d004e05cc02a864b039a104ca2380c121860d3c9cb806f00f503062c7880b00de2a94060805e839b051408941cb81e205cc048c105012a04a2013c09100ba009a048c00b02e603c2026c04d0121003e026800e838f01340fd407d809a01f20cdc04d03350716026834080070e5400141c383fe000a0dec04d146106ee026877e8373013454941b5809a080a0d8c04d1b9106b687a8002834f01342d741a1809a2daa0cccbcb0005065e02693da8327438c001418ba196000a0c4c7330005061e026893e83070e3c00141818e5a000a0b5c72b00050596391800282c71c84001415f809a311a0aec04d14cd055e0268c4a82ab0134571414f809a23f20a6c04d132500b6026802c828701344c7413d809a28ea093c04d142504960268a64823f01345cb411d809a2ae207ac04d172903960268ae681bb013453440cf809a3112064c66f000502f60268bde816701345bd40ad809a2f72052c04d0661024e0268ae4811b1cbc0014081809a2c72034c04d1689017e0268aa6807f01345a340278932125c200800319e222da00bcfa328fe3eda009ce691709002e00180010cee002c01c853d009a000c785800b01e2009c01f80171606004c1c78acf066a009486c85e90101005e7858003002e3be4000802701e20e3c1ca803d28fe078412c8ef2802f09fc14482851de6378c0348eec80170324000c05f1e1602340498f0301c2378c76885ad1dc6034406a8001030a18dc2dd8f088003000c078805f1e16024c78180e11bc602340b68ec91da23b8c0ec93dd00020e3c94a8ef900ce002c77982ef00a23bb413b8455002e16fa028c5ff24a1002e00185ad01a6) (q (ReplayFast.packedGroup 6 0x1426e82f303ce03ec163808507be1ad2005c20d0261000600580010182494a000c12300020152005c0010dde0602000c58f001601840608001019a149a005c09f0316163c00881ad013e192c04a806f0252091c2088017025e023400a808f0032045c219801f004e007400580a5033600d41ec8021032200e2010c12f035a01340e6805f015e024a00cc261010d005612381ad0029005e208858f002201bc1238095025206b40c28015865e071c2cc80a08003163c060824d0a4e0004342400d846e005c8634007800e02ec9704007800e00140068bc9161e033c07c83fc801b001c00286a9001a00645628093002a2c5435080e701ad005648c8014803300343548005000e00643508021029a00540ab4021800e1aa4002800d00321a8400b8959002a13b200cc6ff0e3200143548019077e005c4aa80e7115622d43b2921520c21fd418a82f301f613740ee86cb021e021432591470d6a46b4ab58277216a0d5c19d815080331bfc002811f1af61fcc0738736801b0014003800d0032047c01f86a5017e16142be80250096057200cc0050d520efc00b8b270d4a01fc11a8e171012201c149885f20c20064276816f06c61bb42f8818b04190066b2881930419005e1df8005066a35ec11b83fd0fd205644b384dd0fea077417980fb216a021413f86830d690036562809315621a9411d816901ad001e0028007012a3032003c0050d52001c05d86c8800f2e1c56a8193024202f44bc80ff14ae08142c2812b1b4e2cdc00a8c12800b4b8402e80110d56001497081ad0c96001c56b8c0f09da00345fc80b1002e229a006c4ed181e163c006808f030a147c09781aa801b13b4607823700de15542be8076800f4b843058005035a001c006809f0d52020c015858f027e00bc00c8247008a0b4ca3040198b1e04fc03880e9020a00841e0807b059e1a645ce86f3003100be47c808b1a0d00ae00281ad000e0034038810524a201f403d80218186011a006c60b25c203c409486ab000a06b4008864b00422b5c607934500562fe2003d2e100ba182c355800525c206b400380110c9604a4006802115ae303c9a2802b89da02c40968017826a03fc52c400d8c962fd4566805916fe172411b809c800f0044003800d045e06b400286ab0d5200ac56b4007802200340d680050d56005c003402b81d601ea00bc00d045e06b4002807b0d5203aa006d2e1001a017497080170022091c082950f00a1005e008802e801b06b4970809f000a1aac35886b30316003406080b701a24f7400b8eeb1eca3c7c756811101de07640d240178c1618540f78241002e002c7b380371e410036305800d1c364164138827303de089c02b80e306023002010c45d0446036a006ce150c2a386a003c31f181d00163548193000e001435584ed0d52004407a818706a204740068015010100363ff800983de00a2003c0f1000a001c00892e10c9600245618abf0d4a166ca4e88bd10be50ac20980b1157a2a2c08940098e2a54f403f850b04b2202c5dc87f910d607bc05540078d521b2400286ab0d52001c1a884ed0022254c00a8b24800f001435586a9000e17941a884ed11ea005455140078b9209642f2864b000a0d4435587150d52001c02e81ef0c3621b446091ac800f253427680151645001635886b30e2a1c0c19a80090b920034010864b000a0efc06a806504b2001a002c009000a24e400685e506a21aac35480e500be053c00a40058042002419a86ab0d5213bc034802d0b1e00a4290851f09f204bc209800527a2192c2e485e506a21ea42f981a7002a0392010c0490062185430780090b920cd438187150c1602243a083550042223c423853b0051008604c84ef0052034c27c81b300423cd401581848113012404488bd066a1fdc05c8028811300240248715066a1c0c2e4888f0fd64e5c0978099005213e40c2404980620964032800d0012172419a87030d621acc38a83bf000f012497e808901c220244478535000d00c60068009066a1ac435980f7077e42d406a826b0fee1fe432887eb101654ec01883da81fb00b40e4802881ef002407880df0b920cd43818715005207bc30d886910de223c3b1852b06b903c6354819281a700a427c84f1005a06140a4802b0a5214ac79a4099805a01a62788028801b002419a87032a921a9411d87ef0fd2430c43187f50fae0c244bb84ef0826183c85a888d0af6143c28f802c80131aa4034800900221b2415983350c96069c0aa834904b21fbc3e3912d2a1500261df8069066a1c0c35886b30e2a03c4309825b01a64bf407b90c3110e54ec9cb8239001250741ed88090f5a14d40f38119051656bc0ad800d0f461e5427a84fd031e448409b80990e91002603487150d661ac407880f7218654ec11c80650c26096c06992fd066a1c0c4438119272e0c6400489d703ce14d40ad400983b20a2c00440f78e2a1acc35880690c26034c97e83bf066a1c0c40588bf07ba0f6ca4e81dd063216dc44682bd06921fa43ae85350232056a069c3bf0e061fdc3b187f90fd62314405953b293a034c1ee40f1877e0cd438190b504d6099c3fb87f90fd6202ca9d80d387b60af42db888080d30cd435586a901a601a41df90bd0ff2202cad4406980220d440a1815f00d2005667992d107660a9c07581b10de61bd43768837002903aea018cf325a2) (ReplayFast.packedGroup 5 0x4d40d6804c803b000407f80130022016c00e80112abd0076000801301fe004402d8009035a007412b8040803b000407f80130022016c29e8028803700440d680ac802f000409c80138002005c00980ff00f1004e0008017005a194400980ff035a010a00bc1ad0012007409a801b002e03fc002801f0e6a1a943508a2714b201bc0be81bf14a1007e00082370ca200941b6401d8012006c00f8651046e191c2e488a700160d3c20a84190fd222f44348715000a1d0c30b80210a5a0072010c703067213dc3ae401f846e02d200ec8bd10d200143a186170c3213640338253018e095200dc017035a14f456740178012001400b8651046e24e423e801b0a26025a00bc00500421724004801d002e13c401490c7002a17a428880d6802f001438e83350e06223c00b88bd0eaa00a200ec5c9003a104c01180cb003d008e002871d066a1c0c43f843f033100762e4817f003e0b5c00b801d00bd007e02e80050bca13c400f80d28043179400480df016205fc0e48005003600a400fcaad218e00540a9813500e9006e19b886908f9005e00286490dc5002600080090035004e0028259077e007a004c0170012004c0c0801102ca2e1400383bf297e33f446240138c9600440d68009002e2e141df8095000e2f24009801fa97e167445f86df06f9005e0d685e5000e002400b8095003e52fc45f886b08fa00040768bb0803f000421d4017812a179401081ad000e00040048025003e005c0298b26803f0004012800905722c8c58d801f235900860c586ed0de201740d68023004213b2011c0950002002401180a30875008e00080f31761002600081bb00120204011801101ea1a9401380c9004a55740144027823a008c00880f50012020408f948110ba418401480f10ea9008e011801101e9008e000811d0012020401686a50162008c0e184ed0b9603fc09e85870075008e08f80010b920474011802d0162002404086a5037217dc42e8867000a00aa004c0110012009a015d577035a02ca013c00101f90026004818b00ba059437886ed00430d4c0da400989da008404a811f032e000407a811d041a00b405893cb10ba219c2e587150012185a010c4ed01ea008408e8187035a02cc04a800700ba047cb2b81c50ca202a48008fe10826292406c89e0804300440108095023d008607a8315023a001432881ad016611f443480ff076601acafb84ec803f574c23e401d82a6049a00cc71907fa0cd4863953b12ce51e40ac81dd09ba0bcc3f490c301f6018c08d813b111a1a9c33e875d013613dc0ad4017970e0efc08f4015877e4e5c0db87e90fd641843fa8809297e527497e83db07ba))) (q (ReplayFast.packedGroup 4 0x200bc00700ba4b8a003c01101fe001a000c00117e10056000802c80270004048400f8002323a006c00116bd002e0008c88800f000400480130e06002c02d800d035a287452a8007018a003c00c400d835a0004005805b001204d400989ff0081002e0098095000200940028091001206b400a800b001a00ca00ac001000a02440048a1f15aa04d400a401380020024381802d0026006c11b8017038603fc00180b1041a0dd406e86a12692218410b40178012004c00d823701fe0004002802d001205742c38135002e0d3c0c987e90d5234ac014401b800a02540494017800200b405880050012024c0ae820d06e1004e00280cf0176001406781630301001600e81530022000400d801704b21c74004801f005a007400981250b0e04d4b0483bb0fde1fa43f8886d1086000419a802d0c160014010818b0de2013c226809b0b9a057a010c2590e3a0844010401b803e004c00d401f802206b400f80090026182c011807314aa0cd400295fc8047054c00e40218c32187436e820b0a31007e000806d0012004c00f87eb2c1206b40008011008201b200fc0050022004c45e94bf035a2ff4000853d00d9005e00e80130012005c008801f035a2b4a00fc01102aa0014a5f88bd0fd658240a98a1c803b0004009800901fe007403c8011143a) (q (ReplayFast.packedGroup 1 0x240088007000a0004001800a8003001c002801500021a940068003001d00360e1801302a6003200ac6a10003005408d8703110200140538017035a) (ReplayFast.packedGroup 0 0x380010a7a000c002803c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39220 : (runProg 6 (evenMask 217) (s39220,get4 s39220 0) p39220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39220 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,Z7632,(R u1 Z4 1)⟩,⟨Z758,Z4687,Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5477 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u118 118),Z6773,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u76 Z185 76),Z3818,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z980,Z5017,Z980,Z980⟩,⟨(R u44 Z1836 44),Z5762,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2731,Z6894,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z361 71),(R Z4144 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R (R Z5157 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z6110,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7149,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4430,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1389,(R (R Z5318 u90 90) u107 107),Z1389,Z1389⟩,⟨(R u62 Z2358 62),Z6470,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,(R Z7444 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3645,(R Z7747 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z4917 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1740,Z5593,Z1740,Z1740⟩,⟨Z2642,Z6806,Z2642,Z2642⟩⟩,⟨⟨Z285,Z3862,Z285,Z285⟩,⟨Z1053,Z5052,Z1053,Z1053⟩,⟨(R Z1895 u38 38),(R Z5805 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u62 Z2777 62),(R Z6936 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4184 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u56 56),(R Z5198 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2185 u108 108),(R Z6194 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z3046 121),(R Z7210 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R Z4478 u107 107),Z652,Z652⟩,⟨(R u93 Z1485 93),(R Z5355 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6558 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3443,Z7494,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z7800,(R u1 Z40 1)⟩,⟨Z897,(R (R Z4943 u90 90) u107 107),Z897,Z897⟩,⟨Z1766,Z5628,Z1766,Z1766⟩,⟨Z2661,(R Z6841 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z310 7),Z3884,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1095,(R (R Z5080 u84 84) u90 90),Z1095,Z1095⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5966,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2863,(R Z7017 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z473,(R Z4266 u90 90),Z473,Z473⟩,⟨(R u121 Z1277 121),(R Z5238 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2245 44),Z6302,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3231 63),Z7300,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z690,Z4559,Z690,Z690⟩,⟨(R u63 Z1562 63),(R Z5391 u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u48 (R u44 Z2467 44) 48),Z6646,(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,⟨Z3505,(R Z7529 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R Z4982 u107 107),Z940,Z940⟩,⟨Z1818,(R Z5675 u107 107),Z1818,Z1818⟩,⟨(R Z2689 u56 56),Z6867,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4099,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u118 118),(R Z5119 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2018 71),Z6034,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z7075,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4308 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1369,Z5273,Z1369,Z1369⟩,⟨(R Z2320 u61 61),(R Z6382 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3333,Z7402,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z719 7),(R Z4602 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5441,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6741,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3546,Z7586,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R Z7679 u104 104),(R u1 Z12 1)⟩,⟨(R u76 Z795 76),Z4704,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1698 65),Z5484,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u118 118),Z6780,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,(R Z5024 u107 107),Z989,Z989⟩,⟨Z1847,Z5774,Z1847,Z1847⟩,⟨(R Z2741 u61 61),Z6899,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4154 u84 84) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6126,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7164 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z621,(R Z4436 u107 107),Z621,Z621⟩,⟨Z1393,(R Z5323 u90 90),Z1393,Z1393⟩,⟨(R u126 Z2380 126),(R Z6494 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z7458,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3654,(R Z7753 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4924,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z5609,Z1746,Z1746⟩,⟨Z2646,(R Z6813 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u102 Z289 102),Z3868,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1060 93),(R Z5061 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1900 102),Z5823,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2825,(R Z6949 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),Z4205,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R Z5204 u90 90),Z1222,Z1222⟩,⟨(R u44 Z2191 44),Z6222,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7252 u28 28) u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z663,Z4489,Z663,Z663⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5361 u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6574,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3449,(R Z7502 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7824 u104 104),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),(R Z4948 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1787,Z5641,Z1787,Z1787⟩,⟨Z2665,(R Z6846 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z316 7),Z3951,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1101 u30 30),(R (R Z5086 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7048 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4278 u90 90) u107 107),Z484,Z484⟩,⟨(R (R Z1310 u28 28) u30 30),Z5243,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u48 (R u44 Z2253 44) 48),Z6322,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7314,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z699,Z4571,Z699,Z699⟩,⟨(R Z1574 u29 29),(R Z5403 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2509 57),Z6670,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3515,(R Z7541 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z956,Z4987,Z956,Z956⟩,⟨(R u44 Z1823 44),Z5683,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2695,(R Z6876 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z333 71),Z4115,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1128 u118 118),(R Z5125 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2023 71),Z6050,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z7087,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4324,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1374,(R Z5280 u107 107),Z1374,Z1374⟩,⟨Z2330,Z6402,Z2330,Z2330⟩,⟨Z3352,Z7408,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),(R Z4616 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z5448,Z1640,Z1640⟩,⟨Z2573,Z6752,Z2573,Z2573⟩,⟨Z3563,(R Z7591 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7700 u104 104),(R u1 Z16 1)⟩,⟨(R Z808 u112 112),(R (R Z4905 u84 84) u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u65 Z1704 65),Z5497,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6790,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z996 u28 28),Z5031,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5781,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2757,Z6920,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z389 1),(R Z4165 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5179 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2143,Z6142,Z2143,Z2143⟩,⟨(R u57 Z3021 57),Z7185,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4451,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u76 Z1439 76),(R (R Z5343 u90 90) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),(R Z6514 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3420,(R Z7469 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7766 u28 28),(R u65 Z32 65)⟩,⟨Z873,Z4931,Z873,Z873⟩,⟨Z1752,Z5615,Z1752,Z1752⟩,⟨Z2651,Z6823,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z293 102),Z3876,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1072,(R Z5068 u84 84),Z1072,Z1072⟩,⟨Z1911,Z5833,Z1911,Z1911⟩,⟨(R u63 Z2842 63),Z6958,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z450,Z4223,Z450,Z450⟩,⟨(R Z1229 u84 84),(R Z5213 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2197 44),Z6242,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3121 u108 108),(R Z7273 u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z676 u30 30),Z4495,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5377 u90 90),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6594,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3455,(R Z7512 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R Z4957 u107 107),Z917,Z917⟩,⟨Z1794,(R Z5663 u107 107),Z1794,Z1794⟩,⟨Z2670,(R Z6851 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z320 71),(R Z4059 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R Z5094 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5998,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z7061,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4291 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,Z5252,Z1341,Z1341⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨Z3319,(R Z7333 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z703,Z4581,Z703,Z703⟩,⟨(R u93 Z1590 93),(R Z5410 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2535 121),Z6702,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,Z7551,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R Z967 u84 84),Z4996,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u44 Z1827 44),Z5696,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2703 120),Z6886,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4126 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5133 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z6070,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4334 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1378,Z5290,Z1378,Z1378⟩,⟨(R Z2342 u125 125),Z6422,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,Z7416,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z740 71),Z4632,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1656 u128 128),(R Z5464 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2582,Z6758,Z2582,Z2582⟩,⟨Z3569,(R Z7596 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R (R Z7736 u28 28) u104 104),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z4912 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1732,Z5588,Z1732,Z1732⟩,⟨Z2635,(R Z6796 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z261,Z3858,Z261,Z261⟩,⟨Z1046,Z5043,Z1046,Z1046⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5792 u107 107),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6926,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4172 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1196,(R Z5188 u84 84),Z1196,Z1196⟩,⟨Z2161,Z6174,Z2161,Z2161⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7197 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u93 Z635 93),Z4463,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1478 93),(R Z5348 u90 90),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6538 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3427,Z7487,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R Z7777 u104 104),(R u1 Z36 1)⟩,⟨Z881,(R Z4937 u90 90),Z881,Z881⟩,⟨(R u102 Z1756 102),(R Z5621 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2657,Z6832,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),Z3880,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,(R (R Z5075 u84 84) u90 90),Z1082,Z1082⟩,⟨(R u102 Z1957 102),Z5864,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2854 120),Z6979,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R Z463 u12 12),Z4236,(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u57 Z1245 57),Z5218,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z6266,Z2207,Z2207⟩,⟨(R u126 Z3205 126),Z7290,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z680,(R Z4553 u107 107),Z680,Z680⟩,⟨(R u126 Z1542 126),(R (R Z5384 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u48 (R u44 Z2459 44) 48),Z6622,(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,⟨Z3498,(R Z7522 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z4962,Z926,Z926⟩,⟨Z1814,Z5668,Z1814,Z1814⟩,⟨Z2680,(R Z6858 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z325 71),Z4083,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1113,(R Z5100 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1995 7),Z6018,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z7069,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4296 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1363 u28 28),(R Z5268 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,Z6366,Z2313,Z2313⟩,⟨Z3324,Z7367,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z710 7),(R Z4590 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5434 u107 107),Z1614,Z1614⟩,⟨(R u121 Z2544 121),(R Z6721 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3528,Z7564,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z164,Z3805,Z164,Z164⟩,⟨Z973,(R Z5012 u107 107),Z973,Z973⟩,⟨(R u44 Z1832 44),(R Z5755 u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2716 u84 84),Z6890,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4132 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z5151 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6094,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7123 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4352,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1385,Z5308,Z1385,Z1385⟩,⟨(R Z2347 u125 125),Z6450,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,(R Z7434 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),Z4675,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5469,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,Z6767,Z2589,Z2589⟩,⟨Z3575,Z7615,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R Z7649 u28 28),(R u1 Z5 1)⟩,⟨Z761,Z4688,Z761,Z761⟩,⟨(R u65 Z1692 65),(R Z5479 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u118 118),(R Z6774 u104 104),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R Z190 u84 84),Z3821,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z982,Z5019,Z982,Z982⟩,⟨Z1837,Z5763,Z1837,Z1837⟩,⟨Z2735,Z6895,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),(R Z4151 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R Z5159 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6114,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7153 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z599,Z4431,Z599,Z599⟩,⟨Z1390,(R Z5319 u90 90),Z1390,Z1390⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6474 u104 104),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3385,(R (R Z7448 u28 28) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R (R Z7749 u28 28) u104 104),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4919 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,Z5594,Z1741,Z1741⟩,⟨Z2643,(R Z6808 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u102 Z286 102),Z3863,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1054 93),(R (R Z5057 u84 84) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1897,(R Z5807 u107 107),Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z6939,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4191 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,(R (R Z5199 u90 90) u107 107),Z1210,Z1210⟩,⟨(R Z2186 u108 108),Z6202,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z3048 121),(R Z7217 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,(R Z4479 u107 107),Z653,Z653⟩,⟨(R u93 Z1487 93),(R Z5357 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2413 63),(R Z6562 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3445,(R Z7496 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R Z7809 u104 104),(R u1 Z41 1)⟩,⟨Z909,(R Z4944 u90 90),Z909,Z909⟩,⟨Z1771,Z5630,Z1771,Z1771⟩,⟨Z2662,(R Z6842 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z312 7),Z3885,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1097 u30 30),(R (R Z5082 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5970,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2864,Z7025,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z477 76),(R Z4268 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5239,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u48 (R u44 Z2247 44) 48),(R Z6310 u28 28),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7302 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z692,Z4565,Z692,Z692⟩,⟨(R u63 Z1563 63),(R Z5392 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u48 (R u44 Z2472 44) 48),Z6650,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,⟨Z3506,(R Z7530 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,Z4983,Z941,Z941⟩,⟨Z1819,(R Z5676 u107 107),Z1819,Z1819⟩,⟨(R Z2691 u56 56),Z6868,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4103,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1125 u118 118),(R Z5121 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2019 71),Z6038,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7077 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z573 76),Z4319,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1370,Z5275,Z1370,Z1370⟩,⟨(R Z2321 u61 61),Z6390,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3339,Z7403,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),(R Z4603 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,Z5444,Z1635,Z1635⟩,⟨Z2556,(R Z6743 u104 104),Z2556,Z2556⟩,⟨Z3547,(R Z7588 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R (R Z7692 u28 28) u104 104),(R u1 Z13 1)⟩,⟨(R u76 Z796 76),Z4715,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1700 65),Z5486,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6783 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z991 u28 28),(R Z5025 u107 107),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1848,Z5775,Z1848,Z1848⟩,⟨(R Z2743 u61 61),Z6900,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4155 u84 84) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5168 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u107 107),(R Z6130 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3018,(R Z7165 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z623 u29 29),Z4439,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u76 Z1426 76),(R Z5325 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6502,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3412,Z7461,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R (R Z7760 u28 28) u104 104),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4925,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1749 102),Z5611,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2647,Z6815,Z2647,Z2647⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨Z1062,(R Z5063 u84 84),Z1062,Z1062⟩,⟨(R u102 Z1902 102),Z5824,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u63 Z2836 63),Z6950,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4207,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1223 120),(R Z5206 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u44 Z2193 44),Z6226,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3106,(R Z7254 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z665,Z4491,Z665,Z665⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5373 u90 90) u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6578,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3451,Z7503,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7825 u104 104),(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4950 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,Z5643,Z1788,Z1788⟩,⟨Z2666,(R Z6847 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z317 7),Z3959,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1102 u30 30),(R Z5090 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1981 7),Z5986,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7050,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4279 u90 90) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5245,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z6330 u104 104),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7320,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z700,Z4573,Z700,Z700⟩,⟨(R u93 Z1580 93),(R Z5404 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2512 57),(R Z6678 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,Z7543,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z4989,Z958,Z958⟩,⟨Z1824,Z5685,Z1824,Z1824⟩,⟨(R u120 Z2697 120),Z6881,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,⟨Z1129,(R Z5128 u84 84),Z1129,Z1129⟩,⟨(R Z2024 u104 104),Z6054,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2953 121),Z7088,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4329,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1375,(R Z5281 u107 107),Z1375,Z1375⟩,⟨Z2332,Z6406,Z2332,Z2332⟩,⟨Z3353,Z7409,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z733 71),Z4627,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,Z5449,Z1649,Z1649⟩,⟨Z2576,(R Z6754 u28 28),Z2576,Z2576⟩,⟨Z3564,(R (R Z7592 u28 28) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R Z7713 u104 104),(R u1 Z17 1)⟩,⟨Z811,(R Z4908 u84 84),Z811,Z811⟩,⟨Z1712,Z5499,Z1712,Z1712⟩,⟨Z2626,Z6791,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3839,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5032,Z1023,Z1023⟩,⟨(R (R Z1866 u104 104) u108 108),Z5784,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2758,(R Z6922 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z392 1),(R Z4167 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5181 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R Z6150 u104 104),Z2145,Z2145⟩,⟨(R u57 Z3022 57),Z7189,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z629,Z4452,Z629,Z629⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5344 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6522,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3422,Z7471,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R Z7768 u28 28),(R u65 Z33 65)⟩,⟨Z875,Z4932,Z875,Z875⟩,⟨Z1753,(R Z5617 u107 107),Z1753,Z1753⟩,⟨Z2652,Z6826,Z2652,Z2652⟩⟩,⟨⟨Z294,Z3877,Z294,Z294⟩,⟨Z1076,(R Z5069 u84 84),Z1076,Z1076⟩,⟨Z1914,Z5853,Z1914,Z1914⟩,⟨(R u63 Z2843 63),(R Z6961 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z457,Z4231,Z457,Z457⟩,⟨Z1235,Z5214,Z1235,Z1235⟩,⟨(R u44 Z2198 44),Z6250,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3123 u108 108) u128 128),Z7275,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R Z677 u30 30),Z4505,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5378 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6602,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3456,Z7513,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z921,Z4958,Z921,Z921⟩,⟨Z1797,Z5664,Z1797,Z1797⟩,⟨Z2674,Z6853,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),Z4062,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1107,(R Z5096 u84 84),Z1107,Z1107⟩,⟨(R u7 Z1990 7),Z6002,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2935 57),Z7062,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4292 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1355,Z5253,Z1355,Z1355⟩,⟨Z2296,Z6354,Z2296,Z2296⟩,⟨Z3321,Z7337,Z3321,Z3321⟩⟩,⟨⟨Z704,Z4582,Z704,Z704⟩,⟨(R u93 Z1591 93),(R Z5413 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2538 121),Z6713,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,(R Z7558 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3795,Z160,Z160⟩,⟨(R Z968 u84 84),Z4997,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1828,Z5700,Z1828,Z1828⟩,⟨(R u120 Z2704 120),Z6887,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4127 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5136 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6074,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),(R Z7102 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4339,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1379,Z5299,Z1379,Z1379⟩,⟨(R Z2344 u125 125),(R Z6430 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,(R Z7418 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),Z4635,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1658 u128 128),Z5465,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2584,(R Z6759 u104 104),Z2584,Z2584⟩,⟨Z3570,(R Z7600 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7741 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4913 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u38 38),(R Z5589 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2637,Z6799,Z2637,Z2637⟩⟩,⟨⟨Z268,Z3859,Z268,Z268⟩,⟨(R Z1047 u29 29),Z5045,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1871,(R Z5794 u107 107),Z1871,Z1871⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6927 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4175 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1203,(R Z5193 u90 90),Z1203,Z1203⟩,⟨Z2171,Z6178,Z2171,Z2171⟩,⟨(R u57 Z3032 57),Z7199,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4464,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1479 93),(R Z5350 u90 90),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6542 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3428,Z7490,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R Z7788 u104 104),(R u1 Z37 1)⟩,⟨Z882,(R Z4939 u90 90),Z882,Z882⟩,⟨(R u102 Z1757 102),(R Z5623 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2658,(R Z6834 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R (R Z5076 u84 84) u90 90),Z1088,Z1088⟩,⟨(R u102 Z1959 102),Z5954,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u120 Z2855 120),(R Z6982 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z464 u12 12),Z4247,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1251 57),Z5220,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2215,(R Z6274 u104 104),Z2215,Z2215⟩,⟨(R u126 Z3206 126),Z7294,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z682,(R Z4554 u107 107),Z682,Z682⟩,⟨(R u126 Z1546 126),(R (R Z5385 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u48 (R u44 Z2461 44) 48),Z6630,(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,⟨Z3500,(R Z7523 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,Z4964,Z932,Z932⟩,⟨(R Z1815 u107 107),Z5670,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2681,Z6861,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z326 71),Z4084,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R Z5115 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6022,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),(R Z7072 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4299 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1364 u28 28),Z5269,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2316 u61 61),Z6370,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3326,(R Z7389 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),(R Z4592 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5435,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6724,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,(R Z7568 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3806,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z974,Z5013,Z974,Z974⟩,⟨(R u44 Z1833 44),(R Z5756 u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2719,(R Z6891 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),(R Z4139 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5152 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),Z6098,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2965,(R Z7128 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4363,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1386,(R Z5314 u90 90),Z1386,Z1386⟩,⟨Z2348,(R Z6454 u28 28),Z2348,Z2348⟩,⟨Z3378,Z7437,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z749 71),Z4676,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1668 1),Z5471,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2590,(R Z6769 u28 28),Z2590,Z2590⟩,⟨Z3577,(R Z7624 u104 104),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z7661,(R u1 Z6 1)⟩,⟨(R u48 Z774 48),Z4696,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u65 Z1694 65),Z5482,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,Z6776,Z2610,Z2610⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z983,(R Z5021 u107 107),Z983,Z983⟩,⟨(R u44 Z1838 44),Z5764,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2738,(R Z6896 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z363 71),(R Z4152 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R (R Z5160 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6118,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7155,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z603,(R Z4433 u107 107),Z603,Z603⟩,⟨Z1391,(R Z5321 u90 90),Z1391,Z1391⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6486,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3386,(R Z7450 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R Z7751 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4921 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1743 102),Z5596,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2644,Z6811,Z2644,Z2644⟩⟩,⟨⟨Z287,Z3864,Z287,Z287⟩,⟨Z1056,(R Z5058 u84 84),Z1056,Z1056⟩,⟨(R u102 Z1898 102),(R Z5809 u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u62 Z2790 62),(R Z6941 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4195,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),(R Z5202 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2187,Z6206,Z2187,Z2187⟩,⟨(R u121 Z3059 121),Z7224,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,(R Z4480 u107 107),Z654,Z654⟩,⟨(R u93 Z1490 93),(R Z5358 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 Z2415 63),(R Z6566 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3446,Z7498,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R Z7810 u104 104),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4946 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1773,Z5638,Z1773,Z1773⟩,⟨Z2663,(R (R Z6843 u28 28) u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z314 7),Z3886,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1098 u30 30),(R (R Z5083 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5974,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z2877 u127 127),(R Z7028 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4274 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5241,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6314,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7310 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z695,Z4566,Z695,Z695⟩,⟨(R u63 Z1571 63),(R Z5393 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6654 u104 104),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3509,Z7532,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z4985,Z942,Z942⟩,⟨(R u44 Z1820 44),(R Z5678 u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 Z2693 120),Z6871,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4107,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1126 u118 118),(R Z5122 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2021 71),Z6042,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),Z7079,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4321,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1372,(R Z5277 u107 107),Z1372,Z1372⟩,⟨Z2323,Z6394,Z2323,Z2323⟩,⟨Z3341,Z7404,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),(R Z4614 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z5445 u107 107),Z1637,Z1637⟩,⟨Z2560,Z6745,Z2560,Z2560⟩,⟨Z3550,(R Z7589 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R Z7694 u28 28),(R u1 Z14 1)⟩,⟨Z798,Z4716,Z798,Z798⟩,⟨(R u65 Z1701 65),Z5494,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6786,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z992 u28 28),(R Z5027 u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1854,Z5777,Z1854,Z1854⟩,⟨(R Z2744 u61 61),Z6918,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4159 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1171 71),(R Z5170 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6134,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7176,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z624 u29 29),Z4447,(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1427,(R Z5340 u90 90),Z1427,Z1427⟩,⟨(R u126 Z2384 126),Z6506,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,(R Z7463 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R (R Z7761 u28 28) u104 104),(R u65 Z30 65)⟩,⟨Z859,Z4927,Z859,Z859⟩,⟨(R u102 Z1750 102),Z5612,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2648,Z6817,Z2648,Z2648⟩⟩,⟨⟨(R u102 Z291 102),Z3874,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1064 93),(R (R Z5064 u84 84) u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1903 102),Z5826,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u63 Z2839 63),Z6952,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z436,Z4214,Z436,Z436⟩,⟨(R u120 Z1224 120),Z5210,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u44 Z2194 44),Z6234,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7260 u104 104),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z667,Z4492,Z667,Z667⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5374 u90 90),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6582 u104 104),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3452,Z7505,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u90 90),Z4954,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1790,Z5645,Z1790,Z1790⟩,⟨Z2668,Z6849,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),(R Z4051 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5092 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z5990 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7055,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z493,(R (R Z4280 u90 90) u107 107),Z493,Z493⟩,⟨(R Z1312 u28 28),Z5248,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2256 44),Z6338,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3317,(R Z7322 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z701,Z4574,Z701,Z701⟩,⟨(R u93 Z1581 93),(R Z5406 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2518 57),(R Z6682 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,(R Z7547 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),Z4992,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,Z5693,Z1825,Z1825⟩,⟨(R u120 Z2698 120),Z6884,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4123 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R (R Z5129 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6062 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2955 121),(R Z7090 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4331,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1376,(R Z5283 u107 107),Z1376,Z1376⟩,⟨Z2334,(R Z6409 u28 28),Z2334,Z2334⟩,⟨Z3355,Z7412,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z736 71),Z4628,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1654 u128 128),Z5450,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2579,Z6755,Z2579,Z2579⟩,⟨Z3566,(R Z7594 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7724 u104 104),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4909 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,Z5501,Z1720,Z1720⟩,⟨Z2632,Z6793,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3841,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1030,Z5034,Z1030,Z1030⟩,⟨(R Z1867 u104 104),(R Z5790 u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2761,Z6924,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z396 1),(R Z4168 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,(R Z5183 u84 84),Z1182,Z1182⟩,⟨(R u44 Z2149 44),Z6158,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7192 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u93 Z631 93),Z4455,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1475 93),(R Z5346 u90 90),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2401,Z6526,Z2401,Z2401⟩,⟨Z3424,(R Z7480 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,Z7769,(R u65 Z34 65)⟩,⟨Z877,Z4933,Z877,Z877⟩,⟨Z1754,(R Z5619 u107 107),Z1754,Z1754⟩,⟨Z2655,Z6828,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z302 7),Z3878,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,(R Z5071 u84 84),Z1077,Z1077⟩,⟨Z1923,Z5855,Z1923,Z1923⟩,⟨(R Z2848 u56 56),Z6965,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z459,Z4232,Z459,Z459⟩,⟨(R u57 Z1239 57),Z5216,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,(R Z6254 u28 28),Z2202,Z2202⟩,⟨(R u62 Z3191 62),Z7276,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z678 u30 30),Z4506,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5380 u90 90),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u48 (R u44 Z2455 44) 48),Z6606,(R u48 (R u44 Z2455 44) 48),(R u48 (R u44 Z2455 44) 48)⟩,⟨Z3458,Z7515,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,Z4960,Z922,Z922⟩,⟨Z1803,Z5666,Z1803,Z1803⟩,⟨Z2675,Z6856,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z322 71),Z4063,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z5097 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6006,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2936 57),(R Z7063 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4293 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,Z5254,Z1358,Z1358⟩,⟨Z2304,Z6358,Z2304,Z2304⟩,⟨Z3322,Z7340,Z3322,Z3322⟩⟩,⟨⟨Z705,Z4583,Z705,Z705⟩,⟨(R Z1604 u127 127),Z5431,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2541 121),Z6714,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3525,(R Z7559 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3801,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z969,Z4998,Z969,Z969⟩,⟨(R u44 Z1829 44),Z5703,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2706,Z6888,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4128 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),(R Z6082 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z7112,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4347,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨(R Z2345 u125 125),Z6438,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7421,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),Z4643,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z5467,Z1659,Z1659⟩,⟨Z2585,Z6761,Z2585,Z2585⟩,⟨Z3572,Z7602,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z7743 u28 28) u104 104),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4915 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u38 38),Z5590,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2638,(R Z6801 u104 104),Z2638,Z2638⟩⟩,⟨⟨(R Z269 u38 38),Z3860,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1049 u29 29),Z5047,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1893 u38 38),(R Z5802 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6929,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4176 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u56 56),(R Z5195 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,Z6182,Z2180,Z2180⟩,⟨(R u57 Z3033 57),(R Z7205 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4474,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1481 93),(R Z5353 u90 90),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u48 Z2408 48),(R Z6546 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3430,(R Z7491 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R Z7789 u104 104),(R u1 Z38 1)⟩,⟨Z884,(R Z4940 u90 90),Z884,Z884⟩,⟨Z1762,Z5626,Z1762,Z1762⟩,⟨Z2659,(R Z6839 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z308 7),Z3882,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1089,(R (R Z5078 u84 84) u90 90),Z1089,Z1089⟩,⟨(R u102 Z1968 102),Z5958,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u120 Z2857 120),(R Z6987 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4263 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5235,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6294,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u126 Z3209 126),Z7295,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z683,(R Z4555 u107 107),Z683,Z683⟩,⟨Z1553,(R (R Z5386 u90 90) u107 107),Z1553,Z1553⟩,⟨(R u48 Z2463 48),(R Z6634 u104 104),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3501,(R Z7524 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,Z4979,Z935,Z935⟩,⟨(R Z1816 u107 107),(R Z5672 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2682,(R Z6864 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z327 71),(R Z4086 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1116,(R Z5117 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1997 7),Z6026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7073,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4306 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1365 u28 28),Z5271,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2318 u61 61),Z6374,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3327,Z7398,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z714 7),(R Z4598 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6728,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,(R Z7578 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3808,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z976,Z5015,Z976,Z976⟩,⟨Z1834,(R Z5757 u107 107),Z1834,Z1834⟩,⟨Z2720,Z6892,Z2720,Z2720⟩⟩,⟨⟨(R u7 Z343 7),(R Z4140 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5153 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),Z6102,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4364,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1387,(R Z5315 u90 90),Z1387,Z1387⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6462,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3380,(R Z7439 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),Z4680,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R Z5475 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6770,Z2596,Z2596⟩,⟨Z3579,(R Z7625 u104 104),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R Z7673 u104 104),(R u1 Z7 1)⟩,⟨(R u76 Z785 76),Z4703,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1695 65),Z5483,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u118 118),Z6779,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z986,(R Z5023 u107 107),Z986,Z986⟩,⟨Z1841,Z5766,Z1841,Z1841⟩,⟨(R Z2740 u61 61),Z6898,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4153 u84 84) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R (R Z5161 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6122,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7160,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4434 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1392,(R Z5322 u90 90),Z1392,Z1392⟩,⟨(R u62 Z2367 62),Z6490,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3388,(R Z7456 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7752 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4922,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1744 102),(R Z5608 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2645,Z6812,Z2645,Z2645⟩⟩,⟨⟨(R u102 Z288 102),Z3866,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1058 93),(R Z5060 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1899 102),(R Z5812 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6947,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z428 65),Z4203,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1217 120),(R Z5203 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2188 u108 108),(R Z6214 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3071,(R Z7243 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z657,Z4484,Z657,Z657⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5359 u90 90),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u63 Z2418 63),Z6570,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3447,Z7501,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,Z7816,(R u1 Z44 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4947 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1782,Z5639,Z1782,Z1782⟩,⟨Z2664,(R Z6845 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z315 7),(R Z3903 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1100 u30 30),(R (R Z5084 u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5978,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u120 Z2911 120),(R Z7043 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4275 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1296,Z5242,Z1296,Z1296⟩,⟨(R u44 Z2250 44),Z6318,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7313,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,Z4567,Z696,Z696⟩,⟨(R u63 Z1572 63),(R Z5395 u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2507,Z6666,Z2507,Z2507⟩,⟨Z3512,(R Z7534 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z4986,Z943,Z943⟩,⟨Z1822,Z5681,Z1822,Z1822⟩,⟨Z2694,(R Z6875 u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z332 71),Z4114,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1127 u118 118),(R Z5123 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2022 71),Z6046,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),(R Z7085 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4322,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1373,(R Z5279 u107 107),Z1373,Z1373⟩,⟨Z2325,Z6398,Z2325,Z2325⟩,⟨Z3351,(R Z7406 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),(R Z4615 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,Z5446,Z1638,Z1638⟩,⟨Z2567,Z6748,Z2567,Z2567⟩,⟨Z3551,(R Z7590 u28 28),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R Z7695 u28 28),(R u1 Z15 1)⟩,⟨(R u76 Z801 76),(R Z4904 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1703 65),Z5495,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z6788 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z994 u28 28),Z5030,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1860,Z5779,Z1860,Z1860⟩,⟨(R Z2745 u61 61),Z6919,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z387,(R Z4160 u84 84),Z387,Z387⟩,⟨(R u71 Z1172 71),(R Z5178 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2141,Z6138,Z2141,Z2141⟩,⟨(R u57 Z3020 57),Z7179,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4448,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u76 Z1430 76),(R Z5342 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6510,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3415,Z7465,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R (R Z7762 u28 28) u104 104),(R u65 Z31 65)⟩,⟨Z864,Z4929,Z864,Z864⟩,⟨(R u102 Z1751 102),Z5613,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2649,Z6822,Z2649,Z2649⟩⟩,⟨⟨(R u102 Z292 102),Z3875,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1067 93),(R Z5067 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1905 102),Z5830,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2840 63),Z6953,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z440,Z4215,Z440,Z440⟩,⟨(R u120 Z1228 120),Z5212,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u44 Z2196 44),Z6238,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7262,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z675 u30 30),Z4494,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5376 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6590,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3454,Z7506,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4956,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1791,Z5648,Z1791,Z1791⟩,⟨Z2669,Z6850,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),Z4055,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1104,(R (R Z5093 u84 84) u107 107),Z1104,Z1104⟩,⟨(R u7 Z1986 7),Z5994,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7058 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4283 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5249 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u48 (R u44 Z2259 44) 48),Z6342,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3318,Z7332,Z3318,Z3318⟩⟩,⟨⟨Z702,Z4575,Z702,Z702⟩,⟨(R u93 Z1582 93),(R Z5408 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2522 57),(R Z6686 u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3521,Z7549,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3792,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R Z4993 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z1826 44),Z5694,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2700,Z6885,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z336 7),(R Z4124 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5132 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6066,Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z7092,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4332,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1377,Z5286,Z1377,Z1377⟩,⟨Z2336,(R Z6410 u28 28),Z2336,Z2336⟩,⟨Z3357,(R Z7413 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z739 71),Z4631,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1655 u128 128),Z5452,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2581,Z6757,Z2581,Z2581⟩,⟨Z3568,(R Z7595 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7733 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4911 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,Z5504,Z1726,Z1726⟩,⟨Z2634,Z6795,Z2634,Z2634⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R Z1044 u29 29),Z5042,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5791 u107 107),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6925,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4170 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1193,(R Z5185 u84 84),Z1193,Z1193⟩,⟨(R u44 Z2151 44),Z6162,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7195,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z632,Z4462,Z632,Z632⟩,⟨(R u93 Z1476 93),(R Z5347 u90 90),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u48 Z2402 48),(R Z6534 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3425,(R Z7481 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3689,(R Z7771 u104 104),Z35⟩,⟨Z879,Z4935,Z879,Z879⟩,⟨(R u102 Z1755 102),(R Z5620 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2656,(R Z6829 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),Z3879,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R (R Z5073 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u102 Z1955 102),Z5858,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u120 Z2852 120),Z6976,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R Z462 u12 12),Z4235,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1244 57),Z5217,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,Z6262,Z2204,Z2204⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7284 u104 104),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z679,Z4508,Z679,Z679⟩,⟨(R u126 Z1541 126),(R (R Z5382 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 Z2458 48),(R Z6610 u104 104),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3489,(R Z7517 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z924,Z4961,Z924,Z924⟩,⟨(R Z1813 u107 107),Z5667,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2676,Z6857,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z324 71),Z4071,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,(R Z5098 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z6010 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z7068,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,(R Z4295 u90 90),Z519,Z519⟩,⟨(R Z1362 u28 28),Z5256,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2310,(R Z6362 u28 28),Z2310,Z2310⟩,⟨Z3323,(R Z7365 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),Z4584,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6715,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3527,(R Z7560 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3803,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z971,Z5000,Z971,Z971⟩,⟨Z1831,(R Z5753 u107 107),Z1831,Z1831⟩,⟨(R u120 Z2709 120),Z6889,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4131 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5149 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),Z6090,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),Z7115,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4351,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1384,Z5305,Z1384,Z1384⟩,⟨(R Z2346 u125 125),Z6446,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,(R Z7424 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),Z4644,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5468,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2586,Z6766,Z2586,Z2586⟩,⟨Z3574,(R Z7613 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7745 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4916 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1739 102),Z5592,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2640,Z6803,Z2640,Z2640⟩⟩,⟨⟨(R Z270 u38 38),Z3861,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1051 93),Z5049,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1894 u38 38),(R Z5803 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2771 u125 125),Z6933,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4183 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u56 56),(R Z5196 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u108 108),Z6190,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3034 57),Z7208,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z647,(R Z4477 u107 107),Z647,Z647⟩,⟨(R u93 Z1484 93),(R (R Z5354 u90 90) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R (R Z6550 u28 28) u104 104),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3441,Z7493,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z7798 u104 104),(R u1 Z39 1)⟩,⟨Z887,(R Z4942 u90 90),Z887,Z887⟩,⟨Z1765,Z5627,Z1765,Z1765⟩,⟨Z2660,(R Z6840 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z309 7),Z3883,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1092,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1092,Z1092⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5962,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u120 Z2858 120),(R (R Z6996 u28 28) u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4264 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),Z5237,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2244 44),Z6298,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7297 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z689,(R Z4556 u107 107),Z689,Z689⟩,⟨(R u63 Z1560 63),(R (R Z5388 u90 90) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6642,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3503,(R Z7528 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨Z938,Z4981,Z938,Z938⟩,⟨(R Z1817 u107 107),(R Z5674 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2686,Z6866,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z328 71),Z4091,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,(R (R Z5118 u84 84) u107 107),Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z6030,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z7074,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z531,(R Z4307 u90 90),Z531,Z531⟩,⟨(R Z1366 u28 28),Z5272,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2319 u61 61),Z6378,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3328,(R Z7401 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),(R Z4599 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5438,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6738 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3545,Z7581,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3811,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z977,Z5016,Z977,Z977⟩,⟨(R u44 Z1835 44),(R Z5759 u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2729,Z6893,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z344 7),(R Z4142 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5155 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2102 57),Z6106,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7147 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4423,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1388,(R Z5317 u90 90),Z1388,Z1388⟩,⟨(R u62 Z2354 62),Z6466,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,Z7442,Z3382,Z3382⟩⟩,⟨⟨Z754,Z4686,Z754,Z754⟩,⟨(R u1 Z1674 1),(R Z5476 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2602,Z6772,Z2602,Z2602⟩,⟨Z3609,Z7630,Z3609,Z3609⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39220 ok39220)
