import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s34197 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 1008911880251736208) (lf 1116978477548240924) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 141300197695665) (lf 1026937269984591924) (lf 141300197695665) (lf 141300197695665)) (node (lf 136355080093924) (lf 1044916486537379848) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 79791760605869320014209030) (lf 1026915279751708683) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12550758563) (lf 8412670146501176623132) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 9150449853951027707962) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 1044916486805815308) (lf 7986798647) (lf 7986798647))) (node (node (lf 1712273) (lf 9328754760) (lf 1712273) (lf 1712273)) (node (lf 105564995960976) (lf 116553870278696) (lf 105564995960976) (lf 105564995960976)) (node (lf 2023623) (lf 139646433067080) (lf 2023623) (lf 2023623)) (node (lf 3293449) (lf 7305676347593705472022) (lf 3293449) (lf 3293449))) (node (node (lf 1253513) (lf 83567715876888) (lf 1253513) (lf 1253513)) (node (lf 105015911276715) (lf 1116987273641525292) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 1103464381204840456) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 8191246172719034187814) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138823) (lf 1116976279532273688) (lf 1138823) (lf 1138823)) (node (lf 8338730055520019054755) (lf 85767007666204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 837769591081353270) (lf 15235342531) (lf 15235342531)) (node (lf 130857051963562) (lf 1044925282630533128) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1155085) (lf 123154631229492) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 94562832187432) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 8265096210403906191418) (lf 14027448519) (lf 14027448519)) (node (lf 16712130745) (lf 7674638245168773726220) (lf 16712130745) (lf 16712130745))) (node (node (lf 1220629) (lf 123154631229516) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 1117009263874179112) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2039961) (lf 1117018059967332424) (lf 2039961) (lf 2039961)) (node (lf 3277077) (lf 1044957169407737878) (lf 3277077) (lf 3277077))) (node (node (lf 6862900449933387776138) (lf 1026904284635496472) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 9150611975841031946284) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1103489670912180246) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 7674737344151785357360) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 9060122664) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 9150404801462079504412) (lf 125355869642884) (lf 125355869642884)) (node (lf 116561454579844) (lf 954863182198407222) (lf 116561454579844) (lf 116561454579844)) (node (lf 140203773452463) (lf 936849886690279432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647215) (lf 1008906381149601846) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 123151745187880) (lf 4228259887) (lf 4228259887)) (node (lf 6510223433) (lf 1008911876090298432) (lf 6510223433) (lf 6510223433)) (node (lf 141304358887615) (lf 1044925283435839508) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 954848892909928580) (lf 1026940568519524363) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 981879282806980652) (lf 135802102669479) (lf 135802102669479)) (node (lf 794715) (lf 1035951066443415628) (lf 794715) (lf 794715)) (node (lf 3162407) (lf 1044926384021225508) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 7822284261949826400280) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 954865381221548084) (lf 140200686117023) (lf 140200686117023)) (node (lf 130307766132901) (lf 1103490772168654896) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440993) (lf 1071965575314260038) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73735) (lf 126453166161960) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 9371810766343270563868) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453701) (lf 8486457137089800208438) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023651) (lf 1044949471886704648) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 1008908580441292858) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 102259682132008) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 9150539929242110165056) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 7453376399873705295892) (lf 17248821441) (lf 17248821441))) (node (node (lf 153933305790472) (lf 1117019160754192486) (lf 153933305790472) (lf 153933305790472)) (node (lf 136902151184537) (lf 7822257251347178405932) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101321435) (lf 9371954912317672259668) (lf 15101321435) (lf 15101321435)) (node (lf 3457325) (lf 828755801064947750) (lf 3457325) (lf 3457325))) (node (node (lf 12953313437) (lf 9150539907251877609496) (lf 12953313437) (lf 12953313437)) (node (lf 21475369022) (lf 116553870278708) (lf 21475369022) (lf 21475369022)) (node (lf 131407277777063) (lf 134705745477726) (lf 131407277777063) (lf 131407277777063)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 7084324429206577840156) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1008926169741606964) (lf 1597507) (lf 1597507)) (node (lf 16040960203) (lf 6493929528659879837704) (lf 16040960203) (lf 16040960203))) (node (node (lf 83572078723204) (lf 102258474123275) (lf 83572078723204) (lf 83572078723204)) (node (lf 26941055131661) (lf 8412697168098940895260) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1008908577555415098) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 6051225687487578062860) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 125353386082376) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 136347495497768) (lf 3959857203) (lf 3959857203)) (node (lf 14967005335) (lf 1035944469373550664) (lf 14967005335) (lf 14967005335)) (node (lf 3244301) (lf 882806692101259286) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 1116976278524985368) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221098) (lf 1008900880974053420) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843423) (lf 134702523547656) (lf 1843423) (lf 1843423)) (node (lf 3473729) (lf 1044931881982099498) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 819740903416971292) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 1026906483658752028) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 7674593206973476683784) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 139646432870411) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 1008900880973791272) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 9371900854828492554298) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 891813890684928012) (lf 2105589) (lf 2105589))) (node (node (lf 46732801187861) (lf 136347495530507) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 1035947767908483112) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354475966616) (lf 981901273039798348) (lf 136354475966616) (lf 136354475966616)) (node (lf 3277079) (lf 828753601236353050) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 819738699897421848) (lf 1286173) (lf 1286173)) (node (lf 35738356211743) (lf 864791188308672564) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 134702523777060) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 882809992917844030) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 102258474024971) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 7822257242551085383708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125358554259588) (lf 1035927976699035702) (lf 125358554259588) (lf 125358554259588)) (node (lf 24696963120) (lf 7305766411889671651336) (lf 24696963120) (lf 24696963120))) (node (node (lf 1302673) (lf 1035927976698888203) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 139646432870440) (lf 7449468971) (lf 7449468971)) (node (lf 123159329751184) (lf 1144019866924679232) (lf 123159329751184) (lf 123159329751184)) (node (lf 140204310257855) (lf 1044926382947483668) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84022336846697872777953286) (lf 1026943869403299936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 1116987273641361452) (lf 135802505322663) (lf 135802505322663)) (node (lf 794709) (lf 1117018059967332428) (lf 794709) (lf 794709)) (node (lf 3309863) (lf 7305703376888051138596) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 83567984574488) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 1035930175722176564) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229092) (lf 1103512762401538096) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457381) (lf 1044943977952362558) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122439) (lf 819749699509993516) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508196) (lf 1008892084880998428) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1477224663142137864) (lf 8412697182392592056374) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 1144016568389681163) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 1026922976333217832) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704818709) (lf 8486484164185122619456) (lf 5704818709) (lf 5704818709)) (node (lf 3227907) (lf 7674755343157132083220) (lf 3227907) (lf 3227907))) (node (node (lf 10268893321) (lf 6346382606463792283672) (lf 10268893321) (lf 10268893321)) (node (lf 136351858475160) (lf 864785691555921964) (lf 136351858475160) (lf 136351858475160)) (node (lf 17114603743) (lf 9372062998708729348180) (lf 17114603743) (lf 17114603743)) (node (lf 3375413) (lf 855785095410728998) (lf 3375413) (lf 3375413))) (node (node (lf 10537345169) (lf 9150593950447406153752) (lf 10537345169) (lf 10537345169)) (node (lf 106115691421873) (lf 126450682888244) (lf 106115691421873) (lf 106115691421873)) (node (lf 127008828350631) (lf 7231754255613330292744) (lf 127008828350631) (lf 127008828350631)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 9060286475) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 8043555121041219354652) (lf 11476967587) (lf 11476967587)) (node (lf 5570617411) (lf 1026943867054456884) (lf 5570617411) (lf 5570617411)) (node (lf 16040878283) (lf 7674521149379438624776) (lf 16040878283) (lf 16040878283))) (node (node (lf 106507) (lf 9328721972) (lf 106507) (lf 106507)) (node (lf 11068262641749675245580) (lf 8486511165991677591580) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 954865381221695546) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 7305604284502109274124) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 136348502523976) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 123151745384488) (lf 12550856883) (lf 12550856883)) (node (lf 16577716375) (lf 1035947767908483144) (lf 16577716375) (lf 16577716375)) (node (lf 3162383) (lf 7305766419586253045782) (lf 3162383) (lf 3162383))) (node (node (lf 102815008792731) (lf 7822194189957278826520) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 8043735273822407524396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843409) (lf 1103478675124649996) (lf 1843409) (lf 1843409)) (node (lf 3227973) (lf 882806693846089776) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 85767007469579) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 6863008536317934354460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 864791189114060854) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523735087) (lf 828759097586614280) (lf 8523735087) (lf 8523735087))) (node (node (lf 702640716170477700) (lf 100060390408199) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488486564) (lf 1144008871808172072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 8412724206189379584058) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 7305793435686459179020) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670547) (lf 1008922873824018516) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 1144037459110920232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 1117009263874179148) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473689) (lf 891813891624452122) (lf 3473689) (lf 3473689))) (node (node (lf 10537361557) (lf 837753098406936600) (lf 10537361557) (lf 10537361557)) (node (lf 69823216672799) (lf 981884780365135924) (lf 69823216672799) (lf 69823216672799)) (node (lf 195719848542276) (lf 1103512761596231716) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244369) (lf 891820490707484740) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 9328721960) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360931) (lf 9150422815860589019164) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217785703672605851654) (lf 981884780365316150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 8191237149027105013768) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 864793387331960843) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 100060658843688) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1026926274868248640) (lf 1728595) (lf 1728595)) (node (lf 1153061708849987774) (lf 891813891221798932) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10256632915856606773254) (lf 1117015861950873696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 819749695282135084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696349) (lf 8265123246295321624660) (lf 696349) (lf 696349)) (node (lf 3457321) (lf 891813892295540772) (lf 3457321) (lf 3457321))) (node (node (lf 1302679) (lf 1035911484024619032) (lf 1302679) (lf 1302679)) (node (lf 7084410014100092207262) (lf 954868679756480564) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808136231) (lf 134704134553680) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424615) (lf 1044949475913236548) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122313) (lf 94567328710700) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 954848888547278876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 9371954895824997842998) (lf 13893198019) (lf 13893198019)) (node (lf 2007269) (lf 6493920523659648335884) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 954868679756480523) (lf 9731940489) (lf 9731940489)) (node (lf 4362477609) (lf 105558217064488) (lf 4362477609) (lf 4362477609)) (node (lf 14295802005) (lf 8486529200181396406336) (lf 14295802005) (lf 14295802005)) (node (lf 3449251) (lf 7305604289999667413014) (lf 3449251) (lf 3449251))) (node (node (lf 10268893321) (lf 7084252369413516525592) (lf 10268893321) (lf 10268893321)) (node (lf 34638576050203) (lf 8412580083304722071596) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070927) (lf 9371954915616207143002) (lf 14967070927) (lf 14967070927)) (node (lf 3522869) (lf 936849888703545382) (lf 3522869) (lf 3522869))) (node (node (lf 15100780689) (lf 85765396955164) (lf 15100780689) (lf 15100780689)) (node (lf 141300197744825) (lf 119852807847988) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870068535266394310) (lf 6124985639985762959368) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 83572212432920) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 819740897712701468) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 1035953265466703924) (lf 14161584323) (lf 14161584323)) (node (lf 130857723248842) (lf 7674539163777948139528) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1155211) (lf 119856096297012) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 94561490010152) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1035930175722324026) (lf 6375989319) (lf 6375989319)) (node (lf 25233924214) (lf 828753600296828940) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 116557561364556) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 139646433067048) (lf 12550824083) (lf 12550824083)) (node (lf 2040021) (lf 1035951066443415624) (lf 2040021) (lf 2040021)) (node (lf 3293455) (lf 7674737329858134196246) (lf 3293455) (lf 3293455))) (node (node (lf 120409073885339) (lf 83567715975192) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559213) (lf 9371900847131911159852) (lf 12953559213) (lf 12953559213)) (node (lf 6778806339) (lf 1103503964429336596) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 1071957878195994672) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 981870490002604060) (lf 872488965) (lf 872488965)) (node (lf 125355869642914) (lf 7822239228152575868956) (lf 125355869642914) (lf 125355869642914)) (node (lf 97926681115943860034904068) (lf 8412580088802280210486) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040911023) (lf 1044931879700398088) (lf 16040911023) (lf 16040911023))) (node (node (lf 253969) (lf 954863182198259723) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 4832264232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 9371972912422530613306) (lf 5436465225) (lf 5436465225)) (node (lf 69826438225983) (lf 7305604288900155785236) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 702645114753925252) (lf 1117009263874179083) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957911) (lf 864785690750517292) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489244874) (lf 1035947767908483148) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277083) (lf 6494001601647080685604) (lf 3277083) (lf 3277083))) (node (node (lf 10537312397) (lf 8486340027006813945880) (lf 10537312397) (lf 10537312397)) (node (lf 106115691405471) (lf 1144014369366392884) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474425541) (lf 134705745051690) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244383) (lf 1071964475802632260) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074183301) (lf 119856096297000) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 8043645193033766928412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893165251) (lf 1144014369366573110) (lf 13893165251) (lf 13893165251)) (node (lf 2023669) (lf 1044943974328483848) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 954865381221548043) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 1026920777309929512) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 8043735284817523802176) (lf 14295916691) (lf 14295916691)) (node (lf 17249067233) (lf 7305793440084505690132) (lf 17249067233) (lf 17249067233))) (node (node (lf 12282224791) (lf 1035953267949748324) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 8412535047308448284716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701855) (lf 9371927890719907987540) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260715) (lf 7674728330355460833316) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 1116976278525280280) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588483047582) (lf 1035933474257109044) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108608643271) (lf 1103496271203270726) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342703) (lf 1071984268622544976) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40134926082057) (lf 981879282806915083) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431523) (lf 1116978477548535836) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 7822284280641524072506) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187977) (lf 1026926274868150283) (lf 1187977) (lf 1187977)) (node (lf 864788446912544912) (lf 1026926274868150312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728663) (lf 123151745384520) (lf 1728663) (lf 1728663)) (node (lf 3178761) (lf 1044925283570057238) (lf 3178761) (lf 3178761))) (node (node (lf 1253525) (lf 8264843990133075312664) (lf 1253525) (lf 1253525)) (node (lf 1414162721943142426) (lf 954857684640268332) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202699612319) (lf 9371972933313251541088) (lf 140202699612319) (lf 140202699612319)) (node (lf 3359035) (lf 7305766428382346068006) (lf 3359035) (lf 3359035))) (node (node (lf 15101075601) (lf 954848888546983964) (lf 15101075601) (lf 15101075601)) (node (lf 106115557171377) (lf 136347495530548) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835916005) (lf 7231790284410349322248) (lf 136904835916005) (lf 136904835916005)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 1008911880251703440) (lf 1144000075715117084) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 17248559289) (lf 1035944469373550644) (lf 17248559289) (lf 17248559289)) (node (lf 16644907238) (lf 8781316786604770230280) (lf 16644907238) (lf 16644907238))) (node (node (lf 684626317392527492) (lf 1035922479140667403) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6862972516324592599178) (lf 9150539909450900865052) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448781) (lf 102259682246714) (lf 5436448781) (lf 5436448781)) (node (lf 17114800375) (lf 8781316788803793485836) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027202705) (lf 116557292929096) (lf 14027202705) (lf 14027202705)) (node (lf 105564995944592) (lf 119852807815208) (lf 105564995944592) (lf 105564995944592)) (node (lf 1630359) (lf 981901273039798344) (lf 1630359) (lf 1630359)) (node (lf 3326217) (lf 7305703369191469744150) (lf 3326217) (lf 3326217))) (node (node (lf 1515673) (lf 83567984312344) (lf 1515673) (lf 1515673)) (node (lf 105015911276699) (lf 1144008871808401452) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818512) (lf 1103472077786349576) (lf 193520556818512) (lf 193520556818512)) (node (lf 3350935) (lf 1044943976341749798) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 774704907143184412) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 954848888547082268) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 837769591349788726) (lf 14161633475) (lf 14161633475)) (node (lf 1941733) (lf 828753600028393480) (lf 1941733) (lf 1941733))) (node (node (lf 42334217805837) (lf 125351036878859) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 94563100622888) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 8412670162993851039802) (lf 14966989007) (lf 14966989007)) (node (lf 17249018089) (lf 1044931879968833548) (lf 17249018089) (lf 17249018089))) (node (node (lf 29139004497941) (lf 125351037075467) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347742228) (lf 1144030862041055272) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711950549) (lf 1144039658134208584) (lf 16711950549) (lf 16711950549)) (node (lf 3162391) (lf 6125057707475405668378) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 1116976278525083672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 9371972904725949218860) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 134705744887830) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 8191246178216592326704) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3489988619) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 7084387479601361141788) (lf 1368103) (lf 1368103)) (node (lf 125357547602052) (lf 981884780365283382) (lf 125357547602052) (lf 125357547602052)) (node (lf 1144045712428351662) (lf 999900281473581064) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81605370723245044590002182) (lf 1008906381418037302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 125351036878888) (lf 7449485359) (lf 7449485359)) (node (lf 53331750363153) (lf 1026926274868215872) (lf 53331750363153) (lf 53331750363153)) (node (lf 141304358756543) (lf 828753600833699860) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 954848893111279748) (lf 1026940571136852058) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015642841255) (lf 1008900880973856812) (lf 105015642841255) (lf 105015642841255)) (node (lf 745557) (lf 1117015860944044108) (lf 745557) (lf 745557)) (node (lf 3211559) (lf 828755800930730020) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 8265006119719660945432) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 981886979388424244) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108474179749) (lf 1103492971191943216) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375461) (lf 999913478834339920) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 136348770959400) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 85767007830044) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 9150539923744552026166) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 8781587002582412951560) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1026922976333217803) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 954865381221548072) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 9371900858127027437632) (lf 14698569875) (lf 14698569875)) (node (lf 1157564758855778496) (lf 7674737328758622568468) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 153933305774088) (lf 1144040757645852683) (lf 153933305774088) (lf 153933305774088)) (node (lf 105565532897432) (lf 8043618180232095678508) (lf 105565532897432) (lf 105565532897432)) (node (lf 123710025195727) (lf 9150611997831264501844) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 828759099599880230) (lf 3178801) (lf 3178801))) (node (node (lf 15100797085) (lf 9371900836136794882072) (lf 15100797085) (lf 15100797085)) (node (lf 175926223028272) (lf 119852807815220) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288199) (lf 134706148212846) (lf 135805324288199) (lf 135805324288199)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 83571943604235) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 774704902646890524) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 1035947767908483124) (lf 4765294659) (lf 4765294659)) (node (lf 16040960171) (lf 828744803935240200) (lf 16040960171) (lf 16040960171))) (node (node (lf 83572548509830) (lf 102263909990452) (lf 83572548509830) (lf 83572548509830)) (node (lf 24741897609229) (lf 9150566931048665137180) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1026922976333332538) (lf 5436465227) (lf 5436465227)) (node (lf 17114783975) (lf 6272586616372495335436) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 125353654517832) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 139646433034280) (lf 3557187619) (lf 3557187619)) (node (lf 14161600663) (lf 1117009263874179144) (lf 14161600663) (lf 14161600663)) (node (lf 3260685) (lf 891813891356016662) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 774702702281457688) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 1026915279751970860) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321425) (lf 1103496267042521096) (lf 15101321425) (lf 15101321425)) (node (lf 3522881) (lf 127555698245674) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 837755296490422283) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 1035913683047710748) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734412161093) (lf 8412553067204515938358) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523735143) (lf 1044926382142177288) (lf 8523735143) (lf 8523735143))) (node (node (lf 95118293082253) (lf 837769590141796363) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 1026915279751708712) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 8265123232001670463546) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 936849886958714892) (lf 2105581) (lf 2105581))) (node (node (lf 46732801122309) (lf 136348770959436) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 1144034160575987752) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1008922871206674508) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 6494019610548032061466) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 819738700165857304) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 100060390408244) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859779) (lf 1103490771363348516) (lf 1859779) (lf 1859779)) (node (lf 3391821) (lf 891817192172601406) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 102263909990440) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 8043618171436002656284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1116992771199664182) (lf 1630279) (lf 1630279)) (node (lf 202317522141232) (lf 7674701293364533772296) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1433745) (lf 1035927979182309430) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 837769590141796392) (lf 4228243495) (lf 4228243495)) (node (lf 14027440272) (lf 954868679756578880) (lf 14027440272) (lf 14027440272)) (node (lf 140203773386943) (lf 7305703368091958116372) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256524826167014998022) (lf 1026943867054456843) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802505322647) (lf 1144008871808237612) (lf 135802505322647) (lf 135802505322647)) (node (lf 794701) (lf 1144039658134208588) (lf 794701) (lf 794701)) (node (lf 3326247) (lf 1044931881579446308) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 954846689523990552) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866527) (lf 1144016568389681204) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074083391570215076) (lf 134702926594110) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539301) (lf 7674737355146901635140) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1237127) (lf 837764092583575563) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508168) (lf 1026906483658915868) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 99739700883462732043010058) (lf 9371927874227233570870) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 6051198665889813790732) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 105562176553024) (lf 3288473609) (lf 3288473609)) (node (lf 3288703017) (lf 1035930175722176552) (lf 3288703017) (lf 3288703017)) (node (lf 1531270608053633044) (lf 9371927879724791709760) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 1044949472692011028) (lf 3252619) (lf 3252619))) (node (node (lf 12416393367) (lf 702645108243398680) (lf 12416393367) (lf 12416393367)) (node (lf 1116998273120780440) (lf 7822284272944942678060) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321375) (lf 8412724223781565628506) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 882806693175001126) (lf 3391797) (lf 3391797))) (node (node (lf 12953297049) (lf 9150611964845915668504) (lf 12953297049) (lf 12953297049)) (node (lf 12953575613) (lf 136347495497780) (lf 12953575613) (lf 12953575613)) (node (lf 135805726941383) (lf 7305541231908302716936) (lf 135805726941383) (lf 135805726941383)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 123154362793995) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 8264916049926136627228) (lf 12013838499) (lf 12013838499)) (node (lf 6644359235) (lf 1035951066443415604) (lf 6644359235) (lf 6644359235)) (node (lf 16040878251) (lf 1044917586049024008) (lf 16040878251) (lf 16040878251))) (node (node (lf 221195) (lf 5100699659) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 9150593952646429409308) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 981886979388571706) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 6493992581253686394892) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 136348770959432) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 125351037075496) (lf 12282388643) (lf 12282388643)) (node (lf 16577519767) (lf 1117012562409111624) (lf 16577519767) (lf 16577519767)) (node (lf 3211535) (lf 7305793441184017317910) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 9150359763266782461976) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559227) (lf 8265096202707324796972) (lf 12953559227) (lf 12953559227)) (node (lf 2105569) (lf 1103472078591655956) (lf 2105569) (lf 2105569)) (node (lf 3342661) (lf 891813893100847152) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 85771235721244) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 7084369465202851627036) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 7822284278442500816950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13503584176538181550126) (lf 7231916385199915925512) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 774698310208405636) (lf 100064618414134) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 100059182432296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 8486511182484352008250) (lf 1712209) (lf 1712209)) (node (lf 1941693) (lf 7674728317161321299980) (lf 1941693) (lf 1941693))) (node (node (lf 117108525703317) (lf 1008922874092453972) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503578646) (lf 1117018059967332392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 1144030862041055308) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 936849887898239002) (lf 3162395) (lf 3162395))) (node (node (lf 10537361549) (lf 837753098675372056) (lf 10537361549) (lf 10537361549)) (node (lf 96111964126363120197550110) (lf 1008906378532012084) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848542244) (lf 1103478676869480486) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342673) (lf 936856486981271620) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 9060319272) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 864776895194464284) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736542807803314182) (lf 1008906378532192310) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811059) (lf 1044942874816839688) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 102263641669690) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 954863182198259752) (lf 11879702695) (lf 11879702695)) (node (lf 1745107) (lf 1035933474257207360) (lf 1745107) (lf 1745107)) (node (lf 1153061708313116862) (lf 936849887495585812) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10268893331) (lf 1117015860944044043) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 7822239236948668891180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 630813) (lf 8412697198885266473044) (lf 630813) (lf 630813)) (node (lf 3162411) (lf 936849888569327652) (lf 3162411) (lf 3162411))) (node (node (lf 1564831) (lf 1116976278525247512) (lf 1564831) (lf 1564831)) (node (lf 9371810785588751548590) (lf 981890277923356724) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 13208400242012121219142) (lf 16443572408) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457383) (lf 1044949476047454278) (lf 3457383) (lf 3457383)))) (node (node (node (lf 22541666230281) (lf 94563100622859) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994466657705893576714) (lf 981870486714155036) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 9371972910223507357750) (lf 14698537163) (lf 14698537163)) (node (lf 2007253) (lf 828743704692031500) (lf 2007253) (lf 2007253))) (node (node (lf 1187981) (lf 954868683447631936) (lf 1187981) (lf 1187981)) (node (lf 91880723694654925561987088) (lf 954868679756480552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098995421161226388) (lf 9371972915721065496640) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3482023) (lf 828752501456273430) (lf 3482023) (lf 3482023))) (node (node (lf 12416393367) (lf 702645109585575960) (lf 12416393367) (lf 12416393367)) (node (lf 1414164371814629418) (lf 9150449846254446313516) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17114587355) (lf 9371972930014716657754) (lf 17114587355) (lf 17114587355)) (node (lf 3359031) (lf 999900283486847014) (lf 3359031) (lf 3359031))) (node (node (lf 15101075613) (lf 819740897712603164) (lf 15101075613) (lf 15101075613)) (node (lf 12953575601) (lf 123151745384500) (lf 12953575601) (lf 12953575601)) (node (lf 9076870068535266394278) (lf 6493920521460625080328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 83571944030232) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 837755296490618908) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 1117018059967332404) (lf 15235326147) (lf 15235326147)) (node (lf 130857723248810) (lf 6493992579054663139336) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1269899) (lf 123151745187847) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 819749693805658152) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1116994970222952506) (lf 7449731143) (lf 7449731143)) (node (lf 25233924214) (lf 828755799320117260) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 119852807847947) (lf 12013756563) (lf 12013756563)) (node (lf 837769598262853778) (lf 981901273039798312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745049) (lf 1117015860944044104) (lf 1745049) (lf 1745049)) (node (lf 3326223) (lf 8191246163922941165590) (lf 3326223) (lf 3326223))) (node (node (lf 120407194820755) (lf 83567984410648) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559197) (lf 8412724198492798189612) (lf 12953559197) (lf 12953559197)) (node (lf 6778806307) (lf 134705744871444) (lf 6778806307) (lf 6778806307)) (node (lf 3260743) (lf 7305766433879904206896) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 1035913683047514123) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 8043600157037493141532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182403) (lf 9150449851752004452406) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718415) (lf 855785093397463048) (lf 17114718415) (lf 17114718415))) (node (node (lf 253963) (lf 954863185889493046) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 5100699688) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 105558217130048) (lf 5436448841) (lf 5436448841)) (node (lf 1720444884563640414) (lf 828752501322055700) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7822122132367603810436) (lf 1117009265149542484) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091751) (lf 94562832252972) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244826) (lf 1117012562409111628) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293467) (lf 828753601907441700) (lf 3293467) (lf 3293467))) (node (node (lf 12684861589) (lf 9150422813661565763608) (lf 12684861589) (lf 12684861589)) (node (lf 140200686117051) (lf 864793387331960884) (lf 140200686117051) (lf 140200686117051)) (node (lf 128108474425509) (lf 134702523875376) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277151) (lf 936857586492899398) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221666949) (lf 123154362794024) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 8265006121918684200988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503777987) (lf 8043735279319965663286) (lf 15503777987) (lf 15503777987)) (node (lf 2007267) (lf 8781541966586139164680) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 954865384912748602) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1144014369366392872) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 8265096213702441074752) (lf 1794259) (lf 1794259)) (node (lf 17249067201) (lf 7674728321559367811092) (lf 17249067201) (lf 17249067201))) (node (node (lf 6715326495144419672198) (lf 1117018061242564708) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 9371765739143089799212) (lf 106115288719513) (lf 106115288719513)) (node (lf 12913153249393756454942) (lf 8412724220483030745172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309867) (lf 7674737337554715590692) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 1143997876692156440) (lf 14966579355) (lf 14966579355)) (node (lf 9371806279240076607646) (lf 1116998268757737524) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 128108608643239) (lf 134705745281094) (lf 128108608643239) (lf 128108608643239)) (lf 3375473))) (node (node (node (lf 79790579942186610048679940) (lf 981879286095626284) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611234467) (lf 1144000075715411996) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 8043645209526441345082) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 1035933474257109003) (lf 11879456905) (lf 11879456905)) (node (lf 105564995961004) (lf 1116998268757737512) (lf 105564995961004) (lf 105564995961004)) (node (lf 1827015) (lf 125351037075528) (lf 1827015) (lf 1827015)) (node (lf 3211529) (lf 828753600967917590) (lf 3211529) (lf 3211529))) (node (node (lf 10268876937) (lf 8412417942723020161048) (lf 10268876937) (lf 10268876937)) (node (lf 11584834533905444192282) (lf 981879282807144492) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 17114587343) (lf 9150621011627589025888) (lf 17114587343) (lf 17114587343)) (node (lf 3391803) (lf 7305793449980110340134) (lf 3391803) (lf 3391803))) (node (node (lf 864778000343957648) (lf 981870486713860124) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12953559225) (lf 139646433067060) (lf 12953559225) (lf 12953559225)) (node (lf 136355080093924) (lf 7305577260705321746440) (lf 136355080093924) (lf 136355080093924)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 1008911880117485712) (lf 774704901304713244) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 17248559281) (lf 1117009263874179124) (lf 17248559281) (lf 17248559281)) (node (lf 16644907236) (lf 6051207670890045292552) (lf 16644907236) (lf 16644907236))) (node (node (lf 684626317392527492) (lf 1116987274916986924) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1417261) (lf 9371900838335818137628) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 954865381221662778) (lf 5167947789) (lf 5167947789)) (node (lf 16712130791) (lf 7305586270103599759372) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 116557561364552) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 123151745351720) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 1008922871206674504) (lf 2023575) (lf 2023575)) (node (lf 3178765) (lf 7674638250666331865110) (lf 3178765) (lf 3178765))) (node (node (lf 12416393353) (lf 954846689523728408) (lf 12416393353) (lf 12416393353)) (node (lf 105015911211163) (lf 954857684640301100) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321425) (lf 1103473177297993736) (lf 15101321425) (lf 15101321425)) (node (lf 3408193) (lf 1044949473899970598) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 85765396856843) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 981870486713958428) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 7822257256844736544822) (lf 15235375299) (lf 15235375299)) (node (lf 1941677) (lf 7231871349203642138632) (lf 1941677) (lf 1941677))) (node (node (lf 80999653353768227677749252) (lf 126450682724363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 954857684640038952) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 8486457139288823463994) (lf 16040730831) (lf 16040730831)) (node (lf 16712016057) (lf 855785093665898508) (lf 16712016057) (lf 16712016057))) (node (node (lf 46731190542357) (lf 126450682920971) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 1008926169741606952) (lf 1499191) (lf 1499191)) (node (lf 15101239449) (lf 1117019159478976584) (lf 15101239449) (lf 15101239449)) (node (lf 3211543) (lf 6272631660065350516762) (lf 3211543) (lf 3211543))) (node (node (lf 8043618172539944263818) (lf 1143997876691959832) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823350956091) (lf 9372062976718496792620) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892579) (lf 1103473179177041956) (lf 1892579) (lf 1892579)) (node (lf 3195211) (lf 1044943977012838448) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 100064618266664) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 837755297430192156) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026937276495052932) (lf 1008906378532159542) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449747505) (lf 127555697967112) (lf 7449747505) (lf 7449747505))) (node (node (lf 1187979) (lf 1026920777309929483) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 126450682724392) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 1035933474257174592) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140204310388959) (lf 7305658332095684329492) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1237015) (lf 1035947767908483083) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1026915279751774252) (lf 100617327796375) (lf 100617327796375)) (node (lf 745549) (lf 1144037459110920268) (lf 745549) (lf 745549)) (node (lf 3227943) (lf 1044928583044513828) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 8412580072309605793816) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 1008908577555300404) (lf 105015911309471) (lf 105015911309471)) (node (lf 130307497435301) (lf 1103496269726875696) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391845) (lf 127557308973136) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 94561490010123) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 954848888547246108) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 9371900852629469298742) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023603) (lf 1044957168468213768) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 1035930175722176523) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 981886979388424232) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8265123235300205346880) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 8191246162823429537812) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 1144050653854679160) (lf 10268893333) (lf 10268893333)) (node (lf 136352328261814) (lf 8264979109117012951084) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862875) (lf 9371972926716181774420) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211569) (lf 7305703377987562766374) (lf 3211569) (lf 3211569))) (node (node (lf 12953313433) (lf 8265123213309972791320) (lf 12953313433) (lf 12953313433)) (node (lf 21475369008) (lf 123151745351732) (lf 21475369008) (lf 21475369008)) (node (lf 128108608413863) (lf 5460866824533992112136) (lf 128108608413863) (lf 128108608413863)) (lf 3539313)))) (node (node (node (node (lf 548875) (lf 9060024331) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 774704902915325980) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 1117012562409111604) (lf 5033730115) (lf 5033730115)) (node (lf 15906660523) (lf 7231799291609604079624) (lf 15906660523) (lf 15906660523))) (node (node (lf 83572548509828) (lf 105557411659787) (lf 83572548509828) (lf 83572548509828)) (node (lf 26941055082509) (lf 9371927859933582409756) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1116994970222919738) (lf 5436465223) (lf 5436465223)) (node (lf 2089207) (lf 6493947545257412608012) (lf 2089207) (lf 2089207))) (node (node (lf 10134659219) (lf 126452897726536) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 116553870311464) (lf 3557187603) (lf 3557187603)) (node (lf 16577716423) (lf 1144030862041055304) (lf 16577716423) (lf 16577716423)) (node (lf 3293453) (lf 936849887629803542) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 6715389545532692463640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844155546) (lf 1116987273641558060) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17248821471) (lf 134705744773128) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 7305793452179133595690) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 837755301926486044) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 1116978477548339228) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 9150422830154240180278) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927727) (lf 7305676339897124077576) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293049477) (lf 837769595577647158) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 1035922479140667432) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 8412697184591615311930) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 127555697999884) (lf 2105533) (lf 2105533))) (node (node (lf 83418980732527781374738436) (lf 981901273039798283) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65425170161703) (lf 1026943867054456872) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376087579) (lf 1026937269984591948) (lf 6376087579) (lf 6376087579)) (node (lf 3326231) (lf 828759098794573850) (lf 3326231) (lf 3326231))) (node (node (lf 1946378261) (lf 7822239225953552613400) (lf 1946378261) (lf 1946378261)) (node (lf 69823216705591) (lf 100060658843700) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 1103496268921569316) (lf 1859747) (lf 1859747)) (node (lf 3178833) (lf 936853188446388286) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 105557411561483) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 8264979100320919928860) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151028807) (lf 1144014369366540342) (lf 56630151028807) (lf 56630151028807)) (node (lf 24696717360) (lf 7305793433487435923464) (lf 24696717360) (lf 24696717360))) (node (node (lf 1695889) (lf 1116992772206690358) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 864791188308672552) (lf 7449468967) (lf 7449468967)) (node (lf 123159329751184) (lf 981890277923455040) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153061708850118878) (lf 855785094202769428) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10256632912558071889926) (lf 1035951068658057312) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 6863008545114027376684) (lf 135801968320663) (lf 135801968320663)) (node (lf 794653) (lf 1117019159478976588) (lf 794653) (lf 794653)) (node (lf 3408169) (lf 855785095276511268) (lf 3408169) (lf 3408169))) (node (node (lf 6375858207) (lf 981868287690866712) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 105557948629044) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003074085041038983332) (lf 134703329247300) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359079) (lf 1044943978355015748) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1368199) (lf 864785690750451723) (lf 1368199) (lf 1368199)) (node (lf 1333091880732491784) (lf 1116978477548503068) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12175202411205714526218) (lf 8412724203990356328502) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108019663920054450) (lf 6124985642184786214924) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957257) (lf 105558217064459) (lf 5435957257) (lf 5435957257)) (node (lf 4362477613) (lf 1144016568389681192) (lf 4362477613) (lf 4362477613)) (node (lf 14295916741) (lf 8486511185782886891584) (lf 14295916741) (lf 14295916741)) (node (lf 3318163) (lf 1044957169273520148) (lf 3318163) (lf 3318163))) (node (node (lf 1253527) (lf 6715317487938654404632) (lf 1253527) (lf 1253527)) (node (lf 136352328261784) (lf 8043645201829859950636) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202833862863) (lf 8486511200076538052698) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424565) (lf 891813892429758502) (lf 3424565) (lf 3424565))) (node (node (lf 15100780697) (lf 9150620972045170425880) (lf 15100780697) (lf 15100780697)) (node (lf 106115691389105) (lf 139646433034292) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143297191) (lf 7674476113383164837896) (lf 131407143297191) (lf 131407143297191)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943735320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 9150359765465805717532) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 1117015860944044084) (lf 13356277955) (lf 13356277955)) (node (lf 16040681643) (lf 828747002958528520) (lf 16040681643) (lf 16040681643))) (node (node (lf 352267) (lf 9328754740) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 9371954881531346681884) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 1008908577555447866) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 828752500785184780) (lf 2023607) (lf 2023607))) (node (node (lf 10403111059) (lf 139647037456456) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 126450682921000) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568218308758) (lf 1144034160575987784) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244303) (lf 7674728322658879438870) (lf 3244303) (lf 3244303))) (node (node (lf 102814874558611) (lf 9371720692151699734552) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 8412670155297269645356) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 1103478675661520916) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 936849889374634032) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 954848888546885643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 819740898920677404) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 8043645207327418089526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114718439) (lf 7305703361494888349704) (lf 17114718439) (lf 17114718439))) (node (node (lf 774704907479523466) (lf 100060390408203) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488486540) (lf 102258474123304) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523156041) (lf 9150593969139103825978) (lf 44535523156041) (lf 44535523156041)) (node (lf 140753864851644) (lf 7674737324360576057356) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 117108257235077) (lf 1026937269984591883) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091763) (lf 1144039658134208552) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 1008926169741606988) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 7305793443383040573466) (lf 3195163) (lf 3195163))) (node (node (lf 12684861595) (lf 7822257240352062128152) (lf 12684861595) (lf 12684861595)) (node (lf 106115691405495) (lf 1026920777309929524) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603336999258325028) (lf 134702523793446) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 999906881764573252) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 116557292929064) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 864776895462899740) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106405347334) (lf 1026920777310109750) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 679987) (lf 7674737322161552801800) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 102259682131979) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 981884780365135912) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1116998268757835840) (lf 14698586323) (lf 14698586323)) (node (lf 1148553160883421374) (lf 7305766418486741418004) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12282175639) (lf 1117015862219309152) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 8043600165833586163756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 8486484175180238897236) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 127555698196516) (lf 3195179) (lf 3195179))) (node (node (lf 1826975) (lf 1143997876692123672) (lf 1826975) (lf 1826975)) (node (lf 9371810785588751548574) (lf 1008911876090232884) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 13208400242012121219110) (lf 1103490773510832196) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3285391) (lf 1044957172628963398) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 954857684640038923) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994520702000933650442) (lf 1008892084881031196) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 864793387868880954) (lf 14698504387) (lf 14698504387)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 981890277923356683) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 981890277923356712) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827027) (lf 116553870311496) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 7305649325995941199894) (lf 3547567) (lf 3547567))) (node (node (lf 10268876937) (lf 7822122132363240767512) (lf 10268876937) (lf 10268876937)) (node (lf 1414164371814629402) (lf 9371810775139363586092) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070879) (lf 9372063002007264231514) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 127555698212902) (lf 3424567) (lf 3424567))) (node (node (lf 12953264273) (lf 85766739132444) (lf 12953264273) (lf 12953264273)) (node (lf 141300197744817) (lf 125351037075508) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076843046387410583718) (lf 828743704423596040) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 954846692946640920) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 864776894657495068) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 1144039658134208564) (lf 13624729795) (lf 13624729795)) (node (lf 130857723052202) (lf 828752500516749320) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1400971) (lf 123154362794036) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 837764092583575592) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 1144016568389828666) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 1044928581433901068) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161240211) (lf 119856096297036) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 1008922871206674472) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040033) (lf 1144037459110920264) (lf 2040033) (lf 2040033)) (node (lf 3195157) (lf 1044943975268007958) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 954846689523826712) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 9150593961442522431532) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 1103512760522489876) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 7305793455477668479024) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 1116978478823964700) (lf 2483101701) (lf 2483101701)) (node (lf 125355399856260) (lf 8264961085922410414108) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377182341) (lf 9371810780636921724982) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718383) (lf 882806691161735176) (lf 17114718383) (lf 17114718383))) (node (node (lf 385055) (lf 981884780365135883) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 116553870114856) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 954868679756546112) (lf 6510223437) (lf 6510223437)) (node (lf 1720444884563640382) (lf 7305649324896429572116) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954848893111279762) (lf 1144030862041055243) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015777091735) (lf 94563100688428) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489179290) (lf 1144034160575987788) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326235) (lf 7305658340891777351716) (lf 3326235) (lf 3326235))) (node (node (lf 12684861581) (lf 864774696171208728) (lf 12684861581) (lf 12684861581)) (node (lf 140200686117047) (lf 102259413696564) (lf 140200686117047) (lf 140200686117047)) (node (lf 125909316706469) (lf 1103486374122078256) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 123154631229480) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 8412580074508629049372) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503843527) (lf 8265096208204882935862) (lf 15503843527) (lf 15503843527)) (node (lf 2007251) (lf 7674755336560062316552) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 981886979388424203) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 864793387331960872) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 8412670166292385923136) (lf 1728707) (lf 1728707)) (node (lf 17249018081) (lf 8191237155624174780436) (lf 17249018081) (lf 17249018081))) (node (node (lf 1253401) (lf 1144039658134208523) (lf 1253401) (lf 1253401)) (node (lf 136902151184567) (lf 837764093523214380) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357932668928030) (lf 8486511196778003169364) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391789) (lf 1044943976207532068) (lf 3391789) (lf 3391789))) (node (node (lf 12819095703) (lf 8043735262827291246616) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 1144019866924613684) (lf 1581121) (lf 1581121)) (node (lf 135805726957799) (lf 134705745313866) (lf 135805726957799) (lf 135805726957799)) (lf 3408241))) (node (node (node (lf 79791760533807327459983364) (lf 1008900880973791243) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550774955) (lf 8043735265026314502172) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 8265006138411358617658) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 7674512144379207122956) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940553) (lf 1144019866924613643) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 1144019866924613672) (lf 97318457409680) (lf 97318457409680)) (node (lf 2023647) (lf 126450682921032) (lf 2023647) (lf 2023647)) (node (lf 3227913) (lf 7305658333195195957270) (lf 3227913) (lf 3227913))) (node (node (lf 12416393365) (lf 9150287705672744402968) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559979) (lf 1008900880974020652) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114587295) (lf 9372063005305799114848) (lf 17114587295) (lf 17114587295)) (node (lf 3440955) (lf 7674728331454972461094) (lf 3440955) (lf 3440955))) (node (node (lf 1008893188419813520) (lf 1008892084880736284) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12953559217) (lf 981901273039798324) (lf 12953559217) (lf 12953559217)) (node (lf 136355080093924) (lf 7674512142180183867400) (lf 136355080093924) (lf 136355080093924)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 6862963500321660567580) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 1144030862041055284) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040960227) (lf 6124994647185017716744) (lf 16040960227) (lf 16040960227))) (node (node (lf 79174032212100) (lf 100059182432267) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131685) (lf 8265123215508996046876) (lf 26941055131685) (lf 26941055131685)) (node (lf 12248998395249496195084) (lf 981886979388538938) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2040055) (lf 7674521151578461880332) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 123154362794056) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 125351037042728) (lf 3691421747) (lf 3691421747)) (node (lf 14967005383) (lf 1026937269984591944) (lf 14967005383) (lf 14967005383)) (node (lf 3195149) (lf 855785094336987158) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1008889885857480728) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 981879282807177260) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821471) (lf 1103478674856214536) (lf 17248821471) (lf 17248821471)) (node (lf 3440961) (lf 828759099868315690) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 819740897712504843) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 1008892084880834588) (lf 29140078370853) (lf 29140078370853)) (node (lf 8338874188302428700867) (lf 8043618185729653817398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676909) (lf 7305658325498614562824) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 136348770959412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 981879282806915112) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 9150539925943575281722) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812360888) (lf 882806691430170636) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801155093) (lf 136348502523980) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680295) (lf 1026940568519524392) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950489) (lf 1144050653250650184) (lf 16711950489) (lf 16711950489)) (node (lf 3227927) (lf 6493992588950267789338) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539877081226) (lf 7084369463003828371480) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356211759) (lf 837769590141796404) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 1103478676735262756) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 8781541988576371720240) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 100059182333963) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 837755297698627612) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 1026920777310076982) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 24696963152) (lf 1071957875511640072) (lf 24696963152) (lf 24696963152))) (node (node (lf 1187975) (lf 1026920779927552054) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 136347495333928) (lf 4228243499) (lf 4228243499)) (node (lf 15034097870) (lf 1116998268757803072) (lf 15034097870) (lf 15034097870)) (node (lf 140204310388927) (lf 7674593213570546450452) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 30238650343447) (lf 1117012563684425818) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 1035922479140732972) (lf 105015642742935) (lf 105015642742935)) (node (lf 745501) (lf 1035953265466703948) (lf 745501) (lf 745501)) (node (lf 3260711) (lf 828759099465662500) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 9150449835259330035736) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 1026922976333217844) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003074085041039229124) (lf 134705745100848) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424613) (lf 7305793463174249873470) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 819749693805658123) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 981870486714122268) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 8265123229802647207990) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1116994971498381370) (lf 3288473613) (lf 3288473613)) (node (lf 26941189365801) (lf 1008908577555300392) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933445) (lf 8412697187890150195264) (lf 5704933445) (lf 5704933445)) (node (lf 3195139) (lf 1044943975133790228) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 1144050654123114616) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116998273120780440) (lf 864785691287486508) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123710025195679) (lf 9150621005030519259220) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244337) (lf 1044931881713664038) (lf 3244337) (lf 3244337))) (node (node (lf 15101075615) (lf 9150566928849641881624) (lf 15101075615) (lf 15101075615)) (node (lf 106115691421881) (lf 125351037042740) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143526599) (lf 828739306377019400) (lf 131407143526599) (lf 131407143526599)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 100064618266635) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 7822194192156302082076) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 1144034160575987764) (lf 5033746499) (lf 5033746499)) (node (lf 15906463915) (lf 7305586267904576503816) (lf 15906463915) (lf 15906463915))) (node (node (lf 1138699) (lf 9060286516) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458404) (lf 8412724189696705167388) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 1144016568389795898) (lf 6376005711) (lf 6376005711)) (node (lf 17114783927) (lf 828747003226963980) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403094675) (lf 126450682888203) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 119852807847976) (lf 3959873587) (lf 3959873587)) (node (lf 14966907031) (lf 1026940568519524424) (lf 14966907031) (lf 14966907031)) (node (lf 3326221) (lf 127555698081814) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 774702703623634968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846779546229620890) (lf 1144008871808434220) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 17248821457) (lf 1103463281961631756) (lf 17248821457) (lf 17248821457)) (node (lf 3195205) (lf 855785096081817648) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 85770967253020) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1144000075715215388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 864791188845625398) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523735119) (lf 7674611221371986198536) (lf 8523735119) (lf 8523735119))) (node (node (lf 6346382602072256233604) (lf 864791188308672523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 1116987273641295912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 9371927876426256826426) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 7231979437793722482700) (lf 2007277) (lf 2007277))) (node (node (lf 117108257235091) (lf 981901276328181844) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 1117015860944044072) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 1035944469373550668) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 882806692369694746) (lf 3424537) (lf 3424537))) (node (node (lf 1946329101) (lf 9150404799263056248856) (lf 1946329101) (lf 1946329101)) (node (lf 69823216672815) (lf 954863182198259764) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 134705745002532) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 127556101013566) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 9060286504) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 8412553052910864777244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027628456416746422278) (lf 954863182198439990) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 974947) (lf 7674728314962298044424) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 1116992772475125814) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 100060390408232) (lf 7449600047) (lf 7449600047)) (node (lf 15034097808) (lf 1008911876090331200) (lf 15034097808) (lf 15034097808)) (node (lf 1153061708850118846) (lf 882806691967041556) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10256632915856673923078) (lf 1035951066443415563) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 7010591510958326464662) (lf 819749695013699628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696397) (lf 1144050653250650188) (lf 696397) (lf 696397)) (node (lf 3424553) (lf 882806693040783396) (lf 3424553) (lf 3424553))) (node (node (lf 1302683) (lf 1008889885857742872) (lf 1302683) (lf 1302683)) (node (lf 140200551833759) (lf 105558217064500) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 134703463465030) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 8191291225207982391364) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1630343) (lf 94567060275244) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1144000075715379228) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 9150593966940080570422) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040053) (lf 6272559594774731063308) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 954868679756480519) (lf 5436219409) (lf 5436219409)) (node (lf 3288702993) (lf 105557948629032) (lf 3288702993) (lf 3288702993)) (node (lf 14295916693) (lf 9150593972437638709312) (lf 14295916693) (lf 14295916693)) (node (lf 3350935) (lf 6051225692985136201750) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462601) (lf 6862891440528599253016) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 8265006130714777223212) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 9150593986731289870426) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473717) (lf 909828290939273254) (lf 3473717) (lf 3473717))) (node (node (lf 12953297041) (lf 9372062965723380514840) (lf 12953297041) (lf 12953297041)) (node (lf 12953575609) (lf 116553870311476) (lf 12953575609) (lf 12953575609)) (node (lf 135805189808295) (lf 5534689829625983565832) (lf 135805189808295) (lf 135805189808295)) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 83571943997464) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 9371720694350722990108) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 1144037459110920244) (lf 13624713411) (lf 13624713411)) (node (lf 15235375275) (lf 7305604282303086018568) (lf 15235375275) (lf 15235375275))) (node (node (lf 614411) (lf 116553870114827) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 9372062967922403770396) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 1026922976333365306) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 1044925282898968588) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 116553870311435) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 136347495530536) (lf 12550824099) (lf 12550824099)) (node (lf 1843413) (lf 1026943867054456904) (lf 1843413) (lf 1843413)) (node (lf 3260687) (lf 7453376400973216923670) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 819738698689445912) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 9150539918246993887276) (lf 12685107357) (lf 12685107357)) (node (lf 6913040483) (lf 1103486372243030036) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 127555698294832) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 819740899189112860) (lf 94569074278532) (lf 94569074278532)) (node (lf 97926681115943859833552900) (lf 8265006136212335362102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911055) (lf 7674638242969750470664) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907278172292) (lf 100064886882358) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 105557411659816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465229) (lf 8486529196882861523002) (lf 5436465229) (lf 5436465229)) (node (lf 2089087) (lf 7305586274501646270484) (lf 2089087) (lf 2089087))) (node (node (lf 117108525670533) (lf 1035944469373550603) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 819749693805723692) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1026940568519524428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 7674737332057157451802) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 8264979098121896673304) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 1116992771199516724) (lf 106115691405487) (lf 106115691405487)) (node (lf 195719848296484) (lf 134705745018918) (lf 195719848296484) (lf 195719848296484)) (node (lf 3211615) (lf 127556503666756) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221601413) (lf 116553870016523) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 7822284264148849655836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106338197510) (lf 1116992771199696950) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1666396739890462770) (lf 8191246156226359771144) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 102263910137914) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 1008906378532012072) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 1144019866924712000) (lf 14295916739) (lf 14295916739)) (node (lf 17249067257) (lf 1044939577087213588) (lf 17249067257) (lf 17249067257))) (node (node (lf 12282159251) (lf 1144037459715145824) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 8264961094718503436332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 9150566961834990714964) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 7305793448880598712356) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 1008889885857775640) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 1026926274868150324) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407277777123) (lf 134705745264708) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309935) (lf 1044949476315889738) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40134926016521) (lf 954857688331354156) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745468587) (lf 1026906483658948636) (lf 11745468587) (lf 11745468587)) (node (lf 981897982089117834) (lf 864793388137316410) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523817079) (lf 7231790286609372577804) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 1008911878707740736) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 1008911876090232872) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728711) (lf 119852807848008) (lf 1728711) (lf 1728711)) (node (lf 3383707) (lf 7674584207470803320854) (lf 3383707) (lf 3383707))) (node (node (lf 12416393365) (lf 8043483061248158040088) (lf 12416393365) (lf 12416393365)) (node (lf 1414164371814563866) (lf 94563100852268) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140202699612367) (lf 9150612004428334268512) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522871) (lf 1071957877524906022) (lf 3522871) (lf 3522871))) (node (node (lf 15100747921) (lf 85767007567900) (lf 15100747921) (lf 15100747921)) (node (lf 17248559295) (lf 126450682921012) (lf 17248559295) (lf 17248559295)) (node (lf 9076870067985174806694) (lf 7010429355525432049672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 1008889888475185176) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 85766739230748) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 1144050653250650164) (lf 14161600707) (lf 14161600707)) (node (lf 129757540335786) (lf 7674584199774221926408) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1663115) (lf 123151745187851) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 864785690750451752) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 8043735281518988918842) (lf 14027448523) (lf 14027448523)) (node (lf 3080313) (lf 828759097855049740) (lf 3080313) (lf 3080313))) (node (node (lf 7748434236364146507923) (lf 123154362794060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 1026937269984591912) (lf 169328347856916) (lf 169328347856916)) (node (lf 1843353) (lf 1035953265466703944) (lf 1843353) (lf 1843353)) (node (lf 3227925) (lf 1044949472826228758) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 1008889885857579032) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 9371954890327439704108) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876195) (lf 1103478675795738646) (lf 1876195) (lf 1876195)) (node (lf 3342663) (lf 7674728336952530599984) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 94567328481320) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 8412535038512355262492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125358554259650) (lf 100060658991158) (lf 125358554259650) (lf 125358554259650)) (node (lf 140203773452495) (lf 891813890416492552) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647199) (lf 981884783653765174) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 119852807651368) (lf 3288719399) (lf 3288719399)) (node (lf 5436448785) (lf 981890277923422272) (lf 5436448785) (lf 5436448785)) (node (lf 1720444884563509310) (lf 7674584206371291693076) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954846693886673028) (lf 1008926172627337306) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107859607) (lf 954857684640104492) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410617757850) (lf 1026943867054456908) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227941) (lf 7674593222366639472676) (lf 3227941) (lf 3227941))) (node (node (lf 846763051944411276) (lf 864774696439644184) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140200686117039) (lf 102259682132020) (lf 140200686117039) (lf 140200686117039)) (node (lf 130307766132933) (lf 1103489672657010736) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342687) (lf 127556637884486) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1105927) (lf 125353654517800) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 9150449837458353291292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 8412670160794827784246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007219) (lf 8191291192222633558024) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 981886982677020730) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 102259413696552) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 8486457142587358347328) (lf 1728659) (lf 1728659)) (node (lf 17249018049) (lf 1044942875622146068) (lf 17249018049) (lf 17249018049))) (node (node (lf 13745439023113) (lf 1117019159478976523) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 837764093791649836) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913288357382577569822) (lf 9150593983432754987092) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440941) (lf 1044949473765752868) (lf 3440941) (lf 3440941))) (node (node (lf 14966841503) (lf 8412670144302153367576) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 5100863540) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777095) (lf 134705745363024) (lf 131407277777095) (lf 131407277777095)) (lf 3441009))) (node (node (node (lf 79791760605864921497911300) (lf 1008900883859898412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550791339) (lf 8265096193911231774748) (lf 12550791339) (lf 12550791339)) (node (lf 5436448837) (lf 8412580091001303466042) (lf 5436448837) (lf 5436448837)) (node (lf 8523800631) (lf 8191020978444014092300) (lf 8523800631) (lf 8523800631))) (node (node (lf 1450129) (lf 9060319304) (lf 1450129) (lf 1450129)) (node (lf 864788446912544912) (lf 5100863528) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826967) (lf 136347495530568) (lf 1826967) (lf 1826967)) (node (lf 3260681) (lf 7674593214670058078230) (lf 3260681) (lf 3260681))) (node (node (lf 12416393353) (lf 9371648634557661675544) (lf 12416393353) (lf 12416393353)) (node (lf 105016045559963) (lf 1026915279751938092) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161129118) (lf 1103463281693196296) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473723) (lf 7674737338654227218470) (lf 3473723) (lf 3473723))) (node (node (lf 1008911880251736216) (lf 1026906483658653724) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12953526449) (lf 1008922871206674484) (lf 12953526449) (lf 12953526449)) (node (lf 15638249700) (lf 8191020976244990836744) (lf 15638249700) (lf 15638249700)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p34197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ee39c8274a27315fc3acc4db0a7d1ce63ac87388f031ef43c047a98f061ea2399c7f90e6544de04880e7051a010c052513581ea0c02899c22b1fed1c5e107823c8187030c38b87d50f76156a3aac75504e944c625685f6a25f1c5c061417f809e05fa896c10309420382895c1032253128c07051278e8202a2046c1710119449616b83008e431f543905123812a1baa890c7950df11bb603080970dda43f288fc7e50f1a1e2c1f2511d8e6a1e5a88dc67720a94466207846ea22f12c428a5087a10e030a831c2c520c544563cb87a58ff61e92889c09d05a20382388c06101861c443fc86f900fe0014120511181fe07f2887c06d05a60382886c4670989441e0e28093220d442e06680df05f944261958700a20f042c882c32b0dd5440e01c80a8a203033418050fd8916018420790fca1ff018487ec46508a11c5606187150dfa01fa87dc59109991c6e38d80c2a1f31ae42af50f7819243d606d82fca1e71bf43d850f18e22030a120c2410495422e35283668fd31ff43f48656a0d30e94565476780c2098c01e807a8e931bf43b3470180c21c043de87490492003c00290688e030184380872b2115421e843824ca1df032406d83008eb71ef43ad50e7838a024c87347918fd61e42876c211056943ae08690a88f3f1e0c3cf50e987da0c02873c3b303161e043de873a8e831d0406150e580aa0a84871c211046d1c4e38980c2a0e30dc406190710315438686183e4a0ff083c83f50ab80b242aa86fc06101ca029403e90dd8dfa1c22138c37104e11f8603687e0a1b7025413850d9a09a435e13487510fe9435616d82d505611dae3fe876aa1a70ba41f250d1874a0f7a867c3e5219b1e2c34f878d0fed432e401877b8ffa1dea3acc7d50eb14326352836ca18f03fc18050c58f661e0c387470d8eb61ef438650c38fe21e1a860c2d304ad42fe3b787518fc61d423f0c2d30fc1428e1848227214542f631485f2a1770bc41ef47f18fe61fc238cc719018542e682a831e8f6b1ff43da50b786120c7a85ac30906e942ce184831ca16307641ed505f861e0eb41ba47ff81e6417a3bcc8010ffe1afa37bc30906ea1bdc3bc408381f205a404150af894a0382856c4b10afd42ae1078236a15301ac0ee833d02b541be18490a28eab030c83787548ea71fe43a950a7809e02223a2c7eb0e891bf63f586fca1370194132909aa14b0c94375414b80c6052a375c0630dd5428e18e90a1a0860dd284fc8010ef1427608085910405415682a869a810b0134042509b807601ea3b5c76b06391c1e3fd8706a1230254032820d212209cc3a190998ff61d52843d0870e89420e03290908e831c443fc87048ddf012c02681be8ddb1e7c06186ef0e351b963a087490dca1bb437c879d2105425e38a80c2a107420c03f50958186114438a87998fd61e62849c7490f7a1e72848c20d0495423e2078456a11b042c842508b80f6000c0a45089809e402a3b2c0a505e61c1c3fd8764a10b421406147278fd61c9a843c7eb0e29421638b902102911bae06187150dd61c9c0a85083800e114282fc0990372417a391c7f90e4542060ae8082a0c301ec06190610df141fe16f806d0676095a83ec7d50e7140ae81582f2a0f7070c0a450798ff21d0283bc06901051cd63fd87348f2b1fe43ca507581861c543758799089d41ce06190718e6a41be3fd8712a0db0fcc1eb41a581360692835c0c30e2a1bac393814a8e531ca43ea8746a0d3052403d90678e461fe437c471d8ff61c72832c6ed0e9109063a480c30dda1c6211cc239003a0902831c20d04911d8e17980c30ec641863fc8710a0bf014c057505d80da0b7c3f0c20f04ad1bce37987e09fdf007c01982368eef03ec17e41a78136069a1eac6771fdd0f4e1ea80db07a51bd637a8776a087410c3bc505b8432086c33650598dee1ffa82bc15506a91afe33b86bea07740ec3bc50558fde414e3fe876a8de31fc4378878707bd1bde37b87ed0d39414617283dea09f048418f504d8cee1a72825d0190069412610880550475411e33f86be8ee720043b9476d8eda0f843788786a08b1ffc821c8010ed14106183831ea07f1a0c367503d80b208ea81dc8010fd940e63f9876ca06f0b6c14144cf8d76191c3ff88010fb5131e26380cd099d40d633f83ab066140ce00d8031088140c61098211071d0a7e108829f050540be2878507023d02260348088a05b044409c5005883a40120b2c165021a04e2815c7410ff21d8a814c395071d409e36d902587321ad20bac06f0d22117a042c06901f205d404250238f3640863ea8728a03f117c80ec5d90bc619b280dc0d301b200d280cc213042a19b280bc6a5030614a280ac4b101c1404e07c81d102d207f20bfc0f900d205fc041501181f2402a807c1790a51081606380d5040107fe10280c903fd403625184cc810f01a407d8086a01701a4043500981fe0ffc180500785ae190a802c09f094e11da801c6e10d693ffe04f84171ffd4006037841508bd3ffe24f84769ffb0e7435a4ffb87361ad27fcc21705053fde34d85b31feb1fbc3e2c7fd0f893fce335866303ae07641a94ff18cee17dc3148fef8d361af43f68fed90021ffa7f5c11d03453fa633d869c9fcf135c26c80349fcb194418e4fe385da19327f0c30f07460dca7efc21705b2097a7eec2ed051d3f6e25d84c11a85) (ReplayFast.packedGroup 6 0x167c30c5205812602549044963833214ea33ac675209a258a33ac6750db248144a75223a43a0c7a910c13709e5487e2d185a100694876328869ca437135429c52198332485e26d853aa42b153c49b48fb8cc614e2464c3950d69220e86183e08eff07c40f180e08ceb48144a78569012602549088945124a153c2a989371076135429d819911ca2324902894f0ad248444a289250a9e24dc33984d50a72154c41d877d0efe1fc43b088830cea1ad430486cc8ceb19d4341869b12bd220e048809507360e7447d888324270bb414952118a8a2492464c37706f20e8418786d10d1e2322907c3a107c1483613e861aa41709f41c45209914a481e1848378a40b152c492437b861e0eb41bd50b185b60e1485852038d1a1b52900c0650f3a1e6483290970016092a8ffc09901e603828fec01b046d47ee02b80b0a3f3016411e51f78e0e1e5a750c0ed01ca03ac75051f588a2448403f512983aa0404894502380c61fac8118150a3e719c411e51f18b4a18628f7c7190f020eca8f6c03f08c61144890807ca3d7012c058513f822a44fa2b8c57123d3136c29c51e783ae04540d045338a663faa8f2c0fb23c7014480551e183920cac0a451df89b6158429c51dd81d2011424080a8a32f188c8cb51db8342069408e8538a3b307441f98202a3af164c35a51478b5a451a8eac5e70bd619b28e9c68f0d994746210841f0cd9473e3cf844ea0e3025416390708eab025416383710ea947362c884c6a3970b541f691c2a39344ec22051c7880a0ff435a51c58942117a8e1c1030601470637c848f0f4546fe03581dd01c10fe61fc86b4a37b1a3436c85690da146ee01c8467090201f48dcd0dd014d46de0e883ff02d607ea8dac63b0d9946ce2cf85c6a3470f5c1ec8397234546c616b82fca35f0fcc16a90c6a35b0b2484b51ab8db61b3a8d4c2a90d69469e0ef83d087eb0fd435a51a586e207140c551a386220e3a8d0c3ed05aa0c021dcc3b901c1441e16a81df225540560ef90148463082c13991070461467e321919d8b4a187a8cdc40b089d466631282b6a32b12c48ca501585c640528cbc59f0c3d4656365917aa32716ec336470d80720394386519186120dca8c7c481014d463619283d0a3170c74829878507bd462607984ca855b1a9430242ab855a0aac35a51878b9e180a1f8c3f10d69461620a8440a30708fc8c0c033088545fe3d1871b0df21e7c03f917d800e113a8bdc2e30c8545e62c284cca06340c411b46c38d861ad28b4d16907a145de0128236a2eb0dbc1e8517386de062a8b8d019047d45be37e807ea2db12bc800516b87a60f44346916985c61b328b3c40b08a145961f78362a2c71a3436651618c4a0ac28afc10d02b50ace0e1810b02950abe15986b3055d45763a287b0a2b71b2c17183d8a2b300bc11f51578b8611128aac36f07ba0f428a9c4150889450631282b48e1b02943868272a277106c20c866ca25b015415680b2a0f7071c3d1506780f6419c83d512785c61b041ec51198db21a342b486cca21b1c8c0a551078e7e1d5a881c04d20ed1d960738043051a1d9287fc7472042054287cc6a50c0543c602981b92281437e34a835886af1a541a8434f869e19941ab5091821605423b2c0910ec9423e048912684830194120508780ca421a37bc67b0ded407e037901e8ddb124c37646e580ce1b92400c2c7227509c604a82708ffb03b488647fb812e44623fcc49d21f11fce16591068fd7125484747e78122437a3f1c06f22591f6624690fe8faf024488147d5858a42423e9c059046d01fe030807e80f7018403d407d80c201f2040c0610101062e049818a8493019412440a9812202a2139c09504e50636049818c831f024c0c7445380ce114a228c06708a1029604880a488db025c236444f80ce113a22bc06708ad11560338454849f0194127424b80ca092a126c065049905460318150829b018c0a6414f80c6053a0a4c063029111ae04b846a814f02440534275812a09d2237c09708dd1f463f987d08eeb1fcc3ba474f8fe61d3a397c7f30e5d1f1e3f987c68f571ff43d5475d8ffa1d7200ac7eb00291cfe3f5873e8e3f1fac38f47a38ff243c23c6c7f90f451e2e3c6878a8ee31e343b847cd8fc61f4a3d0c7e30f411f263f187c88caf200432b47bf90021f323c1c7830fb11ef63c187be8f671e0c3d947938f061e4a3ddc7bd0fad1e3e3ea87ba8dcf1fec37346e98ff61e3a32bc7e70cad005637480148dcf1b9c00a515186e2071416383b2a0c70194831507b8216018c83d50eb81e2012c83b50c180da430281bc09d206d40b602c902c853f027414f4477813e11da05bc099016d02ce04c80b28b9319c42e4425780da095a12fc06d04bd096e036825a84b301b412c425d80da0972141c09d05053fe604e8ff888bf01bc22f415b80d6056a045c069011502be04c80ae816b026405a45c78ce2171a2e6c6710b99172e33885ca89e719cc27946a78cde1a9a7f5c09b1fd5068e04d81a28343026c0d0416782ce43aa043c04f010d453e07e9088a29b01448084fdf80da3f7a8a5c6d90d69020e035804b0105452603581d102d6056a8a3c5ab0069451637186b4a2871dbc3b0c7e30ec1426e075909aa28303cc058c099016144fe03581d102d2056a89dc095038a0dc489d818aa103012c0788069210144f60ea858903f9)) (q (ReplayFast.packedGroup 6 0x20a441e86df0cde0e64795885e9187388c7b584631ed9217e411883d10be1a1c41e485f8bfe20ca41ec09f013a20f48cb85fc907b20a41cc809f01320274461883d232e189430f885f056a0adc30e859505ca088c31486490f8e16ca41ec8cb10520e6441e869b0fde1f1404f8099013a465c312861f12b20adc2ca887f844616ca41ec0d10056095c4148399104621fc41e809f013202748cb8625118e0ad415b82e50446192449287c78f8e1f7a41ec09f013a18a441e48c381a200ac12b882312c2233c431887f848a3dd241ec6250c3920ce36f86a6905b04841904829905220f447081f3105a151c2a88832907b15242a0883391b63c8c46f482990fe147443f81f3105220cc4118885107a027c04c809d013624ac0519197118624644a348c392b624ac06880cf013200b400c8f231d2624ec22383db12ce10c41d68eae90ff20cc43f88e7118524660c48e8e91cf25547918541128d230e419887f12aa152449d48b787421b3a44cc28d1d3521fe28c875910fe24cc2a1893e90ff146443f4869845216da210c4210a2920e625d8646906f027c04d853c9053250c411883903e620a40c4883710d120e604f8f26906f026404d8e8f014622da419c899118620cc41b8547113220cc7918517127d20de7919297107120ce44c88c3106620dc2a98918906f22644618551106720dc2a78832918707cc461867b03e60e6c04c809b037e048445088bfa0aa42da44cc54d117e21fc79188990a8220e244ccf230132026c1cd81bf0242150444c884b1fd121fe2a485410eb224ba43dc6430c4121de31486bc90971fbc82990b69047239c4258f2510fe208c2a8887b10ed222e1d091bc90ff0e6c43f487b9e46151c43d487f83e6222c43f854910ed3c9679286250732026400c809d005608f415b4f259e4a1004950c399252719c4795c6270d693c961cc8e8d8132027415a82af0c4e4a62744c5b3115b1f243b748a7860e048c18f48598132026c0df484b91ce229c42c884b1159222e04c809b037e04cc1b4484b909619ec4458227060e415418e4943918622fe2a488bf117524761d683d4919719ec33c88ca90b3239c7778e89050a0344062906f05fa1d6404f809d232e21644198189123921662a2885912853a2e3f7905321653a26142801900563a2c9498e8d046e3a22745c0d1050a031404c809d01363a2c8378f25051a0bf47954e8d8132026c14582871d194a5e2a288329d27027c04d85650a79216604c85451072216405182eb04523a4a473c8e706c20e6c0f990a31e46248694b85450a82248294bc93f0a962472851c0990052006404d813f037d22fe7918541117d3c8e04f809b1e453c9e8ef88be91cf0d8406780c50a3a07f2453c8e7252e229c777883d03124a82744c099013a026c7448f2505123c9a791c4d50a7d3bbe0f58368914f3bbc79188632146229a777cf23119e0344015809b254e095c4318eef044e229a953c28520df006401582369e47233c0688019005622141cc906f075a259c12b8863114e3c8c11e862723e53c8e04c809d01360adc313895b04563bbe791832b1ddd41be1cc8099013a218c453906f044608ac15b862712b54a9636d86d0a5470c0415745d78bae19b2950c759128d4a7e3798646a3e70e6404c8019013a00ac81391f3056d4a7615a80d1018a0c0294dc59d0cd94a6600c802b04791bd637a87f68eb3027c04d8758a52f00a4067929582da056a8cfd19f0c394a4e142929181a2031417e528f85b2085c12c528d85a64a12945c05701654a2658f8b0d085a2c0210fc21d043e19b2943c095057a1c62942c20f04b14a0e249840f08ae445423744198832134c2205281892e103c2e88456a4ff174422a527d8596073484b422f84c60824117527b83b20e140d052798cfa1af293bc0ff24eb074c070527381fe49c60ea80e0a4df1284265526d84220a0a935cf931f5649a60e982d507e60f42933c3ff07de3e6a3bcc7790fd93fd62db8ff50d35499623d84791ced497e92f836aa4c71924930c6f30fe9497e0e9925aa4bb11dc310525b8a3a080a92cc4af0d99495e08080f31cf9108627d84210d9a179c22f525587de0c94929c18306c5494601c847b014d493e02c813ea49b1c14052524b8bda097a924c1c30216062a923c0ed091641aa922c09d05b60382921c107021639a2920c11b034d48fe37386faa0d7018c835523d8b8608f291dc05d006948e636c86cca46f15a41e952358b4e1a4c3365233857a082c14382728893129c224523183b20e1416d83d0a42b0e1481b495f8a2e1102181c2a901ea02ca17dc30301960bea4a7d0390f0d24de1da83110711133e25e84ce924b165c2d9490f8baa1efc3e148a58dbe1ad209ec143003604f241dc2db07b1121e243895f1076253c2a48519126d20ee243895f0a462292224c41d08bd10fe21f801f08911eae379864c8ceb015c20b8440890f19d441d8925242a1eac04b809109a613cc21484870976243a917c4d509e50dde1d28376a45b024404a9212a42306640df52058d2a14524a2c69506a5239633385c90b8e017420c8440907720ec452c9370a9e249233ac7ef0ce920ee452883b0aa62492452d211128a135409088a5124a152c4a7920511ca0664915c5610a754816902877d207242da914c69502aa0d4a913c27d205148962aa853aa413) (q (ReplayFast.packedGroup 6 0x35c06382cb057e37dc8748df28f83425c3cc84570022104c20886eb065e1f02194c5d1059a425c3cc84570022104c20886eb065e0ca43e0c6990cae1fb2397c4290b2a16e42d8894882c701a42c084c110a6058c9598dfc8b071e6c3cc9021212e00240a541638b02058a19ac6a101b20354063806d00d601a40118017004a13346c58e5f1c52384470f8e63249e13bc09c84fd0352398411e87d306da0da430185c10b76409c2e7866d0afe0cd42958e4b2506397429a86151c3238bc085820d100105e62668e4082c7214c26086a10b061f043f8872f02c605e434f88209efb16742e44f5ba5a638aa7acc6431cc53ad630286030b3a172a759c0d7018e181431382fc90a71304986931110a63ad423186a125ea05f406c80d701aa031c03684cd1efa402497981fd0372098c7cf83dd03523d647594eb582fa036406b80d5018e01bc03684cd1efe098c80492f303fa06e47d083dd03523ad47acc2bf0ec9214e98886a1261a05f42948673262a1304012885308c63d648fc87d306da17041cc84030d693d6606c80c700de13347ad4853a6221a8498692f5098203640638f5926221a84986817d0a5219cc97a93150982214a7acc4cd1eb1214e35080d9018e01b401291f90fa60db42e083990d6a10042668f9f0a963df41328852a633165c2d853178d42036406392f52632118c98b531589824c5498cc0d9018e01bc2668fd2a62b130406c80c708c64c5498bc4cd1fa14c56988930d0d424bd2988c4c101b2031c98884cd1dd54c4e8298322a623130406c80c700de4c442668ee2a623130423192b31db64c443508604a5e7035406392f2a62301b476385c31d7e098c2a58852a61f060c790530d89820364063930d099a3b4a986c4c102f24c2e350806f0a5213c49599304a613133498253079f6e118c7df53059f764c0e2318fb2a2af009c00b9156a6030364063806f099a3eea7e3c5c325693cd67e387f31e694bfe2df86b4a5fb20343d152fb87060c6a97cc6770d754bde1f78202a5eb05f42788528a5e7060c10152f1874a1afa977c40f08d54bb63b587eea5d7146c1b652e9845642ca425c84b0d3d4b9e11685b6a5cb41ac28d880aa3ef3b0471f481789822302350c6a11cca205a8fac0691c8938060348e009ccb0354063815d0405384e009800523e9211603580691c25205e73288450a42205a764c4671e251a8629086a11cca4b9440b48458a424b92350c6df1cca19bc037806b00d2008c00b815d0d421a9428c813f1d923c8435a88451dae47dc96e84611c7d4b760348e3ca3ef119c0af8f089daf01bc76b846508ce3b6276bc06f00d237ec2308df89d93241c2a489029d8311942338fb09c731be43ca844e90ab47dc0534845804e005c2df84448d4320cc35048418c4e409a419c68906ba20ca350c15d0dbe39940348023002e3b04764884508ca1a844208519027e3b5c42a46a1908a1194034806d1c561a8400b802525ba4af411e8e2104c20ffc71c52dd80d22114036846525ba38aa422c06f00d239640ae806f00da01ac03c8f83108a3c72764c6870d4d3b06459815d00da008c00b86870a32240c447813f024e3b24447884f002e0094122890d257a242411e822b1d814b96260881e848f1d9c37c82470f45462e183918aa5c70bc41f252dd89824b728f6c40b23d93cf6037806d00d2389c79e82671ec94b8649288ad06394b7e1d08358a5bb2304122894ca58f21040938854a57f1ba42194e65a57e4b1c73250ffa1fe093a96dc023002e04fa963c0d50a3213f40ae80c70046005c10192b3258e4b6c09f8ed2a5b701ac0348e41259f057c78652c782ba1a941ae92c7259d399628c8e649e4303540638203073607f2732ce6525663f0a732d2bf0d4a05740348023002e04fc7328f2102be3bb2790c06b1e414afe290881f0a324afa96cc62b0d754b5e1ef92d58f162022969c2611c714b46829831ea59f210440a8023002e215409f81271dd53b5e0938e00908b0d7442288150d4a008c00b815f0656146409f83ef1dad4b1e0348017004a4b1c11e92bd1cc201b403c88b3121a09147c252cd81ae031c18052cb80da01ac1e392c986220d62963c06d00d239847c282631ebd4b1613282631e8d4b0e0098456a583099440a52bf8a92207295ec06f00da4aee2ce85f4a57301bc0348e3f04c63d4295bc06f00d238fc1328f92a56b005c012823ca567036406384cca5631bfc3cd8465089e001c03e52af857e0902372c6e504954ab6104916f859a092a3d8c4c522de1ec2955c05101114aa63c887a6a54f12bc22f52a58b4a188294bc5e52509491606e80cd02da080a8cec41708ed424608481ab0319415634786cea04b0b0c07390969f83416c12b4fb9872e1ad2793c52f031d3c960e190909d5f018c0e587189d371374212866c9d1f0b1412749df839205424d0c0f1201525ee21e80590b95259e441869e926f0e4c49b496192c2259c4bd81271501259e091812913bd25864d08a29024a30024adc06d04b200ac07049598fde1f142d8494787261ad24a1c68b0d9924fe33c86989277134c499c6950cd924be3709024809b013404443218ca60c82495c68f077a4a9248cc4db0a72112428a48e7885a16c246fc1d32489236e11482e9052d233e02b80b69197027c04e919c918f0b94324485f9f72391c2318fc0907b) (ReplayFast.packedGroup 6 0xffc1f78591039638d47248e55057e03bc195848f0fe61bac70b880f123e0682291c041035604b21bfc0d5004606d41bf81a082ef009c00b86a50a461104409416381b2031c0bb84cd02c513b6294833589a613ca0b1c33509da01bc03481631c7e38f42308e4082c713b419a8163102701bc0348e5902fb394c2308e6082c7058c2aa806b066a13b4409817d02ee01bc3528e629003118471447d39bda11846f4455d9c66118471b4177866a13b40b180d700de01ac034805f0fa637c4400855d1c9a383c6fd859102ee072c72a90f1091e37ac02280e90902402471a82bf211e19141448e5b0c1638b22aec80100d215746fc81770a3a37cc729455d8b22102c23084990b02036406b806900be204c44e81cb21e237b48048e371bfa1e7c3de84570aba173c2e886b71eb137f604882bf01ce1c6a6f8c33509da01bc0348e3f1c7a11842c88e40913b01ac0348e0d08c23842409c0691dae37f2400c0690046005c33988011afd1f4e19a806d00d2388c44e8df0866b0cd42c892b3066b1f4c233881302c615540378fbb1dc60cd47e9417782ee475a758c6910a29375614680a88fa7204c276816300de01ac7d88ed91baa3c4c0e589311f9603b42478fcd0d4a3adc0bb85930d6a1f4c037806d1ef63acc7ce8265057e3ac48c3824a8fa701bc0368f7b004a08341048f8d1eae0a8c3e94eb180de01b47bd82bf00be1d148329097250e02447c68eb1054a1ffa75bc06f1f96123c076817d00de01b47bd806b1e260354063820303fa0fbc0d88f349c0316742e3485b8fea1a7a19ac33521f113be2ad87bd0e590cd6037806b0d22145427783349027119423184ed01b2031c037885b102605f428f930890b7036406384cb1db5204e0b185551c02119423184ed00de01ac4098fb30d4a216c731c52909de145434890f89027036406388129c03119423184ed01b2031c03793071dbe3f440be881390b61322276c0d9018e009c00b8813088213c42768e0108ca38bc7754e01804e005c22084f11c0138be4af84c889db009c00b84410a36005c0138e2f0d4a110427681630aaa01bc03585150d2a0da2200c7a508d90fe620083f8902738bc0b1806f1262204c77184c100de01a46fd8ee71d7e1a940358eb70396123c076806d1d8a017c75c8e63212e1bf43a286050b863af413182090ece09240ae832506560d9c1f78ed49d7314ac03780691bf63afc0358eb70396123c076805f1d72030a765c20904913ae6063806f002e02440498e791d723b1e0d980b09d7f01b40378ec5057e0b2c7658ed507da4b32731c0d900de025c8ce8ee09027204c7174e5d8c56174a727c62b075649e2725c397034538be0138017088238bc06c80c70a2e1332717c06f00d205e42788df51da211947694e1f8cd6199428a4e1981d6099415f87a320d61be4001807a9bb337642338dd49c0708341204dff915a16da6fbc2c52105252617282651e79214e0e491088ef31de4826417782ee008c00b81bb0271192e13092ae8653009c00b86730ce211120b1c9310c960ca4034894902c6397c721846102fa214c72841638b12058a6f9c6230c0937be0cc83110715362e34792ca9293192c0b1832900d201bc71f889d82fa216a325c1630652192c28b889c9263036406384ca913b118c233842900de22742c283351f7922760378023002e2004982464b82c60ca4037864b0b0a22740be852502f23b047d9489d8652058c42dc51725b5214e27892da903f16447e7481389e20cd2400c17d027d192e28b81791f6a0cd60be92da82f3009c00b844082c70ca40b186a112a220040bc894d0cf21a643f790530f6a0cd42328463103e4c2c28d893109d6195418f889c866b2004350832901b2031c034894902f21a8430141798d420ca40bc84f1201d05e60b183291002214c06c80c700d20cd471e846102f10cd60b183291002214c03483352566204c72743358d420ca40be806f0d22058c4008d8b10a6254406c80c700da01a423084cd1c521a7c3fa86f30c0a167442d85f70c520cd4130864a9b17214c35080d9018e01a44a4c9491ca611842668e60929301a497a8e4490a70364063846510a64c5c2668fc490a7119435080d9018e01b442992f509e2455c266885b1ee2098c7a9485388ca0364063806f099a4c1440fc17d103d2006194880110a61a8403780690a5205f471f8ec12601214e42981630a36207a48fc6952591214e0b1806f00d2036406384cd1caa204e25d891e9003058c19484f10d4201bc03692f51eda3efc8ab92b910b51f063f7905320810ca6409832900de01a46fd8163103e058c194806f0f823b8c409851b00de01a46fd8ee71dae01b4762915710023af2409c32900de162477247c180de0ca4772858525650ca606c80c7065211943e08eeb22f23bb23e0c32902c61f0495988129043099442d481388c611944098eda903f207c03c885a9027204c7e38ebe902701b4763880184c6216a3e0c32908c6009c00b858912be3b72194c3290a3a1a82194ce0102c601a46ff83290a3e37d428d9016865313d427e858900d237d44a892b31bfa380424687c11002461c40983291299200606a80c700d203bc6f983ff04051f0603580691bde035406381c925ee37da194c0691bea20040368df100d637bc6bf805f06521f0470183050bad2006034806d1be2)))) (q (q (ReplayFast.packedGroup 6 0x4b3a100c163015e057c100806900ea4b7423089311c810806057820102f23992100c069015e058c0af89311c8247d4013801702f2110c2df820082f3145c0bc420180da01a4057816302be388c6c4815d00d63c8435a83f7069e38ec1958816815f01a4057816300d6382c08389311c8201d424684611c7a08bc0e582a71c620804392871d23ea362406a80c7004e005c220844309ca16fc2e191c71c3a011c09681a9040a14940fd42a780d201ac705806d1c46009c00b82bf01de4b94220422f815e01a403a89311c82118471e91f500da388c037806b1c86162426086a112a208bc460834f07421de44ab86cb0d92391c1aa85d10cd217dc4a6422f8d4225440348e4300d6382c0368e2300de0cac1978e3b0ef21a644ab87ef0d961b243e28e470ba2253439785f6840302bc0348075126239042308e3d23ea058c0358e0b020e01b4711806f23c238ec0bb8e430b12130435089510ef2255c36586c91c8e17444a685f70cd21cbc1aa87c911821fd41978698815f02bc07580e500ea11941008f95045e3a7a100c0d9018e132c03a8465015e03947558dd101ae031c18082fd080a0ff48d440af80ea1194037806d015e08049828f711f8a1d9c7e38f528403058c057807508c6036406b80c700da08046e68f6b0ece426c7a78f9105fa470c153892f0999080606c80c7004e005c71740af80ea119406c80c7015e43ec7e240af8df21c8c37d807508ca058c036806b015e24c47868f71020e47847d682010b1205dc7e1420182c601d4232806b1e1a041c194871d007603540138023002e1104221848309ca16fc755812d0a4606a41028f3307ee080217fc107029505de0e5814a815f01d423284631f66164403a846308ca4acc7d9407581b2031c037817700ea02bc76082fe815f01bc03a80af1f7d0bfe87d8fba8403251c0d040af82c601ac03780751e1605dc0af806d1eda005c01289311f7603b405786f90ece48f47a840af80ea05dc0b1806b00de3c2c0af810712623eec07682010b123ef40e5848f096a0e842c98dcf018e005c391873302920c941f18f9324d60fcc1b782ff0d6a0dfc1cb83951e6202bc92481ab1d510f8e037806d1eda017c13282bf25f908060bb807500de058c0358f0b02be24c47dd80ed00da3db402f83e31f7a072c24782011f2637b415f909b25fa1be2100c07502ee058c035806f1e16057c08389311f7603b41f18fbd0396123c25a80d5018e0fcc10081a9029605dc03a806f02c600ec0358f0b02be24c47dd80ed020e01b47b6872520421c7437f812d0ece13948ab8f50896b01ac0378f0b00da3db402f834f1f560b2c195880f21090f8e03a806f00d63c2c4988fbb00da3db42aa86a10982254425a83e307420cac1a788c087c701bc7c98fab07e623dc86683e2896b05dc037807512623eec260806d10423db2241c0c7004e005c0588441035237c2117c0d9231101d6241816302ee37f401d806f00d624c442986a51f8e252425a815f00ea3c647818ef51bb23c441178e85123e12e40d981091de108be035806f00da057c77e81830076031c02f8091051a1d940d48123227a08bc78d873f091e49f23b2c209057e1d9440583dd0e121d14124832506cd12e6035806f00da3bf415f832912623c6402f891f036637a4778907d0126071425c912e9bd301ac037806d1dfa0afc06c80d700be00940d481b31de2024c0e291a5031a062c780852b06de46741418f17050a0a94245876307ba37ea6ecc06b00de01b477e8fc71dea082415f86a503060ca406a80c7004e005c1f78de903f60c940d482490e861c1c4058e851bf6206e2df844290170a3405244b582ee058c6fe806f090624c44298fc712921a940c1803b00d63764076807b0df21c8c25a92c11e06041c8f092671f364bcc6f48589064a3e8c0e58148896b01bc49888531f8e1a946fe803b00da01ac77e8f65020e01ac037806d1dfa03b40c1880b00be252403d86f90e46383c7bc82c103921e8c25a881a9c1f01ac037806d1dfa060c1f78de925e60c942c4814903963e026f4c3ef06cd37660bb806f1262060c6fe806d1efe4b047d04853830637f46ec815f1016214c1f792f30b12057c037806d00be3e0c7e98fa51faa0afc076909b03964702429cdd900de01b47c18fd31f4a3f2415f80ed04ca214a6ecc06f00d63c72241c17700de120c4988e0c8907058c0908483066a405a241c17700de058c49886a50306383c0af8dd91bfa00ec06a80c70b26385c35a83fb03f637ec6f481b51d420d9c40d832520ce3cdc2418e909c2f05dc0b189310306383c0af8dfd002e009440a89490b82189411d4e1185da0f92707c06f00d63b2478c4e0d9f9a119c7e942ff81ae031c013801705fe189c2214dfd87fe4b326fdc0d5018e060c97981fb0b2637e60de86b49be313940964ded80de01b495b8f6c9bd30e6c1ce80d7018e37a26f5c3a50ef137a617c8de9129325240378f3d04c63d226f4c01722ed163e2c786b4923f031c00b80b082ef01bc03481631c7e01bc034806b1c1e041c0bb891f2566395248fd2f300d201bc0358e0f07de39240e4806d1c4e0ffc71a82bf0656247c07784b90dd61fcc0488e17036637aa0bbc06f00d2060c2c8806b1c1e05dc083891f03e60db248fc18300da01bc0348e2700d6383c06a80c7004644f40fd81fd1cae) (ReplayFast.packedGroup 6 0x22b419150a58d260d5284dc5370cd9420e34a929aa0e3049c4b95067845a3f0e7e18fe88cbb0e5c0cc865ca0b30e841c450438d061b3281fc22d204b0c1c18e4e0b872e382a32ec53b0cba1ad2811c39306220ed41c55017a02e408c538854b14fd408e2a685531a55405e2a785490aa229d2807c05501613fe654185531a613f56665855314ad3f3e17282b08edb0eac3b64fcd84460c727e5c22b12493f261e3868f0da137ee6fd86d09f8f40a41c481d903453f0e18392ec9f7b16747dac6910cd93ece34285f69f5706245354fa59de21a727d1c0dd07b13e6e346866c9b2f365c3be4f95873222927c6c10f02713e0e1d18d9c9f031b5c75c4f7f80ea24527bdc07512213de603a88ea9ecb0eac6ce4eb59d6a17327acc2db03b20f5a7abc031003e04fa7a9c127063d1b7633786dd0d693d46870869c9e9f19fc1d586bc9e670f1c7994f3d8db2250a79bc6db0d993cd634885f69e671a3c36a4f27a0864642790c3a5209a40ec8c84f1da23642da78dc68b0bed109621284170b8d3c667808f179b2e201278ac62b07a93c4e0eb811503453c4608084cc9e174bb434f476d8eda410275ec3bb1d793c163f8869e9dfb17e42ce8efc9c0317e47004f038982191a780c67d25b13bfe492864904c2175277ec6850be13bde094812712fd3bd60ad85149de34c4c3f74eed806a0c64773c4df0cd93b96094812712e13b8e26f811e9dc3017411e4edf803e08f276ec92519653b6e17b82b89d7b1b6c75e48a58cde229276cd207208642ca3e0c7c11fd136764418fe89b3308d42e54d978fe2413235ccd991b2e1ae46ce4ed78c5649e276ac1cf01c1223e03a888e9d931a1c3364ec585a20c0275fc6910c0520be03a882e920701d44814ebd8c2a1b4a75cc6830da13ade2ce89189d6718ac48e4ea18cee19ec5dc47b181da1ec2748c1c520e11d560e287549cbb19f472e4e8f81da4ac2743c09120493a16032927c9ccb072c81146ed81da1bb240dc4b310351576312855c9bab03fc8ec45238212148a021c0431ba9398e0e38f26927719cc49d4e5f893649fa72dc0e9231d395e081926e9cab0b5493b4e5181d246ea138c2c704e1393624987fa8ff307343fc47eb80ce1faa3f3c0390fcd200624588009c93060439946c983b61b22197c1db065d390e16b90089c5f0b849254e2d8756411a714c1df22b5389e07f91b68faf03943eb4d898db636224d0c62324110ca62ed8328853f0b6c14f404b80962682299c1db0a65389636b903e9c2f0b647fc4e0f8ba21b92706c1990a79382e0cc8e098a7619ac1c74e07812602549034e05896237f616e80e09bf719941c44df3845a0a526f8c6250c4622026f6c199101537a62fc84fb0be1376610782569ba30c441a84dcf845616ca6e6c54b112536861dd86ce9b130ef482a4d81845224924acc2d304b9255e017801b0479253634691aa9293083c12d493188ee465a48fc59f0c461722487c64d11ef498434f48c181d61b9244ec3ef24bd1b9670986e490a7083474748458ae6485a410c6d90da1207e02c8140903b150c2a8854f14e5206e2328e0c902f03ec180481597ce341c0948a6a902710c42178afe901f1f1c32440f181e247aa405c4d50a7516a62d480348c9719dc3254801881a11e423547d387b60f641c9838e8ecf177c95347658d461ad239fc11d0a6e069a399c0f901151cbe1eb91d307a11b2625485350afd0d3604f806b069a0d1482d866d084a00d235dc6910be1157613e82b0897318ac35e88050eea1f4419886530ba90f8e2cb89250c56243a194c6610cb6199c82d82a785a60962102c40b091a477438482018f32113a0bec05120ed05e60fe892f03f5058e07d808a81b319e42cb89590d3502be2e8916e80eb01ac0348179015e01d4013801702c6081406c8d81126212e40be884510361ad206cc06b01b2031c013801708c6119410084c902fa3c7c22184b925fd08160578163261d080603583291b41058e4988179040201ac034884500ea05f40b18fc71c09058e035817900d20804057807502fa0ca442286a502c6147c1538e0900da381c13088150a2e4b1a100c07502f205f403580af02c600ec2328f1f0d4a01ac1948027002e3f1c2c98ef71bfa3c1440d80eb00d601b477f82630306035406386b507f607ec6fd81a90eca3a1a0bec06b113a118c2328f1482f301d40bc817d08c611941008589103e072c10242a79d660f8a100c0af00ea05f4231846502f224c47e886a502c6080409084ec840b16040b1817d02be01d41008107093205dc28b872d103a1ef435d417d82f208040b180af00ea1cbc2c8816300ea02bc10081790e5e01bc0358589054e01a403a817902c602bc100872f0b1205f472884611cbd05f60b18075015e08040bc872f0b26041c0be86c90932072c10280690d6a0f8c1fd855d1bf60afc3e983670122039c85246c980ea05e440980af1be605f603486a502fa12cc364472f8e661cbc294473382420cd2397c0690d4a4acc0be46c980d224c473046bb8a86156a325d0590d7512d6104864a82f312d40bc80af04020ca479086b50973100c97944b5804e005c241c62308850f8e1fc836c86ff146c220432f8a6a068a153c65d0cb2145214fc37d053d08be1929230840b01b403488011c4908060c180af82c602bc034807500d6080470584651262)) (q (ReplayFast.packedGroup 6 0xc6c33685dd0c05133e1228ba6804f0e742cf862504fa186c2678027033238241c682e30d96077c8d140278ce2167c312827d0c36187c2558477082e171c1ce80270c6a1ad436b8602804f009c26786710b3e189413e861b0c3e12ac23b84170b8e0e7435a86a30dc5009e0138625073a1b74466c5171a75009e2cf862504fa186c30f84ab013e11dc01388cd11ee0b5c3bf48f784fa167c312861b099e19c430f84ab08ee108c20b85c711ee0e7446686b51efe0c1436c85cb0446009c04f82b50156145c13e839d12a2249a7bfc39d20520e240c8912692a318a47bf838d07420f542a189509eff1a5c0c880e112cb18e430149519e16301a493c62904fa0e7449380e1032240a41c6830507420f544a849278d3e1fbc82982e307120c14493854f063a2ff24a8cf0b181d23de13e839d06224b6491a917b07112336312859f04fa187c30d84ab08ee009c314839d119a02ac15a82e511ed249e7858bf0919b1a5c267859f0c4a09f430d861f0956027c1ce8671119a1b8c46448cd8c7a03841e593b4899f167c312827d0c36187c04f8629073a19c449b93b127664edc0cc8e09071a3e548138555202a3dfc4b28927119a254433f84cea76f09f42cf86250c3e186c25593b1073a027c23b8027082e0ee42e3838d0322038431c8f950c053dfe9d88629073a19c40cc8e09071a409c2aa90150c963dfa1dcc3b707714ed60c8838ca767189449753b1873a02ac17b82b4a34b34f48d24e89845a3a229d7c3ab07a94eb634885f29bff37fc18e53ab833214fa9d4c0cb01920f629d3c5430a9e31429d2c54516194e8e16a83d8a7430f1c8de539f845a4e76785865327114e6e33b8cd6a7330eac1ef48f791ee192290cc56124314e5e0f6889ca5ab4b5435e53958f4a1eba69dcd3b0a8615146984d3b9aae153c69d5393885a21a29c8c52706c54e3e2a58d48a1cf0424873538d8d2219b42d4c5a70b514e2e0cc838aa30701748c1538990b616ca9c3c75d0f094e1626e85a71f691aee33486ba90b71f2442d53838af61b329c0c26f051d4dfe588854516493d4e1838f52a21308b48845189845a4622884d109169541168229024a23f447c326537d85da3f8c9b6d36d07bd4dee3e3864ca6f3253c18f5377848a175275cc6d71c4a12c475c5375a04a089c5835373885e2f7a9b8c2e11f814dbe2e3805d046d4db637987889bd316746f4536b85e2243a9b4c68b0d9d4d9e17682eb15e54d961788b66a6c713747cd536185da0bac57a535f85d619229aec4dd0cd94d6e175890e8d431554350535985e22a9a9abd0df26ab015c0df5353860a3f3241dc38f10760e2a9a8c2f10c914d3e1768648a69b35842a78d44a6970bb41758af6a69315242a58beea68f2ffc2a78bf2a68b4d142a4854b1a614d166af854f1a854d0e3fa87cd0ba94d061ad9228a67f1a3498450df837e03cc059415582aa437a97fc3b525fd44f600e8033088134ae89e8d2b0a96150469450838ce2420a682ccf50a96341299ec57324314cee17686f098c319ec33c8c60a67319fc35e533785d64bb28c3c2eb230d4cd6175828e897319fc25c5333860e19ec198533185d20f7a010c09b00424c82997d31707111eae34c87ab0fe94cb625e84c117bd4c8e9918c08a65715045f15329897a191a75fcebf0cd94c9e1758ac0a64b0e5c98a81d307154c8e2a5854117e14c861c5838d013a4c5a98fc09b013a0e3298ec4d31f354c6e06280cf04054c5e18b83190069491e04b9246a62b06fc0798202a623152c2a08c50a61f0bb41ef530d8d561b3a985c6130cd94c2636d83bb0da14c1e3358663078e0d4a982c67721714c0633883170b4619b2846c06321194bfe34a8dd0a09f134432a904ea5fb0c1418e52f5a5ae1af294fc7f509764a7a979c22706394bb6931904c9aa318ac3234d2b9aa21514695504fa09e13ca972cc670a8a314a96ed019046d4b6e18883c707154b6618883c707114b4e1139024a59f1304487511b82460c8a3b5c22d0cee1daa821c6d720853af61c98ebd0db6446a3b5d04d1fee1fbc329876aa59710a419a4ef19de21a7a964c3a10de14b1e4568924a583152c2a08d36a57308b41158aa8a56f048c3b64d6f9ade15142a08d429adf35bc2a58d3aa56708b41158aaea5634ac46b7854715254ac62a0854d151530265f9854518114a6e94d8a270a8e302294dc5410a9a2892943cd3f0a8a35aa93fca590a82296a93ec669071149de188893aa4d708a455d526780b6110a930ccef24bf153452f524b844e2cb2744ce890645492660a923d8a9a28b2904c31107860e228fad1f514f2152c54951f58aa615346a151d9a3b2152c2a68a76a3d7152c2a68a54a3c3154c4fe51d99a7e154c54751d3a3a635142a98a94a3a7152c2a68a7a9af335e42a58d4aa37746ec8e0cbf30aa6289a8ddc54b0a9a28828dbcbf50aa628a28d5c4d52353017402c84f2a34b35642a28d32a31f19bc18886890cd9462681c9024a30f089c1474a7fa30e15042a38a7ea30f35442a68a7c8de31bc434d517986220e428bbc3ab23152a7e116822b153d455e2a89156a2df150c2a78d36a2b7150c2a78bf0a2af150c2a48a869a7b150c2a78d3ca27b150c2a785491a69269609289a4a2370eec6fd510984562ac287cc68906ba0d42874c7bf0fd943862cb86791fed41461d09050a19b) (q (ReplayFast.packedGroup 6 0x292a4ec5451421526e085818ca933087c14154778b8651da3a4c21f206d0bce3a482f2a92f1a5c302549584ce01eaa49c03900f9524606480dd0995522e00d948a890700c400d848286eb0c3c1ba548f83b60682a46c5bd28ed522e0188442a76f00cc01893b6a913025415e82870ec51e4e3c9870ea90f03f404554858b3a17e42e45483842e0b6412b548183a24c52a3fc00d0026090296bced705e24b5aa3ec2d72202401aa2ac62328a951ee2b2853aa8f30b8412e547780ba08faa3ac57328e712a423b54718c8e1f1c2d851ef839a123c8f7546f8c520f52a36c4750a7151ae077848f0ec551a602e93eaa8cf15cc8f448c1857e2302a32d1c703f5518e0e781a0a0db074c836471580c21c5241fc09d01320abc41f54618bca4002a2fc1cb05fd5176249840f089d516e08a832ea8b30fdc1f586b4a8af072c0a8500d8b0a4032a2ac59f0c35512ea258784a8a703ac03f545184564b82a27c5a5241951361cb838aa8971dec85a544982524102a23c30f066151160c3905e9fa3118c7e8490780ea23fe483854b11fd510e26d85730a29413e8298309209e195a91fd23f00fd510618783a30661482e1ca920a9eff1674037806d1efd3bfe31290268fa3165c4018805100e1f143e886f31dfd50fe906827d24f94836312920c920f01d448351578bda4f2a1f1c67d07c53a3e2468e8e94ff455c53f455d872a1572021c0e70085091e0328246a10b018c842458380c6160a6f4c6851bd1424e2e8928121260932a1ec467007e01f2a1dc2f705ea038209dc05b206604eaa1cc71b0f0618caa1bc68b0c821b3a857c101215d220e441869aa86b048c85c5433880e50c616b927287830f041df80e0a6f34de49f34edb81563b6aa17c61b1c2e17daa16c15706a950ae9e893d8a85319ac4a251a38cc6199408f4021872e026c04e80cf01a2468c0105427a81e33342a78cd8a84b0e945de54238a7214fc2b881db01c1341668285490a9e33e2a10c6930be94c9698b9324a83f2164099931aa64b3f9c9928034a83b073c0d3541b862a069aa0ccf6904c638eaa0bc035032a4c8296fd2df0de14d7634a935ca82b4b240aa54138a962aeaa08c561242d456e8ad8bfd0a8a2fbaa07c543281b151466553ff86124ffa7d0c2271f41502e2a78abaa8130a1c1ef44d78876135c2795405a80a501e6558545192950162a0854b19253b9e3488ee6a807074c9ed8202a793026c04e838e9e870e947d048999f0e22647a1534da7924d329f5c09f27d550060ef838aa7ff0e941ba4ae395c2153c57153fd8a924fee2a58ccaa7f30d440aa836c97730e8c5dc53f7a7a224ca91ac197246924ce26d8932a27344e429e53f585a20b5c30d53f385a20a0a9ebc59f0b924f5c9f8c05d0b8d396e0228e5aa6df19a4109936ea7df075c08a815aa7db07640d351fd805e47f29f5c4170069108e21184768d0f167c34350e7858e439a9f4c2df04b1439e1b890e6a7cf0e941f04fa1a662253c8594f9f88ea268271bce371f3e118c7d053e5832614ea992c131032a047c0b69324a7c701d4962884e98771a4c9e8866c985b30b461d5045a08a2ada9f0c3a518414f3e01d807ca7732b6c57683a315f941a69e7906915994b169dc8e1d258a3cea9efc22704d14f7611390b2a7b7032c06483d6a7b31a5477353d78b3e187c87185c8a7a30c4c9e853d5867219b29e9c505278f13e433653b9a78e4ee2343c6870c354f4618a8034a79f0eac1d68adca79b01d442753cb85c2096270cc0651c3132060ea9314987732041d68c3aa79315242a58d32a78f099c1308e22a78b39147cb93c384ca3dd29e0c69509be0c5433650578d2a415a9dfcca92166301a9dec6950cd60d429ddc3a506e54ee67b192c51c614ede18d913a827f016c09f53b598f20eb46194c2d87560e946165313832614fa8a2c159240941168598adc82270444089866ca06b033406e82029eff17e434285f49d17074c1eb442789ba109a69dc35f06a12e9e85983a51e4d2596745904c91d741147a74765848a40d2343c6250b3e1d942e482330b8e017430f841711d612ac04f839d0ce2254469d86b50dc6259432180d701b600d40cb86870cda0444290931492cb167c33886850c724af433680350222046c0df853b03aa47fa4a8c41711ef12ac23b47658c4a25444758625073a19c42e187651c0245123b2c59f0c4a187c255864311d60b5c312839d056a19c43b288f68eab08343aa4927874a3b5a47bc6e3055523ae2cf86250c3e12ac04f8951046608d447b88eb124e1a4c31c8ba6924f171c20b84ab08ee34ec49348eb8c4a167c30f84ab004e18a44b28625073a1b744758f7b013e1dfa475c09f0efe01d448a88eb1efe234a91ac4e30a7515ae2b581590a292596312839d0dba2592915d3130fb945ee0cb84e324553dfe1d283d492a30e7415b82b10156449247bc0270c4a0e7436e859f0c3e12ac04f8233046a23dc2e3841708ee34ec4a84e098746462a69dc4ab013e198c271803501ae4af4321495192a218e43488ba697532ea41d68bba974f4af43bf48f78956027c2cf88f708ea2e9c33184e3006a01b403780d700ea190c7bd89151166234c1d68ff0974f11d4255809f0b3e19c44a886390bba19b418d80230efd25462558927813e190c06b8035032e48aa47bc4ab0b3e19c423b80310846) (ReplayFast.packedGroup 6 0x1dc6f280c901b6095c1078e6b04ce39c4180814f9bca39cc13383ff1ce101de73c8e830b9e0704192814f0e5a1e7c22a845700ee00340089085059e0b24ab38e74ab0b036cac28258a33339ac1338e81233239c2ad1c72d0f3e1152ad0c78f0f35567e24d849d1cf2567627d8e7eab37140c73c55999ce6037406480db201239c43229597a1f639f28ccc0c901b617848d88301251e0e648cc5595801a39bc22b85cf251d564ea4180951cdd0a6614c82fcab230c9412b558f81da1c52ac6c0ff1ce1559eab38e6eab17122c206846cab131854737557b8392018c19590ff212e1bac3a2800f049d43fe004800b21fd3c9615d82d305aa39b473a820d0656093c3948f24a92b399c1a38e748a1b363c246848f1cf2143473f515582b6399a86dc2bd050e52548aa90daa27f072c0e38e671cd244fcabd8de4ab0f55947ef95858bc23a0283fce7320fe39aaac1c06901f60382ac0c4650b0a39f2abfc095058e425a91dc2631ce60cfc736513ba27648eaabece73067e399aab0d561011155eeab58e7101de099c01e807f0df21e54abc8e830956517473d55798c8a39c2abbc0f924ae3794ab58267007a55b2abac3ed1ce5086e6c7821b04323ba2ab9c6451cf955c61ff8e72aadf006c808556d81da01faab5c46508c237948a68e76aad30cfc7395567a906559619d8e729c070254701556384c209947358de5229f19148a78e7caac30614739555f81de0b3413284651c1d55769cb8e72aab71e6422a555982e639caaa0c2e30d9655029cbd14902d604549cb8e691ce2071c0e28e7f1cea0fbc44e8e2924ae555e3228e82a72f4fbc73481c51cea03fc71393971ba9555607d808b206f05bc73945dd8ba2102c24d845686fb0df41ce90368baf17742eb5553a662253c979555189a6537a77bcc7319e60e8c65c4c399dee30e41d68c7e9def0eac1d28c2a9dd3140427b866c8a1b141c286905a93c73fa463949a5872a3bda4c8c9a513c5262e289866c873f0e7c35a496992d2262c50781271409262e0918125167d25a64c889690252262a23ed5511dd211f473e5551890211e473d47178ce21c5aaa7c0570ce219ccaa7414180b60502aa7c417088d5536947928d056d552e1b68944aa9319bc1b28dd2a2a7015c8a95547a0d6160c008844eaa8b3d547ba82631c894e469c886a69def40a40ec8388934b3bdc4d28a2eaa874dbc11c55418cd2184c3e9553f8afe44e40705487830a521aa9ec11b03414f861d593e0aa77319465483a319c554e655b8a9f15f154de5bc8551141554d61af834e9ca711942308e52aa6706140454fb589a63ed2a98c66b0a7d40ee7f4903b1fc144e606980cf013e026c89c552f8132027435586ad056d4f261c993c8aa5b0ef48de552b8c4a232a952c09f013a4a929bcc30926f154a61808e8caa4f19c4a92c627125d548e384879928b9548618893c8aa3f027404d8311205120a606880cf10520f4243dc0d301a2027c04e887aaa3b027404d911d87260e323f5c7eb223a398aa8dc5a50cd954660198031063553462ce94d0aa2f1544650548f8a7e523c29c551599b6153452b5513950615245494c9f993e151c2a18a48993f292c2a88c9e9957544c655854d1495544e2a38541149949fe93f854d0a8e3392a88c54b0aa62932a87c59f006209f418c920d232e40a4255819f08ed543604e809f232d3666313843d1b31542e13e83950aba542615b80f50161458e2b99162a5ab0e9496a93e6a8970e94a2593e6aa0b3634a828ddeaa0f0b8c30d54f388ca119ca794997932e26b4094896ca9e753cc6ed550588ca376aa81c1a929dd5406a4193ac829b041c0a654ff8ce219bc3028dd2a5732b0460882291685492e95c924b173553f6329831ca9f719c43378604a9f306648115121a242517207bc0f729ef127c26554f584fa24daa79cdd700ba454aa78c209057e092aa77c0e928ba11ec42a54ed83920bfaa75c0ff057150f6076943ca9d30844a3454e7952604a46af51538ce219cc8a954e5934608b44f554e39506049c51654e18d260d62a6fd2a70a294eb630293aca9bb1894a6dc5a50c3553661158964a9af24aca188d88a6ef1a049bb50bfa17e4f7aa19c3bb1d723e0471283930db650caa6ac5a529a718d430d4fcf87463f841ef826f1f9d3ff63398ffca9a3520c2fb48b787be18a445b54cf8cda17dc82d94cea30300748c054cf85be0d0c12b54cd8066095aa65c22b273942f612190bca99318d46c450438c4e17226f4cde92085531e25d864ca98b0bac25d890ea85750ac01a5431896250c29bdd37b0b6d530e346857d0da153061d6867b1ece1bd482654bf896212a48f8540183b65002a5ec68b0c6a17caa23c4db08453d9e12294469e071b3c3148f029eb73d9c7ad8e209ecf3d9c13282631e953d9e7a082671ecd52ee1788aa4a97309847154fa7891a12447d351f9841e47e2a4ad49504ce0bcaa5bc6730d6952d62ab92f8a553103423692a9086952ce1d6830f06e5426e84d838ea963189413e838d071219a408d832f0c3d52be04e82dd215d0936165824c9c1f126c70754ad87fe4492a55c0e500fd52a67aa8f9704c23dd2a53c6db07821b42a52cb33158e08b45574c1b844e08a460d4b59a94a2ed41138b58a94b08ac1148b36a92b00f4a4a54a3a3fa04e2a50c25d04b20d0482d549f8072))))) (q (q (q (ReplayFast.packedGroup 6 0x140c73c85d106974b0c057432d822a054e73481c708a103f6acd80fd1d060cb4014802300ee054c07085ef1cda03040718e4924ae55ac7078de481fb11bc0a986431b1e01dc08a8117023203f473a834b1cf611bc2e791d50cae39e21a5c6110c2a0d2c3364657865a00a4011807702a6038407180fd1cea17bc73681151cd20304082849308a2019404981c7210e44bc192907d07b60dbc731446f8052008c03b815301c2038c07e8e750bde39b403281151cd2024c08c81170182363c35b86c70d9619b473f81c70c2239ec24a852f225e1e3c2af432d82a6046408b80311b1e3a04196901f1cf10cb6014802302a603f473a85ef1cda0cb474195631caa39c219ec6b70c650cb60a98e8101fa39d408c81171b1e175c1968e6f0c86045c08c930a865b045408b811902a600a4011807701c2363c2f78e6d1d02175c19680e301fa39d40328e6901260304137834b0cda0cf43658e7f038e1c6c3d486570c2239ea19ec0770fa60cf4739434b8d8e0d2c3e9415382a603f473a807724ca39f42378de501d639c41f9903688df499491d8e7c881b472c739415381fa39d40a98e73067a4e5a0a9c489019a03f473a85ef1cda019408a8e690126030400d8719212e1c6c83287990f52054c741840d094e127c73c8e7d0ba211bc00980af2ac639c4aba830088df03343ec808d811a3792206c1151cd2024c06084890bde39b4032871b0f52054c206445189fe39fa206ce7b1d06122404980c100ca1c6c3d490970f322684206852f1cfe12b42518e791cfa17442078451097611b2206c4890062006c237840d088639da0a9c489095e12c42558e791cfe195c73d40fd8bde39b403281151cd2024c06081c502a60c9c07e8489095e12c4255871b1cf239fc73d87a90caf14bc3fd40fd82a6046408b8d8f01fa175c74045138e86104e84c827481fb054c07e8327022a39a42f78e6d022e046419680651b1e14443368613082503f60a98327022a39a404980c1038a17bc7368065022e0464196871b0f5203f483e81051b1e39fc32b8e7b0a5e398c1b88e6f0c2619b4237840f0a2639e232bce6900ca1854209c7551cdd0cb66c7832d1cfe126424a8e791cf61046308898a865b363c2878e790826124c73d40fd82a60c9c08a8e69038a17bc73680650126046408b80c1006244bc2088e7f01fa12342878e7881fb00c408b811902a6045473481c5012603042f78e6d00ca0c9c8978029004601dc24480e1082239fc3a38d8f1cfa44ac07e8e711bca09941968e79092639ec20985cf1bee5622209c6430c221b14336432d9b1e0cb2208cd8f093239e4196d1d5254d0c9e011802900ee038c93280e1094a39f20a9c1151cd217bc7368023005201dc741815301c649940708e7d0942128c24f8e791cfe39ec29792812b421fe20a9ce83022a39a40e285ef1cda019404980c1292240bc38c909720ca1e640a985031cf217442ee8e5f08ae39dc009841308220904127832d064e4aac73986571bca1fb403c86991d021a944f654918d22046408b8d8f2a3540be08b8115093a126c73f902f1cf117beab494908bd317a42f7866ca7b3363c348866d0a1b176c74040c18182553428683151b1e0b3c1638e831cde184c9ec554d81820aeca48c02f04ad41b67318e7a818339b41658e75057e39c401480c100463952060ce6d057e39c41658e750576524483682cd1d0612ac73d84af1cf2103c2588e7f058a39bc1658e75018204141b783851cd214bc731873d0f5211baa48c2cd0c763a0a985c6c72615514e0e69397067a39d2921c491059e425a713ce75039a39fc07f8e750392399c0e28e69022a01dc9cb816b07fe389c19c8203036a0e242b081a6a13b0994a29503782da4272721c2c904e51c462e787111cda0b4c4ac830105fa0e64aa686270bfa0d7473947118ba23a0c7218e728b07160c2274219a0ca214a03bd03700ee524473e92431cf203742338e771d0240042ef821880ef524473e8077091e39fc92182ad89f639e203bd4911cfa499415680771cda070472481cf03a637947348e7501260b2c38882651ce656647388e431d0549960769036855b40dc2e792431cf2524473e80771cda01940e080dd2afa117c2248409082a39ec73b809724ca00fc84b8791086a39cc74085af055955f603b8e6d0596074c73a5567812a025c8cc8e6ea95b00fc73b5243a486559aa43c4612335490ea488e7d091a01dc7368e49039e074c6f28e691cea03b43f9523ba90e39ca8ccc6151cf5455e07590379c923792286d5651ce9086e10d85e504b101de03b8219ab323a0a03bd585041e085c737821900ee03240e781d31cd20e4473a8e7306e252b40a7ce6f1cd639c41578287153901de06480db029e399c286807722ae095c00e903720ed455e0a7957c8a1b053c73380c901b605742868de520ee0074ab482568a1b053c73380db2b323a0c7399199067e37620a7c0db029e0c947248de500ee566403c8e832332073c0ea820f250a490c73f91570b9e39e4a2b84992b45053e06480db04ae0074107814f02ba41dc6f2959923323a0a0a7c0db04ae0074064900b00ef070406d8de500ee4a1412c928f04ba39ac8cc8e6f064a099c91d8e83012a0b247388e67029e470c73e850d01da073c921908480ef01dcab3c1d11ccd01de74085e11d06179473c849b1bca) (ReplayFast.packedGroup 6 0x39e40608265011a17447418e812ace019473380c1039639cc082906b0dd60574192832b1cea0fbc845408da40251fc22b407380e6053c7418023005201dc16b832702d6053c74180651cce070c049823b1cf2018c06084890956129438d8e7b1cfa1e7c207956b089d01ce738915700ca399c0e180c10126018c19e871b0f7a1c4c84c808d1cda063c739832b1cea0c94039814f1d06061c8d180310036008c01480771b1e0d2c73f83d91cde0a9c0468e6d041a0194733814f1d06070c06080771b1e1adc360855f0a5e39ec304827506de0f441f386b487b301947338d8f00ee061c8d1814f1d0639c4039818f064a0234736832b1cea0d2c73f9157038603040498063067a1c6c3de87130e6a04141ec86b70abe14bc8cc43d980ee0f6c30a836f20d90d2e01480230062006c01786cb2a823bb41ed433d80ca399c0468e6d031e0cac73a83251ce201cc0a78e83030e08ec73c80310036008c01480770932124c73f8e7b0d961854153c3db262e1f4a0c7ce7100e608ec73c8023005201dc0c78e7122ae10420c7c489091a495c0704073a2ae053c741808d1cda019473381c3047639e4060810500ee0b8c16e8e751cde0cac1b880730822063c24c848d0a5639fc73e863d0b0a42b20a7c08d1cda019473381c3012608ec73c80c10ba2126c0a7833d1ce2455c25a82a71bca0cac2f58e74867b053c11d8e79011a39b42e880651cce0b447928e6e829f08ec73c808d1cda17440328e67020a008c0148077029e0cf4071926522ae02bc0708e7d1ce20cac251849f1cea39cc73f8e7b07da45d43f5433d847639e424d808d1cda17440328e670386024c03180c10e321c6c832879f067a39c4ab1834a867b0194733808d1cda0a9c739832b1cea08ec73c849b0386030404980630e321eec0a785d100ee0fb419e83d8854f08ec2098e78829f08ec73c849b011a39b42e880651cce070c04980c1020a0c9437580af847639e40328e67020a008c014807701c649940708e7d0946127c73f8e651cf50236017814f011a455c1538e70811b061c0a7808d005e02bc208408d847639e4032802f09363a0c170808d04bd053e017814f05be559412b414f80ca061c8d1802f029e49948ab8e7d1ce2430416991c3062a0ffc1a9414f9cea3a042ed85e1029e08ec73c8e830827126c208c0651cce024c0e1810501821baa0a7c23b1cf23a0c24d80651cce070c049806301820414018802f064a053c738915704ae520c38980df1cde1cd41b8818f0a56497211dc0651cce08ec0328e670822179c7368e73065639d42898de50a22104c2e7832500c60304018801b004600a403b8d8f0bd6178c73887e307da39f41ec83d124ca1adc34593171d0217642ef866d1d06047473480932871178e06091570a22104c2e785131bca09947018e6f00ca399c208832b1cea17ac74084130bc6176420883250062006c0118029005e01dc6c784df1dda0f441ed8eff0e9117ae16a82db1ce239bc8ab82651c05179e20985e51d01144e00d95608a23104c208832500ca399c018801b004600a401780771b1e567c7398e831c5e17ac2f38e6d065639d417183ef1dda0f42287c0651cce008c01480770a1d104e018841308bd143e88381031cea443c1958e6c88df19148ca8e82889b0e14737441388220c940328e670182041401780df019a122425684a70942097c73f8e7b1cfa39b40e5809724ca0cac73a8e7320d6057444e441180ca399c06081050822122425684a7094239fc73d8e7d0396025c93286ea8823104473e925721f51046ace92650062117c2e784df00ca399c06081051b1e072c24786eb012643fc7348e6d023617a2138d4611d0101fe138807e865b099484e8271800a092211dc1cb2b3905be394885282d703fc070414f85a600bcac840fd8182041401786eb015f0c9412d408d862a3b8a039c73b0f021d6c39b8745041a0cac138824905d24542032c0c1020a363c08a8117023239a404980fd065a01cc74182d705c60b741708e711cea39bc736915706e201940468e790a1e39fc2088e7b1cc61254839408d81fa01cc74182e11cda0b74737820d0182006c06582d71ce202347408065022a39a41718e7506e2455c08b8391065a024c08c8105005e363c0a780af031e1cec83e875b225e09c424c82851cfe08ec2889192815f006c07e80cb00e63a0c1708e6d05ae39c404682dd1cde02bc739820d0182092c0b58de500ca455c19681151cd2024c295816f0df61c4c249848d089a39ec73e909d1ffe52b20b7c0fd00e63a0c171811505ba39a473a8e6f06e20b84209416b82de41da046c265011902be07e80731d060b8473681151cd20b8c73a82dd1cde0dc410680c10a2501ce19680fd022a39a40498119022e03046c7846f1ce20b4c2f780731ce63a04057901d1cf102be736806500ee126c38992651cfa0ffc81b40738bde1d0c07e846f1ce20b4c7368065022a39a416a8e7505a239bc1b8820d022e0e441968093018240bc38986571cf2174405795551ce63794039816b1371195e07e80df0062117a2f7c1151cd203f42378e7105aa39d41688e6f06e20b4c209ce6d041a0304209446f88de39b47398117023200bc19f93d904b511beab1915709fe39fc24e846e896b455c2e884b5229e39aa237c32d00ca045473480930182425c3cc871920ca)) (q (ReplayFast.packedGroup 6 0x9060b78e6d041a02542468e491bca11940b582bf04ca455c030917f091a39246f2846502d605bc73682bf04ca086c124874b20f21be484e8007239d086e0e4833c82df05ac0b782e11d0655cc0b780df099505be0b78219a39a39f20c7d2951ccd05be740816b02de05ce2f0955682df086c73c816b05ca01dcabc825902de256a0b5ce7105b205cc0b58e6c82e70c9c73e8e7105b201bc03b821902e612442458e831cf60b5c04f80e082e7090410c818f1cde0b1404a8e491bca39cc1938e7d24ca39c416c806f04be018403b90970e8a214c19281731d060b5c89280e110460fb4a8e41739ce2097c0c78e6f058a0c9c73e92651c9237940308241012a425c3a288530e321d6c38d8783041a05cc16a863304ea0eb473a4241831e39cc73891a11c4d08660c78e6f041a0b147248de51ce60c9c73e92651ce20b6403080df091212b42578e7f1d0605cca2981cb1ccd05ce04a87190eb605ca0c7ce491bca063c1318218831f0c9c73e92651ce20b64037825f00ee39cc1a59113031e122425684a7095e39ac73f8e7b1d06082404b92ad059a41941ed8240869739cc1938e7d24ca39c416c806f04be3a047248de500c201dc7378095058a37dc3a2906507b20d2c0708489095a1c6473f83dba8a63abc733434b813e0d2c43043d99cde02549328e491bca018416b82d51d0639d47139242869717642ef8620831f063c73843279ce2395c16cc2d909960c9a19ec3252aba399a193ce791cfa12347248de508ca499416c825f00c255c41938e6f060239cc16a8e751c4e556cabf432780ee4b3488942d981be4024739429988ca55b212fc2991cda097c8928e830ba239e416c8e571cf90b66740825f224a3a0c14c8e6d0ba239e42e784491cf639246f282d91cee400406f830085b312cc24b803f08ce11f495485af0bfd097e14c8e6d0b9e3a0412f91b105fa3a0c16885d11cf217fc224919684bf0bd4740825f1d02173c2ff807708920b6419384af1d050c9e31489a085b301bc070802d08bd0a66740816b04bf1c4473c416b85a605aa11dd05b04b108667388e6b031f0b4414c417385fa0a147214151891a11848b3407f9cf239b415f806724ca12243228e83095612c473d8e7f012e103cab59075004601dc0e58e671c923794a2e879d0f3e4194381808100fe05740a8416f85ca3a0c2558e7b096239fcab5840f012e019c9328489041e085c7358e6f057a41d489f81cb039a52520b5c21b1d010546192815a829f3a042ef8e82823b167c2e540fd812e39ea060c17302b613e428293d4815f040425290fa80e710543b340658c4a0ae2011cd8f047639e40398e6902360474011849b0932124c2468e831cfe39ec73e86110cda1b142c286c88047008c0148077015e39fc0a8816b1d0612c40709257047639e407e8e6d2ad600a4011816b1d0602bc73f94311ce205bc7248de51182173c0328e670182018c0a8814f2ace45fc0e491951ce905be0b58e8301fa39b40578e7f004600a472494311bca0994738416b82a202bc73f816b1ce2019473380fd1cda053c060823b1cf217440c7416b847639e407e8e6d015e39fc0a88023005239248948de52abe39f20a8c0fd1cda08ec73c80651cce03040b5815102de3a0c2e8957b1cea0b5416d8e711cde558c3228df71cfa1d2c3cf92810bba39ec7ff8e7682a3037c07e8e6d015e39fc11d8e7900ca399c08280b924ca455c73e8e710a1e0b5c16881511d0639bc39585d1043105be07e8e6d00ca399c060810505c60b7473a8e6f03920cac891416b81fa39b40578e7f00e639a40328e670182041429a8e7b012e05ac0b78e8305c639d40e4910482df01cc73480af1cfe14d473d852b01fa39b411d8e790ba24a0a0b5c0df015e39fc0328e67020a02e493291571cfa39c428781510e4a1e940b540fd81fa01cc734811d02364f620b5c0731cd208ec73c852b0a6a393473d40fd82d60b4c738915700ca399c16f8e7503920b64737809501f905ae0398e69023a00c400d8023005200bc6c7825704b2143461d414f804600a403b80e324ca03842518e7c815f00bc0a78e6d02d60b7cac8814f1cda05ac16f80651cce072c11d8e7900e639a408e811b018204140178d8f28ae1cb43cf80af0dd6025404b800d1cde39ec22b85cf04be185c1a4866c815f00bc057416b829e39b4017816b02de455c73882d3015f02bc153c5cf04b105be73a816f047639e408280651cce05aca2b872d0f3e1c9c0a78e6d039601cc734811b00c6030401786eb2afe0034737845705b2173c4a2825e82df08ec73c810500ca399c0b594570e5a1e7c393814f1cda072c03180c102de1bacabf959482df01cc734811d1b1e455c73882d32942173c057416b829e39b41928065047615540398e69023a00bc758825a829f053c738823b1cf205ac74185d1054e0194733810505a20b547378e75065605bca2b42a780ca399c1539265015e39f4195840d1ce90a9e11d8e7902d63a0c2e8814f1ce2019473380c1031f55ec73a8e7307da431a0b5c14f1ce2019473381cb00e639a4060810500ee0b5c193956720d61bac0ae8325065639d41f980ff07a206540fd414f80ca399c0e580c1020a006c8ab814f1bca05ac741956720d60574044416ba2ae019473381cb047639e4060808d8ba2558c046414fa2ae019473381cb0476) (q (ReplayFast.packedGroup 6 0x495c247959c800701fc24692568003003c0028e6d0002559403f8e491bca417473582672b1900060028e6d001e00040ae8e7306764592000c00101021be43ca8753011a399c0e18e69001e0014736816b1ce2008c00183430692086c73c80091cd648cc737821724f648541be8064801301fc92b80cb018e03140118d8f041e05bc73b82a702a1000e03f800101021be43a9808d1cce070c734800f000a39b40b58e7101c6032c7248de5004601dc0048e6f000641fa004d27b03de48c2001c20b21b5000600780051cda00040468e6700fe038c7248de500c24184001803d210a39ac192821880030234733807f01c6032c7248de500ee363c04a8093017600040048e6f1cd201ec10b83850df248543918625029251648c64005801e39cc1f78e491bca01dc0028e6b041201fc07180cb001e03f40a786f920f20924192800b0ea605ac73890db1cde092c0468e6702e648c412381c31cd1002e0028e6b041203f40a786f920f20924739800f00fe038c7248de500c2051c3d183ef0015053e0028e6b041239246f2803d01fa003c0468e6700fe038c0668e7324ae03fc13a82991ce239dc73c821b2002173c957925521fd001607e807f018e39246f2802324ae063c37c82751cee00143a590650f3e053c04a80971cde53a473d414f9c92379403f808d1cce495c0718eaf1cfe13ec73c846522fa0a62002c0fd00fe39246f2814f24ae063c37c82751cee0174002800f1ce60fbc0ae8249064a422c74040059c92379413a8e7700fe031c0628023040e001401a8299082a39e20c7c00f1c9237940468e67029e39cc1f780fd00fe038c0308d8f20f2002c3d181470386072c12490631cd239fc1038e6f242a0a7c1c282a30d864f6a005c0950126002c7378e69045e09220a7c00f029e0fbc739414f82d639c407e800f011a399c03f80cb1c92379403b8173031e070c0e58e691cfe495c04086f920f2053c73c955f1d0638a4365832507ae418c226414f80fe02347339257039639fc0078645029e11ba040c07f011a399c92b81cb1cfe038c7248de5010255ac156418f82d639c40468e671c9238646f24173811a399c03f80e31c92379404a8093017639bc734822f0e0103f603f8e491bca0994ac6400f80fe563407e8e491bca003c1338265048239ac1078e6c801f01fc0718e491bca01840468e671cea07240b990970e8a1c9c0c78e6d0656093400789de8433083c03f80cb04ad063e07e808d1cce39d40e48e491bca018403f80e302e61e8c37c82191cee032c6ec818f1cd505ce07e8e75011a399c03f80cb018e008c04a8097001639bc73d81731cd60844a348e770482086437c9079049a3764736424d86560922120c07f019639246f2826504ae39b210cc07f1c92379413a925682e703f40468e671cea39246f2826702e639b4195884682e7564c07ece7501fa05cc736418f80fe03340c7417380fe563410c80951cde01fc92b8e8102e64a3a10cc08d1cce072403f80e3019639246f280610f46425c37c8799043205ac1208e711cee09d41338e811cd64a5c9428e790b9e0542120c08d1cce07247248de500c201fc07187a30df2033406380c50046363c0b58e711ce60cdc1a0816f1cd6063eabb82711cf105be107913a82d703fc03f40fd80fe023473382431cea0724071802300ee1a543f9957b06b239a42e7866b0622069c07e84fb123103f67248de500fe03fc738826524ae02340718e79240a119412f853501f9023603f80ff2b3639c40b58e6d057e39246f2826502de1be43ca9079011a063c120824b0026114a0c7c16f0df21e540468e7102d639b415f8e491bca099483c80231cfa1234227801304920c948a48e72811b05bc37c816b1cda39246f284651cfa090427f808d1cfd05be011807702de55640ad416f9ce205ac736832508a20afc7248de504ca01fc24c92572ad60a641968007239e1d2a0b5c02300ee5564ab4815a811b12643ca807f1c92379422a846524ad01fe03f8e790a0601fc73c818f011a39bc04e824d1cfa01fc73c806f02d601dc0b780e105ba555a0b7c16b00fe39e41268e7d095e555a046c24d1cfa023403f8e7902d605bc73682bf1c923794132915700c2025470190970b9e1bf413a8e77082a4a9caab4275807e119cab6424d80fe49bc73c421b8a06063e27d8e67039639fa046c489011a39fc2479596811b0ab403fc24d004601dc13a8325031e023413a821b1cea39246f2816b02de39b413282bf00fe39f412091570dca01dc0e58e7f1ce656040c192f6828f0c94011807702ba051c8aa427580fe39f47248de502d605bc73682bf04ca02bc741909329ee39ea120c5d10481093624c8e7f00fe39f42518e491bca0934ac084c8849b01fc73e816b02de39b415f8e491bca09948ab8e0f048302bc741415384ca0cac126874720f2408437c89df00064272046c16b02de39b415f915702a63a0c24d808c82a701fc0578e7c80ff112c0b5816f1cda0afc7248de504ca455c03b955f00fe11942468e830dca173c0a98e6f013a0b74070806b1cce0904406825e8483072416c8e7482a705bc7368e491bca05ac13282bf091a455c23286e50b9e557c741844b00fe090473a82e304ea0b6473391bf0136054a16cc1cb232a39fa13ac16f1cda02542468e491bca11940b582bf04ca455c12fc06122fd) (ReplayFast.packedGroup 6 0x38e40588a1a8abf29442af8a4094370e746b091f49387153452140b1938602c41cc839d23d5270e058867707320e541ce8a5b18fa2f5418494351386146c70740b189b602c429d855507320e541ce8df71afa37646be8395073a144c2a68a1a9afb0e541ce8d7d0a9a398a6bec4db016214ec2aa8deb072a0e74a888c948163061c05885551afa38e433b8399072a0e74733854d0aa2154c7358e6918fa336c184851b286a270a735c399072a0e746fb8dd99e2e3762734ce691929399e7338a27149a296c734d2f121964ffa733c54b14aa398c732c5131435398e2a58567148d38e61ca839d1bee474a6bec39d072a35846fb8e39152f2a5c2a68d7c9c730e541ce81871ac20e6471c92612896492272fca970aa235a2726c26f0c3538e665a854d14a102c60588395073a1ac426d91e70a2a24642d287391dd138be2a589e896632c64165c54b1661066e5168e39145d036e35882ca8163136c1ce839523ce14541cc86b11c5e036c064819b12321694774831b003a087c80c80b12545392e28d89e89c870e8c1ba4e398a9a286c2898a1c9c5f136c29c839d072a479c28a86b12a7a19b42d284489ac314741ce8d609c4f18ac9944d618a32405a54aca95150a15346b04a958aa2152454a4e198aa22f02707d5150aa2152452d4dfd874a4b5a353c5ff0d4d365e6cb93fe8bd31ac42f483589bef136c35886ad0ae6458c6fe8df69c0719fc1d687790d3a15543f792170ef651126ffcdff1492049c4b74dff8252048c4da455f8abe38b2165c5e906a90b1e16582c71ec137f630885389bef136c2b988450d1a1b447cd81d92a7937966b889189bb32f145ea92f1182d363ea3194109ae313fc8f39216987330e477b4d6d8ae6458c422868d23ce18d448c4d558af6496269cc6651e6e1b5406e80df01a64c5c9e883d0826b04bc09a80348dd7169437544a582021292195c315065533963398fb4960f0e54a5849ed84ce52e24efc39b1db526e624992ee931711e4ac54945891a521a16cc58105b10ab634882ac918f0a84824417b82f6440a44ec1d1206d21de2d294bc90c30854a46485581ca524a016c03929550086016802088df1b64237434b83620d2a423c62323650816230820490670e5ca0b481389b6508a166c2cd2125008600c80208ad71a542b5441f882a107c27944ef89de0bfa407c6190c3e12bc6fe480d87264c823fdc0f323f51fe60798ec68fe7016482547eb8512527a3f4c397073a4fca1fac057082e110a1f4c3e907e91f8e8fb8fba8fb30b7c12e47d3a18641323dec5af0bf9112e36d844a8d0b1a1477e92bb1efa0b846ec47bb8ec20a5a3d4c2cd049d1e7631587d11e011e3e931869a8f0719dc34d87f70eab1e2c9cc47538b2e4dda252c4a500151d2e8de800b22311d1e25591188e7b46ac8b8473b845a4b8239cc3110236518a396c35702b51cae39480e10af2529a394c5770c763cda388d42308e60384380c57527c90d0617583408dd718d48f886210c4a385a372c3970332437a365c11706351b2630f86190d8f0b74321444589e21112362c0ff04051b0ea8c91d084430a04110465789e204fa319d0cd124917c61a9835505be08ea2f7c5551015112e22586d08bd70ed418892288bcf0eec22593088bc7152c5c2411d8c460472193c94d0c360e8419345dd861e1fa22edc793014d176611687c520a653f42d945858b2a193c43b861a8a27413428987f68acf0e9428887788abf2024289c78b27cd14462aa9217030e512a287d4cb15bd14361ad9056896b01d47bd83d5122912b6091812714ad128e1848dfe891303fca32447d8bc251e2237c68b0ada11ae31f86cc88971b6c20394310d9d10ae225842b1625111602d8f570889115e074803910aa43f2229c0a105122262228c2df234d11362188be088574a24225842b160d112e4099288816b03cc05a44138dc2251a208d1690da110361d183ad19910fb614c848d1c710f6e02c8055037d0f661ca827d2a1e009c7e343d78c4a3e521bec10f03450d2e08781cf03450d264a8861e8687159c9f243418c56203c6c0433d8c4a09f41ca82b686431f1482983210b650cb61dd8eb88657408c49b83b5022a4a3c1ac42a78d360bc486b424d85b20a9c126867b18ce36246728b2506530bc4867432784de0dca16cc2a7049a4462153c677054d0ab62d3845b0be1093633b824d054f35c433b851723490a8e03c8e4484e34db4324425f9c960e22126c6790c6a35b428b8d550cf2153c69c424b8062007c09c4249848e29f40918bfc848f04940938a2484832e7425e8b8c845f027c2549270801300247518e97050e3a7210dc6ab0d66101a10ccf0d1da6057c720421783b6069a104c3112835063e9e5861a82e716942cf85fa82df19bc34486df106643e41a9840706524f1a0b5c59728e1053e036816e8293450c18e41478c4e172a07ec62928a902eea59905f04e61ce40c6408da0be0eb40c392250ef1020631294dd056218a4463407f84ce11a203dc62504fa187a03bd5130aa215346af4023872e52da007c48f039a1e8a005c2e324e9001e24780e908f614bc0c6873d20fa1ea4385846b000e029a004c0091f120a2c7a54009851a0a247a2400580ae4faa001c6430956187a000c00100fe03fc73882c11cea0af473782c31d060afcac38e6c800301fc00080031cf2)))) (q (q (ReplayFast.packedGroup 6 0x381636c93688abf157c2904e038ba2192a290c5211ef63de403a8e051c0622ca702c06d00d613ac1a74e03911e3fa43fb878b1f860f9411182e500da01a49f14521818e0354290925a9bff165c9a14df780de01b46f5c5a51bd318d478d4dd98cd6138c6cbc281071d35f602d935483bf189413e9227071a197c334831103be1ad4893920c903719b41c394988bcf0e4c1dd931f0bcd1aee40d8e611fa23f4a2fac6690cca19ac2fa93710d75358630c861f05ba526240dc81b1ca639626afc30f06122eca6acc6a51e8d355e31a8de89aab19c49808eec99db16847f7843b0b9532ae2d1820f0b911bd61d18f670dea24fa616c47b0fad303692592b89787026c76a4bb9894e511a54bc2871d29160e2a78cfe82e305c4853400daa8e00342c142098a6a0822298c0932119097e29884a908450826104825f034d02a6245847b098a43140544a959fce13ca547c40b151d2a469ae942a951f019c24d9094951b00c41974a8b8cda138e27184e100692a1655782ed15f5207e027823c8acf167c2b386c88283207c0a085ca950701ec255920c94ff015411e4a798a9647821c8c39504fa450212fc25f072129c604e8e0494c3024c83d4a5f83b20e0ca9e48c188ca23022dac597045616d252dd1091592295e114822b169529462a9854f14c9293e7fc85510a9e29e2526caa90a962a8a519c473146529261e993171075290e06984730a7a14fc80a86670c4128ce2b1853c94631b3ca1886d0943b16947744a1b83a2056a266c095057a425a081c103099926e64dc911528b9279613e94548fa708ac96392e881630f34a1b4077873a01dc05887d31ac24ac24bad3f5238525be34684151aaa117a3e9c9750fa6212c4b749dd897a19324e1ca8f0a8e35aa4d1c65125a126469f08c8e92ff18d48f8497983a6530a4bbc0f9211125d61ce807701624a6a3e9c0b100ee0e7494d80b100ee0e641ce87d324fd25ae301891e8fa702c43e9851b00ee0e7453f40db81d2036a3e9c96f12d601dc1ce86ad12ea25dc28985411476299c546869f0d2a1fd44b386f30fa525de2a68975816201dc1ce897513ca151c4bc497581620e7403b8123150e151453a4971948a048c4d8496f80ee0e541ce896e92d70e541ce896b00ee25be0588caa92d702c403b839d07323e0c93f47d387423c0a3dacc5f0edb154451f473985e243422f4c7d307c115a62fe8f5a8acf18e48f8455f8d2e0d92058c51f0161092691b916a81b711ec245908e816301dc1ce83950a3a145c05880db0abe091c2b3824912ee150c4ba45679516150c5414249993e19dc34e87ef20a642dc6cb8deb0a5a09222afc0db0162147428b8077073a0e542af85670ad2150c5e145698a8e144c6064567980a144c5e0455f8abe048c9bc8c9e8abf157c0cd81291bfe365c0c489dc8abf15444f08f1d1369036e05885170a3a01dc1ca86ad01b6157c2a88567074246f42a38d588acf159c4ee89e1136a062485a8f050ef9159e09185670a8e355a2b3c3e10f0a1e1c82987f12445157e2a88c07180a1a342b486d109d70e844b340db8a2e01dc1ce80db048f28942a18a2281b714741ce851700ee0e5406d8a7d0a8a29c206dc5810a862a2c4bb8a4b049a091c45f40b18a2e147403b839d072a0e6406d80b10a2e1ab4275855119b227046718c7902461a342b486d10612062485b83a1214113ae28b84ea81b70e641ce839501b513ae5e9854317a1036e2af80b194b2150c52b4077873a0e541cc8d611bee01dc28b80b101b613ac5308a5f148628744b88309095a4c12275c5171bee13ac2afc55113822f4463c8ce102463c72275c55119c5036e28f8076816301dc28f83950a2e50440c3839d1bee02c406d84eb0abe159c4c88d971bfd157e09281230abe301a275c5e90e7237fc0938d971509036e0588077072a0e74a0891e71bee036c27587399cca28ba275c395073a37dc03b9411030e02c48f3851701b6158435884eb0cab2a142a78a7a89d741349828d970fde19541828307149229143da84eb146210bc34a89331d6e293a2f4c97f12d6365c4b745678aa2267206dc51701b6157c2a88c068abf144c70c40db8a2e158426d85510aa634cc82685130eda4c143fb8c25060a1e2c34a920507c224641d085e881630e746b0839500ee145c28f941123ce15841cc8df709b6397c0588695240a24641b680da8337066ca7181250246301206dd1e70e72036a058c13d07a60d9c6168ecd0162066e4f0897d0252268a058cecd23ce3c1c0af94632ade38ea03bc399072a0e746b080b10d2a01dc0cd8e390abe159c2a685131eca28c22b3c55f1c720e641ca839d1ac202c434a80770336270c701854d1465157e71c8399072a0e746b080b10d2a01dc0cd86910ace157c6768c7d1d6630da2b3ce3907320e541ce8d6101621a5403b819b0d222a422afc55f14b629322afc55f18524adc28d89b68abf4de40d6944a8a232ee45e5419b9bee2a5c0cd8c15152633bc63792b71c95066e91e925f0a9a157c2888a5080ef35841cc8395073a286c6fb8a950336153403b85491492159c52b419b8a9a066a548cc13178a3acc5d94a1b872a0e7450d95171499286e0588695072a35841ce8df70d222a5450d85511526296e5488a3d298227f250dc0b10d2a35841ca839d1bee1a4454a8d5f1aba3174a608b1c8163) (ReplayFast.packedGroup 6 0x88c1a6896702ce030430886d49cd70e7427991811cb20fd410180ff00c90b7e269868f0ce61f2c6b7884b024213cc2148d110c6a16949e082de9097212ca024d1181b234642a08d1099f7345c2a58cfa9cd339ac9ce8c8d1a4a0c24970415382a625e628d80d4884332345f584a31cd22faa1b3cc8b1a42330c7c18c4682a7035434684d302a50b7e36a86cd27da1ab40e9931482a703543398153026204dc16f803520b61fcc1b381210c0a10824b3c1210bf61086026954515be2ae44258b0885bf19cc0eed5191285054e1b380d50ce613cc34693b71cea077433481530d5a25e420841539cda035434684f31ce239cc73b85cf08420b7c36a80730bda4aac17d8f0f1eea3ebc7cb81531c890b7e0e983d105c60b7c9d644218d1a10842d8c6350da910860e983d11cf245aa0eec0d50d1a19cc33685b10d5a104436880dd03ba10822d8c0d51cda19cc279868d276e39ec7388e731cee475490183a10b62259a73dc68d0ce60e747388e731cee475490186cd03a60f4473cc6ab21a939de34694df08be480c06f80dd07a139d680c8ee09ce71454738d3ef290139be68985411a35259e6908967198539b628b80d49cd72fac8708be88f972f7c2a28be28b6319cc279866d085216542d887cb0f921dc43fa869f191a2fac8598e69845a2e02733c28d154139964cc90708ba715942e94dd98446249200bc0171bb12a5600b8a9494e3005c5384bc3802e2f0a545c0171515138e00b84e28bcf005c2f34a91802e2a426aac0171aa91fce00b87f29463005c5184135802e04d2406c0171019290e00b8a429493005c5244d39802e34e2407c017101d398e00b94328e97005c3a54711802e1c42252c01709491cae00b872a8897005c225422f802e08ba2d4c0170b51397e00b938c800b005c0024e59802e51a2005c017001530ee00b8c3a9cab005c90f4e53802e54fa725c01729ad38ee00b94a69c73005ca574e29802e4cba710c01728750f0600b83c09c33005c8574e03802e50c2419c0171065204e00b88129bef005c9924def802e4faa6f2c01727ed0ee600b83b89b9f005c9e84d8b802e4c5a6c2c0172641237e00b88de9a13005c8894d03802e49ca67bc0171ca92c0600b91fe8eff005c3bf49ed802e4052070c01701c100d600b80349207005c7f340d59a0a147406a8902933304a40928998928716ac9b140d581aa241248ac7652419035606a933d12291b06360920c922b150c2a78cf692131a346f249058aa2153c53148ffa3b614f206ac0d50a3a3412275cbe529962c1206acd0501aa33d427581f314a1035668288cf09d615944958e93122224242c185510a9e30fc06a8a6289d7244446784eb1a0a33d46858a510aca24145f0939f0d3e2de43f787f5073a1f1437988ff1a124c6423f86250c8e452c31486590d4113ae68288cf1d26159448889090b0615442a78a631976035461f868f09d6208206ac67b11fe035467e49119a0e24362a78cfa92132424642851d0a923222484cc8b191a143e2878bbc8a0f141ca4c49078b4a50ba193c635064d240e6838d0b17c2532c58048ff802e1a2c79e846f10420b8c3bf44238cc6108c12f91b491a7169431a8620919f233c67b854319e9233e2a2854f1a0522fe2a9854719ed077e1ca81de916719a41888e290c35223e13e927d00f521be21e897b09e502de05b88cf00aa0472427c01709c651b401a46618aca199c33085390c221a8232ece0d0cba183c705482f872e4842408c66d0ecb005c8a346e78c6a513a350c56524710f261e4863d0d9d03f613780fc8ba74c243318ebd0a7116d631a89428abf189435a4279802e382c4b1827909c514862d286350c361aac4a144e7839e06c40fd44b58676520a1afc0ff1d89035e94f8698802f005c48340d58b2e24fc3f787c50bba139c98c4075881610ca00bc0751206005c2a881f3105d01d603a851711fd031e09388be80db09846c240698c4a186a02fc6db0d69009631186b4802f148402f90c9004a005c06a93cd00da01a406380d705f208dc7ad40d580be14841af836d00be035406382031c3207ea1afd3cd00da01a406b80c706024ad47ad430d872e37ba185c52b08ed05563138ffc80df0e8ca048fe080d71f1482994fd1b9d017e2af80751ef201bc036806b109e223c02f822b12120554349859d0bee0bc4314830b0742538418888d3074a37dc48a430b84e23de20aac5210abe0d7c7bd8075109e223c02f860300ea08ac484822710de189c1118f7900da01ac03489ed20863df43348661121a0d6433c92c880bf14842af888f06be3dec03a884f064a005c01286a10eca243449f86790fde1fd43e290530f9a0c748598653060a0c2c18688d31b16245402f891f046e12d42e981550ba912d631489e482ab01d46c5890d00da174425a83a102a9017e03a884f111e2044037806d00d601a402f8017004a242411e85b51eba38847a08ef9007e102c70186e70e4a515a3b2c0750d264af4a6589088d433de4290855f111e0d7c7bd8075109e180c17886931e1601b403583050ca24b7a2afc0750abe244471c80d7018e01b4034884f0d420c047ad46a180ea22cc71c888f060e213c7bc8017004a088c11e90251efe1da448687730d0209143b28331122a0e8434186d71f024e443504e398d4a148270cc39d0c4e1b72707c0b900f9)) (q (ReplayFast.packedGroup 6 0xdce1ca943e82cf137472f4049881a012429680bb06e6059c3b587ca82cf145c0b3854b16ed0dce1b985830aa254dc3b58be08b07287c3b58a0a86e70dcc682455797c2150c5f143759416154c5bb4153917e054c5334373a432233a024c04901aa103467c80bb06ea1fd43798625122624bc1b9827d0726513c04086290c920f5417283a10722447402a87f886e709f41c9865f0cb60e24541920d076e190a024c0bb06ea103429680d519f20f743fa86f306e607cc2ab85fb098e012468243b1815a110a1d7c51b06d1012667c862504fa4ec428d808b06d239147c58fc5012a012468c84bd19f9012607687ed1fda1fd43e687ef0f8a3c043158597124a4c6476b848f26ee01241d883af0e29155ea95855686e70dbc45888b506e619241ea864b0c8e0b0407791ee8aaf189413e944f2762155a296cc47081a02ec1ba80d519f21fbc8298be70a5a4dd45bf452d97ce035467c8c47060e19dc85c852d14d6205428b89788a5b242c312827d276214b468f944f0aaf18dc31c83b901c2064488e452d8fda3fb478085551c1607cc2ab8d0e881b03542c18d2286eb0dd4206852d209a1fbc8298f6514a62f34a2488a7197a26f42a68525198114b606a8a6f17da0c1c2a8852d1a1910362ee840d06ea035405d85ef1eca32fc2a28cba8bdf06641cb904d0bde2f343b58b670dee0e8413e838c8def41343f68fed07aa3b5c314944f198917be3f68fed03320e5c716855512c619ac9c581d31075177620683750176330c1d585dd1a0e17bc6878ded0aaa1de22f7c0bb0bba341c2a085171a2d17762a485431a2e4864687440d81aa02ec2068d010a96151468e8d1509d716246f6440d990634321bac375146a154c61f4375988e035462680bb06ea10346f685551756192c3b58373169d10366218545187d0dd6620854f187d0dce314862b289e31221b3c4750c310cce53682258a9a0cca05dc2250176348462580d51a4e2fac64683671a2606b43b484ea835b0eb47f6909f208e15540d6837486cf1504199c5171a3506b60c3880a81770ccc11280d506ce0dcc206830f0a5a0eb43bc855519f21fbc3bd8375030e202c829830f0176151c0d6831f17c514b633d8a6f17da42e42a681231a3a14944ea440d86ce03546268bab146a3c744b381230a4a26a21b9c0d51a46311c5f383ad0dee1de40c385ef1a210d9e6108bbd0cf60c1c85c89210a4a25c2199c225035203541b38373081a14b42c180bb875a0c3c33d8cf9123a1de43f787ed0c6215543bd87732966417c1998331030e071c085820d0175160e5f694cb161514b65678c4c8a1f152c622440d81aa348c6238be7075a1bdc3bc81870aaa202c0f98d0f0a82345a1b9c50f19150d9e11281a901aa10341b38cf90fde1fb43bd87730b06298c33d830f06ea0dcc1998331030e0b140e1810b041a17743bc85550177202c3bc83750a5a2f8c3b580ba8bbb36746644583881a30846ce8c748aaf155c68b4225844a13462c18d0a825304a485c4225920a294406a81a909a234346838c4117c20eb482686f7273a1dac78e891d0ef21fbc0e3852d044a0424318877b01751346528890d19ea233c64283ad0cee41342a787790fde1fb42aa877b0ee6417ca5981870a7613442ee859717be536483387d5266533d64868a51190a2b3e5d594d9159d321606a8c838a9e3402528cc850a9e320a482c90514a233d2688cfab1a1d33e634d904d0cf63132534c2ed2731298e6268c4b0bd230ba4c8c6370c720382206c991185e26442068c74932326441d193e1189929168e8901e946319cc7fd44eba5d22c220a9c54514c5035606a851902a639b45188a4509d6153468d44eb8a9a13aa522ca6d143e532c4fa4a3194d625e62a68d1692cf28d42a68c44924329142a68c889227244c2a9854d19f1244e534854b14c524262b989088e5f1b4c0e9872e8b631a2c2d848919f7e3ab47e282051f6d120e0c88e2082a7054c24183bb2a3a1b6c0f781e10d1a4cfc1e488718af60382425c6db07e628c2414c3bd10520f02235c68d0af611aa304d41d037d120e0a9839b01aa19cc36d86b51cda212c2418131026e134c304868d0db624843b28f9b03de078443886d10d9e15ec31e80e090e30ef41e095190af618ec69c42df85be2ae2241c39b0db619cc35a84d309e6120c9ab88710c13519c304916290e34fb4a6181a69097054c1cd80d50ce61b6c2af415381aa14640a98e6d19f6259c734415381aa054c28b8cc10a9632ea0a9c153072e212c13e92d89097054c99e8e6d1096054c67d8d6f273a088c438867b0aba0b947a84871a6223112425c0d50f97145c1a64421a76e110a16fc22d1541054e0a9851901a9054e06a8e6d02a6244c485941f11220e749cf887082a7035428d80d509a6054a0b3cbe5273e2df20a9ce6d01aa054c3e58167024215cc16f41678ce613cc21485731cde15cc34681671a220e742d284210cd91f2e7368cfa884332040ed857324810b7e3e5884b1add059e34f87ef02ce17645be854116f5054e4bc815282cf4cac5f241539cda33ec06a84d302a60b7c9f291e9246a059c2798e6b085210844b3c34d273e2ddc2a58b7c82cf48d48f480d509a64f943398121026e059c72f830512ce39a667f854b1a35259e34f87ef20a60c7c1a6cbe50a962f7a0b3c0d509a61a3c3398e691232) (q (ReplayFast.packedGroup 6 0x15be2b783d08da3186c30e85ab08ed137e26f850921521b422bcc57927c93b6e6ce80530679275e4eb8eda853300f414c4f7b94963f8452a43679d8a02743b2836700693d467918f509ef31a542b0941123ce246270bc5970ba92e46315934e942328442a88547172111462d286350d16385c290861b08a24c327b3c8450ae6297c2d84f5d98be153c62a4a11941e150c5084f5798fa152463c4ca18a9e32827a8c765119d3c0e4be854d13d1195632a8f0314f13d16224916d0c313d0605686088c0f16b43034f3da7de13fc4054f259e4a0eb41d58c769e4b308c1d28c308c0f1d94303809d1d891b2622c86c89e1f3c3c3044f178ac2213a787c0b30192069a786c19909c211d429f4ef781be3e8a764c4dd1d91190e06580cd0c85181e3b286130c0e034477b4f0baa120ac2783d53b276a0e941d58c249dc33f6c7704f03875620ca69ac5470a9a34d277cc0311df13bf6346863b27053be623a948e90f721ec5484ef78b563b1480d86428ae311cc2b842cd9fb23e147eb82cd1fa53bd62fd8eb69dcf1a442d485f6827713c409d41679dce059c01a4eed88ce11947ce4ee58b4a3392771c4c109762c42770ccff097a346a4fac55313e93b6e4e484bd139d275e26084bb13ad11f6a41847d28a93b367668e229dab01742214ed39d6e02ea755d58f0e2a03947554ecd9eda11947b840038006186a16ec2dd05053b1e7629007000616ac80d4ec58c36187404f87649d833cec74c828b1ec138c67c98f9108c638c23f0c7e120ba101a75cd0f503f938d601d8039000138ce71984611c693ace7e28e4508ce3eda3f1c7e31d664c0c7204eb79c8a3f142328fbe9d673b042308e3c86ab4fa41aa4d419caa29aa666c43d026e48ba649d0e90d352a1e2a585450aa62a1a5feca0f0aa62e12510ca210aa6350252cca590aa6527252cca0d0a8e2e1a525ca590aa615145254a599926151c5234a5594b233342a38a5496c32d8c2a18b60848f091c2a8854717f927ee4fd854313f1336e34786a0999f333c2188cda88234cf42084c5ba74e316a68acd151de13ac698892e49d47027404c929c9d3b027404c82b688231a342084129860e04a252cc5530a8a296274ace950a92153c6674e95a7f6336a1d1c3a321753a0e5cc92d316453a0645b8b3e9cff012c8f282b8944b152c6484a21944215145124e7d8d1633f43364e7ba5a62bd273cc26f296539de11590249ceb1a7c3fb8e738f16434a737c077252539b6260935a9cd716746724e6589760d324e0cc070a9e2fea256cee5095a270267cc66310412af6a058abc953f2a7ca9c8229167129d6a08852890e313045c4457d8afa21c251dc4631c8926664cc8e65143d28de67c8a370a8a28ea539ca7514e50d16332834490530eec4144279906e09e237ac6790de91e7633e879c8fd703943f54cfd8cca33f2447c395111d348e06a8d22879f1b641e743498692186a0b7c35d02dd38a6030923e8d0b17e4342471189b61c421f6c46507d9114e172845288af11ec22b4007838e001a6cec6252a15357631193d68d0f18943434d5ba63e38a26a9c4bb1fc535062a38bf09a733edc7df84611f8934b6960928699fb19ac67e947a81af18a406b4d2187563eba544c5410a9a2a2245bc7f70f161fd437982ed116e4d3a68fcc550a9631b23aac2ed0ea9347617690d08af725342bd83c09a332b4c2a78ad09a2f504c560490b92162c742a58b0c99eb2aec2a28abe9077066441d4cc599ea154c6624d15824248ba53ac54114e9328e6518a230a9e2882651c5510aa62fba540d0b3204a30aa2fac65f0be929de8b78d2d0a8a354a4b8cca30a9e325a208c7010ae610424a7ca7712e114b6296894f1a7d25c64b88a809a2328f47e191ba9a1f2e3c2a58b9e98bb4d249a34c539a1e314c2a78c5c9a1f152c2a48c4e9a0f1c0426d92351de928f651e854d0aa6314a32ac6550aa2154c6994a799faa15442a78a5493ef29e4588854d13ed29de2a8854f14ed28f651b854b147920ce4198c4f0aa628e2419c5510a9e28da08fc39d032a20cc0df9029023e02ac2c983f7248a237a567cacf0561012634b80489a032f7c2a98a1e99fb159452f882099f3154c2a38c508aeb134c29c853f119e15d4a9e4cf59512151453b4cc58a8e34da661ccb10a96325a660c6770d7932ee2a78bde98b7316c2a28c4e99172f542a58bce990b0e749494c83a8aa465c31d847684b34a3c12c411982320d4a63ac5731231311621d8c4498931b847fd4a5394a635042a78d5c87e30fc4586855313f10fc62a8854f13ed096612c82d305610f9e1f383f0988f10ec6728313188b167421e88b096ff19c42cf93c0831f4a3c0c74acfa01e0ad2537c43d14d7373c49d4a638cd2298a2e6d0a725561732531d36f0b910f3e34783cf0ade1b42529c5490a9634ba528d20f061925e610f82b092e3154c696496789a614524a7c54f1ab51c0626d87009243136c2ba9144921b150c2a78b0e921715242a78b10919f19cc26a866c917f2fec45ac54b182d22c6339890318750f361e680e0902b014c15c43c587860f1407043458cd60d1428a47cb80ee0ada3bcc2b114fe0ad239ec54f16311bde333850b2841160e26a85828c8324ac2588d888c7f42cc4a790d08bdf190431f80e08bbb04c401a45838ce61cf2296c54b0a9234b2206c2c1001d) (ReplayFast.packedGroup 6 0x51ea046c4d50cf61a643f7877b01ae2ad40468ac888d3188c03f86711892543408e81f701ae502c5e08f8317a107de624839703323c348a58d7d1b0a005c1a18a4881af27cc0fb867b00fe1a5c48f847d0c0627e434d87ef20a64b4c2349037170a167c06b854b0bef15045c340d78d222df45c480d70bed11a634b807f13e627e448f86032a1a188c234802702aa1c0422886e288d307dc33d869b0fde414c96987f50f421fb44f9811d0d2e01fc4fc84c7123e180c214847d0caa152c2348b768cab247c23e85d7023a10f421d8691173e19540d68b64970b247c34b811d0c06167c81b8de90c460e740aa8e7f170a1b8a4fcc6230ce231245ff49f39a8a1a5c03f89f31a56189c33889f897270e74949952f0c4e1c063808b929a8b047403f89f3004e247c23e839d252628f431386971a8a277c8f18b849727277c1ce8b929a8b167c08e86711f6a1b8a5c9c5710e22388413b82b0970b101420192c4947b01fc31386710d2e27e649789f88bc7178c2a78a3c93e71a5c03f883303ee19ec34d87ef20a64b4c4f98b85147b15245c449f38cf61a6c3f7905325a6152c2a78b929067188c3388c49106507de03f86970c46247c0fb8a3d0c062ffc4f980271ffa1b8c228874893e7047434b891f08fa0bec28d89f297ff247c08e859f08fa188c28d89f327ea07c41804a3d83ee317434b807f13f30d9448f847d023a188c3388833073a39fc8a592c506be1a1a419c365123e11f408e82fb229a4b120fbc67b00fe188c3388c4903ee20cc518869b0fda1b6c263891f08fa28f460b89f9004e4c8c0d68bc4947b1fd43d0811d0852152c2348bde93f341845f2483397de152c5ff41f78c4601fc3388c4909ca317203fc07f106601fc0fb8a3d0cf60c1c34d87ef20a635143708f0b13f2154c1f892f325422e124fcc07f1e1607dc6a286e10cf61a6c3f790530ce227e482b83991e553c2e6a2867b0d361fbc8298a3d060e01fc0fb94490ce2153c1f892f32a4a2832776cbad0aa6286275ac46f0c6a1a2c4bf86a12339351603f9016947b01fc65149f386d24aac96249138aa627ca07dc0fb057101fe28b8a3d0d3e1fd43d08eed0c4e07dc1cc86971d6a10f478594830852145c2638f7b00fe244c234c4c108d2243c13382651e7d01fe03f869f0fde1dec776862703ee0e6434b8eb5087a3c2c28b826f0ce209f464a94b31dfe351203fc517147a145c48986971dda418c3138eb50d3e1fbc3fa87a120a610a47bd867b204a12ec03f87aa8f771eec3b74eed8a2e3dec77690638a2e46ea776c69f0fde414c8318eed1426154c5c45063a5a628f2830cb43298a2fca7bdc51713ed3afe31382b893e3154c4f84a5583ca07d47f341f7823a07dc82e891f0b3e19c434b8f7b09b6295489e903306363afa52ac1f700ee1a5c52a8623296e417e28b86e29ef704740fb905d0b3e188c1a4826f0d3e1fbc3bd8f7a94ab04740fb8a5520bb3674534c0570679295652a8a69023a167c3388fb5a27a40cc18d8f949e370b141184a5583ee04747be827d14a929a60fb859f1b3236745348fb508a313542cf8d990c4619c47fc863508a23c6c13d8367023621127dac1f70b3e36646ce890914d307dc2cf8d991b3a295648f86971407180c3a4c6230b3e3ed232ac59f2a1a19c46c58221151507de08e891f20921d2423e81f70bae0bec34b836507e24b148f193a90caa0e7a3a4c91f023a11f434b836505f61d2496287558a364aaa3a4c9f7023a10f421d895e8baf19c47fc868b09b615cc78d85b107021d221cfcf4d1ed209847c741f7a092247c17d847d0d2e0d9408e859f206e37a43aa92c523c60144066919d03ee1b8c80b89a10c4619c41cf811d0876247c2cf950d0ce2362c11089030bad1d56501904d0fee28dc52a875514b1280e58c8553140507de34b90490b3e247c23e90371bd2047417d83650d3e1fdc3c58a69258a4aac0fb91e284430c5c1104a69a0b628dc52a8a6914b1416e58c85451655415e5118a0f25a628e2825c2271f853dee7bd8a36a093247c34b8602a06f177c80289a0a05f02ac056899106cd354e35a81ed0dc534366718b991a66354c6864221923e11f41105029a8de515280fd4191e9913be0e584eea03b51544d0828301be4672787c6bb01a939f67e8860900aa3c3a542c27b0691256e73e8a84907f033c04e80c501a2034c4ad9077107d395672a8a8a907f026441f44df8d1e4ef426f8358a03703140689528a02b027404c80c501a24a8a41fc0091eb620fa7fcc63528a93f9ea868fc68c3b1124953861c9fc716949d64fdb94022c5c0518aae9cfb0bc473e4f1b8b4a18d443b901d1e353f5e147938726610a4617582909fab26940d147498a421d242d84fd187b6437a7e3c63d0c7603822f1c5e317253eee2a5854917092a26544937e9f6b1a2c31a845112fe3ebe80285f69f571b6c1df94369f47169431a86eb275939f61758b7288a318d4a4194dd08a1198626a86611cf93e7633386189957188c12d847d19553bb62a6854b14192a262a0854b161d27ee4fd85470aa22c6a4e1c2eb0f1d092654489c283b346f436c941103b2092271bc6350c4a0d9a2b7c6d90c6a53742da8e0504ee15ba719ce371dda38ca7cac4db1f353bd677a80d49f2312ac3664f898cce16ac22184f29eff187c30c863d24d93df66418417232d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc62b5904d0fde1f143b593930a962f9253ac017069215ac53a94cb167929d600b83490ad6152c606939d168515ae4fc8a75209a1fbc8298b310ad62e2a598d04d0fde414c2a58c0d182240946364b1f8a962e6a39ec73d164511365c7854f173110c617589dc8693113400b8517154a2c8c5588b3516322b6c5648431069222b645692e6954b29ac539876b157929ce551854f154929ae589854f163d113628b844c94af154c5174a17942e154c5c7444d889a005c53a8a57166229ac4348a7308624e7c5fd4b3196b62e3c5cc867b150b10c47fa4a75983a31cc8258ba294e74e7c6034a6b8f921fd4524c69b273e3a82226c517002e41343f787c5149229ac3b5844d10d129be114875d090a0bac14b444d889a4dcc5f7444da7261132535d04d0fde414c2b5854f1eba4b4c6004a49949229a6a658a4d967e153c59e4a49972a28f62a78b8a9423532c6514a05949a1dac68b4a0395622cd49cf8ac893f32cb44f9c54b16251e8631587528e93532c8dd456b97ea4b4c62a447d940a154c59e44198fb255120a3c39b028d0d265588b35207e2b220a3ceef080d04fe29694cb18b901fea8c8e9a802f005c03f9049018e04fc2ce8d99028e10ec80a8dcf1cd504fe82480c700fe04fc313859d028e534c4bf867500ee0c061af82b8827f01fc824847d0b3a031c0a39033202a410c00b8749027e0c041a48d2b073a40dc8198609015a19d40558419134215ac4c84349a0921674063814700fe0c0423e915b0c4e0d2413791a5284e3c845254301818e01fc80a869700ee0c0434392930ae209dc3bf86e2860341242ce80c7028e189c81987490d2e01fc23e87a127ea0c0406481a114e91e8626d80770c4e0ae433a948e8e93147c03f86970dc639bc063447da09216740638147002e1a4c338831114d24722063d049018e005c2ce950d188e047206bcf2309aa30ea063c6970f4241240638623023a3ad429440c7a09201fc00b874900fe41243d08623023a1a5c34f87ef002e247c338836d13e627e406380d70fea1bcc3bd92ab05f616744998561060a280c9628ae308fa1cf46864a038bca0d12063ca030a9e4e6c0634a03997a2dac57994c51995031e2a789bf179e031c63b49f9872e1ad42c986e293e701fc34b87a12092188c1b6811d25560bec48f80170d26167433883f1258a17942f08907062224cc53c8e75142120ce1cb92d88f43412400b807f0a3e1d262ce86710d3e1fbc8298d2b18ba34144858933060a3a54979936b1f7612ec5c4465582ae17c2054c0e9015118de2b18473243517aea86811d16fe11422ebcd3514e511f69dd83a504de40a2228c43d08763502208c01b026e18220a0c113028109461ad85ea82cf059c01a866b08b6145203fc0172a1a04742cf807f087629ba0fbc251000501fe48f86230ce21a5c03f860303ee471c31189df07320474a8682b90cea26840f0899083ef01fc3118671238e047431181f680ff1a5c208807f03d614a2208c411023a01fc48f80170d2e412434984512066167c33880d70622408c3368ff303451146349859f2a1a247c311867108a214a449984db03ca54f429d84fb120e07d44c844518d260c441da90231ba219b42f085370c31104600b869706b614a403fc11d00fe005c2cf843d2a1a10ec53541f787321fec15c407f8c4619c4497807e83b30ef4347844a80ff188c3388c49023a247c34b807f0726035c08e90331b1d035e2cf86230c0644f480e86370c724674141861e80ff188c3389002802f01fc06b80170ce21a5c311950d023a167c21d843d03ee0764208839d08fa409c2288749150a3d1401a84f10ca911f603f80d70c46005c08e81f703b210447fe86970dc62e4c758441190661e842eb869f0c46258c23e86ad08223ac24b1c6db146120ce2eb87a10d3e11f41cd88330a2630c42a58c36906731c42a58c5888fb1fbc3fa90530ef61bcc85990b702424d5c0c3920704de515431486490c8e0a1c23e47a19846152c61445d7975a152c5d941d9823a54341cb802703b21e8223ecb5109762d3a0fbc51701ad047e2cf90371bd1035e00b8c53002e316c311807f0ce2312406b839d22961a1c137950d023a07dc00b811f159a2b2c5598f2115b5047e51e80d780fe005c34b88331a3102366c58903006a13c408f401781ae01fc23e86270bae3ff434b8027123e023400b8a030dc5195628d868d263a39c44b3811b1901175e23e807f01ae1a5c046801708a304743138ffd004e167c37184511e8a175a06bc08d01ae242a23ec08d01ae11f454445d78ae61a3428d8d0688fb195448f869708fa175c30146558d2e023400b807f0dc6188c06b86711f72195200bc07f002e017e1cd86710c46017a00bc017011a035c54447a1887a10ec01a84f1032a4d5a00bc07f011a035c00b86558cf61a6c3f7877b0caa11a4598465595ce08862a58ae0802f19c41cd859f023a54340cc8f0d1afa362c00b896309fa19b2046c08d00fe0e742c99292811b1a5c311891f023a023475a8602811b145c04641d98b3e0882046c62300fe19c4624808d284e3d948d2408d80fe047404686230ce23124a8681f703b1023628b862300fe19c433d86990fde414ca86811d03ee02343bd80d715c611a439e8e8288d324740dac0fd29650236338807f0c46543408e81f708d21354046914b036a) (ReplayFast.packedGroup 6 0x3f1c1b94a2f84460e842c285b294574fbc0ad83192899284611c824e93bf088c4ef4a0587761362501c629289d19862d78a052376280c5088bcf175a28ac6518a210ce619847b28bfa942346ec5018bad0cf616541118ff50852328c2ca8349144246ac9178525142128ae2ca822321c2213a511c4f300b228468ac813890b710b442d85b69407154c5014a0d93224eb2501ca03140b1654111939c9407280c5178a190cf628148dd86730b2a088c8708a2b0cc22882502c59504462a145114a038b2a088c82687ef0f8a16dc216939d143d1b3618889de879b1b641e7868f1f8e1b3482a856d079927e6a658aa293bf482c828855c93830e8417286f09183169461d456f8dce15ba459c26f2775225645b8b40909f2fdc2a98a2a907f2ff42a7855114191cae3378ec88c83135477c441984ca10621dec623077916663468c748acf0e044594531906e213a235c1c30a61106624688c0877b037c2b342f7819a290a127c24f05ee362420c82d70c8216541cd83bd0c4a392c0f08b01013a0ada1dec24f05ee10641de85950d1e0e6c94883ff0895106612782f71b1218d412780170b2a0bdc0f78d8903c207ac34b85fd1f8e0efe00c883e85ef093c17b83bb24d2093c2358635002e093c2ca84190d2e0bdc23585fd28f20efc0f9889507de0bda1dfc3bf0e5511ae12782f7077649a4127859508320bdc0f7839b0db63a341e0846b0b320bdc00b85950d2e17f43ec81f307de2256a548a8890a707cc69548298db63bf2395c62513be409c8f986590e550bde20c8697049e165436d814705ee22d44a68635107a530c7e34419849e165420c863b10a607bc41448538d2e18f436d814703de0bf220cc599002e093c2ca8697129a0efc1dd81f310a627041b48895002e1a5c20c8a88938316542cc81f30a3634aa44ac5a51f464eb4a66947290a7093c3bbc68d1e6d10663ec85fd08321ddca5444198bfa10622ccc24f0db6458a2cac5950b311c061158fc28b2b1654317c51707e116562ca85171421165600b8517129d136613e8b071bf510c6339931c864318d488c42cb8c6a3812127c431002e093c44a8d790642532c1654321a9962c62127c9f9112a165482687f50de61fbc218824f073218943178ffd2a5e2704429854b064253643808a88864318947fe952f0f8a2b8411590e10b6e0c8426c8c9890a710c44fc89c1049e1654312862f1ffa54bc44a904d0fea1bcc3f7839910a6280ca6c85450e022c92501c6251ffa54bc3e28ae7045616dc1908edd09b310a40908081245e13cc13d84d91e82240a4e0c24f0b2a18943178ffd2a5e225400b89c11a7e1c0496049c18a96093c2ca86250c5e3ff4a978895002e15143808d6a8c5f27e444a84311382280c317854910a5280e2a5854f29962c724e0c895138127e62ca88b5049d270600b852c916b18942ae833d13be0264056848307722a0c3348765032a489a44ac1f30b29214e64a94d916211d0e13e8d9d20ba3b6c00d801f245e1d243348fd5244d16562ca85998b321d0a3a4c07b150611da3a1c01723b1165612783490862165400b894e8c5f3244a6c8b0c8b2b532c1f845698cf63192218c43117f6165445a44318b2a093c62e8749049e10c42ca862f18ba2fcc44a8abb0c4a277c82687ed1fda0e6400b86970aba0ac415c8bbf04f602b448187430ad2214c3148615132252d49898bf090a71694458803123e237bc8788a948e872aec34b8bad2906530448e8bf70c523f8a317c24f0b2a10c400b8c5d0c5e0b943a147498ce618948e347438cee39943d5448384fa223c88e83730956120a317c6251ffa54bc4ef904d0fea1bcc1cc855d05620ae413b827b015a18bc3a1862910724ca45f247438a961a5c56085690b4a22c48f8847103c203822b4d28f0bfa15a4a54835b21d515a694785688c5f520c3a186290c56152c3174743a09a1fd4379932907aa2f141d68bb28c5f1a5c7f18c128b2b093c0f98431a376328c1a4c6732765093e218824f06924e7ca658ab08693093c5fd88b5049e10c428b8348889b295c5fd434993824e7c226424f88620d2433b862f049e1dac3a18aa329b244cc5af859524ed1d0e28b876b0e86152c5544743a09a1fbc3e2822b064216dc09092ca8b331d244fb424f8c5e13941a4904d0fea1d443f787c50cee10c4192801710a627e45018abb045221a46c08ff70b32166c17593370c62436413687ab049e119c01f92bf0e85280e68b904d0fde1f1433b82291b024e4c7fb85950d2e2fa4302869305d64cdc85e90d893f3145c3174853967a145c2a58b428c5f0d2421880170c5e1dac539876b14d118be62e8a4d064a2a9482687ef0f8a08a46c088690b021fd43a8875d14de0bac99b933526b64364136862f0ffa45744294431802e10c44fc8b348ad719442b587dc93f3352c5d194c51a4515ae82992f288630d2400b904d0fde1d748298a050ad628f42188a0313f110c600b8517086128f65028ac317ea53145f34431a09a1fbc829843114d515ae2b5894e940b28f45ca8b8b0a2e2c7a501c22727ba330c49b826f266925c65fa854b182115ae28b91d8886329dca7c897127ba2fd42a78c0086930d2400b856b086228145014431802e0d242b58a751a1e2cc4524939f0fea2fec379843096634e7c60b4a75802e0d242b58a750ed62cc45f9932d26b5)) (q (ReplayFast.packedGroup 6 0x405ca7c885b004e14b209fd0170bc634ac3518a25032e1cac09f87ee8e571a7c9a2413fa0a64d1462e90b30446005c09f46a3833209f442944b9a9962b9a0cbc5e3032e34aa20dc6891a75065e80b839d0cde065c36b855e832f242c80b934d139614b4313819718a6106c7008a53048a12e401389a08837272c29690170d46299420d872a8d47065c4e5852d202e1a8c532ca6508811a8e332866b0cde105c9d593b6832f272c29690172272009c51281970cd619a418a8a650d4629a462e46a3a02e321431386a30b8d29a65379017190a37bc29f818714d2088c76c826f232d29a631386a30b912996313839d015a08d418041978cde1a245378627073a29940cb8a691caa02b41804a6fa27a168a534c233046a3952532c689073a19bc532823307b6167c5454a658cde1a2453291c9023929961ce8d7d0239272e48589cb269a405c1ce8c5d04563a546bd8a2503320c4413e838e944b28946508c94944b152451249cba69a242c6298c5d045639dc5f4876f0f9216dc9fe8cce93430eb41d58f56933318941ce82b922c202b453749378fe23fa2481c23905f63d2a465ce730fc922c64cc89cb14ca048c5f043579b9e0d5a447d3f5159d214e0ef8e0a8f771aac1ce80ab29d51ae61cc862504fa0dcc4478b071d7a12ac3219007159d184e17592d3044e1eea29acd4d0a6a2eb2306c671173d14de2638fc48a6b145c54a42e191962642001c2e11fbe000a1dac0f92a650df62f082e125090cbe58b8bf9044e2e32195c53528e50b365ea82ed1685094633c8dff127d067e04a91ac833b07bc07040c1872624dc140819d018219c431186b50d2a0e4c1888903065d030606094f5142103060ce94f502de030433885fd047236bc0acc537294903061c9893705020c440ce890325fe0ed434a832b06b205640cf860d0181067e1da8393126e0a04188819d12061a541ac815906564bfc0cf86170181067e1c9893705020c440ce890304a24bfc1fc8413076a1a541ac8159065603041da8393126e0a04188819d12061a541ac94f502de0c942cf86130bfa08e43998ee1098e140c7ad82cc833b0c441da934129ea06740cf86711421067ea7a819d033e2844a7a86930726188c4d08d5d0d6a1784197c40314d106761da9023039e067c0ce85a50d2624dc1408311279205bc1978f1303460df47f58359003600c433688b10d5e066c8f885e11b350cbe0f9819d0b4a0c4449d8d2a833f0674a64893704fe53d481183b5072605bc3078615065e1ae435a86730ce20d2c1178239049e214c0cf46b9862216940ce893b0dc234aa29bcb3318364acc5a4432f833a408c0f780cd0192068c0188476833f19c411c867303361ae20ced4c90b4a1a4c49b827f06224f24a7a9023076a05bca7c88cf033e06745d08615065e11cc29b80e1210619b411c859503ea066c09e86b99b261ae452d8b329743136c811819d0d260c442d288cf29f224dc13f93c929ea05bc29c90830cda1abc11c91f1297e26440fa813d01fe2c0407c85950336364c6ca8d7f0002099c7ed4b339666306c5d04ea78b3e2a42750cf27216d3a6e1c6838b0c1e54c2741c02720ba0472692c62b1a4939fe111824e9ceb088c00b4e6f85d6091485f92d29cd70e845424e6594861d22725c22b1af515ae4e1856b26bd2fa6178917696e32fa457c82eb16e1323e5f690b3191d38d6a128bcc9bd708d411980349bd338d403e4de79bca056a365c2130d9526ee4f783ad1375367633690190236396258fc067012e124c84b47bd857e098476544618902118438487910f32102c0a884350b9e1ef2539ca732a722f5c1138b7093f327e49358b3c93f34e7c4fc44d9963e0b7a241c3950db60eec24184d89b0b489c334807a9af70bc431f48b38ca622cc2c243bda32e0ef49364d67a6a610c26aac4d3087610f46aa410380ee040c15c48019a7e4e544004d45819603241e841f781ce13320c7d28f03ee063a089c113249d34fe24584790ff934d61c192409a470aac7e84d1983a607547c04d1785e20bac5b54d0f84ee0ada686d069277128261788a089a0f0ba47eb4c7581be44025f3cbe7037d31ce87786c498e33a6c23b4c55a06a3c423ecc7d928f23892623cea91bce118c7534c379da237d42318ece90e312ec4384bffa9ca264a5fec4b1226112667b684991ee52fa617882ed15550c0618082b692074a3c9f483888cab1a546e786550069168e31385a30466172a333c6671b32240a5f3c1cf0d892c7634a8b1c975b153c6b34119823219b25cfc62318912e6e2cf800291a7135433991ab25b914866f5852111a6116ca3a480f894e203a5cac20f031d2e4e26a86230b3e233c320886f1b9d2e2e0b69534970b1804805954496ef4fd47634b318bfa3d2a592c2fb0c0a3d2a58fc22b04522cea0ecc39903b106260c490b4963b0c54a164aa582b20754a14920482df0c441da839302dd2a7e09b8d7d09e52a566bd854b1a992a1e25d937a950b0c449054a7586220f1c90545d7950e175a539c5af153d29be13d8530827f04fc4854a6b885e10b46654a69876a3742298d2350a61295e1cd84051d1929361178f909493290c3f9448389060e4242dc24f04464e7442d4a4380663b7a42dc24f148619840f586970b5e0da442d8bf3098e18149968fc490b7088c2d7885b0091290e0f98660947b) (q (ReplayFast.packedGroup 6 0x123c1b3802d1d561bec16082c3057a1c1c7b48f771ec20e041418615050a30b47b740db8192032c0668b011d32024407c8e23007203fc7b181011ee200347b9848f06ce4b1479d802d1d560a3437d82c3057a1c1c7bb8f61185a18fa061c0ff1ec6032406580cd16023a6407c8e2306ce04047b8805900b64b1479d8f6b005a0a3486e91dc80e30034021866b0a5614ec51288530086030c0d4811b019206841c38f61012a297c7b482c7001a3dcc0e682e5051201c407c8e2280e304047b8800d1ee6123c02186690cca19ac1b380e31b6a01c403080392b1e036c84792c51ede12046ce8f6a818704047b8800d1ee6123c1b380e301e63a6404880f901fe388c7b180610072030c07a8f6d04e6140c77d82e729363ca40548383014a3da4206870485cf00e403080910e6e41f437e870b225e00b417380a4870703fc7b180f91c46010c1b38a5f015206c43f3815f1d8509ce00680f51eda3dcc0e581e98a063bea061c0ff01f203cc74c800d1ee607a405e80c30d023db4009c0131edd07a607181011ee20d9c0068f73091e03cc74c80f91c4603fc7b1855b00721ee43db86fd0e0e00b417580a48153010c33486650cd6032c6da8285051202a2006c0f9001a3dac0808f711c4613ec7b689450f2e1c1c01f840b07da033406480cb16023a64240865c801b04047b8800d091a13ec7b640a990363d82006c04302023dc4064800d09f613fc7b68efb015203e47118e8f204216241598f2914be0e0c69a81e903de15cca0140a982ba4aac0ae80431c46057c76181110cad00367b480c5019a032c6818f63058203cc74c80f91c4600e4030809100860d9c07184fb09fe3db477d81c9001a1c6c38a815f0f3e4b14761945d0426044472c8f6e808703e40798e9902023dc41398f6d01520d9c06680c90196031471185891a0611547ba804309fa3dac25e85c31ede03542bf852b137113f60808f71091a0d9c07184fd005a1974308c6110e11197606280cd0196340c7b182eb0fad18463cc894489fb00e437d87030e0e1ecc053854d0989010e7b18f3b0532437402144bd882e07da22ac0c5019a02a406582731eda03cc6818f631c463a641b381011ee211ec2408f6f1ed6105c22a86fd14c207dc14c4455815203cc74c81011ee211ec7b784811ed6105c1958f2904be031406680cb04e63db46818f63091a019c6da84fd09fe19b477d861103863a1c7bb427389f602a60668db5015203d47b68f750a0213dc5224201943a112207ac1011ee23dcc25e80f483ef170c76a40f581ea3dbc06480cb019a04047b88b011d3203fc7b181f70512272a0fbc0c9019603340808f7116023a6407c8e2301fe3d8c24783670fae1c243cc86fd14c20a644a284551ed6173c2e185fe81eb04047b880ff1ec6032406580cd16023a6407c8e23091e0d9c20780f52a4630b207ac1011ee211ec1b3846d0f4e1bf4175802c815304047b88f73091e0d9c07a8f6d01e63a6407c80ff1c463d8c01c80131ede11ec34080a905ce1ec2009c0f91c4603fc7b1874d02023dc4247836701c6004c26287af0e0e1f5c144865c802703fc7b180f91c46024403381011ee2123c1b380e3019a03240628db5090218543088f6b1ec2105c8ce82bd00261d5c84c875b0dfa1c4c75788550532071c77d815d00ba3ca408a8de680270a2415e806704e648cc10380131e76396410081f7038e072c79481151df5294e295919c8533388c96282991e75272e32289ca81eb3dcc52980f51ede214c16182bd139719747bb40f582023dc424780f50f5e1e9442982c3139529869e1802c93973dd47bb81011ee201cc4c58f6a81eb0d9c0808f7101c6131423d84791d323dac07a8f630586272a529c0c3144b03cc74c40c382023dc47b9848f06ce038c04885031df6018c0e580c293973ddc0398f748d03388c01c80611ec602440808f71091e0d9c07180cb08f602a426287b1050a0a243d692c51ec22984007926d1e520e147b440c38f46030c3d6852b098a11ec34049a180e6242e7b186451eed0d9e1b38f748d0340147b743678d020404066874d0bbe03e41b3474d8e9a214e07f8f628e9b3ddc08086451ee11cae3228f628d03040407c8ecc8cbb18547b0463f8c2a3dba296c4ff1df50d9e7118f711d9a119c8008f6a861b189400f80310066537430c83672906401479a41979b361ad209fc2271e85031e09f890b032e4d1462e82270a5a031c6294197827e242c0cb822718b9065e62e813f032e3a5448582e91a56405c2968c53061a289431f8fa121664d342f1c3a10ede3894379862926bd0c361cb831103320c341c783a104de341a296c13f032e3a5448582e91a56405c9698e0923161dbc51283a10ec20e5c0cc93810719128e34083ab0c564bd2063c1971d2a34ac09f8285202e1a5c9cf872b0a5a1fbc3fb80c720a61e2c11190b314a228920cbc197027e0a14251885b18a614b442980c6894704fc48581970d2e03043958a250fde414c9ee8c5c832f31740cb9345202e0e6c31188a4832f14b480b839b032e22949a241978d5604fc69590170736065c06081991d36197462983a1077615549a690471006414c969890a832f04fc1168a250bb2128c485874d0fba0bac326826d08ce341209fc13f0bc60f5c9a2872b0fde414c0cb8a2518ba39fc859485384463f0c62e41979a56) (ReplayFast.packedGroup 6 0x3dba064c15d007651646ea83f70a0a13e41f693c5258a01542e082ab22e1030e0e384ff1ee502ce1ee8e2301da024c6da80b328b2471c7b48f631d220b047b0958f278a4b142e188c68167015c006912d1e764a2c18182a501533d8c96294891ec1018e00380451c4603b40d98f29037a004c7b6848d00ce00346da85890b263dcc35a81c700c63dac02b912d060602cc14c8f63054a1bf42668f6080c7001c0d98f2903723b0c0228e230b123dcc0e385930b02057c77d81d10076004c2598ecd0212024c7b6806301523dbc29788008153001c6da81bd0d6a011471180ed03723b0c0d98f29021206a40098f6d091a019c3078d231ec24b1474891af1ed1018e20580ed091a1c543d88e29057611e47098b011ede12ac3168f76808b42040034013800e05748758007002600b68788ec28027388c0af81e8800f3a6400381cf1e52030c0098efb005a3dac711815f1d8613c408581d31ed2011406780a900c603a40ae813d03520784748835f1ec1030e0168f6b02ba00340be4007805a3dac02280131df6018c74c80e902ba00346da92ab1c46057c76191af1ed2030c0fd86c509ce06a40dd85890b263ca435a8f730216001a061c15d005a3dac0098efb2556388c0af8ec309e2016c06181f30285030e022840500263bec6da800d02ba00b47b592ab1c46057c76191af1ed207240318e9901d207f40d481b11ff63ca408580c31ee6001e24780071d223dbc3078f60818703a4048800d09f63db42468e911ec20b44538822f1eee3dbc167874124a1004e2818e9903a20574061915f1d8601049f78f29035601140ad80290152006c07484b3001a3db403380131ede53bc83b8ecc802707440ae915f1d8601049f78f290356056c0828031003600bc00680c91ed207147488f6105a2004c515880d03f503260e8815b00520b541f98cf71baa3bdc34686d91499030e74c802d1ed6011406180c903523b0c02080e9012212cc0ae800d02fa388c030850309f213fc7b68ecd1ee61264a778f6f013e105c06d91af1ed20d5c0e682c700ba1e8c760924c81b706a474c8ec300821a540e8815d001a36d41688d09043e12ac06d80e307e637541c291191d15038e7b48dd1039a004a06dc7e9037d03267618b1d064a07440ae800d1b6a07ec1ee83f325fe3da4396946306263ca40d590e71ec24fcc31284888073388c01c805b0966105c20a8f6f1eda3b34a818164818700b47b5815d0185029694c8a48808b00340ae802d1ed605f425980db1df601142818ecc808b03240d48e99001a05740168f6b02fa388c01c8f63008a3cec962913721ba55b2022c0c903523a64006815d005a3dac0be8e2300723d8c074805d008a3dbc20b81f714c21bec38387eb01c60292022c0db1df6074406481a91d3200340ae802d1ed605f47118f6301d211ec2459251008a1c2432293c50f323ddc2e180730bfe3db42e790fc81b703240d4800d02ba00b47b5817d1c46057c76181bb01b63dd2071cf61050a438a06dc9a11c463a642598f6d1d9a036c93385ff082e173c22b8f6e81b73d8c74c85c30b7e3cec96282b91ccd0326006815d005a3dac0be8e231ec612cc3228f771eea01cc76680c91df6057c09d8ec28193057400681d103fa030c76185171161030e0868656808b00e4ab686fb0e0e03a405387b1035216040fe402d82ba003401684670116388a016ce990902030c01680c901a246bc02290c6819302a47118061090203a4048815d1b6a46bc7b480c9050a477438787070f661ff42c08c73080a0ff406d91110382038c38940db85ea0ff4202828523ba1c147b480a91b6a078471080db01c70b1c14e86b481b73da4074809102ba00343d1800f039207147b98efb1e5212a408a93ef10261cb4188941c819305748d78f690152388c03080e90122003406481a91cb61c143c682fd21ee0aec16887a3001e07240e28f7313163bec7948f6f022a08249f740c982ba46bc7b480a91c46018424080e90122003406487af0f5a1e9417e82bb0f46003c0e481c51ee6262c77d8f2928b63dba064c7fd0b023ae2022cf6901360274a8e8f291ec20dc446b402d8186388c74c8f63008a1e440618e231ec63a640228481120200b2022c4810e121e9c3eb864505123ddc7b086152b163dba016cf631c46120402287990dfa00b453092c501923b0c06d89451eda36d43228f770ece102426e8501086a16bc52440db806219147bb8767128a3db2064c15f1df625142818f6c81870574006808a815312442478f771c063dca038c00d02fa3dac28190a702c63db48758f3b1ec63a641468204808743ac74c401381220a0c30a82851eee02941678740801b00347b98043019a03240658b0101fe3a647b180c31d86004c39b8071050a0a240548f611e52071c10e8283035604248b9407180261c2406480cb019a2c0474c80f91c4601c40808f7123ba30b47b5919d1edd004e0618ec30192032c0668b011d3203e4711800d1ee60d9c3cc86fd10aa057c77d85031eda03d4a2e80128187032406580cd16023a6407c8e23007203fc038800d1ee6010c332866b06ce04047b880c51b6a04441a58f29038e030c06d82130fe6102407193c5047a08dc2d785c3050a3dac24091dd0f2610d2071c04301b6084c06480cb019a2c0474c809101f2388c01c80ff1ec604047b8800d1ee6)))) (q (q (ReplayFast.packedGroup 6 0x16c11c82fb06da3d1c031c2f1273a2ce202dd39d15310146020803f14e60144176805b181a145ca5d854f13f1016e2c08a7300a20bb4020860509b213042a494bb0a360db462a8fc480a300fc8678a728087173c24880ed23da50f47a486f90bca41e43d48f3880832dc401f869f0fee1e2c02083e514e501065b88239164900fe4ad823902b22c9201dc77f0aca1a841718820807309743458fc0805b1b6c6d0401580ee3afa009c57b0eed003e7c28fd90ba23f4a006c51d018d001e0098f73001e3dac01c8e23002a001c006805b20421bfca1e926f1ee1004e27d8014801f004c76180391c46018400a800f1ede025c003800d1eea01cc7bb8497239a3dc407684fb0a063dcc77d805b020e072c3928727248e490c0cf870705760b0c7b48f611ec60fcc17c8285053630b474c4015a39a005401681a900823a640de81b31d9a1bbc8084015805a06a40208e991ee2005401f80ed007500fe0078f6f1eda51743cf8703005a06a40208e99002a004c7618007279e00ee0418e22805b00547b6800f1ede004c7618007007e3dc401690131c463b3401d80ed00a100b601f8f71002a1604016816900e100b601f8f71001e3dbc7b684931c463b34016403f8b2200540e8800d02da07f2016c00f1ede004c7618007007603b4016807d1ed61c0c3d984c508f61fec74c40158086003c7b78f6d081e124c03a800f1ede3db477d8043081e124c01f80131d86041c0338097000e00346da82ff029a05dc15994ed03820c947b98f291ed2422479d804708da1e9c00a820704163d8491888df21620e1490a83f307d60fdc2bb81a500ca0a946fc403f9df63db40078f6f00263b0c0038e23007600fc031945c807f004c76180431df6041c0078f6f1eda103c24980071d9a00fc7b9817700eb100439240638f361e7c81087031c1e0bfa021cefb008647347b84043801e3dbc006847b08f23a647b580570ff64a2c3fc81a91e52010c076914d1c45010e0e180131d86041c7b6800f1ede010c39287270e6a2c7c0c682bb0a5e3dcc0ea8b0109623ddc16182c91ec60a6c7b040438386004c761800705fd00fe006900c801f0034a7b8f71001e3dac00380430df250f47118181007d010e0078f6b0f2a1c8c4a280a91ed900fe021803f0073003401c403f814202440098ec3000e003471180e5007e06ac7948063094e107427d850317863dcc77d82bb020e072c835849d1eee1d9c7ba40639c46003c7b580131d86001c7b688c31bd21be43ca8723233602fc24c82ff0a5900fe00694f70081003e01f800f1d310146890807c80833dc407480131d86010400380751c4601447b7847b24a2018c3848ecd0e4e02a627d805b1ee50146007805080eb4534028cf711ed6001c7288e2300ea01447b640758c22396a028c0131d86010400384fb0a063dcc77d805b020e1c94383871d1cb604b47b584e500a2461202dc0131d86001c281805a807f015c20b800712be19d428d80f7007d003e20b80131d86001c00780a909f6140c7b98efb03960bfc81086ff10aa02cc711400f801e01d47b8400f801e388c3aa80b8801f03a405a8f6d091a004c7618041000e3a3c03e872120fa1be43ca844f002202f477d84ff1ee6003c79481c70356148c84887e703161394295828506de44f421f89512039003e7b680b501d2001c0098ec3008201f424686f90f2a113c00880bd1df6075c27f8f7300ce024404f800d018612ac070800b0576003c7b440c39eda001c0098ec3008203a403e86f900ce02447bb80c31ed20b3c00740c3a35e1caa05ec0071d1e408404f80131d860034a7681771ed23dcc11789ed05aa242a05cc41700a2110205ac41709663b34059c05106fe4aaa054c4fb1ee602a4253800d200a14ac05994f71ee102ce0098ec3000e003424785031df613bc26180b31d3206cc8fd40b38122004c7618007001a041c0e5906b05762f0a054c4fb242e401203ac49f001a132a02dd45f1df500e60c0808a805b50f48798d3e802700b4009851f0151004e00981b91d31004e04280131ed6016c0d4802d03623ca403a8efb0b223dc401c895e80eb001c0e180750b163dcc15987250e6a526c295852f1ffe3dba03ac10b0386001c8868f711c46039438292511ede105c4af4013805a00340bd81a9000e388c728801280c7215407291b8808b12c4070402d805a031a01fc9d71ee100b62638f71005a146c2638f7109e23dac02284e5000e00344e791031c4600fca1e86f90df61c8c3748075086610e47b680110b5e035427d89d50a063dcc2ac814b1df50116006846702f6388a016c4f108fe3daa003c02d000e131c7b8402d800e004e2c88f70800f011400380b502ba0034022802d016607ec03180b9017a1b841ee8db5000e03c40098f6d050a05e415582a91ec64b1417982988167001c0ae90eb03a23bec022815d1c46057c76180a98a2e04f2031c045000e02d46da800d02ba001c022802d03ce03c471180ed0dc20f740098f6d091a019c15581791e760a9415480a8805b001c0ae90eb001a057402281fd03a23bec0038e2302be00b2022c0131eda12340338007096605740068db5035206e40d98ec31e5204240228e231d9a03b40af803b1df607440318203018602cc7b5840b09fe3dcc0648f69089e024c3cb87990e6a425c921818d05763ddc2978b010956) (ReplayFast.packedGroup 6 0x1cc1ec419f96122bfc0c68aef273a058400b88510a9615145828b0300162c2c33b8965034a2b7c0398aa0831b2bfc4fa818d02c22bfc306854b160906365848ab9049e088c2d7885b01aa2c2c4b280c115bd04fe4c789bd027e26020c1c18302c1061633b81a48307060c61f854f0a3631020c1cc4d1352060c62586770d361fbc8298017187e088c0c2911b1469061611190b318420e5c2a28323063a310c0908305033220bc872838e830730fc28e850e82c3244428b8cfa828b01dc36e410782fa016c0838c1307ae0612083c17d00b6041c60883d702fa30540c1885a820f173c0c688070e62016c312817d1142167c0cf8c151582041c1ae81bb182e063c5f2862b24f20e841a78b8b028a03c403c8160820f067c60a817d00b6173c6558ac117660914003836101e218945f286a5020d067e0c687f5127d06360be805b037a30540c18bb310b630443388185182606340a58ac1298206e20c6c1bd182a0614609817d0306216c6088bb30cf61f3402d89e5004e18a45608245127e4ddc3f686530ee60cc41d086b8830b05f460a818310b630442cf8bb300b622847f487ef0ef606143738e8300f62a0c03981a108ed06160be885b1822167c02d86250296357c0c28327182d06160a5817d10b630442348bb2830730540be805b030a304ca64819f030630420c2c17d00b6173c33c8185031a30420dec05b07ae05f20ddc35d03b106e64208c16836f057c78f417d97e62f5456082f117ca12ec32687e50f1605f202dc05b01ea30520c0c6852a860802083c0790b9a38aa02dc1070302304402d8c1321c206ae11185948303041c513805b182619e45a1869b0fde1d745f980170146088c9938296820f016c6098107018e060402d8c130cf22d0c311801712c6088c5ea81a58d361fbc3fa875d0de6062e7ee80fd269d060602d8c130cf22d0c60b862b0315041e0c08c1080b72d0c02d8c11020e2ecc42d867b17aa069460b83ab2675069635b805b1822041c42d8bd517e62ecc33d8b430b9e226c44f82cd26761eac3c783a7075212dc25f9438820f016c34b8c11020e00fa02dcb43034a305c33b869b0fea1bcc5f28ac105d6531c5f9402d8c6a1a2c016805a834b188ca6a826f0d162d0c06381a5002e258c1118bd51fba3c143af41a5818e4a6c46980168343305c33b8be50d361fd437985a717e620e4314830c833f470400b82350466305c82687ed1fda19c44508c090a62138c2aa88c125f218a47cf418d8d361fb47f68c13031a305c7808555209208cc11a819f144e14c4604419f8aa62fca0c6c6711082362431486791686062e4e18ac0830b1a5c0c1cc15030a305c82687ef0f8a060a0c2c8a11b1224ac8dd824f0446438460981ef03aa17ba0c1cbf3182a2f942168e7f0b6d041e60a85af2646060c6098693020e031a0c1cc11182a060660690e082fb4b8c560417b8b3e188c00f843d1b32320c08e926d1efe05e606f847682ef19c4420416d8d1a19cc0ee955082d301cc741416585d60bb457e414d8b2231520a5c0c7029a146465a8e750a3232d40b2814d209205a45e28519196a059465986790d321fbc829831d060a05341198235029619c44708ea682d32f1428c8cb519122b9c0a5816519662d9417586790d321fbc8298b6525e60c143fa875104d209b41218079136e05a42868c7c82d326dc33c86990fde414c97983052829059628c8cb50d3e1fbc8298bc50a3232d40a6859d002e088c0a58693063a0c1446794068297146465a814d185219ec34c87ef20a6052c00b416385e2531a0a6c0f5196a2f1425c8cb08297088c8128bc48287414c73b413b8c564bb2079d37d15f5002e2b286d90b6a002a01dcd8d1bb6118c6eb400b9d26159436c800b0d1e3f24079803b1ef104961b6835481e7002c66d84ab23bd002e8de813b0286049400580f31a8a14740928391007d002e0e9813b024a3a4c2b2911900160b8c25284ab095e0f4470681fb0a4e060c0c08ef482870494749814318ea33da0a1c0ff0aca1b6441086d30cc60b5c29c84ab028504ee8ef91190ce23a4c255813b0efe33f42cf8f9482873a4c2b28bc3001633e4a3d413b89563a4c065874a824b3a4c09281f90e95049606e85650ba607cc3a388fe822b3f1c48a41118732157a087c519001904361b187d9048a001a085c6d7231e0f1c18884de8213135429d922f23563e3207ac519018d03c64cd80f101e9041e2c1824e820b030442d4101a7ea44d2078c54b01e103d62a7899c81e3145c4cf40e9937e276c4cd88eb1355039602c94a281c74fc42e440e184ba4a3c8bc40db9fde438c49840c98d2a4fe2061c6711f7902fe5ac8ab3153608b456c40bd94b62cd45d18227183902e60ac8f54816b1ad432f83888167169472640a983f2079c7d5846f01c1025e311894681072644a27407d824a048c5d74075951a0caa02dc6db0ce218d47d585b50d16016a039c59f00f608cc11a950f08ea00d2038c6e11461019e029810f036e04e202dc6231ff2141c48340518cf2324c2ea402b8056027400c809f047e189430f4043815a0ad2020c3ab25e900fe11c803f00820144021939f00b62c92031d119018d016e17682eb156d010e0288041007e08e417d805b00ce05740318f4716623d2c1b283252712243c327859b030a3fd43c780431c35019e01f804100a2)) (q (ReplayFast.packedGroup 6 0x11d428c802b04460acc6b7402b89a6006400d8315000a0c4c014809f006a107428d81390a3218947fe84710a2e19a434a802b0c3609dc0298339066e14547738d030c4a01dc15c80ab09920db412785350c063b84007405380ee014c87882b880a710140e386c48057189430a90f10f9500a600284f10a36006400d8313062a1894334861f013a00d4213845908b6145c30c80050d2a01dc26986730a32131c363902700a617ec06a802900560db475940538cd2189430185c680530c5433980a48033001400d8311026e0164312866912f6014c02b862500ee0ae428b8673296e15c428c81030b2a04bc7b38908800b006c18a8313062219a4312869500ee19cc28b80291b32011400c81250aea146491794b70ae246ac00284fb0b2a0ae43e58103101649ec30a86d5025f18943718ee107f218147e2412580360c44014804500ad03ee30d88f70c3d0066014851700360c4402285d7003614641888029008a006428b8315062619a4312869500ee15d4490922f296e15c46b891ab000a510c15c8e210dc5011600c862500ee3ff4056841123561eec0e787108053145c00d831506260c44334862500ee134c01485eb1d3a00d419a8def082a186430f851b04ee00ac28c80fb1ffa1eec40986090536049409781e1008a100c1708e39068a4b142fd819f1dc63f12097cc81228a4c52092c3150622085c8a281a681f7006c189831500ee18940148e9d006a0c4432080578a2e175a015d0eb01f641da014c01b0cd200a4a86802a8053134c279801b06260c54228823c8037006c097893b09a613cc02e81c28037146428d801b1dca189434a807709a619cc74e8029024a2042014c5190a36006c0978517127613b403b86251d3a145c33980570abe0cf40e787cb0c2e07fc03b87bb1026104200dc93b0b56167c2d68ee50c4a1a5403b84d30ce60aec014801b02ae255c12c865507de0d6215dc12f1276167c2d684d3057608f402e84f28577146428b8ee51276189434a807709a619cc74e88110b3e1894300824f026a0ae405691f4826b093c77084c707fe3f12097c93b0b56167c2d68ee50c4a1a5403b84d30ce604bc09a851b0a2e0aec1fc83e9014a09641a842bb8b5616b4125813703fd092e98d8034826b01dc26986731d1a04d44088137049504be0978ee50a3219cc269893b024a055c2cf85ad0c4a1a5403b82bb06b247e412c42bb87ce17c2125c6251d1a092c3f98815027104960ab8315005e1a54092954a85673bc4991401390521a3471d80130c7a15f2022c1d500890aae23091dc8553083c53f42a5a9062564158429d915a40fa14cc58113ed0a5e27280c6851f133c5e4428d8b163c4203ec99700fa28e40938a18851316942ef90050c3109ce30680c684bb4c7c411423fa4564d7a117c4d5245e0fd429f421f85e2297210ec0d30b522ff2105c19f05d64d92104caa305da2bc2103d34b15510816859814a8407167c0348b9b0c86223a100c39d0abd07f64d9854b0296145c2a789b483f70bc44ee4181a09e031a09fcd810f8e4d7a086c42d150d0106078804113a604340b094cb03cd043602089d31cea079c31186710082274c7e189a902161e1c08686b5027e275433b8965136203044de81a505e20f7c735898e827f1b6c19489bc821b01044e9810b0ebe188c08687710fee24fc82689d113aa53541378077266a263a086c04113a63f0c4d490b3063a26c432880c1072a26f40d2898e821740e43f880e1a43a0c72020c04101c2188c452839b0401038633780410dbe04444c780e1135205bc4d880f10612058411685d9063a1f743b787c90216079a070c32501e219bc0f380e1131e39bc11392d305d627443b787c90ec21bcc147826f0216058431185f9290a06048cb410b85d621a4326847f139103861eb8041937a03c40708307021627541d581e705e2554c4c78625075619fc251804107be274431487850b4a513c30d877b1cf226c2085c0e101aa355c4e88325021a079a070c0f1137a26a40fd898f03fa04fc06a859f1aae079c07089b127ba178c7d040e18d5a1a241cb8fc9078e0f248c7810b0a66038209fc1fd03f603c409f89b1072e08064b98553139107f64de81fb131e26a434480f103fa275409f89b10622079c10081610406274431588cb26bd080e311859f0cde17e4a4280e31aba438c84d89cd0dba15044e74201844e0bec17685af04723564481413f827e27520fec66f01aa1b5c01241fb83f6035436b9293073a25cc2a689cf0016054a0fdc9a903ce275431280f1137a07f40b08e4b03f60e544d841fd93aa20640fe82231af606844d841fd8c4a521474189d11bfa26c20fdc6dd139e152c4e441f7875a4ce20f4c581018d079e0f38517130a153c4c141e7930e152c4c141d98d560c020b4d50d02d1010e1ce804283af19ec4e141d182364bea0e7c6251a1d071e0e98aa482cf1a440b341c58c4a40ba0e1c59f1f1107063ac8f1681af19cc06b411f823e21da0dec5a50c0d06ee28d80c6833f067c07a818c833f14740c6cb09033e088c00b816105be2bfc584819f0446005c06a8b0b0b2a0634577904d0fda1fdc7f6878b03762b7c97890d10a8a15541728999160506ee584819f0446005c06a8b0b031a06ec82687f70f161b3457741bb9612067c1118017009106e61d288b2833f067c55c41a18622) (q (ReplayFast.packedGroup 6 0x19c462488d5037f152c0a5415b8fea1bcc06088e91b1218a4424935f02ee21aa0a3c77b1146381c06088e28207024404a8290813b223404e886d012202540de87ef0eba051c14a409d813a019c0de87ed1fda06fc47e8103150a0e841ea8ed702b5040e0de87ef0ef6040a0dfc1bd0fde1dec04e8a75020506f634f8066813b22344578067012202540de886d013a23e449b875f1cea0a520dec8af00ce06f447c89370efa040c47681690a8a23d20dec067115e19ec330869b0fde1dec08186a311ea150c00188f0813b024404a809c83670bac14941a39dee1b420b5c00b018d056e501848680cf043c494810f00ce145c2a78938826704cc0634155812a1d749094147844e213209cd22704fa0c641c683cb0229040e4688e071119020e05580ad0d4606440ca827d0aba020c08181bd16ed04d672188868237151449640bb844e215a04ecdf323121d7a04dd3b30cbe482a033c0f500cd021600180c680cf254c2a589288067216c06381570066216c0338b6f16ae2df433d869b0fea1bcc438864d05e2081a033c54b0066216c33080c700ce2d445c48085013615546f685f681371984019885b00ce2d445c4867b0d361fb40428fed16d238b45c78541267a2e1a042cb691f062d7a033c0c710b6055a029cfe128820e8c3ea403380a600cc9cf88be80a7014c12782850b5e08e2029c76b191619dc34d87f70f163842019c5af00660a14022c697007d00ce34f885b1b1218a401987f50de616bc32384c101a900ce9cf8106806316bc01f4029813a027c06880d3233d005628b84c68007001403b84d30a360054019851709e606fc0018691006239c4640851502aa1054014403180061a4400a8077006606fc28d84d309e6453442c85170a32006400286730062014c31384d70b3a131c6aa91c719ca5164022811700ce3b8410c8fad137626ba033c59d0c4e005c15085c30bea13ec90b80fa80a7005403b803303c2000c34881bf0a36134c27985170a3200640028029291608bc20f815b12ce42b430282ac80631464018400380ee145c28c80190ce6157c37184d3006613cc03b8015153e070c3128f450ce6157c8a685170a32001420184c7000622d4301896b1da5000e0198517002a01dc0df84c70ce6157c2018625238e134c2798a9f03863d148a68019000a0a8430f861b07ea000c2e18066806700cc28b81310a32134c03b8015153e006433986250abe06f403d827d15061b8c04f911d03de0ee2019c157002a13c428b807709a62a7c04281310a32006400286730c4a157c0de8a57098e026c05d8033008a180c35d85030a0213ec361891900a600d2019c4f10c4a19cc04283f90065026e098851909a601dc00a8a9f000a19cc2d185c7006a0c6c9c28602808b001403b84d30ce61a44672831b042625e2019c6250a2e146400a84c70fc63acc27d8603242e0a22018c51b000a0da200ac1b109a613cc00a84150876007c01885170a3600149f780190ce600cc348896703b610840cc857f01be3f0410e40338136145c00a84c700ee146c26984f3003e10ec0198157085214640028019008a07bc0d9811b05ea04e48048257170a3b8a08dc1470571026e26984f3002a10ec521404582c201246938d251dc205ac29a401582ae134c27985190a2e146c002809b0ce604d40228443098e00541198deb0b8616f408d873306d23394774825b00cf3adc9e2819e802b06cc00a404580ce01120a3c2af0d5642c40a3413589a613cc28c85170ce6068c2218605235204d20d1c627238d019e013806682ab146428b80190dc605520b6ce2f13b1055e28c8517003201dc33986e30abd019e26984f3088600a402291a90679006600280770ce6145c312815703ba006428d8963034605b49f7806717ce011414d81c329aa166407d406782da006428d85170c4a258c98d8673000a055c0ee868d09a604dc098806704961fcc13d87ca82db01dc00c851b0a2e18944b18673000a055c0ee84d3153e21140b6813100a6092a0b6c51b0a2e1a340b641a380ee006428d85170c4a258c98d8673000a055c0ee868d09a6068c54f8845020600d4098816d9ce24c5464081d30b6205b436a41a38c4a00644b1851b0ce600140ab81dd0a2e01dc26981c7034613ca0e3c1370262019c097824a834701dc00c851b0a2e18944b1931b0ce600140ab81dd0d1a01140e184210862046c18d8deb04f6458200cc517003205ce3398efe82af189403b81570db6258c502415784fa189403b81731ffa055c913838d0cd21b020abc173267a040c28b84c702ae1b9c01385fb000a146c1b5931b050a06440d1866903a21d2403d8a3d082e40140558890834705cc0ca80770a36145c98d86251ffa1a342698673102202b48d481d882e709f437381570c4a145c00284d30ce61d0c28d836b038e131c0e781ff1f36250c4d283d902e618740d180d5291634e20ffc6730d1a134c80c8669063240b403d8e5909e5073e03b80050a361b9c0e381cf04fa189434692271b0a0e34802856712cd073e13e8f13244e0e3418c83cb02b5071e28d8f3d0b31055e03b86d70ce6157a09cc60506d23f12097d0ed057104961d58510820700cc029c6250b5a014a052c625047a0854029c27b01f500ae8d4823c80530ec427940198a3607fa002c01b06260c540028121003200a404f80350a2e) (ReplayFast.packedGroup 6 0x71e060904d0fde1fd43fb875d0ea21e2c0e383a121760f545b38629028f051ca2a41c78d2637441218e7504d1070e5f68bcd167619dc0dece75034900c634b80c1006106ce59d8c8f12ca2d720d1cf2d1f0e0dc47c741a185f6082c7cb416d9e623cbc2318e1482b73edc51d8fbe82af252415241558726550c1c440cb819603343bf4073877601cc37386b8829305247ee4135872e452a02fc05f0269051e1379186826b043c6898b7b197e046e17690ce80bf02ec5f1810f1a26035408d8c8700be39d41848a67063a1dc42a687f7049a1a6a02fc05f01a9046e06a810d8ce21b6c04b4105a1663f0c61341039cea3f0a070d36126b22db206bcd6b0a9634da05dcb2b021e35d405d8d732996303a05dc10f1aea1a7c3f790530176035c1119025181d035e08780171ae902ee635810f1aea035c05d801681af33ac595810f065235d205dc223021e35d434f87ef20a6303c85980c1195d02d61cb86dc813701dc0e140959132114c1458f46812704bc40f4091833e3c4435d408f948228047378a1480e33374671879d19bd01064ec807113d6188c020407387760e6c36d848304fa37ec1b980ab071a076c7e3407193b216bc020862513262ffc0f382eb021a274a020c041138e154c2a5854f12fa27a403889e0808301044f380730a862782039c04113ce150428b89e8808301044f7800b02d90106039804103fa48640b6407392fa3c0c2a8851713c101064c489d9074a0bc485d87890de6531c020406797f228b40518b488037006c3f781bc8037024404780670136088c04a809300e629d48268311003624f2039c09b044602440498095011e019c03983dd0b2a1a8c05d869c81271dec0398093016a035c09a888881af02d4047877b00ce381c7f488aa816b026c11180950122023c3bd8067209a02d470388e90032236205ac005112d026e0478067013602448298067016a035c4438105273a231206bc08f1fd2019a05dc09100ce19ec0d18003117102d6048808f20a6019c53a904d0d363f94454409b81361a6a04ac54301221dec03983dd00ce16542a7815a81231d740398091012a02d406b80e110ea02ec44b40e18446019c00b854f0235035e047877b0eba019c0aa88651c0e24fc435869b090e19ec2d2927710cd02d6909808f20a6019c070886481371dec8298093012a19441bc831d1111023e0ab808f0eba01cc048809524262192047c08f0ef6381c05a905301ae21ac04d9025000a22aa04dc77b1c0e023c0338223002e026c115884881af1dec3ae8067012202546f981471cea026a047c0b520a61d74048809502ae035c04782230646048491782950205023e06b815700ce02d43ae8091012a005c2ca808f034237cc081c8730a8a21e2047c397011e48bc0cc8f0d026e04c46c58d970069035e0ab807300ce02d43ae83dd011e024404a84290366005c2ca8397020637cc43980d90a8a121c43c854b0b4a06647868ded10fa35f46c580d72802002c41d41b3a0a61d741118861204a49dc0a38866834722f42a3882682af02d403983dd02ad06864918545128104167418223063a0c140b483d8816b02d448b80b5020a150c3bd807307ba246c4498e070aa22354351883082b7246c35188d51c0e224a082c10510e5055691680728237040c3ae8073012202544398df311b6210a082c09102aa01ca081c75d00e6024404a8104816b02d40814105a4262202081c54f0ef6414c3ae8067011e24d400b8223028e21d444b90251c0e22e40d088d8816b1fb47f6877b0eba01cc0338091012a153c0818661018e22e405a8fe11e9e1adc46c8629020a21d414a822910ad041603983dd0c4a09f41b986a30345040e2a78103016a031a081c54f0fee1e2c3bd8073012602541bb88d90236154c5288834816b24f4005811a813b0014063407380ce01cc34f409b9146381c47140738fde1dec04e80670206216c082807302ee1b6c1428df10732228c70388e3077609f405a40738fde0414033885b0fda3fb43bd8073118a257433d81b311c609f40ad83a10136252c2a5892282b71af476b815a8367024c04a837a82b718a4a6e848680e704143f68fed036618a40398887115207dc444802702b501ce08287ef038e414c0478e8300e6088c97e83d8838f1dec703905300ce22ac73a9024838709f410141b38b3e019c42d8105050a1fbc6f8877b0386549c0d941c38126025444388a913ca0dec44441b38fde1dec70381b3038615340e341c3a41a070a0e3c9e5105506ce4f2814a828f024404a8294820b019c42d81051102219c00b87ef20a6088c8128864820b1fbc3ae809501220a54111806710b6165400b89230a9607cc4a5410380ce1fbc3ae809d012202540818105273e06cc42141058fde0274081877b020a051c06087ef038e000c3bd8e0711b21dec703854f11a9071e00188970a9e224a0a3c09d0fde040c3bd81050182051c412854d0aa2041c1a48896828f019c70394cb10910416033810510d6381c43241038fde051c3ae8091012a040c42181c7036621920e3d5271b9a041a0adc8930aa62092081c7ef028e1dec703815b01821dec703875d1092071c43582270205071e0e3862b090e1a4c311877b1c0e023c0e1882b0aa223641a48b930296150446e41c78ef6381c424862300ce4cdc43581c31056154400288d88387))))) (q (q (q (ReplayFast.packedGroup 6 0x92204bc573012e07bc05a88370db60f0471d86d30cc615e47e340b588e623ec39440979256216c04b800b23b1025e0b580170ce21b6c04b86db016a48bc2e28a311ad902d628d80b509e2211a05ad1ab02ee1b6c2e085c31462528c91740b18446062a046c205020d01ee0c18baa80e3041c2a58bf680c72b148598aea80bf0eac3c583e080a313cc26b808c801b29e406381ff00a2337c479800d19c61b64058846f0efd00365e8805f073a0034670869f0fea1bcc3f7877b00a2337c479940d19b21a8c63c8965044602041378277240e061c519877e80bf2dac0068ce10d3e1fd43799367197a531c665405180a218ac671862900c501460388cdd00be33840288627028a031a028cb6b00a231e4579935f03ba1f72028c1ff00be33840288ce300e233742e7831100f62dac311859f15e6063c9af87db1fda3b5c1d0841b17a2089c11f80c7016a12b203dc1ff0622017c670868900e233742cf807a80bf014467181ff064a23bc34f83d50fea0e8437980d906de0c4402f920b16d5017e78c81cd0276354416082ef091e017c1d940d980a231e4671807119ba2f444b282230b9e4122028c00d19c219e40068ce100a2194c34f87ef20a62f440388cdd0b9e3f34824405180a21e3c10381ff0d3e1fbc8298bd115e609848598a7518f101c60ff83250b2e2f440968ce10d3e19e48709133273e1fd4379807100a2192432380ef0f7a0afc815407180e2338c5e881ff025a33849cf8b6b01b210a434f87ed0fde19e42cb862914ea31e488c8180825b01c46718bd103fe04b43148e25078e31e4184945115e504b60388ce303fe2bcc09f81d114ea2daa038c5af0b9e1adc0b6812d00e22bca0b6c67d0c5649e43e88af2825b18ac096816d0c8d04b6315812d0c9205b63ee87c517a23f2c579412d891e07340ff867d0c560c9447782c101de04b43c09065076608243b781db07c6385c3e787c517a208b47e5816c83b707fc19287bd03b5082633e862b0b2e1f243e689250f7a17520b2c62b0b2e0c9434f80511e3204ec87083d50fea1ef43e686f30e8a39746a8848d01de05920ffc1d3001a33820e9cc3317a20c1c0ff8cdf0d2e074a0ffccbd18660034670867b199612ec3d581ff040f4d9c5b541ff840e337465e800d19c230cc33d8ccb09761eac1728a6b1fea088c330820919c61a6c3f68fed03fe15544cc9426840f00341038ce0841300346708c330cf61a6c3f687730fde1dec8298bd1060e08241d0933304861484137919118f21b9c5b592f315e5082616580c6840f005c1118c331f862f420ffc64b0d7e18a4a278f0683bb414c9ee8bd083b742cc5e841d395e6514466e85cf19c2180c49f87ef20a60c74111891e83a32f443e98c78839f038c8714031872e06641ed86e480231a5c0088030838f163c3f1407b872a19c413e8a8300f6426c63841c3a166292a0d7c66b060a20b427941a1a14e4aac2e54171846a005a02fc781025900b6338822302161f7c3af8697050a188c2cf8147031606840b8805f21c6038c301802d0c6a2bdc8a5829f1c090686111810b0ebe1f7c0c582850446051c3118671021620140d781c328aa18a43178c4915fa06846608311072e41620e1c2850446051c0d786230ce2438c02e81c3038e34541f841c78a2e27ea0e1cc4903420e5c8eb41af818e06bc87191ab151106be111810b0fbe515431486471dc6067a0d0cafd12ca2b720b8c2850d1e05c47be800b11a6031a0b8c59f0c46088c0b8800b1a2a031a0b8cfef01f5051e2b5810b0c521d7c0a3405f80be130434f87f50de6191c3148d89259e4d6c142854b0411017e14280170b021a3c35b8541018e234c02f41418ce2050200dc01b151d05b600d946a82cb006c742414f803644ba0a6c01b212d04b600d871881ff006c84340f380361d8a073c19f044e2faa053c21b21ee03fc88740318622429484186f7002e00c434980c105f60c441a883a1214a420c2ce85c30a163fc405381711c61029e0b28b7505e22ac2008c69301820c44a7d85e50bc2181417d81a10062029c00881c2814f181400b80f2802316bc2f085e504a653ec34980c1062247f483790ab12ee053c11b8c3710be00dc02a8c4728aa039c0088e3d1c7e102c2748485035e176c21b401181ce1f8c0b68fb109d212140d780a70e121c7c3c88437002204b40ae814c82db0b0c18883250936118c0e38347070a3c240b6815f08d5071e3f1889d06a5070e83781c683430c440e9908281e718140d080c112b60bec0e780c10bca3e4c12181d1074203cc0e18bdb07be4df43c384650e9e09aa079c3a10bca1a4c06083111b76218c07981c709760cbc7a341d18c0a0c4434983531b7616749e941cf85f6256c01f8311039e07420e9cf330a124c1a0e8c95b16e61a4c188835107420f7c3c486f3298e2e320e7c8851f2e1a4c33882530bca071c7a3811d188a2e5c2a7832e838f47f44bb814f1c61070e4ad82fb0386089c12985e51e8e51dc4bb8e308387256c01f82fb0386173c3018f96838719c418885350b3a429418893d2806300c40d0cbeb17021a4c060819f05f6082c1138f47034217e466381c30c52071c1379454838f089c7ee8d070ebe0e843a78dd104864f7a0e1c2711f320e841be8dd0806303040188161038600c40b080c1033e082c0e38b831992089c085878721a5) (ReplayFast.packedGroup 6 0x111a05cc0590e2d02b633880b90cde181405640bf8a3e031a05cc0c9017e31d435786b11d4643bc32d93f512ea560c05c40bfa1de19bc1b286710ce608e46d4815914e602fc01293a3017a0eac6e540c98cb2197c33780c905aa0b4c9fc40c9a386205c05cc66f0ce219cc01c86051bbe3634233843f1bad02b61ff8dd28157377c6c680392a0a45b42338dd680eb18ac33e92d4807300e407a851d0071012605580ad150a0c441e29227150606543b24039817200e40b0804901960d32024c0b900720584024819f299628441a480c8809302e401c80d5009201d45f68bcd1c6a17a203ac0b90072032c0b040498072058405c80e700ea012448240758c4a03e41ba8553273e2f7a024c0b90d3e1fdc3c581610a4a01241ba939f1c222f32024c0d500920c4413e9227072a48240a9827d0c6e467c2ca807508ea46ac221810881f3282c9cf8a1e81cf00e405c80490a2e0c4434f87f70f160584073800d17c24e7c9ce89df16f1039e188869f0fee1e2c0b085432432155c65f939f273a277c5bd40cba996063201cc0b900721a7c3fa86f30fde1d7400b8223033e02d69af80fd266901ee1138146807302e473a80b90072167c03d80cb01ce2e0c33b819f0d3e1fdc3c587ef20a60c740d9830501822d9c15390bb048602d2073c0b90d3e1fbc82980251ace005a01cc07b019602e42cf81710d3e1fbc829950d0ce2005c11182330071032e59d807b000a032665d8be080f7032405c80cb00f6046c5a7407b817216bc065807b01b7006401240cb8172005c111867b01920694064819f01723fa43fb878b0746005c1118fc31676036c5de40c9831a02e42d780cb1fd2032407381031799039e3f68fed0fde1dec05c809701ce03be73f8fc281cf2cec5f680db177a06d40fb40db804e3402065c07b012e30ba064c1d71fd218a43f794550eba414c13792d3266a39fc5e640b997d602e40648a6d0006134205cccff019229b405c8cc7170238443c290530a9615142688d1b1a2613ac64680e7216503262a882251a1502e605c8a6d019202e419940c98aa2342a05cc1f31cd102d61d080c8815f188c2cf86972092180c0e740a9862e365a052cf0d1b162a2a04ac3970352025c34b82850c4a009c351827d0dce01bc1c882b7251a17f41b28a431f163ab400382c5041a1c34722804f014901be1cb8099015602b409c81950322045201cc31d060a2a42012c0c700de025c01280390db208042b78c850d2e17ecaa4406f804a00e41ce806503da428a032c0cb079900e6012800b012e1a3403780b505b21a6c3f79053012a02bc054806500724092054c6d9001602a204ac6d9001630d445b8b5480cb002c04a809705b21a6c3f79053020a16bc3fb878b0fda1dcc3bd87c1025602e45b18b6d0746019205cc7ef20a6002c36c88b71cf502d62a180afa37a0e840378321012e074c6308882812b19c4311813480df4e8404a806f0d3e1fbc829800b002e088c01690b316c1025634f86d90016025c34680950a8602a644a8bd2812b1a34740800c80df025c02240258016091c03785950446002c9d0802480df002c34f87ef20a6165411181c322b50196a20806f1e3640ea01cca770a9e150c1168b86804b3f0c62d4013860e0522004c6db00121a2c7d585a50b6a532431a86cf0776004c337802509f63eca012c6eb04be00e2009c0090c6a4a940548097002607bc8fa40138c6a4a94009400f9132025454b8e9e8013003c012800900ca025c36d8dd30222024611c80b880cb009400785fc8013009400785fd07de25341fd83ef00120d6c0f281f504ba3f1a004c63b004a0da4495828d0c7a18ec01283691256075458083fb07fe003c2c4800904724a64521895702fe1894097803500ba02d2004c63d0c7600941b4892b03aa2c0400783fb07fe025c03283bf02b23f1c74b8f5f01f207bc7ed82411eb64a3c0044025801e1b6c3418d19004a05bc1dd951d07924c242f3832d0fb21b3c4258fc71c3216241b086a500e603e427f82391eb6079c06a84fb01223b8c2228eeb036e3982012c683001e1b6c012835d0d4d0096012863d1a3218ec341800f107a51e44258fc71c3207e407c80af07de1a947c080ef1eb613ec0488519087d02be341800f0db61a9a012c683001e1b6c71283ef0d4d003e36d8671001e02bc71283eb004902bea86800f0b3e188c0bb80af1cc60eec352891f01c6438c0aa40af801e3464341863d1fce07bc0bb86230ce21b6c35a945907f63e042cf86230ce235b427a84ff047652646b0834f0259003e05784c70b3e188c04b86db0a6a3b84301891f0b8e2e544b7800f0c76295406d81730a51036e2cf862301c6247c3388a631f2a036a057d50d0219025e0578177012d04360fc8012812f1a340578671012e1b6c00b810d0266188c2cf8f7f084601fc802866d28e61b2c70f4133aa5a025c2eb8097015e005c086839b20de3fbc8fe81331256085c06383db1a8104ce09f8097021a02bc00b91fd073604cc73e413f812e02bc00b810d23fa41bc1cd868d0ce21a5c1b4844b27da031c1ed84d325b904b603f8c82821b043405740d9a1c603ea057ca1101b2031c00180ae81b307cc05740b589f63c3a057c097015e362406c40af816a525c2ca80af01df25dc52192a71daa3c3a05ac635223202d206cc85b198902d604b94c910b6)) (q (ReplayFast.packedGroup 6 0x2842032c85b145201942a88c0080cb216c56186970c0a146c030c0390d2e0da40788e490545016e600904118bd015e1cb862504fa2a140248a2f056d00b6087802c807715744e0803a806f0e9401b8f20805b02e402d8061005a2b540818abe805b02e4030805b005a019461a8fe90fde414c01680b900ae2f4c9698b6d004e005c11180bc80cb02e4030805b00ca02ec00b822300f619ec7e182a70486091408f8c0a80f7006c02b80b9002e088c3118bb102161d7c3ef818b16aa0e748a58c5103f6319a032c2f10172018402d8057209a1fbc3fa87f70eba1bcc3c590d100ca309c0138b550316089c5d8406585e21e0c05c406180b600b403d80e100c2019459340618036015c016807b01c20e7480d862526c202e402d803305b2452c34d80bb0fde1fd43f687f70ef61f347f687730f16025461a8af50f42018405885a50c520f5448e83a118f6399401d409585e22b547a78e4f0c52014c065407b803602e402d807b00660b6402b878f0d3618a43fb878b012a0e74312914b017604ec05890d10192032e572944f1651032600d80b90c4a015c019839d229602ec09d82d90f1e18a4a6580c9289e302a064c0b900660b6434d87f70f1643449cc8c268163006c312805700b602e4019839d229602ec0168af519d2513c63d94d917a50256016803e80f7016c0168b27007e019663480b91fd21fdc3c587ed0ee61fbc3bd867b005a339c1428065195a1bd4029406580ae31a40168ce70172025402f80ba80b7015c016807b073a406c02d80b90d3e1fdc3c580b119ce2c9c17883df07422a1465683a50176019406b40b180ae01ec05c869f0fde414c0138017044602c405ec02d17a642cc63d40b181721a7c3f79053002e088c05e82f1016102f655f90b315c902c686780b880f701ec55380b90d3e1fdc3c5802d25c62db203dc02d007e02e434f87f50de61fbc3ae807b0162005a03dc02d007e02e45e9807b15e9016e01685af007e016c05e80c90456456a064cb0f0a9e2c6a02dc5af01721a7c3fa86f30ea200b401f862500b603245e98c0b157e1a4c2d282f126a209a431482431f5e1862064d39d0171016e87080b8805b016c05c802d0b5e284202dc01b00ae4ecc042402d81ce015c064860d019602e402d802d16c603040778b54805b032406580570c1a02e404b805b017641343f787f50eba1bcc00b8103044600b405a8ad480b700e405c805b157e39b45a040e78172025c05d80c90196039c82687f50de61fbc3ae801704462afc05a8b4081d73fbc2cf862301f649b40bc83bc81cf032405c8097017639d44b240cb8172015c00b8223012e02ec013860d01962594a0240cb820e152c5f840c980ae07cc696406da09a1fbc3bd891d00da52ca05ec00300ad02e64668d6e816716bc022405d845a18ca02bc05700b902b600280ab818e028600d93b280d708ac035406d8c5202ca030cc350f4233a202ec81d1a52154c53e403d864a198400c8a5d0cf600f4006812917ad011ea6d85a52a0100f633d869b0fde414c5eb88a70a36271200cc01903563f0a00cc67b0d361fdc3c583e5064a00f43308c1d004a2b0c1748019168900f61d583250cc219ec34d87f70f160f7c01e821f13fd00f61d5855321762c4a01dc27d0c4a0e541c6833d0106165201bc67707aa3c744b286f10c62011c143823080030504000401ba9fe0ed405686710cde00dc337803b0ce2006c064803d0c0a377a01ec0390ce219bc30294f2806f18146e3401b8cde19c4065866f003619c401b86051b6d00de02e866f00360184036803d0b9e00ec33894f120f21be484e80370c0a377c075827522a6375a036c5cf003600ec6c18da51b5a10643228dab1b5e177c6d8406180c201b46c182651b4901b6133806c80c302b46c38da704c636ca02ec03b015a19c433785fd1b8e377c32280ab1bc5006e01d80ad0ce21ac433786af0486006c2fe928f1b1a371c6ef805d00c236bc158826702b22ab4555864504a1018605686710d621abc10780b880bb19c41428239015a371c6d782871b7100de01d86710cde1814a82401b8cde19c400d803b0c0a00da00dc01b007617942f68ddf0c8a378a01bd5050071006e2e7803b015a1ac43578dc71b8a361c2f285e101da37046e48465006e01746c880610562520c6dd84b5067e36f46cf82cf0392006c37680f31b7d0186056803b0b9e361c6e385e51b8217846e48dc500ba364401b8da71f4e19c432d866f0ce61abc0ac8025017a36ec0308dbf2a9e1862030c06101da02b4337815123da1e640ae836906760cfc3188dbd1b3e07240a6405d815a371c6e280371b4e19c4358866f0d5e02840734037815a19c4337805d0e2e0aa411c8dbf006e364414282aa81e7553c6e1405d80ba1c5a075cdaf015a19c4358866f0d5e039e15c80d5807e28440ac403b807602b4338866f0ce603243028dc71b5e099c06a842b1bad03563388673087d032e3028d8c819353ec6c6403b819200ea05cc779047100ee01c94fb007653fca7d80ad0ce21ac435784a11b1a371c03080eb0472290c142845f0b9e13ec2818de11b46072c05c85ed1b6e099406584951bba03dc30a82b481970afc07f80f3064a0f7492940b9839602b46e380eb00c2196c32c86b10d521abc6f185f30586127405c814f032e40840af82fe8193017433886731486) (q (ReplayFast.packedGroup 6 0x3ea08ccb3d179e2efc68e8bfa80db16bc192885b0cc21a5c08c832510b619ec34b803f0d360a1431287ef0fda1fdc3e2877b0ee61e2c09287010266088c492805317b201b45ee4133864a1a5c42d8701061e19ec34d87f70f161fb43b987f50f9a1fbc3bd862506ca0f4c7e78bdd175224743d083310c522f64121813529b9049633d832510b61a6c3f7805f00d62eea02fcfe90fe20c94330885b0d2e00fc092839d00bd0496192869707ba0d941e9867b0d3634843f78aed1796050c65c405f864a1a5c1ee83650fbe189433d85fd0d361fdc099812500be04dca41808080bf017c576822b197104de19283dd06ca0f4c5e58ab50756020409ac39f203e09dc40b4125864a0f741e98f4d1f860492099c67b0d361fbc3e283250d2e0f741b283d3100a1f7c1118fc3178e2f2c5df8ab51fea16cc1d582f10c9a12042c288c71d4904be33d8803100a20243bd87750f164c3c029412d805a151453b915b0a86532c586412b87ba00fa08dd38f023635da094c5450059047e0cc827d0d4644740f782f70771046e6a4854f0a2e358a08cc39d007d0456037833c80a3199c3138051004501fe005802c8037006c03f411380360802088c01b0231043600d855e8213006c80141058036354a07fc01b10f503f600d93d281f3006c62440f78036358207ac01b082503ce00d8c3a81df006c8a540ed8036533a074c01b26b9039e00d893281af006c6f240cb80362322064c01b125d02fe00d90188173006c35a4095803619b203ec01b0b1e071c2e18eb680c3018406340798072171c759815b0b4216748e240618a3e00bc03280330d2e00e405c807d214e0da404a806100f2032429486e1017e1acc2e287e11d66056c72b93c4817f088c05f40c98d2e00cc032802f00fa0da404a806100f202e411185c10a5202fe00d855118923f0c4b640798036429c01c8079024e39146fa85bb0c061a4408940618036019403e90a70d2e0da401c80b9005e088c01980f100c21a7c03c85c10fea1d44294826d017e3124175813d12d237d204ac06500fa1a5c1b48039005e088c01980950fea1d4406480f100c201e42e0826d017e0bac59f40c98d2e00bc01c807d012a1fd43a88065214e0da405c82230066032c03c826d1c8a170429481f3027a37d409180bf05d6283a03ec0b9005e019401980c904463bc47e1827300f903260178abc817300bc0128065044600cc05c82850d3e03243f787ed0fee079c3bd8fed0ee61e2c06b8ab315922adc33d8f4f1c9e014c31480e593ca2ad206bc69f0fde035c070c12713463e9206bcfc315a5032e7e189ac819300e401980650172188c34b802f004a0dac111869f0fde1fd482987510de602fc03c80f1216607f44f28629107203a205fc01b214e088c01c8e4504da14a42e1860300ee071c2c785df1c82191472340b9805e00940328223017e003405c80c90a9e2f3a064cfa51f86049c4d340bf805e009434f87f50de61fbc829875d00ca088c019818b017e2e644ca8b4b1ea62d6a05fc02f0d3e1fbc3ae87f50de60194111803303161fdc3c580bf16a62cdc7788127131902fe7e183ab21762a6205ec51b01c900be28b802f00ca088c68840a5803641bc11b86030426397a017c51b003600cc03286970072000c017860d098e02942e180bd0422084c85383691aba515475b844917724752052c01b006600bc30684c7012e188c2cf950d00ca1a5c01c833506d204dc098804d0fc6140c27b84fb1dd21404109831b014a1fcc0b390050d9100be00d80030066167ca86806504461a5c01c836b0a2e131c01783350d3e04dc098804d0fde1f8c8298ee90a02084c18d81af014a4c8a017c4c706d6188c2cf8039087610f42e180bd005e084410990a71aba515407d8f511d6e12ac0ba40bd887a08da04ac025209a15a434d4065802e00ca02dcacd034a2a6a01dc1a5156100ce01e80330072198402d869700ca032421f80cb007610bc2a78543017a00b201dc039007a032c82687ed1fda1fbc3bd87c50cee016c0328025012a035c05f8baf1176313c31288e7273a06e4111803b1849035e0658f650129032e032803d0192016c01280950cc21a7c3f787f70ef61e2c0658c65180e34cc9cf939d0a8a2e64111802d0c4a0e743518fcf1951032e829854f18b2276c7a98bfa819300f401981ed0cc102fe0128baf18ca1dac5a94095807a00cc28b8039007a016c006842f0066025400586610d2e10fc2a78cd70a3e02f6005836b24320f4c7928fa8817319dc33d8c3c812b016c016940f00cb00f428b8032807b00f402d8044807b016c0328095007a28fc28b854d18d90256001806580b6019401e87b480cb0194006854f19a101960128065176a3d9460e4065808a0094312839d00ca30e405e87ef0fee414c3bd878b15020f7c11182e5056209bc8c88c2b00be32e2032c025017a1fdc0328c5f00be3592032c6a30161016e03280b9012a216c04b80bd0fde414c02d80bb83e6031a02dc96100b641043b640958a2e216c69680650a2e02543e0885b1a3d025604b885b0172145c05e87ed012a048491780bb07364d5c0cc8d7910b6330c0d68d1e817b41344f140bb89aa16548c18a228173146c05f40958142025442d91d8812b028404a851b015502c62a1802c812b1a5c001852880cb216c032897100f7006c1cd86e10abe) (ReplayFast.packedGroup 6 0x460088053007a007c1908011003a00440158005025900de0298545192d00ae008801f006e0c44a958625062a0c4c182866b0d3e1fdc3c587ef20a6002c064803b063a088c2ca811306860714015403b80a630745eb8739178d00ae1ce831d0446076200fc037062a0c4c18883050cd61a7c3f7877b002216940298697018e47646968cc300ae00ac00f8625073a3ff402f86e304de38dc1bc8187153d00de2d280e719ca0044096401f8022007634b8a11007d00462d286972a1a188c031869316fe0074190801700763394074809501ce37ac47280fb206e438c00f81250022030401b403b802e018c00e83212a1a1694189803b1b9e08dc22d8077009e147c00b80390c461a5c0d0836d00f9013e0318313002e0074190803b2a4e08da01dc311060a005c11180390d3e1fdc3c587f50de61fbc829875d16fe145c0b8803b0c1a363c18e82468077005c111800b063a02d408c81631671007e2d2863904aa3cd200ed50d00c62dfc00e884708a2031a00ec017007600748d580c6803b005c01d804f046a007c00e85c30c46018c34985a5005a40dc07d806924ee0b744834069898e00e43f1800b0d2e14a41ad82fb1c66150c68b403b802e188c03185a5013a019401d80d880cb3fbc00b4063805e018202dc1fd216603c201dc5bb20de3fbc06b40319cfe259200cc02514ea00ba005c0310032002c0b4803a80a30014017403b807600b2005c031002e0064005858100b60144544405b8532002a028c19900c900ee2a0800a8063002c02989f28033014c00c89f30015006600b82230032002c34f87ef20a642cc1104019a826002e00c80310016154c55d400b80161654111869f0fde414c19181230aa6079c2928b108063002c28b89fc80330fc4005c0530d2e00c400c803b15f200fc5898545005a002c59a85130d462ba201dc01900f600c200cc0310c1a00c401d8627002e08d400c80cb00a2163413c4051805a00ec00c839d0c4e005c11a823304463a8c34f87ef20a615142a18cf5161a0c8c09080508033005c111806d00760e740188627002e3a8c00c869700b6189c8bd856123d237ac301842480b7005c1198627073a3a8c11a84e30d2e1674079851f0072116c1b6873300f900ee01880190d3e1fbc8298017044600ec2ce805b00da002c0738305063a2adc56481851531016e2ce921924ee01a201dc031002e006434f87f50de600ec03281992742016a01dc01704461a7c3f7905300c601b4005803b208901b634f87ef20a600b42a28cf521662b82032c39707b640c202dc02d20b615145518af117222c5201bc51f06d900c601b8053165a041c34f87ef20a6005c111808d064604840188a88806f21740298b2d020e1a7c3f79053002e088c1198235011a0c8c0908051018d00660298019007a00dc4f880370206244a01bcabb02062b4200cc01900a600dc083806d165900de029860d0079006600c806500b600643118037073a009c00b8223010200bc07786871a1a09bc39e80ab15662e9c56540ab9e2a3f0c55a80ab025e07da01bc05b003200bc01280371592040c56d403780a63d9455980b1006e2b2a058c169146d02ae314903b01c9020600c817d00db040c56b405b8032016c032cab702062b3202dc01900da00bc0128adb0cee0194111805a80db19ec08181bd153100660298697165a2b6401f805315f2006408986d91eca2cd201dc69f0fda3fb43fa86f30076249c315934f153900ee33c803a80d300b448693a480bf18941588101056d015e015824e80a7014c05980030cc204cc029c08100ae198405980250c4a00a409a806900ae216c0298c31004a01b45784053810201a402b8661016600943128029073a0a1402f8c590cf61a6c3f787ed0fee1f143bd87730f1602ac64e80531bb23f3a055c11f1a79017e04080570cc202cc0128625005204d482687f70f161fb43b987ef0ef601a402b805f27ce308a02fc05710b601a47928f150f1619dc0598025050a16bc029805e810301a402b80b310b6009414281d3189e34cc33d904d275e18ac3f787ed0fee18a4697877b0ee61e2ca278053192101a602b866101660094312802900d2047c09440698a9e04da02bc0570a9e0094059862500521a5c055808100ae1a7c3f79053027204f42a88a47073a01a41828bbf063e049c08289b280d302cc3128029027a154452380b102ca32642d280b3073a31dc31280290d3e1fd4379869701721b8c0a08a33027e18a403482770efd05062d28693012a31dc0c9873f23e218a409fd35115c104f605986250d3e1fb47f687ef0f8a2a1413e83a10b0a150c016811f10fe165209cc02501661894014808100ae32742a88a7b026b047c05840ab815602ca040c0b30c4a020406480c68103015c34f87ef20a60094040854f17f642cc1158b188103015c2a780250166189401480570d3e1fb47f687f50de61fbc82980c70a8600b42898a79073a05946698139010204d413b92f90c5247c4239877e8273088c8598bce826b1554059839d0d3e1fd43798081133209dc8634057826a04dc059951f004a1a7c3f68fed0fde1f1402b811f234904de09b94cb15c602cc01280c70142003409b94cb0a262c8a09bc0b30d3e009406380a1001a1fdc3c58c0727ce2f0209ac59504464e746514133800a02ce2d78a110165049600e801f0506)))) (q (q (ReplayFast.packedGroup 6 0x4e01b805f015e09bc01b8043045a150404380130079010e0038039006d00961cb80ef000e258c01b8025007315040284025872e03bc4b18025004e00e42a08036807302b401e8e6f00a900de1cb941f0192004406d80a9153e035c6fb4025800e258c1cb80ef004a041c03182ed0072447a013c39701de4b6c07280c8802f0e5c07780c6800f005c0138285072e06a431286e7022a29d413e806f02ae17f494c807306ca001c7c58ead058a0834386804b1c89005e04280a1009e06440ca8037002e044c02183c30092431c1c840438c4a00849d19127008500de04285172416021402783110192028402e880506e618a42a18037001a3d3c02b405da07202140588305009e02847e686250042020c19e404f810a145c02e8545009d017602e8061813200b202ec0850142077a021c0431229013e2a18080805f0324070401f81ba0334069880e803b0284056804f012e02bc056859701aa249400e87c30f7e1d4c319802500c20d04a96802e803b02bc00f8e890039013e05780970c524464315802f00ba013a04bc1f3012e149c04940978a2e07cc28e809681cb15042a280688037006c1854039898200e2071c52b034d00b629d802c81c314f401640db8a7e00b206cc4730059035e23a802c8197158c01640c9833200b205ac4e10059026626d802c8093026402440b3862a0442058c09300e2153c058405b8a9e016a058c00300b5026e11380548127026c28b8092807700ec2a780368017002ca7340af8016046a048c00b0121019e0058066811f002c047404180160102056c00b0a6902ae005832e813b002c770409b8016293a04bc00b0335024e00591f4811b002c4aa4087801633ba040c00b1a6101f60058c5680f7002c5c6407180162fe2036c00b19a901a60058d4280cb002c549406380162f6a030c00b176d016e0058c0480af002c631405580162cba029c00b172d01460058b9c809f002c5d240458016221201ec00b18dd00ee0058d4e806f002c6b440338016326a018c00b194d00be0058c1e8057002c58b402580162d2200fc00b155d00760058ac68033002c5904017870a3d62008c4d50059002e0058025005e005c60380190d3e1fb47f687f50de600446018bc100562fbc3158927265200340f981068017002c00bc0510039002e018802f003e00ac00b8223003200440058965194a00dc0a5860d0066003201bc03100221a7c3fa86f3005e006400f8017044625946488e27194900c6017801f003a00ac00b8223004a006434f87ef20a6000c9df402f852e1a7c3f68fed003e00ac012801900221834017854f00d900be34f87ef20a6007c00b8223003200bc070805a805f00ac00f801d0c1a00941ce86250d2e041200fc0250032014c005869f0fde1fd43fb90530de61e2c00f803b005e00b40188d4b19e6058c01c4031803200440058053006232dc63f803385e204ea018c02b003a004402990b30a26088c6788f19027615541728998805f0094008869f0fda3fb400c8053006e15146a58d47124e334200fc69f0fea1bcc3f79053004a0064029824f0446007c65c90b31839007e00e80a100320044029802f006600c400f4033820e389c60c402f8032014c64b803117e9007600e8033005e00ac13986970066004434f87f50de61fbc829875d2092088c655801900160d9400380b500ae2d1c1228b368067007400c8025002241240758019004a004482483bd0b3e00cca86847501ad00ce31186970022167c30180e2804b1a5c04b802501b601a43478033007e188c2cf80171fde438c46980fa8067036c04b8697007e009400c802b199a05ea00cc02b0066009404b80110d2e0064017803f015e20ca019c02b072e004401e80330182548402286250d4609f4024839128fa31d43684045807a00cc0608044807b00ac1cb80110d2e188c2cf802700ca02bc3018b9b28aa038c1718d5a80570044027803d0056006402a402b805600bc002804e805701842ca82230056004434f87ef20a642cc0638f79193d00f6029803d009e0014031404b8096021c049406380a6253a015c053236e013c03180ad005501b65fb8bfb177e249c5e7406380da013c31280630022026c82482330b3e05c4015869f0fde1dec5bf807701fe0704182802d040615141378bfb177e4eec5e7406d809e0274015c02b089a01a6017802480c7036c02740558c4a026a015ca210022002c015884f29823bb2015c04f005605a40088595129218940058697051e2efc5e48007127e0d943fa83990de60424713810680571adc2ca8223009e1894008800b00a630645da8957005653041728bc7072209f480780550c863b1202fc541020d015e81290b31699013e008869700ae025c01f90490446002c02f810b0fbe1d7c027405f80ae0094008805f0a2e01c202fc6970022015c04b803f2092088c005893f0fde1fd43ae86f3009d015e2ca8223003a002c34f87f50de61fbc3ae8057016a11f202bc5950446017c0058965003a188c02b869f0fea1bcc3f7875d016a3f0c03185530a96284c07a8a0680c72d7c0608b5080bf002c34f87f50de61fbc3ae8595003a088c05a8a1680af002c008869f0fde1d7434b803f0fea1bcc8248223009f02d441f8a5909aa46a487194550c52192450482f10aa62da200fc14b003e32da015c24521ae24fa00fce27192d) (ReplayFast.packedGroup 5 0x18c00480af00420c843014011803e021c01f805105da008c072811d0c46167c028801506de004405a80d70d1a03da008c2ed0136023400a8e09018e00f421e80110025008e311859f011a01a400a836f04463dfc7048545018e00f400880d710de004a010c6230b3e01fc36c891f108e3dfc52980df0ada18ec397401f80fe007c2a2806c803f00fc00f859f05f60bb403f801506120dbc2a28543015600ac0408e0902923e84975807d04de0e8434783cf034602cc071401f80fe151403d40018d1a167c31180b7000100560038033007206fa003c0070125003e02d8070800b153c03640038006146428b809c8007005428d8519000a0da47e285190c0a146c28c800506d214640018517013a14da001c51b0a3200141b485190006146c02084d309e616e421e8517013a131c0028089043203f408b8a1a8007146428b809d098e134c01081310006007c02c800f014a3f12010c01f017a000e28c851b003e00142698627000640b402683690186180c2788078803f13c408e400f8a320ebc002c519003e003c34a800509a617ac05f8236803f003c269843d2442024a007c519000a145c00740098b5e04aa003c0090c46001a009c68f1b9e0252003c007005a150c01040078012001c0118013003e00842cf81950052134c4378ced0069008e011801320bd00260048024804f00f402a861300d60bac3ee829d09021932007c09d006d002602181bb01820da400380090bfa0242004c0090182003c00f80290322011c0f78990801f001c2d283970d560784007951d080e442c0f780a71419003e0f08691000e169402080c1072e0edc0f783f3001e216401389910472035422e8ebb01da022c70e84f902be3bca007c0070b4a005c1cb81b10ffe02a412b903d275a182c007404383e6009201ac03505023b1430f84ab061500e62a2807e802f001c00b807b0a2e00be2a78052802f031c0038045005e005a01bc605098e035411c8f5e805f001c01c4017872e03240088a9f072e032400b80a90bba437a016c0210a8a0202010c0c90041007e0168397017200bc06e902307ee07ac1c58a2b0cd61994334801f222e1862017c0dd20460e5c25384a907ee07ac1c58a2b1c3d00b600980430052009a010c013005a027c06280cf01a2034c010802f01f2394a016c397017200dc024802d0cd60e2c1c782db0efd00b62c3802c8093032c0304037872e02e40098043006e036401780db09623e72021c39704fe0e3c1c686692a0d00de371802783c2067200bc0b501ae036a009c013002d0096003803e8027009c1cb80ef12c600dc01294d50d1616944bf86350026534400f841d0615)) (q (ReplayFast.packedGroup 3 0x361d290bb003100260028007002e00040408071006601ec08986e326f2049c0f68040800f001c002c0050019001e007800700160e947d08008801700c42a78032801300642a7802a8003000c0f480010006031a000c6d9000201dc0864001802a00240088309002601a40288001015e1cec05694c9004d0006004801100261b6c311801b0006014403480650146002c000401b873602e2009c015012e42dc3b48013015a0074a96860d213e222c03f80150312023a009c09700fe0dbc345863508de0b2c2d294c907423a84137801b0c410046083801106420072008c0970c1a019c0018000801300541b78011020e) (q (ReplayFast.packedGroup 1 0x2ec04980010076001c004802f000e005c005800102261b8c00480050a9e01d405683a50162003c3c2800c801f18943bd919103e2078c13782e129b9) (ReplayFast.packedGroup 0 0x8780030126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34197 : (runProg 6 (evenMask 217) (s34197,get4 s34197 0) p34197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h80 h84 h90 h100 h102 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34197 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z808 80),(R Z4919 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1650,(R Z5376 u90 90),Z1650,Z1650⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6746 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z166,Z4231,Z166,Z166⟩,⟨(R u117 Z1067 117),Z5015,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z5519,Z1937,Z1937⟩,⟨(R u57 Z3033 57),(R Z6899 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4472 u100 100) u102 102),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5128 u84 84) u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z5662 u100 100) u102 102),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3357,Z7231,Z3357,Z3357⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R (R Z4756 u84 84) u100 100),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨Z1484,(R Z5256 u100 100),Z1484,Z1484⟩,⟨Z2454,Z5962,Z2454,Z2454⟩,⟨Z3611,Z7615,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4042,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z859,(R (R Z4941 u90 90) u102 102),Z859,Z859⟩,⟨(R u65 Z1701 65),(R Z5419 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6804 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z247,(R Z4288 u90 90),Z247,Z247⟩,⟨Z1108,(R (R Z5061 u84 84) u100 100),Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z5544,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u108 Z3107 108),Z6987,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z440,(R Z4528 u102 102),Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5155 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5696 u100 100),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3417,(R Z7290 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z646,(R Z4793 u90 90),Z646,Z646⟩,⟨Z1553,Z5301,Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6202,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,Z7713,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4126 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4964,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5444 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2869,(R Z6843 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z316 7),Z4342,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2047 56),(R Z5591 u100 100),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3246,(R Z7093 u52 52),Z3246,Z3246⟩⟩,⟨⟨(R Z491 u90 90),Z4627,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1376,(R Z5200 u90 90),Z1376,Z1376⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5733 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3498,(R Z7499 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z705,Z4828,Z705,Z705⟩,⟨Z1589,(R Z5330 u90 90),Z1589,Z1589⟩,⟨Z2599,Z6506,Z2599,Z2599⟩,⟨Z3760,(R Z7753 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,Z4990,Z971,Z971⟩,⟨Z1819,Z5468,Z1819,Z1819⟩,⟨(R u121 Z2955 121),(R Z6876 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4396,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R (R Z5104 u84 84) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z5615,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),Z7152,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4704,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1439,Z5225,Z1439,Z1439⟩,⟨(R u107 Z2428 107),Z5773,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3531,(R Z7568 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z787 80),Z4866,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5353 u90 90) u100 100),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2646,(R Z6702 u52 52),Z2646,Z2646⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z4924,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5390 u90 90),Z1659,Z1659⟩,⟨(R u117 Z2748 117),Z6753,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4259 u90 90),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1079,Z5030,Z1079,Z1079⟩,⟨Z1977,(R Z5525 u100 100),Z1977,Z1977⟩,⟨(R u121 Z3048 121),Z6918,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4490 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5136 u84 84) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2228 107),(R Z5667 u100 100),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3375,(R Z7249 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z609,(R Z4766 u84 84),Z609,Z609⟩,⟨(R Z1495 u125 125),(R Z5261 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z5990 u28 28),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3617,(R Z7641 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,(R Z4946 u90 90),Z877,Z877⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨Z2825,Z6813,Z2825,Z2825⟩⟩,⟨⟨Z270,(R Z4311 u90 90),Z270,Z270⟩,⟨Z1118,(R Z5066 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z5550,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),(R Z6994 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z459,(R Z4547 u102 102),Z459,Z459⟩,⟨Z1355,(R Z5167 u84 84),Z1355,Z1355⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5709 u102 102),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3427,(R Z7322 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z652,(R Z4801 u100 100),Z652,Z652⟩,⟨Z1559,(R Z5314 u90 90),Z1559,Z1559⟩,⟨(R u121 Z2548 121),(R Z6362 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,(R Z7733 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4135 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,Z4969,Z938,Z938⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5449 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6849,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4351,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5597 u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3256,(R Z7105 u52 52),Z3256,Z3256⟩⟩,⟨⟨Z514,Z4650,Z514,Z514⟩,⟨Z1385,(R Z5206 u90 90),Z1385,Z1385⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5741 u102 102),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3505,Z7515,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4838 u100 100) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,(R Z5335 u90 90),Z1594,Z1594⟩,⟨Z2608,Z6530,Z2608,Z2608⟩,⟨Z3780,(R Z7780 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4196,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4995 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5482,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4419,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,(R Z5109 u84 84),Z1193,Z1193⟩,⟨(R u46 Z2154 46),Z5627,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3321,Z7158,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z577 80),Z4734,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5236 u102 102),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2433 107),Z5788,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3563,(R Z7588 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u80 Z795 80),Z4887,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1634,(R (R Z5358 u90 90) u100 100),Z1634,Z1634⟩,⟨Z2655,Z6723,Z2655,Z2655⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3927 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4929,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1674 1),(R Z5397 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2757 117),Z6759,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4268 u90 90) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1099 u54 54),Z5037,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1987 7),(R Z5532 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6925,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4506 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R (R Z5141 u84 84) u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2234 107),(R Z5682 u100 100),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3382,Z7258,Z3382,Z3382⟩⟩,⟨⟨Z628,Z4774,Z628,Z628⟩,⟨(R Z1499 u125 125),Z5269,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6058,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3635,(R Z7689 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4079 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,Z4952,Z887,Z887⟩,⟨Z1729,(R Z5432 u102 102),Z1729,Z1729⟩,⟨(R u56 Z2834 56),(R Z6829 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4321 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1124,(R Z5072 u84 84),Z1124,Z1124⟩,⟨(R u71 Z2023 71),Z5566,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),Z7009,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z473,Z4562,Z473,Z473⟩,⟨(R Z1363 u28 28),(R Z5177 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z5715 u102 102),Z2332,Z2332⟩,⟨Z3436,(R Z7355 u28 28),Z3436,Z3436⟩⟩,⟨⟨(R u80 Z679 80),(R Z4814 u100 100),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1572,(R Z5319 u90 90),Z1572,Z1572⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6398,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3691,(R Z7741 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4144 u84 84) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z954,Z4977,Z954,Z954⟩,⟨Z1788,(R Z5456 u102 102),Z1788,Z1788⟩,⟨(R u57 Z2941 57),Z6860,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4371,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5091 u84 84) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z5602 u102 102),Z2083,Z2083⟩,⟨(R Z3260 u125 125),(R Z7130 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z519 u43 43),Z4666,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1389,(R Z5211 u102 102),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5761,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3512,(R Z7524 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4844 u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1600,(R Z5342 u90 90),Z1600,Z1600⟩,⟨Z2632,(R Z6550 u28 28),Z2632,Z2632⟩,⟨Z3787,(R Z7810 u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z141,(R Z4208 u100 100),Z141,Z141⟩,⟨Z1044,(R Z5002 u102 102),Z1044,Z1044⟩,⟨(R u117 Z1909 117),Z5493,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6890,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4431,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1200 56),(R (R Z5116 u84 84) u102 102),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u108 Z2177 108),Z5638,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3333,Z7181,Z3333,Z3333⟩⟩,⟨⟨(R u108 Z581 108),Z4738,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1461,Z5241,Z1461,Z1461⟩,⟨(R u107 Z2438 107),Z5822,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3570,(R Z7592 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4905 u84 84) u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1639,(R (R Z5365 u90 90) u102 102),Z1639,Z1639⟩,⟨Z2660,Z6735,Z2660,Z2660⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4004 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z4937 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R Z5403 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6774,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5057 u84 84) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5537 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6961 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4516 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5147 u84 84) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5688 u100 100),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3388,Z7273,Z3388,Z3388⟩⟩,⟨⟨Z635,(R (R Z4787 u90 90) u100 100),Z635,Z635⟩,⟨(R u126 Z1541 126),Z5276,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2515 57),Z6158,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,(R Z7696 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4956,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1738,Z5437,Z1738,Z1738⟩,⟨(R u117 Z2864 117),(R Z6837 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4331,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1128,Z1128⟩,⟨(R u56 Z2036 56),Z5576,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3231,Z7061,Z3231,Z3231⟩⟩,⟨⟨(R Z487 u90 90),Z4583,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1370,(R Z5195 u90 90),Z1370,Z1370⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5727 u102 102),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3446,Z7490,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z689 80),Z4821,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1582,(R Z5326 u90 90),Z1582,Z1582⟩,⟨Z2589,(R Z6486 u52 52),Z2589,Z2589⟩,⟨Z3753,(R Z7747 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4160 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),Z4983,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1802 107),(R Z5463 u102 102),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z2949 121),(R Z6867 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4383,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5096 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z5609,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3293 126),Z7145,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4676,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1393,Z5216,Z1393,Z1393⟩,⟨Z2411,Z5767,Z2411,Z2411⟩,⟨Z3522,Z7541,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),(R Z4857 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1604,(R Z5347 u90 90),Z1604,Z1604⟩,⟨Z2642,Z6634,Z2642,Z2642⟩,⟨Z3825,(R Z7848 u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z161,Z4223,Z161,Z161⟩,⟨Z1054,(R Z5010 u102 102),Z1054,Z1054⟩,⟨Z1925,Z5511,Z1925,Z1925⟩,⟨(R u57 Z3020 57),Z6894,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4447,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1229 u84 84),(R Z5121 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5656 u100 100) u102 102),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3351,(R Z7213 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z4744,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5248 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2443,Z5842,Z2443,Z2443⟩,⟨Z3589,Z7598,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z804 80),(R Z4911 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1643,(R (R Z5371 u90 90) u102 102),Z1643,Z1643⟩,⟨Z2694,Z6740,Z2694,Z2694⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z809 80),(R Z4920 u84 84),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1651 80),(R Z5377 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6747,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R Z188 u84 84),Z4235,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1070,Z5019,Z1070,Z1070⟩,⟨(R u46 Z1939 46),(R (R Z5521 u100 100) u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3045 121),Z6900,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4474 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5130 u84 84) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5664 u100 100),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3359,Z7241,Z3359,Z3359⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R (R Z4757 u84 84) u102 102),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1485,(R Z5257 u100 100),Z1485,Z1485⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5974,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3613,(R Z7616 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z4942 u90 90),Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z5420 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6808 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z267,(R Z4291 u90 90),Z267,Z267⟩,⟨Z1109,(R (R Z5062 u84 84) u102 102),Z1109,Z1109⟩,⟨(R u71 Z2012 71),Z5545,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u108 Z3114 108),(R Z6990 u52 52),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z452,(R Z4531 u102 102),Z452,Z452⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5156 u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2280 108),(R Z5697 u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3422,Z7307,Z3422,Z3422⟩⟩,⟨⟨Z647,(R Z4797 u90 90),Z647,Z647⟩,⟨Z1554,Z5302,Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R Z6226 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,Z7715,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4127 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z4966,Z917,Z917⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5446 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2876 u120 120),(R Z6845 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4344,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2048,(R Z5592 u100 100),Z2048,Z2048⟩,⟨Z3247,(R Z7097 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R Z492 u90 90),Z4628,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1378,(R Z5201 u90 90),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5736 u102 102),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3500,(R Z7502 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),Z4831,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R Z5332 u90 90),Z1590,Z1590⟩,⟨Z2602,Z6510,Z2602,Z2602⟩,⟨Z3775,(R Z7760 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R (R Z4991 u100 100) u102 102),Z973,Z973⟩,⟨Z1822,Z5471,Z1822,Z1822⟩,⟨(R u121 Z2956 121),Z6877,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4399,Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5105 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z5616,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3315 u120 120),Z7153,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4707,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5227,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2429,Z5777,Z2429,Z2429⟩,⟨Z3545,(R Z7578 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z788 80),Z4867,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5355 u90 90) u100 100),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2647,(R Z6710 u52 52),Z2647,Z2647⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3895,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4925 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R Z5392 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2749 117),(R Z6754 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4260 u90 90),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1082,Z5034,Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5526 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3055 121),Z6920,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4492 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R (R Z5137 u84 84) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2230 107),(R Z5670 u100 100),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3376,(R Z7250 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z620,(R Z4768 u90 90),Z620,Z620⟩,⟨(R Z1496 u125 125),(R Z5262 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u80 Z2489 80),Z6010,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3619,(R (R Z7650 u28 28) u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4067,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R Z4947 u90 90),Z879,Z879⟩,⟨Z1723,Z5425,Z1723,Z1723⟩,⟨(R u56 Z2830 56),(R Z6816 u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z287,Z4315,Z287,Z287⟩,⟨Z1119,(R Z5067 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z5559,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),(R Z6996 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z460,(R Z4548 u102 102),Z460,Z460⟩,⟨Z1358,(R Z5171 u84 84),Z1358,Z1358⟩,⟨Z2295,(R Z5710 u102 102),Z2295,Z2295⟩,⟨Z3428,Z7332,Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z4802 u102 102),Z657,Z657⟩,⟨Z1560,(R (R Z5315 u90 90) u100 100),Z1560,Z1560⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6374,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3672,(R Z7734 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4136 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,Z4971,Z940,Z940⟩,⟨Z1765,(R Z5452 u100 100),Z1765,Z1765⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6851,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4352,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5088 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5598 u102 102),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z3257,Z7121,Z3257,Z3257⟩⟩,⟨⟨(R Z515 u43 43),Z4651,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1386,(R Z5207 u90 90),Z1386,Z1386⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5742 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3506,(R Z7520 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),(R Z4839 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1595,(R Z5339 u90 90),Z1595,Z1595⟩,⟨Z2611,(R Z6534 u28 28),Z2611,Z2611⟩,⟨Z3783,Z7798,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4199,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4996 u100 100),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1893,Z5487,Z1893,Z1893⟩,⟨(R u121 Z2963 121),Z6887,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4422 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1195 56),(R Z5110 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5631,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3322,(R Z7165 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z578 80),(R Z4735 u90 90),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1445 u84 84),Z5237,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2434 107),Z5817,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3564,(R Z7589 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z796 80),Z4892,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u80 Z1635 80),(R (R Z5361 u90 90) u100 100),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2656,Z6724,Z2656,Z2656⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3947,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4930,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1675 1),(R Z5398 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2758 117),(R Z6762 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4271 u90 90) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5040,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5534 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z6948,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4508 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R (R Z5142 u84 84) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2235 107),(R Z5685 u100 100),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3384,Z7265,Z3384,Z3384⟩⟩,⟨⟨Z629,Z4782,Z629,Z629⟩,⟨(R u126 Z1530 126),Z5270,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 (R u80 Z2499 80) 108),Z6114,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3641,(R Z7690 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4080 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z4953,Z897,Z897⟩,⟨Z1734,Z5433,Z1734,Z1734⟩,⟨(R Z2851 u53 53),Z6831,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4322 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1125,(R (R Z5073 u84 84) u90 90),Z1125,Z1125⟩,⟨Z2030,Z5567,Z2030,Z2030⟩,⟨(R u126 Z3208 126),Z7011,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z479,Z4564,Z479,Z479⟩,⟨(R Z1364 u28 28),(R Z5181 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,(R Z5716 u102 102),Z2334,Z2334⟩,⟨Z3441,(R Z7357 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z680 80),(R Z4815 u102 102),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1574,(R Z5320 u90 90),Z1574,Z1574⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6406,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R Z7743 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4146 u84 84) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R Z4979 u100 100),Z958,Z958⟩,⟨(R Z1789 u43 43),(R Z5457 u102 102),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2946 57),(R Z6861 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4374 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5092 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5603 u102 102),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3261 u125 125),(R Z7132 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u107 Z523 107),Z4667,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1390,Z5212,Z1390,Z1390⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5762,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3517,(R Z7526 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4847 u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1601,(R Z5344 u90 90),Z1601,Z1601⟩,⟨(R Z2634 u52 52),(R (R Z6562 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3789,(R Z7825 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z158,(R Z4211 u102 102),Z158,Z158⟩,⟨(R Z1046 u53 53),(R Z5004 u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),Z5498,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4432,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1203,(R Z5117 u84 84),Z1203,Z1203⟩,⟨(R Z2187 u110 110),Z5642,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3335,(R Z7205 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u108 Z582 108),(R Z4739 u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5245,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2439 107),Z5827,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3572,(R Z7594 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z800 80),(R Z4906 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u80 Z1640 80),(R (R Z5366 u90 90) u102 102),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2661,Z6737,Z2661,Z2661⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4006 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z4938 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),(R Z5406 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6795,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4285 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5058 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5540 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6972 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4523 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u90 90),(R Z5149 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5691 u100 100),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3390,Z7275,Z3390,Z3390⟩⟩,⟨⟨Z638,(R (R Z4788 u90 90) u102 102),Z638,Z638⟩,⟨(R u126 Z1542 126),Z5292,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2516 57),(R Z6162 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3647,Z7698,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4103,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),Z4958,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1746,Z5441,Z1746,Z1746⟩,⟨(R u117 Z2865 117),(R Z6839 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z308 7),Z4332,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1129,Z1129⟩,⟨(R u56 Z2042 56),(R (R Z5587 u100 100) u102 102),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7085 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z488,Z4584,Z488,Z488⟩,⟨Z1372,(R (R Z5196 u90 90) u100 100),Z1372,Z1372⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5730 u102 102),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3447,(R Z7491 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z690 80),Z4824,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1583,(R Z5327 u90 90),Z1583,Z1583⟩,⟨Z2590,(R Z6494 u28 28),Z2590,Z2590⟩,⟨Z3754,(R Z7749 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4162 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z4984,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1805 107),Z5465,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2951 121),Z6868,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4384,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5101 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5610,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3294 126),Z7147,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z540,Z4688,Z540,Z540⟩,⟨Z1426,Z5221,Z1426,Z1426⟩,⟨(R Z2423 u43 43),Z5768,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3524,Z7547,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R Z4858 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1605,(R Z5350 u90 90),Z1605,Z1605⟩,⟨Z2643,(R Z6646 u52 52),Z2643,Z2643⟩,Z3826⟩⟩,⟨⟨⟨Z162,Z4224,Z162,Z162⟩,⟨(R u117 Z1056 117),(R Z5011 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,Z5513,Z1928,Z1928⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4451,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5125 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z5657 u100 100) u102 102),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3352,(R Z7217 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u108 Z587 108),Z4745,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1473 u61 61),(R Z5250 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2444 107),Z5845,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3591,Z7605,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z805 80),(R Z4913 u84 84),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u80 Z1644 80),(R (R Z5372 u90 90) u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6741,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z810 80),(R Z4921 u90 90),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u80 Z1652 80),(R Z5380 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6750,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R Z189 u100 100),Z4248,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1076,Z5020,Z1076,Z1076⟩,⟨(R u46 Z1942 46),(R Z5522 u100 100),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3046 121),Z6910,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R Z4476 u100 100),Z387,Z387⟩,⟨Z1235,(R (R Z5131 u84 84) u100 100),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5665 u100 100),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3372,Z7243,Z3372,Z3372⟩⟩,⟨⟨(R u108 Z592 108),(R Z4758 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1487,(R Z5258 u102 102),Z1487,Z1487⟩,⟨(R u108 Z2485 108),Z5978,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3615,(R Z7625 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4059 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,(R Z4944 u90 90),Z873,Z873⟩,⟨(R u65 Z1704 65),Z5421,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6810,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z268,(R Z4295 u90 90),Z268,Z268⟩,⟨Z1112,(R Z5063 u84 84),Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z5546,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u108 Z3117 108),(R Z6992 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z453,(R Z4535 u102 102),Z453,Z453⟩,⟨Z1341,(R Z5165 u84 84),Z1341,Z1341⟩,⟨(R u108 Z2281 108),(R Z5700 u100 100),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3424,Z7308,Z3424,Z3424⟩⟩,⟨⟨Z649,(R Z4798 u90 90),Z649,Z649⟩,⟨Z1557,Z5312,Z1557,Z1557⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6350,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3663,(R Z7716 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R Z4967 u100 100),Z926,Z926⟩,⟨(R Z1762 u100 100),(R Z5447 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u56 Z2888 56),(R (R Z6846 u28 28) u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4347,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z5593 u100 100),Z2052,Z2052⟩,⟨Z3254,Z7100,Z3254,Z3254⟩⟩,⟨⟨Z493,Z4631,Z493,Z493⟩,⟨Z1381,(R Z5202 u90 90),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5737 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3501,(R Z7510 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),Z4832,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z5333 u90 90),Z1591,Z1591⟩,⟨Z2605,Z6514,Z2605,Z2605⟩,⟨Z3776,(R (R Z7761 u28 28) u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z4992 u100 100),Z976,Z976⟩,⟨Z1825,Z5472,Z1825,Z1825⟩,⟨(R u121 Z2957 121),(R Z6881 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4403,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5107 u84 84),Z1182,Z1182⟩,⟨Z2136,Z5625,Z2136,Z2136⟩,⟨Z3318,Z7155,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z573 80),Z4730,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5228,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2430,Z5778,Z2430,Z2430⟩,⟨Z3546,Z7581,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z790 80),Z4876,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5356 u90 90) u100 100),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2649,Z6713,Z2649,Z2649⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3903 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4926 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R Z5395 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2752 117),Z6756,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4263 u90 90),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1088,Z5035,Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R Z5530 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6921,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4494 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R (R Z5138 u84 84) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2232 107),(R Z5671 u100 100),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3378,(R Z7252 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z621,Z4769,Z621,Z621⟩,⟨(R Z1497 u125 125),(R Z5266 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u80 Z2490 80),(R Z6022 u52 52),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3620,Z7660,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4068,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R Z4950 u90 90),Z882,Z882⟩,⟨Z1724,Z5429,Z1724,Z1724⟩,⟨(R u56 Z2832 56),Z6822,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z290,Z4316,Z290,Z290⟩,⟨Z1121,(R Z5068 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z5560,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),(R (R Z6999 u28 28) u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z462,Z4559,Z462,Z462⟩,⟨Z1359,(R Z5172 u84 84),Z1359,Z1359⟩,⟨(R u46 Z2299 46),(R Z5711 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3430,(R Z7343 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u46 Z659 46),Z4803,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1566,(R (R Z5316 u90 90) u102 102),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6382,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3689,(R Z7736 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4139 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,Z4972,Z942,Z942⟩,⟨Z1771,(R Z5453 u100 100),Z1771,Z1771⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6856,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4362,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5089 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5600 u102 102),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z3258 u125 125),(R Z7128 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z517 u43 43),Z4654,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1387,Z5208,Z1387,Z1387⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5745 u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3509,(R Z7522 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z725 7),(R Z4841 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,(R (R Z5340 u90 90) u100 100),Z1597,Z1597⟩,⟨Z2612,(R Z6538 u28 28),Z2612,Z2612⟩,⟨Z3784,(R Z7801 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4203,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5000 u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1894 u53 53),Z5488,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6888,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4427 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 Z1197 56),(R Z5114 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 Z2164 108),Z5633,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3326,(R Z7170 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z4736,(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5239,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2435,Z5818,Z2435,Z2435⟩,⟨Z3566,(R Z7590 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z797 80),Z4896,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1637,(R (R Z5362 u90 90) u100 100),Z1637,Z1637⟩,⟨Z2658,Z6726,Z2658,Z2658⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3978 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4935,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R Z5401 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2761 117),(R Z6769 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4272 u90 90) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5041,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5535 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6949 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4510 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R Z5143 u84 84) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2241 107),(R Z5686 u100 100),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3385,Z7267,Z3385,Z3385⟩⟩,⟨⟨Z631,Z4783,Z631,Z631⟩,⟨(R u126 Z1535 126),Z5271,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,Z6126,Z2507,Z2507⟩,⟨Z3642,(R Z7692 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4083,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,(R Z4954 u100 100),Z909,Z909⟩,⟨Z1735,Z5435,Z1735,Z1735⟩,⟨(R u117 Z2862 117),Z6832,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4323 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1126,(R (R Z5074 u84 84) u90 90),Z1126,Z1126⟩,⟨Z2031,Z5570,Z2031,Z2031⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7017,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z481,Z4567,Z481,Z481⟩,⟨Z1368,(R Z5182 u84 84),Z1368,Z1368⟩,⟨Z2336,(R Z5725 u102 102),Z2336,Z2336⟩,⟨Z3443,Z7370,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z681 80),Z4816,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1580,(R Z5321 u90 90),Z1580,Z1580⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6410 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3708,(R Z7745 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4150 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R Z4980 u102 102),Z961,Z961⟩,⟨(R Z1790 u43 43),(R Z5458 u102 102),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2947 57),Z6864,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4379 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5094 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z5606 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3263 u125 125),Z7138,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u107 Z529 107),Z4668,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1391,Z5214,Z1391,Z1391⟩,⟨Z2401,Z5763,Z2401,Z2401⟩,⟨Z3519,(R (R Z7529 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4848 u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1602,(R Z5345 u90 90),Z1602,Z1602⟩,⟨(R Z2635 u52 52),Z6602,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3823,(R Z7830 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z159,Z4215,Z159,Z159⟩,⟨(R Z1049 u53 53),(R Z5005 u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),(R Z5509 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z4439,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R Z5119 u84 84),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z5653 u100 100) u102 102),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3339,Z7208,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z583 80),Z4741,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5246,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),Z5837,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3575,(R (R Z7595 u28 28) u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z801 80),(R (R Z4909 u84 84) u100 100),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1641,(R (R Z5367 u90 90) u102 102),Z1641,Z1641⟩,⟨Z2663,(R Z6738 u28 28),Z2663,Z2663⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4939 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R Z5407 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6796 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R Z5059 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R Z5541 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6980 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4524 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5150 u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5692 u100 100),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3413,(R Z7276 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z641,(R Z4789 u90 90),Z641,Z641⟩,⟨(R u126 Z1546 126),Z5296,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z6166,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z7705,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4959,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1758,Z5442,Z1758,Z1758⟩,⟨(R u117 Z2866 117),(R Z6840 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z314 7),Z4339,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),(R Z5588 u100 100),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7088,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z489 u90 90),Z4587,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1373,(R (R Z5197 u90 90) u102 102),Z1373,Z1373⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5731 u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3449,Z7494,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z692 80),(R Z4826 u100 100),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1586,(R (R Z5328 u90 90) u100 100),Z1586,Z1586⟩,⟨Z2596,Z6498,Z2596,Z2596⟩,⟨Z3756,(R Z7751 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4164 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z968 u84 84),Z4985,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1808 107),Z5466,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2952 121),Z6869,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4391,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5102 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5611,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3302 126),Z7149,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z546,Z4691,Z546,Z546⟩,⟨Z1427,(R Z5223 u100 100),Z1427,Z1427⟩,⟨(R Z2426 u43 43),Z5769,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3528,(R Z7550 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z748 71),Z4860,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R Z5351 u90 90),Z1606,Z1606⟩,⟨Z2644,(R Z6666 u52 52),Z2644,Z2644⟩,Z3827⟩⟩,⟨⟨⟨Z163,Z4227,Z163,Z163⟩,⟨(R u117 Z1058 117),Z5013,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,Z5514,Z1931,Z1931⟩,⟨(R u57 Z3029 57),Z6896,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4467,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5126 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z5658 u100 100) u102 102),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3353,Z7220,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z588 108),Z4749,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1475,(R Z5251 u100 100),Z1475,Z1475⟩,⟨(R u107 Z2446 107),Z5852,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3593,Z7607,Z3593,Z3593⟩⟩,⟨⟨(R u80 Z806 80),(R Z4914 u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1646 80),(R Z5374 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6743,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z4923,Z811,Z811⟩,⟨Z1654,(R Z5381 u90 90),Z1654,Z1654⟩,⟨(R u117 Z2746 117),Z6751,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4255 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1077,Z5029,Z1077,Z1077⟩,⟨(R Z1947 u54 54),(R Z5524 u100 100),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6912,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4486 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z5132 u84 84) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2226 107),(R Z5666 u100 100),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3373,(R Z7248 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4761 u84 84),Z599,Z599⟩,⟨Z1490,(R Z5260 u102 102),Z1490,Z1490⟩,⟨(R u108 Z2486 108),Z5986,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3616,(R Z7633 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,(R Z4945 u90 90),Z875,Z875⟩,⟨Z1706,Z5423,Z1706,Z1706⟩,⟨(R u126 Z2816 126),Z6811,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,(R Z4308 u90 90),Z269,Z269⟩,⟨Z1115,(R Z5065 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z5549,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3119,(R Z6993 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z456,(R Z4546 u102 102),Z456,Z456⟩,⟨Z1352,(R Z5166 u84 84),Z1352,Z1352⟩,⟨(R u108 Z2287 108),(R Z5707 u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3425,Z7309,Z3425,Z3425⟩⟩,⟨⟨Z651,Z4800,Z651,Z651⟩,⟨Z1558,(R Z5313 u90 90),Z1558,Z1558⟩,⟨(R u121 Z2547 121),Z6358,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z7717,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4131 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,(R Z4968 u102 102),Z935,Z935⟩,⟨(R Z1763 u102 102),(R Z5448 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6847 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4348,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5596 u100 100),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z3255,Z7102,Z3255,Z3255⟩⟩,⟨⟨Z499,Z4644,Z499,Z499⟩,⟨Z1384,(R Z5203 u90 90),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5738 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3503,(R Z7512 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),Z4836,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,(R Z5334 u90 90),Z1592,Z1592⟩,⟨Z2607,(R Z6526 u52 52),Z2607,Z2607⟩,⟨Z3778,Z7769,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4195,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R Z4994 u100 100),Z982,Z982⟩,⟨Z1831,Z5481,Z1831,Z1831⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4416,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1183,(R Z5108 u84 84),Z1183,Z1183⟩,⟨(R u46 Z2141 46),Z5626,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3319,(R Z7156 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z575,Z4732,Z575,Z575⟩,⟨(R Z1443 u90 90),(R Z5235 u100 100),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2431,Z5781,Z2431,Z2431⟩,⟨Z3547,(R Z7586 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z794 80),Z4881,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1633,(R (R Z5357 u90 90) u100 100),Z1633,Z1633⟩,⟨Z2651,(R Z6721 u28 28),Z2651,Z2651⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3915,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4927,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z5396 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2755 117),Z6757,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z194,(R (R Z4266 u90 90) u100 100),Z194,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),Z5036,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5531 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3057 121),(R Z6922 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4495 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R (R Z5140 u84 84) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2233 107),(R Z5681 u100 100),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3380,(R (R Z7255 u28 28) u52 52),Z3380,Z3380⟩⟩,⟨⟨Z625,(R Z4772 u100 100),Z625,Z625⟩,⟨(R Z1498 u125 125),(R Z5267 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2497 108),Z6030,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3633,(R Z7688 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4074 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,(R Z4951 u90 90),Z885,Z885⟩,⟨Z1726,(R Z5431 u100 100),Z1726,Z1726⟩,⟨(R u56 Z2833 56),Z6824,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z294,Z4319,Z294,Z294⟩,⟨Z1123,(R Z5071 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z5565,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z7001,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z470,Z4560,Z470,Z470⟩,⟨Z1361,(R Z5176 u84 84),Z1361,Z1361⟩,⟨Z2310,(R Z5712 u102 102),Z2310,Z2310⟩,⟨Z3434,(R Z7354 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u46 Z670 46),Z4811,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1571,(R Z5317 u90 90),Z1571,Z1571⟩,⟨Z2560,(R Z6394 u52 52),Z2560,Z2560⟩,⟨Z3690,(R (R Z7739 u28 28) u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4142 u84 84) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,Z4973,Z943,Z943⟩,⟨(R Z1787 u43 43),(R Z5454 u102 102),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2939 57),Z6858,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4364,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z5090 u84 84) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5601 u102 102),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R Z3259 u125 125),(R Z7129 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z518 u43 43),Z4655,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1388,(R Z5210 u100 100),Z1388,Z1388⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5752 u102 102),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3510,(R Z7523 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4842 u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1598,(R (R Z5341 u90 90) u102 102),Z1598,Z1598⟩,⟨Z2613,(R Z6542 u28 28),Z2613,Z2613⟩,⟨Z3786,Z7809,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4206 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5001 u100 100),Z1023,Z1023⟩,⟨(R Z1897 u53 53),Z5492,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6889,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4429,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1198 56),(R (R Z5115 u84 84) u100 100),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u108 Z2166 108),Z5636,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3328,Z7174,Z3328,Z3328⟩⟩,⟨⟨Z580,Z4737,Z580,Z580⟩,⟨Z1447,Z5240,Z1447,Z1447⟩,⟨Z2437,Z5821,Z2437,Z2437⟩,⟨Z3568,(R Z7591 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z798 80),Z4903,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1638 80),(R (R Z5363 u90 90) u102 102),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2659,Z6731,Z2659,Z2659⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4936,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5402 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2764 117),Z6772,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5056,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5536 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z6957 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),(R Z4515 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5146 u84 84) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5687 u100 100),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3386,Z7272,Z3386,Z3386⟩⟩,⟨⟨Z632,(R Z4784 u90 90),Z632,Z632⟩,⟨(R u126 Z1536 126),Z5275,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2509 57),Z6134,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R Z7695 u28 28) u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4955 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1737,Z5436,Z1737,Z1737⟩,⟨(R u117 Z2863 117),Z6834,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4328 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1127,(R (R Z5075 u84 84) u90 90),Z1127,Z1127⟩,⟨(R u56 Z2033 56),Z5572,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3211,Z7046,Z3211,Z3211⟩⟩,⟨⟨Z484,Z4571,Z484,Z484⟩,⟨Z1369,(R Z5193 u90 90),Z1369,Z1369⟩,⟨Z2339,(R Z5726 u102 102),Z2339,Z2339⟩,⟨Z3445,Z7378,Z3445,Z3445⟩⟩,⟨⟨Z683,Z4819,Z683,Z683⟩,⟨Z1581,(R Z5325 u90 90),Z1581,Z1581⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6442 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3752,(R (R Z7746 u28 28) u52 52),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4151 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),Z4981,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1791 u43 43),(R Z5462 u102 102),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6866,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4380 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5095 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z5607 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3291 126),(R Z7143 u52 52),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4670,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,Z5215,Z1392,Z1392⟩,⟨Z2404,Z5766,Z2404,Z2404⟩,⟨Z3521,Z7539,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R Z4852 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1603,(R Z5346 u90 90),Z1603,Z1603⟩,⟨Z2640,(R Z6622 u52 52),Z2640,Z2640⟩,⟨Z3824,(R Z7835 u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z160,Z4216,Z160,Z160⟩,⟨(R u117 Z1053 117),(R Z5006 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1919 u102 102),(R Z5510 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3019 57),Z6893,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4442,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R Z5120 u84 84),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z5655 u100 100) u102 102),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3341,Z7210,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z584 80),Z4743,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5247 u100 100) u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2441,Z5841,Z2441,Z2441⟩,⟨Z3579,(R Z7596 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u80 Z802 80),(R (R Z4910 u84 84) u102 102),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u80 Z1642 80),(R (R Z5368 u90 90) u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2665,Z6739,Z2665,Z2665⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z4940 u90 90) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R Z5417 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6801,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4287 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R Z5060 u84 84),Z1107,Z1107⟩,⟨(R u71 Z2007 71),Z5543,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6982 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R Z4526 u102 102),Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5151 u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5693 u100 100),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3415,(R Z7285 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z644,(R Z4792 u90 90),Z644,Z644⟩,⟨(R Z1547 u90 90),Z5297,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6190,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3651,Z7707,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),Z4960,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5443 u100 100) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2868,(R Z6841 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z315 7),Z4340,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2046 56),(R Z5590 u100 100),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7090,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),Z4624,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1375,(R Z5198 u90 90),Z1375,Z1375⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5732 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3491,Z7496,Z3491,Z3491⟩⟩,⟨⟨(R Z703 u110 110),(R Z4827 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1588,(R (R Z5329 u90 90) u102 102),Z1588,Z1588⟩,⟨Z2598,Z6502,Z2598,Z2598⟩,⟨Z3757,(R (R Z7752 u28 28) u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z88,(R Z4168 u84 84),Z88,Z88⟩,⟨Z969,Z4989,Z969,Z969⟩,⟨(R Z1814 u100 100),Z5467,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2953 121),Z6875,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4392,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5103 u84 84) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5612,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3303 126),(R Z7150 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z548,Z4703,Z548,Z548⟩,⟨Z1430,(R Z5224 u102 102),Z1430,Z1430⟩,⟨(R Z2427 u43 43),Z5772,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3530,(R Z7559 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z751 71),Z4862,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5352 u90 90) u100 100) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R Z6682 u52 52),Z2645,Z2645⟩,Z3828⟩⟩,⟨⟨⟨Z164,Z4228,Z164,Z164⟩,⟨(R u117 Z1064 117),Z5014,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u46 Z1935 46),Z5515,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3031 57),Z6898,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4470 u100 100) u102 102),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1232 u120 120),(R (R (R Z5127 u84 84) u100 100) u102 102),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5661 u100 100) u102 102),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3355,Z7222,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z589 80),Z4750,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1476,(R Z5252 u100 100),Z1476,Z1476⟩,⟨Z2451,Z5958,Z2451,Z2451⟩,⟨Z3594,Z7613,Z3594,Z3594⟩⟩,⟨⟨(R u80 Z807 80),(R Z4915 u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1649 80),(R Z5375 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6745,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34197 ok34197)
