import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s25017 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412490000317058220056) (lf 90117) (lf 90117)) (node (lf 7449600047) (lf 1035940071326974004) (lf 7449600047) (lf 7449600047)) (node (lf 1513262256791076940) (lf 828755800259641370) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 3293449)) (node (node (lf 647215) (lf 112162668904506) (lf 647215) (lf 647215)) (node (lf 136901614297241) (lf 9371900858127027437632) (lf 136901614297241) (lf 136901614297241)) (lf 15101305051) (lf 3350935)) (node (node (lf 981886983751221386) (lf 100059182432296) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9371810785588483047582) (lf 1103496268921569316) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1892553) (lf 3391859)) (node (node (lf 88859811084653856798556166) (lf 1035922479140732972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477224663142154248) (lf 104458302767112) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 2007253) (lf 17046683659))) (node (node (node (lf 1597603) (lf 12482723880) (lf 1597603) (lf 1597603)) (node (lf 1369121227842879528) (lf 1035953265466703924) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6107586579) (lf 882806693040783396) (lf 6107586579) (lf 6107586579)) (lf 3162395)) (node (node (lf 14027202705) (lf 139650862661696) (lf 14027202705) (lf 14027202705)) (node (lf 103916399583387) (lf 9372062994310682837068) (lf 103916399583387) (lf 103916399583387)) (lf 53332690051105) (lf 3162443)) (node (node (lf 53330676293657) (lf 1008906378532012072) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 1103486374122078256) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7315497005) (lf 3441021)) (node (node (lf 1400875) (lf 9371846803936382615596) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 7674512144379207122956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1007725) (lf 102258474123275))) (node (node (node (lf 13221666949) (lf 116559775957036) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 9150503894947532996662) (lf 3959873587) (lf 3959873587)) (node (lf 1843401) (lf 882796791127900198) (lf 1843401) (lf 1843401)) (lf 3457321)) (node (node (lf 116558434312338) (lf 119860995244116) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356244527) (lf 134701985955848) (lf 35738356244527) (lf 35738356244527)) (lf 15504023779) (lf 3539285)) (node (node (lf 6644080675) (lf 954873077803057192) (lf 6644080675) (lf 6644080675)) (node (lf 46734412161093) (lf 134703328313412) (lf 46734412161093) (lf 46734412161093)) (lf 16040911055) (lf 1138728)) (node (node (lf 59926403964965) (lf 918834384642424884) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849541) (lf 747674508655378444) (lf 121509793849541) (lf 121509793849541)) (lf 14093884496544902398014) (lf 918836583665713163))) (node (node (node (lf 614411) (lf 15435874356) (lf 614411) (lf 614411)) (node (lf 1396149973036711974) (lf 9371846811632964010042) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 104576584825608357357961242) (lf 909834889216999492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473717)) (node (node (lf 1253525) (lf 136354743648356) (lf 1253525) (lf 1253525)) (node (lf 106115691372719) (lf 720657312494387220) (lf 106115691372719) (lf 106115691372719)) (lf 107598678076771388835266596) (lf 3391845)) (node (node (lf 55528357437477) (lf 1026943867054456872) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167502018) (lf 101166075904008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1007699) (lf 13690830859)) (node (node (lf 103915460010125) (lf 918839882200645684) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 738671709057744916) (lf 7449747535) (lf 7449747535)) (lf 17248821441) (lf 100065759117336)))) (node (node (node (node (lf 548875) (lf 1026904284635496472) (lf 548875) (lf 548875)) (node (lf 16040468655) (lf 1008922871206674484) (lf 16040468655) (lf 16040468655)) (node (lf 14027448521) (lf 828752502127362080) (lf 14027448521) (lf 14027448521)) (lf 3244301)) (node (node (lf 1433745) (lf 125356808634426) (lf 1433745) (lf 1433745)) (node (lf 136351858475160) (lf 7822338331533634011208) (lf 136351858475160) (lf 136351858475160)) (lf 15101305037) (lf 3522881)) (node (node (lf 6375612447) (lf 112155286732840) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028272) (lf 134702523793446) (lf 175926223028272) (lf 175926223028272)) (lf 136354878750920) (lf 3375481)) (node (node (lf 100067236438178) (lf 7527091331768779194412) (lf 100067236438178) (lf 100067236438178)) (node (lf 1712329) (lf 114355518177288) (lf 1712329) (lf 1712329)) (lf 8523800679) (lf 119852807553035))) (node (node (node (lf 1409359877) (lf 14227767336) (lf 1409359877) (lf 1409359877)) (node (lf 11879702701) (lf 7379535399074901999670) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262509879364) (lf 7674728330355460833316) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3326235)) (node (node (lf 1220755) (lf 123158724870216) (lf 1220755) (lf 1220755)) (node (lf 102816351084699) (lf 8412724223781565628506) (lf 102816351084699) (lf 102816351084699)) (lf 1585320401323032608) (lf 3457357)) (node (node (lf 123708011454623) (lf 864793387331960872) (lf 123708011454623) (lf 123708011454623)) (node (lf 4765294659) (lf 134701986332720) (lf 4765294659) (lf 4765294659)) (lf 69826438291503) (lf 3359103)) (node (node (lf 102816082665643) (lf 8412670155297269645356) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 6125012663782550487052) (lf 42336231399437) (lf 42336231399437)) (lf 1711434936395595868) (lf 119852807651339))) (node (node (node (lf 319495) (lf 126455380754476) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 8265123229802647207990) (lf 12282388627) (lf 12282388627)) (node (lf 1646745) (lf 855785096081817648) (lf 1646745) (lf 1646745)) (lf 3244331)) (node (node (lf 1253523) (lf 136353669906516) (lf 1253523) (lf 1253523)) (node (lf 69823350956079) (lf 134703328296968) (lf 69823350956079) (lf 69823350956079)) (lf 1892579) (lf 3162463)) (node (node (lf 11476967587) (lf 981896874993221672) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021381) (lf 134704133701702) (lf 55531042021381) (lf 55531042021381)) (lf 1958097) (lf 425991)) (node (node (lf 11068262641749675245580) (lf 1026920777309929524) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 882806691430170636) (lf 114912724033677) (lf 114912724033677)) (lf 17181958334) (lf 1008908577555300363))) (node (node (node (lf 1663115) (lf 105565330604086) (lf 1663115) (lf 1663115)) (node (lf 1396180759832092710) (lf 8265096210403906191418) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 121510733373595) (lf 12348801094) (lf 121510733373595) (lf 121510733373595)) (lf 3408183)) (node (node (lf 12416458905) (lf 139654620758136) (lf 12416458905) (lf 12416458905)) (node (lf 140200686117023) (lf 1103489670777962516) (lf 140200686117023) (lf 140200686117023)) (lf 125909316706469) (lf 3539301)) (node (node (lf 125905692565667) (lf 1144039658134208552) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 101166210138120) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 679987) (lf 14630469639)) (node (node (lf 846771849111306380) (lf 1035933474257109044) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989319) (lf 7453250299084138692628) (lf 6375989319) (lf 6375989319)) (lf 3227907) (lf 112160387203096)))) (node (node (node (node (lf 1138821) (lf 8265042148516679974936) (lf 1138821) (lf 1138821)) (node (lf 12819226791) (lf 1144030862041055284) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 882806692772347936) (lf 123709085556881) (lf 123709085556881)) (lf 3244303)) (node (node (lf 1695903) (lf 109964048269376) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 9371981927318366765128) (lf 34638576050203) (lf 34638576050203)) (lf 69825498701915) (lf 3342661)) (node (node (lf 10805829787) (lf 125351036878888) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 882796794684669990) (lf 106115691323553) (lf 106115691323553)) (lf 15235375275) (lf 3473785)) (node (node (lf 1035927981531652258) (lf 7379535393577343860780) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175256455500754599946) (lf 6124985642184786214924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 206716307161204) (lf 837764092583575563))) (node (node (node (lf 2483134469) (lf 16643981352) (lf 2483134469) (lf 2483134469)) (node (lf 11879686289) (lf 9150422830154240180278) (lf 11879686289) (lf 11879686289)) (node (lf 14832804037) (lf 7674638259462424887334) (lf 14832804037) (lf 14832804037)) (lf 3277089)) (node (node (lf 12013756563) (lf 139651399532616) (lf 12013756563) (lf 12013756563)) (node (lf 846779546229620890) (lf 9371981937213971415130) (lf 846779546229620890) (lf 846779546229620890)) (lf 17248821457) (lf 3244369)) (node (node (lf 864779649745617040) (lf 1008908577555300392) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 6644359235) (lf 134703731900490) (lf 6644359235) (lf 6644359235)) (lf 13503584176538181550126) (lf 3506559)) (node (node (lf 11745452195) (lf 8265123224305089069100) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947140) (lf 7453178237092054122508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2007261) (lf 126450682724359))) (node (node (node (lf 9740061028098481635332) (lf 12482723892) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 29140480991253) (lf 9371954895824997842998) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101141145) (lf 1071957878195994672) (lf 15101141145) (lf 15101141145)) (lf 3457325)) (node (node (lf 1499295) (lf 126458467762266) (lf 1499295) (lf 1499295)) (node (lf 69823216672815) (lf 134706147213320) (lf 69823216672815) (lf 69823216672815)) (lf 1859747) (lf 3318163)) (node (node (lf 12013854883) (lf 1026937269984591912) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 1103512764549021776) (lf 125908377182403) (lf 125908377182403)) (lf 2105521) (lf 12214951990)) (node (node (lf 97318390292645) (lf 864793387331960884) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 8781559983183671934988) (lf 936861435992506508) (lf 936861435992506508)) (lf 2105599) (lf 981896874993221643))) (node (node (node (lf 95117487743109) (lf 119858981978166) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819308727) (lf 9371954898024021098554) (lf 12819308727) (lf 12819308727)) (node (lf 14698496154) (lf 1071971072872398928) (lf 14698496154) (lf 14698496154)) (lf 3359035)) (node (node (lf 10404224882845061103626) (lf 864785690750451752) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200551866543) (lf 1103489671583268896) (lf 140200551866543) (lf 140200551866543)) (lf 61029808136231) (lf 3244397)) (node (node (lf 1026915284114751620) (lf 837764092583641132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 101166881308680) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1859763) (lf 15033524320)) (node (node (lf 3288719399) (lf 981894675969933364) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 101165002440724) (lf 16040730831) (lf 16040730831)) (lf 3449251) (lf 125354526933016)))) (node (node (node (node (lf 1204363) (lf 9150620972045170425880) (lf 1204363) (lf 1204363)) (node (lf 26941189365801) (lf 1144034160575987764) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206673) (lf 828753601907441700) (lf 15101206673) (lf 15101206673)) (lf 3178773)) (node (node (lf 11879456909) (lf 123158187999296) (lf 11879456909) (lf 11879456909)) (node (lf 11585104749883086422042) (lf 8265123241897275113548) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 12913153249393756454942) (lf 3260743)) (node (node (lf 12819095707) (lf 837769590141796392) (lf 12819095707) (lf 12819095707)) (node (lf 141300197695665) (lf 1103512761730449446) (lf 141300197695665) (lf 141300197695665)) (lf 15168258218) (lf 3219847)) (node (node (lf 26940786647049) (lf 8412580083304722071596) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698520779) (lf 7010429357724455305228) (lf 14698520779) (lf 14698520779)) (lf 2039993) (lf 981879282806915083))) (node (node (node (lf 10000375941) (lf 102266124582956) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 9371810780636921724982) (lf 3691421747) (lf 3691421747)) (node (lf 1843413) (lf 909828290939273254) (lf 1843413) (lf 1843413)) (lf 3260711)) (node (node (lf 46732801122309) (lf 125358016593996) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559213) (lf 9372063005305799114848) (lf 12953559213) (lf 12953559213)) (lf 1859683) (lf 3391829)) (node (node (lf 1008911880453030032) (lf 1008911876090232872) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 124258371535043) (lf 134706147819630) (lf 124258371535043) (lf 124258371535043)) (lf 1958063) (lf 10201686040)) (node (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 7010501415318493364236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2089087) (lf 918834384642424843))) (node (node (node (lf 1138699) (lf 14227767348) (lf 1138699) (lf 1138699)) (node (lf 1387172460461588500) (lf 7379562422871689527354) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52233044189211) (lf 909831590682116158) (lf 52233044189211) (lf 52233044189211)) (lf 3309873)) (node (node (lf 153933775577096) (lf 126458870415456) (lf 153933775577096) (lf 153933775577096)) (node (lf 106115691405495) (lf 1103472078054785036) (lf 106115691405495) (lf 106115691405495)) (lf 59930162274341) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 1008926169741606952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 747678904554258440) (lf 125908377247941) (lf 125908377247941)) (lf 974947) (lf 12886040640)) (node (node (lf 95119232770189) (lf 1008908577555300404) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 6125057704176870785044) (lf 1695823) (lf 1695823)) (lf 17249018081) (lf 1144039658134208523))) (node (node (node (lf 918813498284261508) (lf 136351656640566) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819292327) (lf 8412634137495366893632) (lf 12819292327) (lf 12819292327)) (node (lf 6241869901) (lf 107758448328772) (lf 6241869901) (lf 6241869901)) (lf 3522875)) (node (node (lf 120409073868947) (lf 1008900880973791272) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 1103478676735262756) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16040911015) (lf 3309935)) (node (node (lf 1368103) (lf 954857684640104492) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 114361557975048) (lf 44535120453701) (lf 44535120453701)) (lf 958549) (lf 15435874315)) (node (node (lf 4228243499) (lf 954875276826345524) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 7674755343157132083220) (lf 53331750412361) (lf 53331750412361)) (lf 3178761) (lf 774702701744554008))))) (node (node (node (node (node (lf 286725) (lf 9371720692151699734552) (lf 286725) (lf 286725)) (node (lf 11879702699) (lf 1117004865827602484) (lf 11879702699) (lf 11879702699)) (node (lf 1513262256791076936) (lf 7453250302382673575962) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3326217)) (node (node (lf 9961593105864873558022) (lf 116560715481146) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 105565532897432) (lf 9150593972437638709312) (lf 105565532897432) (lf 105565532897432)) (lf 14832853205) (lf 3408193)) (node (node (lf 1302559) (lf 102258474123304) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 936838890701586468) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2040037) (lf 3424627)) (node (node (lf 88859811120685952419553286) (lf 1116987273641361452) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477224663142137864) (lf 936853181466918920) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8523817079) (lf 17046790270))) (node (node (node (lf 873787397950750852) (lf 12885426216) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1369129474381430828) (lf 1117018059967332404) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1744981) (lf 101166076182564) (lf 1744981) (lf 1744981)) (lf 3195163)) (node (node (lf 936845490254913676) (lf 112163608428616) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015911276715) (lf 8412697198885266473044) (lf 105015911276715) (lf 105015911276715)) (lf 53332689952801) (lf 3195211)) (node (node (lf 1297071879269629976) (lf 1026920777309929512) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 9445602264933595480224) (lf 1103489672657010736) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1639370194458083372) (lf 3473789)) (node (node (lf 90067113590792198824411146) (lf 7822338316140471222316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 666609716973174796) (lf 1679437) (lf 1679437)) (lf 1007709) (lf 105562444922932))) (node (node (node (lf 13221798021) (lf 119858310889516) (lf 13221798021) (lf 13221798021)) (node (lf 3959840803) (lf 8486457137089800208438) (lf 3959840803) (lf 3959840803)) (node (lf 2040033) (lf 7674728331454972461094) (lf 2040033) (lf 2040033)) (lf 3522857)) (node (node (lf 954846693886673028) (lf 123159530176596) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244511) (lf 16443179016) (lf 35738356244511) (lf 35738356244511)) (lf 1876195) (lf 3391835)) (node (node (lf 2886000675) (lf 1026930672914726952) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1103496271069052996) (lf 55530505183301) (lf 55530505183301)) (lf 16040911023) (lf 11543085063)) (node (node (lf 26941055082509) (lf 954863182198259764) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 7453232280287582666764) (lf 112713566560397) (lf 112713566560397)) (lf 14093884496544365527102) (lf 954865381221548043))) (node (node (node (lf 1155211) (lf 16643981364) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 7822338323837052616762) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357895706) (lf 936856486981271620) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3506485)) (node (node (lf 12416458905) (lf 139653278580836) (lf 12416458905) (lf 12416458905)) (node (lf 106115691372703) (lf 1103472078591655956) (lf 106115691372703) (lf 106115691372703)) (lf 13134604257418382180388) (lf 3424613)) (node (node (lf 55528894308389) (lf 1117015860944044072) (lf 55528894308389) (lf 55528894308389)) (node (lf 7822338331541218279556) (lf 882795691481792520) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1007667) (lf 14227767303)) (node (node (lf 846773498580123812) (lf 954868679756480564) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5302214727) (lf 8781388850795878055956) (lf 5302214727) (lf 5302214727)) (lf 3162371) (lf 102264782405656)))) (node (node (node (node (lf 548883) (lf 7822239225953552613400) (lf 548883) (lf 548883)) (node (lf 11745452199) (lf 1026937269984591924) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 828753601639006240) (lf 15101206735) (lf 15101206735)) (lf 3326221)) (node (node (lf 1695889) (lf 126456320278586) (lf 1695889) (lf 1695889)) (node (lf 1116998273120780440) (lf 9371900862525073948744) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 14832804045) (lf 3547567)) (node (node (lf 4228112411) (lf 116553870114856) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 101166210834470) (lf 175926223028256) (lf 175926223028256)) (lf 16040878283) (lf 3408249)) (node (node (lf 126455515504802) (lf 7822239236948668891180) (lf 126455515504802) (lf 126455515504802)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (lf 8523800631) (lf 125353654517800))) (node (node (node (lf 2483101701) (lf 14630469672) (lf 2483101701) (lf 2483101701)) (node (lf 12953460911) (lf 7527109351664846848054) (lf 12953460911) (lf 12953460911)) (node (lf 12544308438262509879316) (lf 936838887815823396) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3178785)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844221098) (lf 8486511200076538052698) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101305041) (lf 3490125)) (node (node (lf 106113677861009) (lf 918836583665713192) (lf 106113677861009) (lf 106113677861009)) (node (lf 5033730115) (lf 134702926594110) (lf 5033730115) (lf 5033730115)) (lf 1648378493358686254) (lf 3383707)) (node (node (lf 11745468587) (lf 8486457131592242069548) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140421) (lf 6272586616372495335436) (lf 51132727140421) (lf 51132727140421)) (lf 2105589) (lf 119856096297012))) (node (node (node (lf 581639) (lf 136350985551916) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 8412697182392592056374) (lf 12550824099) (lf 12550824099)) (node (lf 2039961) (lf 882806693846089776) (lf 2039961) (lf 2039961)) (lf 3326251)) (node (node (lf 1302681) (lf 139652204838996) (lf 1302681) (lf 1302681)) (node (lf 69823350956063) (lf 16442245128) (lf 69823350956063) (lf 69823350956063)) (lf 15504007363) (lf 3244383)) (node (node (lf 12013838499) (lf 1026932871938015272) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 16442441798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958065) (lf 425995)) (node (node (lf 11068532859376786292772) (lf 1035927976698888244) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301325) (lf 909828289194442764) (lf 121510062301325) (lf 121510062301325)) (lf 140754603065534) (lf 1026922976333217803))) (node (node (node (lf 1206988890263601156) (lf 109963377180726) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105015777091763) (lf 9371900854828492554298) (lf 105015777091763) (lf 105015777091763)) (node (lf 14765744330) (lf 130854232637510) (lf 14765744330) (lf 14765744330)) (lf 3424567)) (node (node (lf 1269787) (lf 94561490010152) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 1103472079396962336) (lf 105015911309487) (lf 105015911309487)) (lf 15369543845) (lf 3359079)) (node (node (lf 125905692565637) (lf 1117019159478976552) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 882796790993436680) (lf 56630151028807) (lf 56630151028807)) (lf 111830139851395718072385586) (lf 14630469643)) (node (node (lf 846773498580074636) (lf 1144019866924613684) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 828759098391920660) (lf 7449731143) (lf 7449731143)) (lf 3260675) (lf 116558433779736)))) (node (node (node (node (lf 1204357) (lf 9150485864056349065240) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 1008926169741606964) (lf 16040452263) (lf 16040452263)) (node (lf 14027432081) (lf 101165807747104) (lf 14027432081) (lf 14027432081)) (lf 3260687)) (node (node (lf 1695919) (lf 112163071557696) (lf 1695919) (lf 1695919)) (node (lf 11585104751532957909034) (lf 9372062992111659581512) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 69825498701903) (lf 3162439)) (node (node (lf 1319071) (lf 126450682724392) (lf 1319071) (lf 1319071)) (node (lf 106115557171377) (lf 134701315047462) (lf 106115557171377) (lf 106115557171377)) (lf 15973761226) (lf 3506553)) (node (node (lf 26940786663461) (lf 7527109346167288709164) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 6272559594774731063308) (lf 120410416455883) (lf 120410416455883)) (lf 206716307161204) (lf 918828887084204043))) (node (node (node (lf 4630618117) (lf 17046683688) (lf 4630618117) (lf 4630618117)) (node (lf 12953460881) (lf 7379562420672666271798) (lf 12953460881) (lf 12953460881)) (node (lf 14832803989) (lf 855785095410728998) (lf 14832803989) (lf 14832803989)) (lf 3359011)) (node (node (lf 1220629) (lf 116561923440716) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 9372063002007264231514) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101206689) (lf 3293521)) (node (node (lf 1008894837821472912) (lf 1026922976333217832) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624713411) (lf 134704134553680) (lf 13624713411) (lf 13624713411)) (lf 1958119) (lf 3539327)) (node (node (lf 12550791339) (lf 9371927868729675431980) (lf 12550791339) (lf 12550791339)) (node (lf 100344237589254090412032012) (lf 8781343810401557757964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007229) (lf 139646432870411))) (node (node (node (lf 9740205143286557491204) (lf 12885426228) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1387172460461703204) (lf 9371972910223507357750) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711950489) (lf 882802290296651824) (lf 16711950489) (lf 16711950489)) (lf 3178801)) (node (node (lf 100066162573458) (lf 136354072559706) (lf 100066162573458) (lf 100066162573458)) (node (lf 69823216672799) (lf 666609718516678668) (lf 69823216672799) (lf 69823216672799)) (lf 1876069) (lf 3342687)) (node (node (lf 15235080355) (lf 1035944469373550632) (lf 15235080355) (lf 15235080355)) (node (lf 117111747322053) (lf 666609712007053320) (lf 117111747322053) (lf 117111747322053)) (lf 1712305) (lf 12482723851)) (node (node (lf 103915728511147) (lf 900822184887795764) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280989769868) (lf 7453178241490100633620) (lf 990906280989769868) (lf 990906280989769868)) (lf 17249067233) (lf 1026937269984591883))) (node (node (node (lf 112711552868493) (lf 123157516910646) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639143) (lf 9372062984415078187066) (lf 12416639143) (lf 12416639143)) (node (lf 1810525) (lf 882809985267433534) (lf 1810525) (lf 1810525)) (lf 3391803)) (node (node (lf 10404368998033136959498) (lf 900814488306286632) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551866527) (lf 134700912394272) (lf 140200551866527) (lf 140200551866527)) (lf 13208400242012121219110) (lf 3342701)) (node (node (lf 125355399856260) (lf 864785690750517292) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736546106405347334) (lf 104465953177608) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16376414386) (lf 15301640199)) (node (node (lf 4228259887) (lf 1008916274136809524) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 936849887495585812) (lf 16040714443) (lf 16040714443)) (lf 3514795) (lf 126454038577176)))) (node (node (node (node (lf 1335435) (lf 11543085096) (lf 1335435) (lf 1335435)) (node (lf 35737416622121) (lf 1026943867054456884) (lf 35737416622121) (lf 35737416622121)) (node (lf 8265082710607389065360) (lf 7453250307880231714852) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3277077)) (node (node (lf 14026940557) (lf 125357211287616) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559979) (lf 8412697194487219961932) (lf 105016045559979) (lf 105016045559979)) (lf 12913288357932668928030) (lf 3293511)) (node (node (lf 1564831) (lf 864791188308672552) (lf 1564831) (lf 1564831)) (node (lf 141300197630113) (lf 101166479269930) (lf 141300197630113) (lf 141300197630113)) (lf 130857051963562) (lf 3375485)) (node (node (lf 1333091880732508196) (lf 9371810775139363586092) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893198019) (lf 7231790286609372577804) (lf 13893198019) (lf 13893198019)) (lf 1040507) (lf 1026915279751708683))) (node (node (node (lf 11074117765) (lf 105564659515436) (lf 11074117765) (lf 11074117765)) (node (lf 3959857203) (lf 9150485880549023481910) (lf 3959857203) (lf 3959857203)) (node (lf 1745097) (lf 936849888703545382) (lf 1745097) (lf 1745097)) (lf 3309863)) (node (node (lf 10182981044251920580612) (lf 126457528238156) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105565801365676) (lf 134700912082952) (lf 105565801365676) (lf 105565801365676)) (lf 6913040483) (lf 3424597)) (node (node (lf 1335331) (lf 1026926274868150312) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1103489673596534846) (lf 1613893) (lf 1613893)) (lf 17114718439) (lf 83565568262155)) (node (node (lf 26941055131685) (lf 9371972904725949218860) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 7453223273088327909388) (lf 114912724082885) (lf 114912724082885)) (lf 69826438225983) (lf 954863182198259723))) (node (node (node (lf 106507) (lf 14630469684) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 8265006138411358617658) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 936853188446388286) (lf 52232909905947) (lf 52232909905947)) (lf 3375413)) (node (node (lf 1261025489527668744) (lf 136354475212896) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115691405487) (lf 134702523580428) (lf 106115691405487) (lf 106115691405487)) (lf 13134604257418382426180) (lf 3514795)) (node (node (lf 1351717) (lf 1026940568519524392) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 792714901499052040) (lf 117111747289221) (lf 117111747289221)) (lf 974931) (lf 13422362631)) (node (node (lf 103915460059277) (lf 1026922976333217844) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 6493992585651732906004) (lf 5436465227) (lf 5436465227)) (lf 17249018049) (lf 10200875032))) (node (node (node (lf 918828891648401546) (lf 139650191573046) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 855785096552530086) (lf 9150503900445091135552) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6510321749) (lf 936856480941473860) (lf 6510321749) (lf 6510321749)) (lf 3277119)) (node (node (lf 837756402512576650) (lf 1026915279751708712) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9371810785588751548590) (lf 134702523777060) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 130857387704486) (lf 3342703)) (node (node (lf 56627600613411) (lf 981879282806980652) (lf 56627600613411) (lf 56627600613411)) (node (lf 40136939708425) (lf 12348801032) (lf 40136939708425) (lf 40136939708425)) (lf 958517) (lf 16643981319)) (node (node (lf 7449468971) (lf 981896874993221684) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 828750302701420570) (lf 53331750395977) (lf 53331750395977)) (lf 3211529) (lf 83566373699608))))) (node (node (node (node (node (lf 548869) (lf 900803493190074392) (lf 548869) (lf 548869)) (node (lf 11879702695) (lf 1144026463994478644) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 909828290133966874) (lf 123709085573325) (lf 123709085573325)) (lf 3178765)) (node (node (lf 1187979) (lf 119859250413626) (lf 1187979) (lf 1187979)) (node (lf 136352328261814) (lf 9371954901322555981888) (lf 136352328261814) (lf 136352328261814)) (lf 14832853197) (lf 3440961)) (node (node (lf 2214846491) (lf 105557411659816) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 1103512761596231716) (lf 1581121) (lf 1581121)) (lf 1876169) (lf 3506547)) (node (node (lf 88859811120685952352403462) (lf 1144008871808237612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 107758448312328) (lf 14027399365) (lf 14027399365)) (lf 8121147495) (lf 102258474024971))) (node (node (node (lf 1089541) (lf 13422362664) (lf 1089541) (lf 1089541)) (node (lf 1369129474381430824) (lf 1144039658134208564) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 51132995624981) (lf 936849888569327652) (lf 51132995624981) (lf 51132995624981)) (lf 3277083)) (node (node (lf 1204243) (lf 116561655005256) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 9371927890719907987540) (lf 105015911276699) (lf 105015911276699)) (lf 1585320401457348688) (lf 3342667)) (node (node (lf 1297089471455674392) (lf 1035927976698888232) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 9445602264933327044768) (lf 134701986136112) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1957999) (lf 3506557)) (node (node (lf 10994466657705893576714) (lf 9150503889449974857772) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 8781316788803793485836) (lf 44535388921925) (lf 44535388921925)) (lf 958573) (lf 116553870114827))) (node (node (node (lf 882795696851353733) (lf 123156845821996) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12550856883) (lf 9150539923744552026166) (lf 12550856883) (lf 12550856883)) (node (lf 1843353) (lf 882796792738512934) (lf 1843353) (lf 1843353)) (lf 3162411)) (node (node (lf 116558232961156) (lf 125358553464916) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956091) (lf 12349038600) (lf 69823350956091) (lf 69823350956091)) (lf 15369789635) (lf 3440987)) (node (node (lf 87650737709102135901454371) (lf 1117002666804314152) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55531042054213) (lf 134703328510020) (lf 55531042054213) (lf 55531042054213)) (lf 17114718415) (lf 11543085067)) (node (node (lf 59926672416805) (lf 981884780365135924) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793849485) (lf 828755799320117260) (lf 121509793849485) (lf 121509793849485)) (lf 17181958382) (lf 981886979388424203))) (node (node (node (lf 1269899) (lf 17046683700) (lf 1269899) (lf 1269899)) (node (lf 1396180759832092722) (lf 8043699252721969889338) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 104576584816600607743361050) (lf 1071964475802632260) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522869)) (node (node (lf 1319065) (lf 136354877866086) (lf 1319065) (lf 1319065)) (node (lf 140200686117047) (lf 134702523645972) (lf 140200686117047) (lf 140200686117047)) (lf 15369789637) (lf 3457381)) (node (node (lf 29140078338053) (lf 1035953265466703912) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412634141899923931268) (lf 90164651393032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 811091) (lf 14227767307)) (node (node (lf 792728653582860428) (lf 981890277923356724) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 6494001592850987663380) (lf 6375989323) (lf 6375989323)) (lf 3187075) (lf 105563317338136)))) (node (node (node (node (lf 548899) (lf 7822284261949826400280) (lf 548899) (lf 548899)) (node (lf 12819226795) (lf 1035944469373550644) (lf 12819226795) (lf 12819226795)) (node (lf 14027432137) (lf 828759099197227040) (lf 14027432137) (lf 14027432137)) (lf 3162383)) (node (node (lf 1302667) (lf 136351925076026) (lf 1302667) (lf 1302667)) (node (lf 136352328261784) (lf 9371927884122838220872) (lf 136352328261784) (lf 136352328261784)) (lf 1008927827197329612) (lf 3178821)) (node (node (lf 6375596059) (lf 119852807651368) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 1103486373450989606) (lf 175926222913568) (lf 175926222913568)) (lf 16040878251) (lf 3424633)) (node (node (lf 126456052375714) (lf 8412535047308448284716) (lf 126456052375714) (lf 126456052375714)) (node (lf 99739700883462732043010058) (lf 5903624713299868942348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798647) (lf 139646432772107))) (node (node (node (lf 4630585349) (lf 15033172008) (lf 4630585349) (lf 4630585349)) (node (lf 106114751766673) (lf 8264979114614571089974) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726246480931749908) (lf 828755801064947750) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3211553)) (node (node (lf 1269907) (lf 126457259802696) (lf 1269907) (lf 1269907)) (node (lf 855787295844221082) (lf 9371954915616207143002) (lf 855787295844221082) (lf 855787295844221082)) (lf 15101304993) (lf 3178833)) (node (node (lf 123708011454617) (lf 954865381221548072) (lf 123708011454617) (lf 123708011454617)) (node (lf 5033746499) (lf 134703329247300) (lf 5033746499) (lf 5033746499)) (lf 1648386740299874350) (lf 3408255)) (node (node (lf 11611234467) (lf 9150539918246993887276) (lf 11611234467) (lf 11611234467)) (node (lf 59928820162629) (lf 828747003226963980) (lf 59928820162629) (lf 59928820162629)) (lf 2105565) (lf 123154631229492))) (node (node (node (lf 40134925950981) (lf 139649520484396) (lf 40134925950981) (lf 40134925950981)) (node (lf 12550824083) (lf 8412724203990356328502) (lf 12550824083) (lf 12550824083)) (node (lf 15101239497) (lf 101166881488944) (lf 15101239497) (lf 15101239497)) (lf 3391789)) (node (node (lf 1499289) (lf 123159932829786) (lf 1499289) (lf 1499289)) (node (lf 69823216705591) (lf 134704133701640) (lf 69823216705591) (lf 69823216705591)) (lf 15504007331) (lf 3277151)) (node (node (lf 15235063971) (lf 1117004865827602472) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 134706147213382) (lf 117111747289283) (lf 117111747289283)) (lf 17248936113) (lf 1138740)) (node (node (lf 11068532859376786292748) (lf 1116992771199516724) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793800333) (lf 936849886958714892) (lf 121509793800333) (lf 121509793800333)) (lf 17114710206) (lf 1144016568389681163))) (node (node (node (lf 1207006482449645572) (lf 112162400469046) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107957927) (lf 8265123232001670463546) (lf 101717107957927) (lf 101717107957927)) (node (lf 14765744282) (lf 936859785516154954) (lf 14765744282) (lf 14765744282)) (lf 3506487)) (node (node (lf 50031738740763) (lf 819749693805658152) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309471) (lf 1103473178908606496) (lf 105015911309471) (lf 105015911309471)) (lf 1099004218327990436) (lf 3457383)) (node (node (lf 94569074278532) (lf 1144050653250650152) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027628456416746422278) (lf 91264163037192) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2007267) (lf 14630871130)) (node (node (lf 1433647) (lf 918844280247222324) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 855785094202769428) (lf 7449862223) (lf 7449862223)) (lf 3318163) (lf 119856968712216)))) (node (node (node (node (lf 1335429) (lf 9371846792941266337816) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 1026940568519524404) (lf 16040583343) (lf 16040583343)) (node (lf 15101206729) (lf 909828290536620064) (lf 15101206729) (lf 15101206729)) (lf 3293455)) (node (node (lf 927837191354318986) (lf 116561118134336) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11585104751532957909018) (lf 8412670172889455689804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 69825498701855) (lf 3211591)) (node (node (lf 12819112095) (lf 136347495333928) (lf 12819112095) (lf 12819112095)) (node (lf 106115557105825) (lf 1103496269055787046) (lf 106115557105825) (lf 106115557105825)) (lf 15973761194) (lf 3539321)) (node (node (lf 22542605918217) (lf 8412553061706957799468) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 6493920523659648335884) (lf 13893214411) (lf 13893214411)) (lf 206716307161204) (lf 954857684640038919))) (node (node (node (lf 2483200005) (lf 11543150636) (lf 2483200005) (lf 2483200005)) (node (lf 864788446912544912) (lf 8265006136212335362102) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295802005) (lf 882806693175001126) (lf 14295802005) (lf 14295802005)) (lf 3162407)) (node (node (lf 46732801122323) (lf 119860458373196) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559227) (lf 9371972933313251541088) (lf 12953559227) (lf 12953559227)) (lf 141302345375905) (lf 3342673)) (node (node (lf 1008911880453079192) (lf 1116994970222805032) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15235326147) (lf 114361558327376) (lf 15235326147) (lf 15235326147)) (lf 2089199) (lf 10200743943)) (node (node (lf 12550758563) (lf 8412724198492798189612) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 828750301761896460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1810621) (lf 139647305891892))) (node (node (node (lf 9740205152082650513412) (lf 13422362676) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1387172460461703188) (lf 9371981917422762115126) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1117015867118911640) (lf 882809992917844030) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3211569)) (node (node (lf 1253401) (lf 139652607492186) (lf 1253401) (lf 1253401)) (node (lf 96111964126363120197550110) (lf 1103463281961631756) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 59930162520133) (lf 3408225)) (node (node (lf 12013887651) (lf 1117009263874179112) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 76970511663112) (lf 125907840344261) (lf 125907840344261)) (lf 140753461969072) (lf 12483387450)) (node (node (lf 97318390292621) (lf 918836583665713204) (lf 97318390292621) (lf 97318390292621)) (node (lf 990904631520952460) (lf 6051252713483388846100) (lf 990904631520952460) (lf 990904631520952460)) (lf 17249067201) (lf 1008926172627337306))) (node (node (node (lf 112711552835717) (lf 125356540198966) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292339) (lf 9150485886046581620800) (lf 12819292339) (lf 12819292339)) (node (lf 6510321755) (lf 7674728344649111994430) (lf 6510321755) (lf 6510321755)) (lf 3440955)) (node (node (lf 85232590957989897410068490) (lf 918828887084204072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833775) (lf 1103473179177041956) (lf 140200551833775) (lf 140200551833775)) (lf 13208400238163494748198) (lf 3244399)) (node (node (lf 1026915284114751620) (lf 900814488306352172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106338197510) (lf 107764488110088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 991349) (lf 15301640203)) (node (node (lf 7449485359) (lf 1026930672914726964) (lf 7449485359) (lf 7449485359)) (node (lf 130855844045002) (lf 7453367392674450538516) (lf 130855844045002) (lf 130855844045002)) (lf 3547567) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 426024) (lf 1335443) (lf 1335443)) (node (lf 35737416605737) (lf 1035951066443415604) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 828759099465662500) (lf 6107603027) (lf 6107603027)) (lf 3490073)) (node (node (lf 11879587985) (lf 126456722931776) (lf 11879587985) (lf 11879587985)) (node (lf 103916399648939) (lf 9150611993433217990732) (lf 103916399648939) (lf 103916399648939)) (lf 12913288357382577569822) (lf 3342663)) (node (node (lf 1318945) (lf 918834384642424872) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 134702523875376) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7315693645) (lf 3391869)) (node (node (lf 1333088032240467976) (lf 8265042159511796252716) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14698537163) (lf 666609715362562060) (lf 14698537163) (lf 14698537163)) (lf 1007707) (lf 100059182432267))) (node (node (node (lf 13221601413) (lf 109962706092076) (lf 13221601413) (lf 13221601413)) (node (lf 3557187619) (lf 9371846809433940754486) (lf 3557187619) (lf 3557187619)) (node (lf 2040021) (lf 101166210596902) (lf 2040021) (lf 2040021)) (lf 3326247)) (node (node (lf 83572884127876) (lf 136353133035596) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 134701180551176) (lf 1564735) (lf 1564735)) (lf 6913024067) (lf 3473749)) (node (node (lf 2617548835) (lf 1144019866924613672) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 134702925660222) (lf 46734143692867) (lf 46734143692867)) (lf 17114718383) (lf 327687)) (node (node (lf 26941055131661) (lf 837769590141796404) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301387) (lf 8781388846397831544844) (lf 121510062301387) (lf 121510062301387)) (lf 14093884496544902529118) (lf 981884780365135883))) (node (node (node (lf 221195) (lf 15033172020) (lf 221195) (lf 221195)) (node (lf 34638307680295) (lf 9150449853951027707962) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 1071961177267748926) (lf 52232909840411) (lf 52232909840411)) (lf 3391797)) (node (node (lf 10805780629) (lf 139653010145376) (lf 10805780629) (lf 10805780629)) (node (lf 106115691405471) (lf 134699570216972) (lf 106115691405471) (lf 106115691405471)) (lf 13134604257418382426148) (lf 3539297)) (node (node (lf 55528894275619) (lf 1117012562409111592) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311429) (lf 101165002031112) (lf 125907840311429) (lf 125907840311429)) (lf 974899) (lf 13422362635)) (node (node (lf 103915728511141) (lf 1035930175722176564) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 828752501322055700) (lf 5436465223) (lf 5436465223)) (lf 2105569) (lf 94568200896536))) (node (node (node (lf 918828891447050372) (lf 105565599039546) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288719513) (lf 8043735284817523802176) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 114355518177350) (lf 6510321741) (lf 6510321741)) (lf 3309887)) (node (node (lf 981871590588432522) (lf 1116987273641295912) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9371810785588751548574) (lf 1103486373316771876) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1892581) (lf 3482023)) (node (node (lf 56628540153895) (lf 1008900880973856812) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 130854232637448) (lf 44535120453641) (lf 44535120453641)) (lf 2040053) (lf 16643981323)) (node (node (lf 4228243495) (lf 1008918473160097844) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502292552) (lf 7453223280784909303834) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3227913) (lf 1026904284635398168))))) (node (node (node (node (node (lf 286731) (lf 1008889885857579032) (lf 286731) (lf 286731)) (node (lf 12819243183) (lf 981901273039798324) (lf 12819243183) (lf 12819243183)) (node (lf 14027448525) (lf 936849887898239002) (lf 14027448525) (lf 14027448525)) (lf 3195149)) (node (node (lf 1302673) (lf 123157785346106) (lf 1302673) (lf 1302673)) (node (lf 1116998273120780440) (lf 9372062987713613070400) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15101305045) (lf 3506497)) (node (node (lf 4228128799) (lf 109955995041832) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 1103478676869480486) (lf 35738356162593) (lf 35738356162593)) (lf 2040009) (lf 3252619)) (node (node (lf 127005875298467) (lf 7379517379178834346028) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646789) (lf 6308806664) (lf 1646789) (lf 1646789)) (lf 8121147447) (lf 116553870016519))) (node (node (node (lf 872488965) (lf 13690830888) (lf 872488965) (lf 872488965)) (node (lf 106114751783085) (lf 1144040757645852724) (lf 106114751783085) (lf 106114751783085)) (node (lf 51132995510293) (lf 882795691616272420) (lf 51132995510293) (lf 51132995510293)) (lf 3293467)) (node (node (lf 1812111379) (lf 119860189937736) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 9372062998708729348180) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401457348640) (lf 3391821)) (node (node (lf 106113677910169) (lf 1144014369366392872) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602263833815416992) (lf 1103496269726875696) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 69826438291535) (lf 3539325)) (node (node (lf 10994520702000933650442) (lf 9371864818334892130348) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 6051225687487578062860) (lf 44535388921869) (lf 44535388921869)) (lf 893021) (lf 116557561364532))) (node (node (node (lf 73735) (lf 125355869110316) (lf 73735) (lf 73735)) (node (lf 12282388643) (lf 9371900852629469298742) (lf 12282388643) (lf 12282388643)) (node (lf 2040009) (lf 936839987327451174) (lf 2040009) (lf 2040009)) (lf 3195179)) (node (node (lf 116558434312324) (lf 126458065109076) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823350956087) (lf 134702925594632) (lf 69823350956087) (lf 69823350956087)) (lf 15369789603) (lf 3490139)) (node (node (lf 11208532131) (lf 954875276826345512) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1103512763743715396) (lf 55531042086981) (lf 55531042086981)) (lf 2105583) (lf 11543863340)) (node (node (lf 59926672416781) (lf 1008906378532012084) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 7453250294686092181516) (lf 121510062301381) (lf 121510062301381)) (lf 140754603065534) (lf 1008908577555300359))) (node (node (node (lf 1400971) (lf 102266795671606) (lf 1400971) (lf 1400971)) (node (lf 1396180759362289702) (lf 8412634134196832010298) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 104576584825607806998102042) (lf 114361557975110) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3359031)) (node (node (lf 1515673) (lf 139653412798566) (lf 1515673) (lf 1515673)) (node (lf 140200686117039) (lf 101165002874900) (lf 140200686117039) (lf 140200686117039)) (lf 15369789605) (lf 3506533)) (node (node (lf 55528894341157) (lf 1117018059967332392) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 936838887815544840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 811059) (lf 14228217940)) (node (node (lf 846773498580123788) (lf 1026926274868150324) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731147) (lf 828753600833699860) (lf 7449731147) (lf 7449731147)) (lf 3195139) (lf 109961363914776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043681219631762702360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452267) (lf 1117009263874179124) (lf 16040452267) (lf 16040452267)) (node (lf 15101206733) (lf 855785095008075808) (lf 15101206733) (lf 15101206733)) (lf 3211535)) (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (node (lf 1531963) (lf 9150620998433449492552) (lf 1531963) (lf 1531963)) (lf 53332690034767) (lf 3195205)) (node (node (lf 6375858207) (lf 123151745187880) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 1103489671985922086) (lf 106115691389105) (lf 106115691389105)) (lf 16040681643) (lf 3449251)) (node (node (lf 126456052433063) (lf 9371765739143089799212) (lf 126456052433063) (lf 126456052433063)) (node (lf 12175202411205714526218) (lf 6051198665889813790732) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2039929) (lf 819749693805658123))) (node (node (node (lf 1409392645) (lf 15301640232) (lf 1409392645) (lf 1409392645)) (node (lf 12953460909) (lf 8412553067204515938358) (lf 12953460909) (lf 12953460909)) (node (lf 12544308438262509764628) (lf 828759099599880230) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3244321)) (node (node (lf 1466515) (lf 136352864600136) (lf 1466515) (lf 1466515)) (node (lf 855787295844155546) (lf 9371972930014716657754) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709890896033) (lf 3211601)) (node (node (lf 123708011454609) (lf 981886979388424232) (lf 123708011454609) (lf 123708011454609)) (node (lf 5570617411) (lf 16443179078) (lf 5570617411) (lf 5570617411)) (lf 13503584176538181550126) (lf 3441023)) (node (node (lf 12550774955) (lf 9371900847131911159852) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 693631313126834188) (lf 44535388872717) (lf 44535388872717)) (lf 2105533) (lf 125351036878859))) (node (node (node (lf 40134926082057) (lf 12214255668) (lf 40134926082057) (lf 40134926082057)) (node (lf 837769598262853778) (lf 9150593966940080570422) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711852185) (lf 909828291610361904) (lf 16711852185) (lf 16711852185)) (lf 3440941)) (node (node (lf 1499283) (lf 125358956118106) (lf 1499283) (lf 1499283)) (node (lf 69823216705567) (lf 16442441736) (lf 69823216705567) (lf 69823216705567)) (lf 1859779) (lf 3293535)) (node (node (lf 11476983971) (lf 1144026463994478632) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 134704133816400) (lf 125907840311491) (lf 125907840311491)) (lf 2105553) (lf 12214255627)) (node (node (lf 11068532857727317475340) (lf 1144014369366392884) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 990906280989769924) (lf 909804095509413900) (lf 990906280989769924) (lf 990906280989769924)) (lf 17249067257) (lf 918844280247222279))) (node (node (node (lf 9887797121270128132100) (lf 116560447045686) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416639155) (lf 9371927876426256826426) (lf 12416639155) (lf 12416639155)) (node (lf 120960977551514) (lf 114361558089808) (lf 120960977551514) (lf 120960977551514)) (lf 3522871)) (node (node (lf 50031738707987) (lf 837764092583575592) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200551866551) (lf 134702523744288) (lf 140200551866551) (lf 140200551866551)) (lf 1892455) (lf 3195245)) (node (node (lf 125355869642914) (lf 819749693805723692) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217785703672605851654) (lf 936839987327189000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007219) (lf 15033171979)) (node (node (lf 3288719403) (lf 954873077803057204) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 882806691967041556) (lf 14027448523) (lf 14027448523)) (lf 3350935) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 8486457120597125791768) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 1035947767908483124) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 936849888300892192) (lf 14027399313) (lf 14027399313)) (lf 3326223)) (node (node (lf 10805715085) (lf 119859653066816) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957843482) (lf 9150539935839179931724) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 69825364451407) (lf 3227975)) (node (node (lf 1302683) (lf 139646432870440) (lf 1302683) (lf 1302683)) (node (lf 106115288670369) (lf 134701315244070) (lf 106115288670369) (lf 106115288670369)) (lf 15973564586) (lf 3187075)) (node (node (lf 26940786663433) (lf 9150422824656682041388) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980291) (lf 828743704692031500) (lf 13758980291) (lf 13758980291)) (lf 25233924212) (lf 954857684640038923))) (node (node (node (lf 4630683653) (lf 100067101294636) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 101166210400294) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3211559)) (node (node (lf 46732801155093) (lf 123158993305676) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 9150621011627589025888) (lf 12685107373) (lf 12685107373)) (lf 1153045214430625952) (lf 3375445)) (node (node (lf 8265006124671624741008) (lf 1144016568389681192) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15235375299) (lf 16443179102) (lf 15235375299) (lf 15235375299)) (lf 1958095) (lf 10200743947)) (node (node (lf 6862972516324592599178) (lf 8486511174787770613804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939107644646129676) (lf 6272631652368769122316) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140753864720572) (lf 837769590141796363))) (node (node (node (lf 9740205152083657170950) (lf 13690830900) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11363716796102272647188) (lf 9372062982216054931510) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 104465953243198) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 18143619751945) (lf 125359358771296) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251522628260181950494) (lf 666609718919331852) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 59930162520101) (lf 3440993)) (node (node (lf 15235113123) (lf 1144030862041055272) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342661) (lf 738671705165299720) (lf 112713432342661) (lf 112713432342661)) (lf 1007735) (lf 12885426187)) (node (node (lf 103915460059301) (lf 981886979388424244) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989720716) (lf 828750302298767380) (lf 990906280989720716) (lf 990906280989720716)) (lf 2105593) (lf 1026940568519524363))) (node (node (node (lf 774698310208405636) (lf 126456051843126) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388647) (lf 9371846814931498893376) (lf 12282388647) (lf 12282388647)) (node (lf 6241869909) (lf 936853181466984510) (lf 6241869909) (lf 6241869909)) (lf 3506491)) (node (node (lf 120409073901723) (lf 954857684640038952) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833759) (lf 747687706351681572) (lf 140200551833759) (lf 140200551833759)) (lf 15504007335) (lf 3285391)) (node (node (lf 125355869642884) (lf 918828887084269612) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646665) (lf 12348604424) (lf 1646665) (lf 1646665)) (lf 958565) (lf 15301959780)) (node (node (lf 3154468903) (lf 1144024264971190324) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 7674728321559367811092) (lf 1712209) (lf 1712209)) (lf 3383707) (lf 139648178307096)))) (node (node (node (node (lf 1597587) (lf 12214255656) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681343016) (lf 1144037459110920244) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107586627) (lf 855785095276511268) (lf 6107586627) (lf 6107586627)) (lf 3522841)) (node (node (lf 14027071633) (lf 136352327729216) (lf 14027071633) (lf 14027071633)) (node (lf 103916399648923) (lf 9371972922318135263308) (lf 103916399648923) (lf 103916399648923)) (lf 1843297) (lf 3457353)) (node (node (lf 53330676293663) (lf 954863182198259752) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545776) (lf 101166881923120) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7315693613) (lf 3416479)) (node (node (lf 1333091880732491784) (lf 8486403088396713525292) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698504387) (lf 7453151215494289850380) (lf 14698504387) (lf 14698504387)) (lf 1007675) (lf 100064886702132))) (node (node (node (lf 11074183301) (lf 112161729380396) (lf 11074183301) (lf 11074183301)) (node (lf 3557187603) (lf 8412634131997808754742) (lf 3557187603) (lf 3557187603)) (node (lf 1745049) (lf 1071957877524906022) (lf 1745049) (lf 1745049)) (lf 3408169)) (node (node (lf 954846693886673028) (lf 139651667968076) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244535) (lf 134701314785288) (lf 35738356244535) (lf 35738356244535)) (lf 6913024035) (lf 3490133)) (node (node (lf 2885984291) (lf 918844280247222312) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 1103496270666399806) (lf 55531042021443) (lf 55531042021443)) (lf 17114718439) (lf 327691)) (node (node (lf 59926672416811) (lf 864791188308672564) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082829) (lf 828753600296828940) (lf 114912724082829) (lf 114912724082829)) (lf 14093884496544902529086) (lf 1026920777309929483))) (node (node (node (lf 352267) (lf 15301640244) (lf 352267) (lf 352267)) (node (lf 65425170161703) (lf 7527172404258653405242) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961290) (lf 107764488126532) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424565)) (node (node (lf 12416393365) (lf 126459138850916) (lf 12416393365) (lf 12416393365)) (node (lf 140200686117051) (lf 1103496267310956556) (lf 140200686117051) (lf 140200686117051)) (lf 13134604253569890156580) (lf 3375461)) (node (node (lf 29140078370853) (lf 1144034160575987752) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 101165807435784) (lf 125908377182341) (lf 125908377182341)) (lf 1007715) (lf 13690830855)) (node (node (lf 103915728511117) (lf 900825483422728244) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 7010501419716539875348) (lf 6376005711) (lf 6376005711)) (lf 2105537) (lf 10200973336))) (node (node (node (lf 385055) (lf 109963645616186) (lf 385055) (lf 385055)) (node (lf 136902151184567) (lf 8265096213702441074752) (lf 136902151184567) (lf 136902151184567)) (lf 6241820749) (lf 3326271)) (node (node (lf 981886983952621706) (lf 1144008871808172072) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9371810785588751483038) (lf 134701180829732) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2040039) (lf 3359091)) (node (node (lf 88858040197222780681601030) (lf 1026915279751774252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 882809985133166600) (lf 44535120437257) (lf 44535120437257)) (lf 2007269) (lf 16644137080)) (node (node (lf 7449468967) (lf 1026932871938015284) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252525640) (lf 828753601236353050) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 3260681) (lf 774702702281457688))))))
set_option maxRecDepth 524288 in
private def p25017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a82344c68b0d1119e634586788ccb1a2c33246438d16190a30fc68b0c3d1b6636d86d88d8f1b6c36346bf8db61afa355c6db0d551bb637e86ec8d531bf4354469f8dfa1a7a372c6fd0dc91bae39586ee828b1cac0a246818e561baa291c6810a451bde34086fa8da71a0436946b58d021ad2348c6810d211b4636886f88d9b1bdc36646318dee18c2319c7190c651a3e38c868e8b531c9c2d447058e4a16a237fc71d0b511bce39185a88de31c842d4456b8e0a15aa377c6ff0ad5148e37985228c671bbc29145eb8de2148a0a2c6330289003e2f5800e8bd317a4007462f808e18ba67bc04919ed351e0828d889a4715ec6914cc980ce332265dc06719750e8603483a080fb018c03e41b780ce06da649c067192501e6031807880ef018c03b407b80c601ea276c57f09d910de2c0843681fb019407e40fb80ca03ea080c0650201037e06f8d469b17044c07180d28c5f18bc0284d8980ba029c0784d87899e008a328c6610dfa1942685c2b903c5191e68586469b0b1ab42004d83856e0aba6c0c5350b9717442e5467d8da219f2192c5ad0b6a0c7a18ec3250b5e0c72352c6810d49188638b86209aff044c13980d29afb051c1098d189af7044c04a4d1989f2062a309cd19034d020e309808290cf219c163887c8c371bdc30d4d7986fa0ffa34bc3070245184604186110e0e1a5c6b04d638d2617e2306c0831ac618322f6c04700c217b46b24ceb808233aa6bbc32d072133de0fb8cf69aeb02846ba46a38e321a8a6bac067040602526b9c231012935c604e81329adf09e41814d6d840a02526b5c37f07f935a6013806e8a5f1b4437c852e9acb0f6c023832d1ac9359e0238d6586fa0dba6aecd5d0105358e38b86ad07fd3586023837d06e5357e20980949abb18442fe80548c2f185c0414d5b8b7612726acc5bb05ad326e2518c9a9aaf17f43584d558c1a020a6a9c4fd02dd35460dc822082ef05dc0c047018e3e1c042b54919858a24626a7c2c510f5353602381950056014232bc5fd0cad352e183822499ff128c201467b8dee19ea2f3c00f010633fc2f34627821601743134d498292079a6a3c0a91a391a76340869c8c4f0b54078867d0da2189a2f7c5ef0105351601d81d91a8705240b6460f8c1e020a680c291010634040784c9b8106100c64d860c8c5f18bc0914d41845e079a69fc04700d6014c69ec5fd0c1134ee10382fe8347017c0d14d298aea34a269cc21d061934de16283088ce71c7c3394d358d6a1a043054d33807e02f2698c70d0d0934be10281888b27164c696c5a90e161c7c38e46418dfa19022cac575083a11dc2ca45f38be61afa676c20519d934ae66084a69a53160c2c946c38e3e1b0a386c70f0e19185630a80828d731c7c35c4d278af608ec12a4d25881e1552691c23b04a5348608c83029a3f090416682948e531cac3948ce09a3b046c13880d29a37069468cc08319fe191a322c7170c8918be31785fd8e0e17f2338c72b0ce1345e04f84b3026d345604883029a2315ec1298cdf0b25181e68886069a27191c688cd0b0441341638c860699eb33d41104c958ad616a464a86fe8c771c643234635820a020c03685ef8c1a1c5c30245ed8d3a020c2f786168bcb18d431d85e50bda17e434d8d049a1f18440414d059a0a0152686c7070d2d342e38c86549a1301a4683c3ef012919662f686589a0b00141b74cf180c633c2679c051010633cc2fc46258dee1892681c7170c69188e38c86228d271c5c3494d018c4633fe38c860e99fb18ac0924cfb810e08d267cc5ed0c7505de31d80830bda18520b7c16f002a05da07fc06501fd33de0a1817e99eb020c3298cf38e2e1832678c03900ed33be0438089060533b60a3818899d710d40614ce98422339e0a3818a99cb160c2df8c89990e164238dc017004205b22fbc5bf0e5217dc38d85a885fb160c64442fb85fa023c17d4ca58ba219be29d85c68beb17d43374153994a19c20a8c15102a615ca2cac42b0d7e16542f9c5f30e25338e2c2859099c3160c66b4cd199a219c266fc70b0cbb1c7c32e45f18e1a17c4342830899bb085c18445c18b16170266dc1210615199e395866699b3129435c871f0da9335e2cd85c099ab1ca4652c72b0cb5197e2d48ca50cbd1c0e381856a99a7104c2aa46bb8e1e1aea30ec5f30c3933463958708999f027411a4ccd8e1e197a665c23304560252664c20d036d331e2458359079d178e20e84210696003c34687170bc533162428399079d330e2528cc18e1a1c3c36b4cbf8b160b1c1314cbd8026007c1b1414b829605241584cbb8292075c0db4cb98b5a16d42438135196f04cc08a831e996b0ae415a899281bb0374659c0a9017932c605e801d02e532be15b82b0995b0ae42db4cab811602440994ca98aee138c653c5a90dc6329638787209947052c0a685729943166464fc0e908a932761ed84008d931c5c364413989120f5a09ac139010e04d264dc7170d5912d625a84af0b6d3266034833307760fbc1d04c978b520c2438e871f0d053256395871a9927053c0db4c918aea164c26e870b0dc31c7c3704c8f8b3a11e429081cb839616a432886fd0e45323624485b6991711d42304c898b2616fc643c709190b1cac39445978aea165a641c5750b0e1652640c59f04820afc1494191829e082c0c84c7f82fa066a2c8c5750b21) (q (ReplayFast.packedGroup 6 0xc2a732c03d00f931ae6328b7d06f631aa6a0c57b1a81398e5b48c3506f630da730c6e90c86066a72fc16109c5397609683269cb715ac72cc6bf0851395e29285be9cab1c2c32e8d269ca7018c0088067003605cc0f44e5180c6019c0f34e4f89ba393637286608f3f0ae43cf4e4b84720952721c6d10c290bf62ba82cd05f9350632f8d228f071c2c32e8d228eef1074215476d80d20194241846e8eab1ce43a680b70ecd1d46215874784aa06fe33286c0811b06fc00c808d01a6112c3bf45f78de61b9426d41bf8eaa06fc3a882cd04ca1e0a0dfc76d0eaa06fc3a885870aea11cc2cf806900ce35043a38d970a2e09943bb85250f06147c2fb4d418b6a1e7e03180671a8119ae2cf86da84cb01a40338da4837f1d443b684730b6a15d43aa859f00c6019c12085870eb20994334866b0ce61b6c3428c810612085c0df81e70e8d1db63a88755011a0064069879f0eda10fc725479f8eaa177c3cf87511c8e0af416685c90f051e7e120823b0f3d1db6721876c9c8f161c7234e4b8b0e09042ba859f00d2019c3b38759083a0afc13286690e0212e428c4e498b0e0904723c2651c8b16442fac5f50e29390e034806508dd38de12a872f8cca38da377c6ef0e5d390615c822f064d381670284289c7f16d41934e3d8a6a155271dc5750b221c2c71cc6e10db6157c26e4e378e2a164271ac20b029e062a719c20519cd25064a88947068625020abc15502ae15ca718c09d062e08d2717c4f106e538b603083e50d4138ae0fe810f1a1d38a608c82a701f5389e04e8e25822a0252711c20303a238860a481b68e531ca43844e1f874e0e945cd4269813e025c5d0426184c21574134438d88ba0e32303c03f018500c601886068e0b1b643824e1d80ce083404a4e1b9a0a01aa323c04309d605ca10fc22d057201cc0f341a383de087c32381a29c3307bc09f81bb0349181e1d381c30c0e01ba70bcccd0d09385616c82450555384e1668c83190e335a708c17d1865383e25d84dc9c1b176c2db4e0b890e16da063c0ab01f50306063801301810da619d842886c30d8400b83689c13175c2db4e07807a0f0c19983629c0b1afc3824e03892211d42534e018d721b8426d8dff8aca10a21dbc47f068e0eda14bc2c5052d37f61ac84369bf708e416382649bf30d642764db9873236e26fbc675199a349a6fac1af195d37ce26185129be30af41564def890a0e642354ded8daa12926f5c49108c537a635f87130b21379e02e80611b9a107436286bb0855379610682fe9bc71c2c2c84de18bbe16da6efcddf04a9131626384c50045377e2ae85909ae708a46b94ddd856e16da6e6c4771b99376e698830a9bb30af41854dd7835e14526eac5a90aae16426e9c1af0555374611d82989b9f1b1438685909b9b10742324d21841a0a9c690400780921a6c6868cf91a1e001c0c043e780c20f9c3504dcb80c6025c04a4dc9802605b26e3c5b5079d3716242846e8c5b048c316806a9b8700f403c4dc19a0a1a521b7c36f1ac601525e8c4c90a252f3e5e884f1179d36fe240848901fa004c03c4dbd822e02b407d4dbb89d60e1c1b24db9890211aa6dbc11101f536d601983af00dd36ce0dd8ce4826f044c18881369b0f13446c34db1813a04c2680c69d06d9184e02f81f91a010c6e02f81f90522184a0d3c63b034d0c5618d83150b6d36be21a83669b5b0f7c3504dab82360252189c3130b6d174e2e985c89b53009c1bf83af1a7b014c69e806c9b4f15142e24da58a6a145a6d1c4750de118361f0860c9b43024c20d4d9f891616da6cec301048a0ac216ec2dd0129003e0928631001d366e194836c9b3314dc04a462d9a0a18b26cbc4c30a31365611d82929b27348c0a982929b230ebc0364d8f804205ca6c6c54f0b6d36260ba802106c935fe35086170bf21a7402a800506d933f63508cfc9aef1b442964d69994605d26b3c5fd00a9356e08d8d558152034a6a5c02f00d534fe01d809703c201da658c1ef1961347e65384e09a2700740ba4cff813e04ca672c1ef027e32c668981a499170cd42b9472b821a1a82393c5d30b891c96333865a8e47027c20d4721813601da0bbc04902ed178e20f85e28bdb0f8c2f645e58096179238fc3df19fd1c760f98d4a8e3301846bb471787da356a387c05b1a7d0bf62cd82fc8e0f00fc658470387ba359a37fc05b1ad11bf62cf8d1e8df7166c67245c18b36170202ac04700a90146023805080a7011c0294057808e015a233c59d08cd118e2ce846288bf167422f44df8aee137a270c57709c103c602e80f082ff01240bf406f80b601ba0d2c05f034903ce02e80f281eb017407a437180960dc21b7c04b06dd01ae02d806a871f01841c7436d80960db21bac04b06e90dce0258372830b01240c24181809206020c1c04903050e36030838c80db016c03642578af6095a12ac57b04a909662bd8258885f15e4217442d8af210b2215c5790855094e2bd8252834f017c0d3439180c20e422dec59b0b790a4e2cf829288cb167423244618b3a118237cc59d19150a662cf8298852f167c14b42958b3e0a52214c579085116fe2cd85be8b87166c2e144e38aee138a26dc57709b513762bb84dc81c7038c6bf46ef8e1e1c0a335c70f0cd51b8e38786e28db71c7c37f46a78e3e1a9a326c71f0c9917a638385e88d431c5c6aa468b8e2e) (ReplayFast.packedGroup 6 0xac2478c16702c623c254dc47708fe2a6a7f1c47708fe27ea215c0b708553f861a284288d0b1b8c3424fdf80860d9a7eec47711a93b4e11c8ed29fb70d1c7004fd988ee11ec4664fd7816e1d427eac5af1de5367607e8d9d055d3f4e0af89509fa31d1c2174fcf82c623fa7e6c27f04f51a0634087089f9712ec2c28c909f9308e42c686ea939716144e54cdd857a33727e3c16112151c1609087049c0b15e47024fc5816e1f9a75fcebf19053f0e23d885c9f830304571461f881e12da06dc6c10c3e036a7dfc57d1d9d3ef610b8fbb87ee14942aa4fb9807601f27dbc1671f6b08e412943378042005c19b4fb38de21b8c7824fb1814208d27d7c11d1ead3eb615a824505b20ab2779c2351f410cde19b83331de53eae276850506c53ea67d488b308fa230a7d4c47f08f622da7d3c03b00f13e8e11c8fa29f4b1b9c37486650d7e3e9412b4f49842e078a3a8c7511e913e962b4842c9f47056c1294fa187de0fcc2aa4f9f82c6383a355c3fb0d553d1e7a3842c9f3b15ec2c94d9d81fa36727cdccaf1f330aac08c80fc994f329c26e4ebf84723afa7cbc07503cd3e5679c87529753017402d87791c6a13c45d44f9383a615527c8cf630b213e3e2cd87049f1b02441804f8b8ab6335a7c4c43f0179383615c8e0c9f0f02ac05e4f858aea15dc5114f838b9e17227c0c2c71bb537b63618dec8187007c00b80c29eff02dc12a45d98afa17642db4f7d816e16527bdc28d15f53de62b482529eef162c16385be8b9b0bbc2e64f758baa17127b9c1531b2933461628d2919a236527b8cd2719be34a266accd50b7d3dbe08b80ad01f93d262c8870b0cba1ae47a44f6d9d7e165a7b5c70b0b2d377e36d86f10e1633346ef4f69889603027b3c59916bd3d9605b87f69ec73b343854f61883a39a26e7c41d1cd2160c6e74f5f857a1ca27aec0b70fc93d6e24887289c1315f47044f59802e05ca7abc5dd096d3d5620383f31e4138362be8e0c998333042cb4dd19ba2054c6914ed59daa320a6edcddb19053d4e0b584ec941f15d42bc8a0e9ea3044404a4f4f845e3c827a6c0b70fdd3d2e04780fa9e833d0433a4f4988563d1e2b482549e8b166c2c185929a5b34b42cb4f438b06161c4e74f418e1a34a2709c58b1c2536ee0218dba8c27042c309431b82160c6a79fc05b1d251aae1a186aa9c5701247154d7987c235e209bc09d026d3b960538ee49d1f04347474e6d890a39b279ec5810ae538be1f58e2e9c4f081c7134deb88ea37aa38bc10f0e2d1c3e013870e9e4f010c7934f0d81323c32720c5df1c8135be08d8d6e9e770b1c2e04de788ee379a172c5d505c93c3e27b8f0e9deb083477a4e778ba239da649c20b19250dbe278836e9e73017402f8dd09e6f166c3794f3582ce073a799c24504f50b9617285c69e63058428f8e0e9e5f08140c74f2d803a004c0b94f2b828e0632794c6a10bcb00241b6436f86de1792744c1431d1124fe1a38345127d04f609e81fd02fd3c9e0e88f2589d605240b84f23899a008a644c58319113c862ef85549e3f0c0c18082b505613c762e282fe9e3702b468e4f19899e0e5c2894f179e2e3c6441a8163108d3c660af816110bd3c5e40d882f02ce207278ac01701793c4e08d83009e2306bc0f14f0f8ada0544102818a9e1b0754785c03d00ed36d619483dd1b6a1824784cd0d06d93c1e0998e7502613c1628e84da9e07161425d8e7b0b213a6e2788e9a9e0310c42db4eff820e1ca277ec6050d160e3a77dc37917113be623b841d0851322664485bc9ddf3bbc3574ef78be2165a382c70509513bd614d8cba9de705b42764ef18ba216da777c6a3071d3bb608481249dd712cc0994ee9890a0f4a255c3cb1b190c6625583189dcf00bc0364ee5805e02ea771c4550963122c21b4319896216da189c31906253b8636984989dbf04f40bf45f38be6165a5f5c55317d53b765ae8bf106fa2fca394c7291a513b6e12282ac8eef11dc3bb472f8e5e349a76ccc1706fa304a76bc19518493b56385865d1c953b4e2c886eb0e1118d602e86349da30ae46f04ecf8bbe39e2766c65d04b13b2e1bd8c629d9330d40cb8c4a9d8f15fc2db4dfd891637f2762c5830b793b0e1cc85129d830b146704ebf8e163af632e82529cab39542cb4ebb82ce147c2714eb998be2dda1b7c00d00060dba72fc51f1cbd317e1be837f18bd3ade2fc869306d937066e0806c9d6b02dc2174c31833230c2759ce4d04a53ac632b82209d5f074411a4ead856a0c8a755c1bf1a4d30760cb819518393aa60bb8ea7801a0dd2752c19718993a8e23483a09d4317fc34c837d06da001402945e58bca060274fc245056e0ab274ec13d1d3707fc0c04d6787fa359c3584da78ba2369a6b7c2111add3a661e18e9786660e8274ac0a701e53a4e0fa8d0e9d2305440c44e8f88ba03d26acc10f04023562746c09700ed3a2e19b85729d1307dc0c24393890a0e4c2354e859d0a18f2743c1a50c963a1637b852a9c87390c2954e8386be00fc2764e81824239fe6ed85969c2b0ad470a4e7d90be1fc405b88c48037062c00d80949cf71c2c37084da9cf30ad42db4e778a761712738c51d1ce139d62f08cac9ce7159c12b47518ab615743a84e718686136a737c1151c3939b61cc83d48d5712ec28e84db07621aac3734e6b898606ac28a4e6988ea124422f4e67858e))) (q (q (ReplayFast.packedGroup 6 0x1a42881c241052913a602f805d175505d62748174834704fc0dd81a28d23007c1b2460b8d22182a44ec8d90fe6048444e5101916222a424888a6a1ff21cc416817d11b1053e0a7820b031143f6004800d02ed43ee45088dd02421fda87ccf0f1c6613b287bc3ed07c2129287ac04904cd37161cc8dc4a053084c0c74c7da052156463e5029a0521642758ceb100a93b4e2bd8ed29327348c4c950f387b60ffa0bac04302e938ee2bb8e3b0ab2155c65346ef8dde335a878cfa10a6e144a877c5251e9d43b610683029e470ae41178f22a1d7010c84b50e9855a28a605680228b17162c5144d078222019404f8d06a1cf04cc0988489062935760238d5ca1cb05440c650e387c60cb41b650e1814e041407950df81360fbc1df8079002e0e8286ec4c30a29436e29a8514a1b3120c23650d7857a172286ac4c91bad434e23d8750a1a311f436d50cf8716144a866c23b05291b3e33e86ce84c709041314d2b9a56338a865c59f04761baa864cb6909e22dda863c241057e098a6e9c2b71ba53fa66eb81af20213a861ee8ea085e317441784fd99fb23fa2788c2b71e214316240846c94df166c5374f858af63e12861c37f005a014a7f3c5771fcd38e62bb8e38844f08b41138094a18311e437850bf890212da05fc041197a02fa81fc2e905ce02522e0c4910b81407e81f901ea17b0b144e950bb8c4617ea543c3ef0835295e52b8a86a17330cc0ca8b72a127131c84950b7898613b266ac2c519aa348a7f1c53921461552503cfe3140e11e44fc50b5847642a2537c59d0b3e29ba859c351086d42c62998514a15f06ec6ca50ad83423652855c06500ce0ac276cc2c51db1425e0349096a1530b1414a50a784f6033414650a5a0fa15ca84ec0932139428e10182090a29428610181b6a0b3021c82c4cfb811e33ea84fc54b1be5427604582349b2300cc6c8509b822e02b406950998112024c20d85549b9300746e450978666008a84ac3331f420e82849c01500423eaa33fc52d0dee19fa848c22f03d5423e2488c88941f15ec507462783f2189a846c2110315189e14886269bf7162c6fd4a5794e60afc52b508b858a0c2a76cd0431c2e348a0a4c4c31be614640a49080946f0e7c6f94a319db22d7a514cfb50e4a37ea4a7c521129d25ae278896a925328c451b491b858a28a2382c47d0e0924664948919123541be8408df2983b41bc5b08c1d1831422610e81c8a10f057c0cd508582be348a841c9571df2257a17fc089010e0bfa62dcc5b18dd420628c8539036d164e2ba8a550b2541f6123907ca0f309bc2b9506fa0f241ba83fc3f1083541f6124802292530b1c1668928a0f7084c0c54a5d88fa41ea51bca5d059a28da83dc3fb0951316e63885bb18b541e60cc819316d141de1248572a0eb08ec7b65073819a1152838c2c5052541be6178c1d16e128c616382c5146141b6124827a85030a0413d4f739a460b147b94ded847608e451647838f0634a265fc17d197d2ade2488dec8637050c18d42dd92c605f455b42db85b60b72804c167201141ae128842ca057059c81550698112021c180506794aa1642832c2070601418e16383089f8f3f1c4bc44118686397a178c2f10a7a171a202c411080a0252791c5df0645189e053862698fb31f426e44cb89963c8a830c34d086d36260218d88a0bb147c82e505f883a338638587090d8632146708460a0bb15dc0b386f10dc6333412c82530166159c82e84369a5b11ec2bb8d2c8d171a2c3024ed38b0e3b4a0dfc1bf08593dfe11c8f7e9f9f059c7e78984a0bb0cec27047fb82c21fea82dc3451df11be61a286f8a0ab05f427946f9a0aa1be26ecc1211bb13f4605b8fd0a0b3024420d4f458aea3d126f6c4751bda117a82bc34107f6336666c8ef8a0ab1b1435d8ef8a0a715a48194747816e1d1c3bb470587f61c12828c33b1df1413e05b8776a09b048418646a98d521af26f4c5871bd1412e1a08de99bd23be2661ccc30b211be620e86f8a0930b647994363802a00841b14e058ab638126eacdd50cca094c2b1855d0b25411e2c385851485411611c858704c5410e10e8308a08340ec1554a558b06161c2c28a54a07f11f423a89fa855b0ab41578067207540f60328067055d40ee125824d0045375638a8dd4a07314342b950378baa0b7c2e450358b0638da819c15f04a540c612282ef055540be0af8fb49f3b161c7ce502d8b9e17126efcddf0aae158c71b502b9a5240a6648870b0ace3af263ec55d1d6531ee2cd85830a3a404a5c4cc7b18fa0dec5c44f639ec6165a813c16702c623e2739cccd1ce540962488f3aa047059c0b188fca043236c23a88d2a03f27f423c8a12a03b15d4696501b90ba11d442d4ddf8aea377a525ca4d08ea292a80cc58109163b3a80bc3fb0949405644b84751131404e2ba8592a02315c4155500f8b063e42806c2451e79402e2c885830b0a239a4b0c15f12c140267278258a00f091417582aaa00b3afc43a5003917a11f446d5001858e320c7c08709094232142e04fff91ae11f445c4ffd913211f44494ffb91ba11f445f4ff990ba11f442b4ff7890637c6021803f086d338667080eb1be13fd604880fc9fe715ec36d4ff182ce3f4a7f4cfe911813fbe10b85f18be216427f6c525042e15527f5ccc31a513fa623a88c29fcf147c36d4e599cb21b9a7f2c5b501fa) (ReplayFast.packedGroup 6 0x7fc5d281ed02062b546ba8f130606092481c4f1383fe2e941f98b9f173a0cb45d181f7172607f45cc8081014a0a3c1538b8b08ba3a3c31486a5072135d60ff854517491a660ff8ba502060fc46ba462383da0f7c0818ad51e3609c468e8b8b014a02bc5ce857306fa3c4c5cf845d21c61a5434c86230d9a3a3c24e828f0b720c0a789c27103da46145ca830f1e26142c816828aa30b07d40f78ba50a1e2e4a64dc109193545fe1f082011a1d385e0cb80548933115c24c4db18d3a385a6b0c0e51a2d1846308810f02122e645c6917f020603946d8461186fa0fac02581fb00be1a842fc8d610c2213c45c88e33171e00ac8c280548c23017c0fd83eb009618426b0c04b0c2e1a746b0410382062e7238ec02d1735040e8cc8b9102362e640fe8103022e2e2c02e871d1742044c5c68ba300922d4c1be8c9aa3130de46cd471d8e3a2d4a5a8c3e917391c7638e811b17311c768c48113171a045c5c5805d174646645c8819723322e440fe80490206152438e8ba516a2194a8cdc549174946660478ad5172e09cc748519789e22e726b0c4ef1ac146161028e33031e46145c7519587b60cac1c751938a922e828c8c3eb173906ee0f281bb033223ca8c7c279173146360f781bb0441462e06a80d2a30346045a94c9b87be326a8c4c5531729461e2a98ba083f3017c0fc8d0e9aeb07c40fb8b951aea2e4a8c2c195172e09cc5c851838a962e928c0d179172a066401580550bf21a4c8c08b9122d246128c0d179172a066401580550c0219642fc8693230213bc8c19185974a0fcc8718b9ea3072e540cc81f51c6a08840dd8b92a30335945cf83f30c962e928bfc30f172d45ee08a8db0a2f30df45a946f5a2da2e440a386f51a1a192c277818d0cab09cc5cb464b86fa14b61f58372844707bc02f8e190376192c31d86f70caa183c29682cb04453a1e0fd8e86a2e7065c5a9516d96a645a60ff819706fa0dba8b3ce1b172d45960738b969c37386c5c68d8b1d3b02b45c5810d1745386e0828b8b01ce426a70bc4f106520fac1ba4d4da086385c8194bf79b4e02524d3c51f0a3a269a52bcce30d022fda494c92914ad2fe66418a5294b728d41668a5a97ef12ec27a4aff856e459256fc7dd108202dc41a4add9c3e2fda56ccad917f20ea45d04ad9875e0e945cf460981ce2b0a0eac22f03aa459c066916c83ab0754117860915b6039c57f460995ba45e456f8add0b662b64015857d045e06e406a828d15fe01ac3048d0d0bfa01540ca8b090a9645a459c84ef165e0f841b94adf8afa08bc56f80d5051a45ca5a8c3ed0d412b7e56e81b90aa61c3c56f4add8b662b640ad81e90afe15f40dc83770aa6152c28484ef15ba2b7c5a88d4d162a053c1398b329a9b00ac0ca8e9d1c3618da56ec57d0b662b640ad81e9045e0df456e917b1a9a03541468b2e9a9b35348bf814f04e62cba8bfc57d161245f6073828ca2f70df41bf83770afe16040dc85fb1a0a1bfc1d18361168145de858850895ff15f41468ada95b32b640e8917695b3075456c8aff045e3dec06a917983721c3a7bdc57d1ef52bfe10b8af906fa2bfa879c32b21e53bbe77783fea1e70e9477790f28c8b19140d240c5808203120eac1d522ef15b48bac54b0a2943ce1d290f2a2e7154c59951719cfa1f7c8b7c1630fb5258e0b18962a2db15f41428ac29ddb18c4776516b9a6a0ffa8b4ce351c6607a28b3c57d051a2b0a296c1fb0a5945966578119055512be2578722a2c71fcc46380b710c145867b2886495032a043ed4f1f8ae2143478f4a2d858a0b1c5164a81905a048441140b1816203ea48dc2c7123529ae5238a6b057e2a0249dc90511e224ea8afc521039d457600a802106cd456e11d8746a1570ad4855515980ce01941228caea2af10f41b34d8380ce01946c1500f82c6403a7c9c5af0a6a3e4c86d5155856e075410382b1023202528a9c5a72249454644284771105453e4428475110d453623e8886a297130c00f81af049a375c6cb8caf07e603e41d0514980ce01a46cb4f5386be3d4a8a3c1af056e3c440f4809900f102362b785b32156023275ec6e11d7a159c26f4b018a3a31f257ccb010aa62be28a2c8e302c620ca813c3c31b85286e4878a1b02c225f26c7c0431b1e0d9a4b0d02712c226d28a1c163105945060b18830a27f159c1294ff19fe215fc2c0913f11ed3fc62bf85811fe144fe0b189a89ac7358c8714e018a3e380289ec1af1c2944ee03981ea8d1b1a4c34651398792370a89bd0e3074e370289ac4bb0bed44ce2b6913180ce01a428c512f919202dc431512d89921452895c1630f0541562c69054a2530afc64083091e9306847a44d938476364a893c0b31ca938060b38c7c9bc738046f1512582c631f22fac2cd0b0e098c2fa8d2884c705f4131512383de020a815c5830a3e40aa890c581090616da762c4911d89447e2bd8862a23b120407e511b932a25c40b188eea2330b341208292a163132485851178a662f421b7c3eb06dd44560838616a18f16340be90c6a07f175481f85c891fb259c48a816711f9288e0af81611445444e88989c902be2632889c16302c225ba884c02b2211444601580528a87372405e41b18a8606c428a415782ae06da887c45701f90cd619a8364a21b055c664510b89ee15ca884c19900a1441e0fe86a0a20b009c02946918026)) (q (ReplayFast.packedGroup 6 0x2e4412d8ba303e22d4c0cb800307d200040848b8d04d245e41988081000a340431e400196a6011c003814317420df4000401b80fe040c8b2865501a500066bf8001066100261f4869300062d4c023837306ea0df4004826905221a82001cb9d030a01fc08180f50006096c06980e505222e8a001c00317422d4c082801b172207c40cb81430a922e947428182828713c48cd40f5820a006c5c881f102862e941f580f48287464c001c10500362e445a98197020645a40018ba502862e4c033820f012906260238d7e8287006c5c8814300be0f745a9837d020a07c40cb80471afe0f745a9837d020a006c5c881f1032e0c6c0bf863d1a0617e470b80051a01006e0828b53003607b4109820b174a2e4c0c48ba107c22e741be81bb171e1bd41048b53020a006c1058b9303122e845ce837d03762e3c32a8f2a83130e240c441bb8056066402a86010cb246320c4cb9d0036082c5c98213174a06241f58211173204145a980470376088c5c741bb828e191a0c4cb5317360dec0c4801b04162e4c08282170caa3cac0dd8b8e8313006c10590b08037040c00d8ba11a122e7c5ce8ba300362e84082807f020615245d2818904be04245c680e501a506260fa832d07c601845a980471a1e34341ba81f516a6011c1f385f900fe040c2778ce7171e442432a918a803704145a98b9d07ba006c27784f9174a07d40c481f703322e3c37a852a83ef2d4c1988025000a00b4015870317362e3c34d84eb028e19646a8817083132d4c2fc86930c95006e5ce81050206062c136801a820b2e542a98105173a0cbc5a9810317420df41ee8317173e359468686b103122e4c0338d6d1722152c1ff8ba51c3e07fc17c8f27032a2e3a0c4cb9d065e2d4c5d08317173e359434d8cf903122e440fb8e890bda0c6e12d91668313068418b810502063c3c0c4851a862f041408180691ada2e445ce8ccb0a962e945d08b5303fe0be40ca8b8f062e0c6c5c9431784063aba082cb9d065e2b541b585b5062e152c2a98ba517420f645c88f0f093a04142b943d983720f645a981ff05f206545c781d11726050c743449d829e33b40f44317865e152c5d28b530aa62e841be909d07b2011c03f81030a5e2e4424e8b8f172e0c5c1878b8d173209cc083814f23162e4c88885fd03f114be5a9837d07b207fc5cb8317061e2e345cc8ba30e3e16ec29786b2893b354c719436b95aa12741b5909c893b06e419783d915aa152c5d285510b6e074c0ee8b93171e04fc743436b86262e5a198c37d00a90cbe1978b910a96465c5d2432fa30e13bc71a8b930a962e945ce8b53063718445d1415182a2062a104c4ef0a55000e5ce8b9103e245b45d283f3173e45e403f810316a6438c34d869d19f2180c02b800301aa0822148c109171909b610b814723022e3a12fc10f231d082612d80d2834f039c83c80d28313084c27c801a820b09b45cb40f589e245cc003c00721fa0dd2064c50f173d000e00180548103065c70b8003800605fa03fcb9d010203245d282131722083c5c9807f009202b45c5821517320a4474e805d014a041407a8625010606161f48ba2820b02040648ba504262e441048b9522e6083c5c98185028601fc0c08b5300923a740568b8b00ba115c08285fb0c1e0f8c1ee836b173e2e8470b8c990e39041604080c9174a0854056820f17162e645c98291042604120c2c08101922e941098b91015a2e2c10a8b99041e2e4c148814300fe069c31b40c9830a02040648b95040a2e4402480ad17163a7402e807f2322183a0c2c0ad171602040648b95040e2e641018b9305220814082cb91028601fc0d340c981922e445cb80af003a09cc0c4818c819345cc5d183ed1d3a01240568b8b00ba01fc6878d0d0c2a33e45ce84f11d4e3a6a040cb9d01922e9412f80190206061404a8081172202b45c5805d00fe13c41f5831b171a04140038ea8863709a417cd17906de2d4a064c10301922e6405680af15aa0be42b980cf1e3d0be60408b91009202b45c5805d015e01fc56a85b90ae62e8c086850b173e0f9422e80830d9a127212fcb9d0032040c0c2809501922e640408b91009202b45c5805d00fe097c5d284f122e60fac5ca8e27171a04145cb861504e20c3c36890690b7214c212fc0811722152c8b98b9484bb09c45cb418581922e640c28b9704e2386a0c2c3d901022e4402480ad1716017403f86150c2e1b443528185174a2e74278852a830b0f641f98b9d17462e7c22e8718819303240568b8b01022e440578177030a18940528ad5174609745cf8e8f052240e45c9425d97160124287831b172506160568b8b021602045c8804900ba01fc041817796a22e8a064cba5015a2e2c08580811722012402e807f15a62b5c17c91910c2a343c67c8d0d01922e742788e2f06ea0034198832f02ee061412f825d172e1bac5a98709009e16442cc881885f302bc56a822d899215ca040c6550101062656a910a810300740c4407f80fe07b400e818900fe02045d28201231d020603f81ed003a346203fcba3172207dc5c981ff174a143c5cf81fd173208b41538b8b051e07c45ca80191aea389c5c686991742020403f80a5094611747478ee10c5108b65c881f1172a040c00c81ed1aea07f45cc809503ee2e4c0ff8ba5003a2b54664850d045a41dc17c4d75972207dc5c981fd1732) (ReplayFast.packedGroup 6 0x85415e8d8b1ada164438587150cba19cc344825305260c2c184815b0342047410b84b71c8e07941f8886f01360bdc04a4d6d8b0a35b26c5c72f0b0a39dc4634751893e1d4446987ed110a097c105872e8ea311dc3a88d2d11191d466bf87511ac935fe75587768ea308ec23b849f0ea23d9405c80b7016a172439b87350fce0af46ba870b0e2a197435c868904a63be4185833d0ce6003e14a829301da04fc0074d7599c635b673b91628fcb10e42218cf70572225c44a889f10a61f9423b8fd69ad31fdc3ef8d490fc5359689787f49ac3167c4474d538b3e407252bc58514ad35460d085149a9f163c2844d499e8242d269cc2bf1a9d34c62cc8bd69a5b1d4444180b70fc5346e44881211151346629288e911ca162466a4cbf847232fa688c2370ae5342e16287289a0336f48624cf9a18a36dc25b4cf78b6a0adc6de846c99db36f486c4cc98a6a171232fc65f08dd2aae28e8aaa995f04845574c8d88f63f825d2c3a5232918462ef861097470f748c44ba1822635825cfc48b20c106c626681b082eb05340ba4b9d845e342a5cdc48308d513a602d84e89733026c89c45798af2396a5cbc3791b692e562bd8dd4972716746964b918a3e3cd25c7c47b20ad2e362408fe497170ae484846ab88fa1aaa5a9c2b505592d4604b8dc295af025c03c4ad59d72319a569c211031d2ac623e83471bc51b8e2ba86f120261b8c2ac8e70955f422c6988d28955b381480942638b1a098a154c2a91f2e40ea29dc53b05c91c6611787192121157e80985910abe39ea0c3cf310d0a34e20acc18702b12aae23f8fda95530fcc3934aa58b3239021b5c58106d5187e2ee84890c3d2a667fb8d6883770ae42ef81ba884f109c7814a8d84f6034a53bc1091dfd151681f85451ee9030e21a80c29493017c68d49b189661c8a4afc0411b5d250e0da8158928310d4060493f8b0e404a40cc1630de50c6e15e831a8483167c12087008fab1ae42bd906b0e01182e019834b0c1601b2379c57b0de616a437286650fa91fce28f81670dc219743ead13f09b91cee25c85591cae145238ec04701b112861628f451a521ca438a84a10d12422a38cc16f1a9205ca381cd870a311be623e90168a9b15342db46f5816e2252368cd2304b202dc44146cd8afa175c28384ff0fb61f9c3f9816309761b3428e851f0fd21f7436882530cc21b9426f8345087a1faa368c237047208ec3f087e3035e377415b8caf09121214245903101d61fbc3f687eb0fee124437c46cd8fb6058c27f87f30bae15f42bd8e0f0dd21b9434486430cca348c1298fb50fc6158c3f086f308e637743ee821d210e410c0bc82bd0b323cca34ec09d21cd0fe61fc84931fd5040e2618105216e39b401d81d902051a6e27c90288cbf11ac08046598cb2197c4a540c38082030c1b3469993da0d1c4f7465f928219641a089428cb324fc4a04655812e01ea328c5e11cf1192e29a82e48c8f0afc1668a768c7b0fbc1d0438d87ca0e3231bc33107ba3ada314c6f10abe136a311c2b7035e452c7cd461185724482300c03900f117b62ee85b68a6314640f483f31d3114be01081b7041e3c6228dc1630522096224ec59f20250f9e0d782b703d10f660b1823b1a210dc62ee8c8c86d7177470543358af6325a197c53321a90c5e29c8d9885f30d6c258426d8abe3242134c5ad07ad097e13682690b0a2aac652826d12b209b42c28aab062e097c17c431b83420a4a12fc58704da292413482f705ea1f5412f851f0a3a26c454c85d11b4e35cc6698bf6862f09b4509826d0b0a2aac89282f989fa2aa2136c26904be1c9a134c5850b0615742ac8aad156209b45578a1912be058c12986610dca137c134850115190a4672684de84db160c2c284fd1561097e12f85830b0a14cc5584269868a10e4552425f8b0a14ec468425d803e3c52111c0b710b9084e460820b816e216a104c2b5064107de83d8514837708bc18f41858afa176c7e6831f1e1e15ca0c1cdf3066a144a0c0c1c90ca2094a0bfc65f205d05de0d785188287008c26881b5020b0e6428c410380ee026c66240c98ae209ea040c3df021e1a8203fc2151c49015e05580fc803700f484b4009877e01ea002c39517a1000e12280fa8003000c5a9804700fe040c00280a1013a2e845c680570d2605dc000918b0caa2e5c5c8827117322e7408381fd06fa3ca2000c01b172202040bb80570006001404e8b8d16a6011c5cb82711732041c0fe86a100be2e4c00d8b9116a600040ca8b8f000600140508ba11e4e2e6c86186030d6a0022000c01b17220204066825b00ae340c0018005013a2e340508ba116a6011c000873b19ee17f45c9825d1732041c0fe917f0d422e941ed80c881eb128c24d408181ea02045c840f5973a015c3498003000a02845d08b5306fa38bc8c140818006022456a8e9080af1ab4004c003000a02745c680a117422d4c5ce8ba306fa1c7a000c003000a02745c680a117422d4c5ce8ba306fa0f740848057000203540fe8b970c462e62002cb9d172a006c5c881f116a6065c00285f90d26340c0048081028606040068370810300142fc869300122e5400d8b9103e22d4c00181971a0601fc5d080a307ba0db4006817f04b6362c5cb4009800a17e45ca801b172207c45a9837d1742050c0048ba2800b01fc081800522ca034a002cb950036)))) (q (q (ReplayFast.packedGroup 6 0x37643ef433d8a06217a18dc0a710c50b0e67b82c3014e13fc46942c3814e003c18d85010585076e0ed81e109da381c28c42c389fe0adc05382b905860cf444687f5115e10fc464841d09521a0c36a872d094a39dc47444a588ea16bc24882c51a6e170c7de84a489531ae464684fd11c10cf6090833d06160af465284ff111a422c47443699106422c465433d8d0e1b647018e7709fe23a218dc4ff11b50b0e27f889e81b3165438540a781b2029c72a84d6858321b428e8874827f246c53040d999ee216c007885d056e214415c88530176219406c813f0fbd03667b580a719ee216c35c8777087e2162053c0d9001e163c0538455019a0b02053c0a719ee216c05384490fbe029c00780d908920c6c26b82b910a6048405d82c310c90c6e5048223100d0b060538369109d03660538369109e0ae467b800f0166135c05380d90b6a0be421b834d0582033c14842c180ce01a43d58da50f5a1e8c05d87b4852341f401184d11e79036615c84d70b3e029c0078cf7203616d4059843b06d2036416089df13c20a444f342c18b6a003c059836909ae029c06c843b087e167c2ba87df10aa217442f88570a3a1c12148c51d0dc5036621b90b306be213c3a682c0814f0da405982b90b6a029c06c8291086e42cc1af875910d20b0683e8f3d019e1312148c2b9014e225415c8cf7014e225c06c829102b6165c53e870a852341d426b40d9814e135c15c889b1046058c83a40a7814e112406c414182c60a44691413f82420b0a079c68321ae336a053c4d7047633dc16080a7016a04fc0a082c5155e342c69484931a9202ec08f870b0e2a017407987690ce61a243128293224634da0a0c8b111aa10740a088e31726165a0a0c5f3191904fe67b84d7047604fc7b6815b02820c3646781631055050667b84c3149242da09fc0a7017202d467b800f01b210fc7ec84d70476167c20e85971eda4074385815b0ce61ae479c8ef90676136409f833d0682050418685af0a7e171c18d912c8283165c0ad870b0aea06e42c287010972050427687730bd217aa186d0b711bd04fe85b88aa814f0b0406c843f09ae33dc46080bb014e232a05dc4911a15029e2cb87150d121c2c33984d704763db401a80d901aa06e418682bd219a0a4c18480a7027e07bc05d86450c310c362d785c8858716bc53542c181b210fc00788c3001e036421f8cf71fb2135c11d859f119a165c80e870b0d723be47b6833b02b6136485b88d681b3135c67b81b90cde130465781210dba11d473f859705860b04090870b0e261c5432e86730c3a1b643448d231e721c7425484a701b20c3236ec8d50ee23a0206cc3df19ea066406c44c189ae08ec1b480b319ee16d42d987ed0fc2222c3f886dd0fd62fec8b184c10b2e1c2c7b686b902b63be419d84ec97f7338c5c9cf6d0e16056c53ec6b90e73414485b46dd8e721b7421b488ba2de3db23b8c2bd1b0119be0078f4d06d202cc2da85b310e6230c3b884370cde235c36ec35f216641f436bc4c30ae519be00784d70476450c7b644d7801e0adc44382b719ee003c8a782b910fa135c21f85af0fc604844428a7d094e34ac36b86dd11161c343448d2919b6223c15e866e94fb12444478a6b8b920af473f44d7856e29ac67b8885083a003c443914f14fa21fc26b833b0be610a226bc2b709ae220428288890a3a2e4a26bc2b70b6a16bc20683d703be135c2aa4a7d856e29ac67b8885083a003c443914f0b2e1c2c35c8429191a0cec44482b70986135c85b81d70a2929ae15b888289af149429a908f111d0da626b836919ee0adc007914f110a21446f4859d083a3afc7ce833b09b23b4c0ad8889097213b226bc2b9056e0da443e800f0b5e221c441843f0fc604846ed8f81057a1724447445b86aa42da1b4c00f19ee0ae443390150b3e161c22d889710a6107475f8f9d1da616440ad84d709721c2c44d86b906d213b222dc2b910ce22542da82b90166096c2c3800f10ce164438585750b5e0adc67b845b048212e43848c85086e292444c889701de17044504a498a6a3e4c64c851288b7096c22d8e49057a0b34524843f1b0243ea524c2bd1b0229aa22dc5870b221c4c36c845b14fe29f47018cc91141116e2c385910e261b6412d858f087e04d4143845b1ede2fea22dd0151132225c22d84a690cf0afc72447e587e60e823b3c6650e2a320a366c5030fe21b343ef4751a2c2232a39ac50710fd125e21c80c0880b084c394400f888a003a109c86701df34e407788a0818b32f406240ef859a21a2007c49f19ee0adc0dc8443088210e43f284050b721d4424b85830b22084c38587ed0fd61f8c39b87350fce35a433986b91afe3be405c823b058a1e0c55780ef067a003a24bc8d31aca23246bf888c8427160c2c8870b0cba1b4410991511a5a220a109c5830b221c54344870b0ce6197411d82c51a4e35246858d3705261bec05b821301da125c0fa813f0ec629223a8c85b10c6216442888550b062abc2c8811d0e161ae477c83410c3e215a2cac6b90eed10163f284390882110c67b82b70b6a16bc3a8885b10ca218c42c885110aa17142e48215080a16542c28e7710c1101642c8d75057a1d3438587150d721a2477c830b0682047442b84b7080a0bdc724884e8ea3110c22087e5087233dc15b85b50b5e1d44465888311921d9c2e285c90476) (q (ReplayFast.packedGroup 6 0x11fc45c4d2b856a34aa717c86d08fa21ca712c86f08fe21b26f1cde31051387e19d8aac9c37025c0f345d39c8a4112058c0b10ba5385e21f8288955b15845564e11924e3afc48b45618ac210a2707c9190b7d382e181832299eb0adc641cda503c512a664187150d1212a41f68f8120c6042467a4de98b0e08e405b8e3694a73b545294dd99c6a3762113c227025e0ae4191453d9f86216217ac2f50a7a172a6f1c47f104d37660c5820503c5253e4a788fe9baf15fc26190769bab028c18b41f79c6a07da6e3c18b20f639aa6dac83d0a42228a6d7c8490a4222ea6d2cfa703cd367e1af8d99a0fa3cf26c5c413080e02526bacd290e2a1a243858673058a1e0c8578d369adb11fc45d4d698a3a43426afc4810b6d05c6010801702e1339e71a8ce703c5352678b8bdc9a73106c39180a106391c6615c87188813102420b80949a6b0bac17680948cdb078c33681e69a63102c04a4d2d83aa33ea661c58308ea1244661420985b208225e6c477119d2a662c08a9885c70b8c04a4a89856e3fa23bfcbcd114d0f4e3bf83d3151134ae16d9040837f11dc20e81bf1a4d34664578d0b94b222ac43f88552256209267bc5c119a7380c15e811d1e45090620e8240995f0fb467a4a59956222c251ec39f0a2528ce1668671220603ac86c491b83421cea323c5e11cb904fe09f8a33027e191c52c413f827e0afc48d8a3c97ef360417382e90a6a17446308bf6994b079c651866c98c308cc6694bcd88f2228a5e4c8a908fa228a483c907179a0e9c1d28bc8979b31841d78bca920f2f3463683a918c523ce483816711e53236119854498ff026403d464382c23cc410e86e90c8631fa3bfc47f1145156e23f83470efe15642ad8e591e09321e3cf822f0a6a3c842098407207d310e26c8f6c97f7445c28442418482135477c4aab95563daa5f2c2b9064d2f6e1ad80f8976306bc808817697272ac42cd88b0971f0d7c741843696b701f4732803b216d2ac62e88cc8953b1204235850b0e4d050e29a872681f30d946e280f9028529f624285b694e70a9c07f4a6b862245ea524c37b18850d2e194834a8e5f02dc3974a1b96be2dec2518b7892c32f945ad819517b5249624085ec9117120c21b487d87ba0db2403c45707411ed62bf84b48f5702dc7a347a38b3a43023bfc51d15611dce28e84bb1f651d661638e108e9b06d415847478b0a161c49247398a26146410781568e6b14cc28447258e4a099a398c2ef1b011cae4b08a1a8e0b003c0f1470180ca3d42371c5ab0b660c9a36ec00f03d51b4602d806117611b3615b82aa8d830f6c1d383fd1a6a01ba35bc3e108051a1e1e68dc28cdf05dc1f98dd68cdb00ec0b9464588fa20b230cc4190aa917ce2cd859f14e517ae87090bb0635172626881ad0a290a9615b81af03cd084e02e872a8163046415280b081df084c077888e864b16d41928327025601fa2b5c4bb02c6137a26bc5811b3d130615a82aa8953320c6438f76894b3f3c48b816102c626121e9c47f11490f3e464847f11790c6e01480d700a10b0e02f81ef1a1d07960d790dc83bf0f4c78583ce83bb077454e85211371077628f851d134905062a590dc81b70fcc74b40a787322f42007c2b70b5e33dc00780a70952036c46d81411192234c446843f0fea04840ee86870db2380c66488e883bb048466d908b057a3604474414181b60adc053888d0b3e003c67b9021063605040ee88e1103220c20eec14101b60adc053888d0b3e003c67b9021063607740ad8d4083bb0c6c2bd80db014e003c15b888d0b3e33dc81081410de21aec0f2414181b6029c18d82b7111a12a4161814111c207740ad81d70986437486d8d1883bb036c053814111c2077435f81de83cb029c06d81df99ee1ce4469414183ba1b1c35f8cf701b6029c469841d0586239415b888d001e236c18d84bb0a3a323445e88af03be20c419d814083bb33dc06d80a711a6107418d82b7111a08ec2cf82c311ca1dfc2bd85af0cee129447084bb0a3a15ac45e858d0b1221e447484c11b4e36040ee81e4894b19b434387310cc619dc18d80db056e029c446823b0952003c46d82c311ca33dc4698831218e094c43c815b094a22f426190b70a0a292445788e909222e3a252d0b701b6029c00788db063612a467b88d3083a1dfc15b888d204216bc19d84290d721b5425288e91b4e17240f2c2bd05ea0bdc6ca80951ae6068403981e489831dfc25d851d0ad622f42c488e91b4e14d46c0855505ea0bdc6af41df99ee036c05388d3001e236c2da85af081a0f5c6e381df071615547b0853511d10da62c4849119ad036e22584d7098216bc15b843d09520c6c2f580db11061fac1b4865d1a4e1b440b185c38a0639f21b4c1210d0603cc1b440db856e0c6c254843d0982135c2f585c30d9a0484027904f016e036a2f5c8210fb6456c41445c38b8617ac3a3823b0e6917ae28388a48b87141c3f344d78952130467b800f087a0c6c15c844b09ad165628188ce89af230409a80c10fda048405b8d30898333dc00782b70636233421e8887118635fc2258f4c895333dc15c88970572029c254889f087a2252254c0a70572227c15c82b7063621f42258f5d1afd0c6e18d800f19ee0adc15c850710a610f4428885d10b6215442c841d0a06217c64686b70d821ae464286890daa1294432844b1b02) (ReplayFast.packedGroup 6 0xc62c790b7067600c45588a550b221c2c35c81830b26316c3d58fa9155a3d1446547ab850a15fc49287ab0575316e6f18aad16c9164e2c78285006214145588cff0b2639944a58e8721ba06cc60e8cfb0aa60c047ce8c5b1b5e36d47a38fdd18813a1e2c78285129633fc2a58c1c9297252c4134909921214844754e65a12633fc2c78285028230747c6894e8f5715fc4928cff183a152c3d54593830611142c948f791ee14844a347aba1ba0a848624593a13643120c1c58f216e0a140188ab114aa164438586b919fe0cec3d58fa90b26060c60e8cbf8aa2152c7de47aba16e163c1428031156233fc2ee8fbd0a961eac60e8de30b251eae01890b70bba3ef42a5858f050a2ac452a85910e161ae432e8cff088a1eaa0c1c1831297148440d47ab8b4e0cec60e81830a4223ac3fc87ab11ed060e4a38ef9129100c68a484c3216e0d441af80310a0a252c81d82bb2242151c86e8155015e060a4a5c4c31e7900c65588a550b221c2433390b706be0d4426191490afe10e44a580310b263fec7178ffd0c8a407c8008cbf11b1164e2c98c0d9e8a167446a494ba0761ce41d08093011602440ab8a3c80632ac421c90b706be0d442618fcd1f9210fc85b8fb300620e84528909d0a6e15542d78e86806304d42d385a1216e399467f858f050a37cc292854b183a252c54086fb1812305c6068bb5182a07cc0184fcd8b1e2ac452a85910e1619cc85b8cff050a15fc15d84310b6e151c2a890dd034230747e64fdd82fa21b22b0c5610db5381e2a385511be6381c0f54fdb8a4a37ca7e6c821103e320441149278e2a1a243858673124e24dc894893c9f9333fc4a14fc5898615fc2b94fc3877615246f94fbd9be63ecc2aa909d1d2d3ece2a48c991be53e7645f852110993e6e2f08d5e925b24b477c892e9313147428f89889f2f147428f88f494cf299c29089949f27160c2cd8d2920261c2c47d8fe70a3a23d27c6c9190df6149486e90b70986424c2828f411ed632f4044808f012603ec862846d083616b47f1494b924e253c49f4141a142050247dc8fb0a42252a7c0d0b9183d3dd68a688809ed743746f981b701263a5a78ac1ad0a6101f603e807b00263c527b2c4150a113d8657f80fc9ebb14d479043cb905e20b4414855b104d08a614c8dcd03420e2c6cb420d811208a41068c8303ce0f2c2aa4a9d8a7e3dd2058ca9d01611dce0b08c7685d30d1c3b942e79b0214d417382e91ea310247a74f479b6a14841fd88449e83388484981b69e6b0d7427640ff812203fa68fc5771a3d3bee77d80229e5314d42e8855521be144a78ac08701f52dbe8a3803907cd0cc60158330947b0c5c28a49a7934e3c52033cb6f00ce361c51e80229e3b17441d085cb01223c7278fc1211089296e7ee88ca945b210423b8842857f0afc5168a5a9e37227c09088da9e2b2a7c29089ba9567166c2ce8ab29e2715dc89a4f0b855604641584ca78a4222e2542d09b21b129c65af8ca7182129460498f8c8a5f133c2978c2a857f29c454282bf14a104fe56a813e9df70e7c19c4ecb9e162322653c37b182531de2bb8ca698eb42042894183a12e42040c14c73878216da615c3970a312fd61ce846a970313ac2844b7f810e0c0a408c37b1855132e26584fa901f203c40a849110212d664cf817d130d2b7656e8b8106f60dfc63b4add98ea2dfc1be8c7295b32b6456e8bf48fdf1fbc3fa87ed19861fda5abc4c91e79064e5ab819316b12e0e00f836697032e041bc8b8299ff053c34d90dc988331045b44ce999d238cc18f4b6796ce0c7262fc4871ce9311e85890dd0a11310661b837d18752e1e5c28efb170d2dbe28a851700d2361a25ac4b519fd2a1e1de8a868caf0f1c1b0422589d62b52028c197044a195c0284b6d989a312c1bd8b7096d729245b54b678112023c0994b659e8a255a5b1cb6516ce0de45b14b6b96de2dac1bc8b6c949329241bf837d188129265248c4695ab2b5462f8ecb16f13c3e02786589e1711dc4694c5f98be0de45ba4d158126345231fc1951875067e31f819e898b13146cc46818d021642782c47d08f2233277fc88108f22212770c85b08ee21625e6cbcd11893b4e55889f69d73330452e46298e161c34370862884831ae41204ea98b3e24fa216c5650859395e0598ea885e3003c17881e980ce018c0f442f1801e369c72b82f11ae644ec04a4eaf935e40bc4ab4eab90ae11e442d4ea98676222a058c0b10ae520360b18fb48deb3d7437a880c9d4f3cbc81485549d3b063c81482110b9527a60be89e891e323c449d816112e53a6e7e288549d3315ec86546198bba1862136c55704d903d61ef80f494e704645394139881e04e25d8c2b717611b4602e86d08a6314c428a418584fe0612314c5770c5133ce0238cf28ddf15d488f42a98b361bba14fc29f05513a460fa860c9d1f018c8aa463786fa18da136c5a104d936b60848dac81eb042407a436f83fe0dba744c57b1f913a1e81e90e89a83167c6a04ba9975213a2742d03d208139ee0888dca9ce3226c3f8812111ad39762ee8ddc816302c48624e5b868a0d0c5314e598b5e078a6b6c0b31115231e6b688c69b4b216423f885695470ae46d28b9c9537105c095823301452a5654d8a9508f22a8a72bc2f31b01272e2c389ca9c93232c23f88be9c8f225423f88928c8b19144134e45918a))) (q (q (ReplayFast.packedGroup 6 0x99e2bf85e109863e6c0c18141212a31d20c1cf6f1f5901362908f44806b29b477c8a68806300d4026886f09fa00d402690470b221c2c32e8031216e0bf442c826703060c4c67d8de286270cec26186a70cba177c7a28eaf0a6a1714289838b07620fdc7f190371e81060e4a381831345099e27e8035009a411c2c8870b0cba00c485b82fd19f623da026c267006a013471284fd006242dc19d82fd06261c2c2c883838b0a21da189c65d0d7210a440f9053106d099e427804d806a00c42c3804d0626164438587090d72199c6d284fd216e0cec17e842912120e0c2b482668773148442b4383930214845004313806a01346d285870b221c2c35c8e1f216d01362c384fd006208e402685910e12199c85b82fd1b5e252c133c17d04cd0bf62ef82b9045e39945c58b9d0356370c5cc8b51010e3d747054165888a0a22026c0350062177c18281651f5214146648f4511ba22c441988bf030601320b2c03509fa00c42bf814302ca3924239847f1bc6231c2fa8ecf1101059601880350286141427e8f450b0e164438587090cce1ae4458883311ce22fc1a0817d030608b4822884d025a0af4791404d86820132028c58720263d146b040358a0a00d2026c47d0b2e1c4c36c87110d3e1c2c3538eb907f61be41c183b902120134027862c806b014401880350b1e2e74117814f1c2e3072028c827006200d45c58611045e014441283fb1056130c6618f291065014621c882c806b014441b805102ca127401a843905fa1eac189892085fb12740288165006a10e401884fd1e5e0bf46da8313907e13f479780310b0e1644385865d1f6a1c4434f83fb0afe42dc19d84310aa60e0c189863e85fb13f42bf899d136e05f485b85530f59014624e8165030610e4018857f0b2e014438585210cba0bf20b2c81b02ca207a2e2c53521b905960188439093a13f43a385910e16171432e8e4b1f6a059438986d90e221a7c2ef8645060a40743d5859d0b3e42dc19d89310c5e252448e892a8c5f0fec52e86f90706042406b862e9263167c2ce89591262247615a91208b8b1484413449d8b8a25d44b7849d006a00c42bf84fd216e33fc48e89808b8b213c21c80350b8a3fe4018894f0f56215c1fd901d0afe42dc2a9843106262cd24a7c035093a00c42bf852109fa42dc67f89ed140224762a9817d0f5b310421883128b8b3fe401887ad13fa14847a28c8d143d127621c80311202161c55641a38b221c2c32e902f206638bc2b19012806b10e40d185c50f5620fc2e2892108fa0fec2cb87110d3e00c421c80350bbe068c2e2849d129e2e5224ecff912ea25f44b789770b0e0fec75c849d023a25c415a9121064625ec16f8cc3130917160d1803508721714028c59719be01422e2c1a308721eac42b85750afe00c421c81a30b2e1c2c386891d0e221a7c7fc803507f61b6c2e2894f160524767fc89fd0cd61e8c4ec8a1309063b3a0d1c031006a165c385865d03462474384866709fa15fc4e0898716b2267c85b904508620af476789910bea36044d049c1806200d42cb870b0cba068c48e883f006a165c0d180310e16197448e88370b2e00d4388869f034600c4385865d123a24841fd84391f6a253e85b8cff0b8a0cec1c181951861248621c8844923b15fc290902f05fb421451582fd216d068e01a8031106a42dc2bf85211382068c17ec4311d9d068e27e8a0113aa17d45588a0480a3057c8178e2f172900d6018843909fa1d1c55686450b221c2c32e82fd2026158c71b82530e8e164438986d9087e00d45c9859f087200c4182858f05122c7c56281a31636053c58581f100a2035c4168a5d104d0bf621f82fc8b8b41642ef857f098642dc8788fb30862152420d90d91cf2437404480fb003a06da17ec439104a00c42ef857f0b1e0a2426190b721e20bf42188f2121ba39e469c90590b8a43b217ec5250b1e0a2427e87470b221c4c36c80310bbe10e42bf90b70a6a10c44a78e790df60af418e811d05fa248452e891c85fb0bf44104aad8c8a24247a2849d122e40dc48149379e8a2192496c12f062d24667a2901d0b3e24da1aac2bd1b290a1e7a19012845b1fdc4328eb5119500c60188287045a003c85b835506b215fc7038a7c845b163c0188287050a2ac485b800f19fe130c1ac833b0afe249c29882fb0342246411682370b2e1c2c55686730d723e04149892c923333fc2c78285216e0d541ac857f14aa381c2c885b7078224646f94aad898642dc01880ef124f0adc0d78530850f42dc0188e65098615fc65e828718b524663848c850a4a152c60e8e0f124d0a1e018800f155a163c55890b71cca0bec890843f050e165c67f836b026a154460e8927150224646074aad806232f485b8e65098615fc0078f15155a42dc01884c3001e15fc7a983511e02151c2a88df303d60e8404580789ccb451c01e83e6997b0e1c85b4c5b86c62ab665e824f0ae5164e29a8593066637ca3d5cb93179240722c9c5351e3a37ca018c4fd006237bc3d590b700622ab41ac8fd90676419c385865d0d72164c62d8cfb90b22104817886e98b710a477c856910b640cc4214aad898615fc86d85351be60f0477882bb053636023d5c031098642dc7e185dd1fc633fc2c782850f563074667861e8f5742dc19d803106b2050c52a85910e161ae42c9c82b1df220a20c1c15f1d7d) (ReplayFast.packedGroup 6 0x17b47fc481f8a3a36947a288f50aad156608885590a3a4494429455f903e157c43685870b221c2c32e882291cf13bc2844823901a215a40fc55f0a3a4494411881f02863fe240fc8230a3a157c40f91250e8e3aac42788651a520b1c384871514661a244289043058220d2411c51d0abe155c1a183471c7605847a291250222163c1428ed3104624fc432859f0a023a74585817d11ce23fc4c048238062444c4e182c1137a167c80985011395207e2af8111103e454c429481f8a3a157c892881f0b0e157c28e81111c76155c8098161068e167c4b989e30582274240fc51d0abe044489289be8bef0684838455f904e157c6f184390c89157e40e851d0aae377c19d8347016620a440f888b127e167441545598222208a2abc5750abe15642ab85f691ff0b044ee48fb90b2156c42b48ef9c0220fa3b3c51f0a3a25da31fc84108fe20fa2e6ce0114591336268894282b313340ac45938bbe31822b0c4cf185514d623b905e844f02141134531810e33d2192c5ad064913162408cf883b7130c0ed449d845e2a8a132c26517ed0a7e032829e834702647474111822214d408881a317161e7c7a7809b0a891046262828883470444325849d0346044401890370ac2104429886450b25104620891248ac30444018849d206e3fe42b0853112063aa44804561893a04447fc8031034640dc208856102c238ea2b0c96f0b0e15822c9ce0111de3aa44764561a02638ec2cf8161223510462b087671311068e088864b006212747ff8111206e068c29889331d52248a0d1c0311ffe17340d18587147e26348898a2f0a4235020d1c0311ffe17342088fff2026068c2c944119ffe10442e6c97f13fe27244ed85211d5112760888e770939164e2cf89948823299c2c8823b0e1619748198846822304442088593117e20cc28e912488d7147445f4411822217321e5c47f11f50b060d791471cca2dbc0098017111606a42b88f611be906a60bb866f074104460888593082200c42c78b9d17160684160891d051206a423583cb0c2218fc28e8921104d0f2e48483ca88d734a438986d90e1619cc235861111ae22244678cd31b2906a60d488fe923b39040dd8cab012e39ba47fc2d91f5a3c8c6558e7a8583104408885930582247447f86110c7f3d1431f8644923b0b0448e8d290e16197428e88270a3a164c208912b09ee203413e8a2a87970f2c490d12b11010b0648e81111a521c2c33980311ffe3d14018859308222e740d0892104fa0b02490cb9d034206ec27b82bd1b2a24ca160c88922320b0248ec411045e3c4247dc51d1fe504462c98411173a2e2c222811111f624743d685830fd2248405b872f1f22058c495492194c644ac4a3491d91f610442c987ad1213147447fd1251bc63d1247dc4110b262e745c58445022200c43d6846b9cfa3dc44444111845e17842c781a911f60a2416c8fad1e462b5c088812f1b96004c6df8fa108d603f247dce41037604a46e582bd081643bc37d48f5868e28422c9c59310c9082613e82088f5b160462f462d81122dfc1914593882218b42c946479d8a3eec661462f857a1494544462d8c5e3fe4316462f85720dac6d2862d98f6215a27bcb8b173a08bc2ef81bb1c82307404b8e6f1c6a13dc87845938062217a208c0310c5a10442c989a71c02449447f459390ca104631680310f5a10442c9902b0c8e20fc28e862e8b27121c81585810b2623d48958cb51bc1164e815881b0a3a40ac2c944118c5a24242088d2911f61c2a208c62d0f5a242442b8d290e161b8440e84111233113442a490992ee14742c988ea8f5b18b401887ac91cf28041a38a0c8f5b239c3d6902b0b26147441f47ad8e8e34a4385859b1fce20d2316c03111c600c442387ad1a521c2c2cd8575194e10e431647ad80621eb247dc59b1ff23f9a47bce4d1d75239e6f18f92918f0d1c27147ad9c8a329c7a24747a2a63692323c6451f2518fe7a29125203d18be7a291251ff118b67ff86da8b9b00c44714593a24a20d22b0c51f1312147440689768a633e5c47d44c588a2142224ec58f0062110428444299f6a21ea1d8cf4511c50bf628e8521108d08b623f8341045900c627e803085df149486742eb890633b4235900d0a161732105d149216e375c1a840318062130c105914905fa42da14dc4c30a32036c86e42678b3a26ca116c575045a1c2c2c885571c0908b635c856084170ec414d800f0536099c2bf858f216e130c732850505d60cec70385ed124a11cc7d985311fc606842c985970e161ae41058895045a220c6688858841710bc77c820b0fd90a6e2c7829b07620bae2828454853714145ad8267093a10a4222803105d60bb417782bd216e0d8c261914904ce163c14681f70bba0a6c8788c1d012a106430c80a30a4a047437d8e7f127910a685b836308510a6e2bf854b197e437414d8924893b099c018858f076242dc1b184c3051a07dc79984298576130c2bf81410bba31d4492909487630334018435186be0d442624159848e0562189c27d0c8d099e0189149216e130c13382fd86a2367a133c5050b1e00c483990b704ce00c4261835f22920d446cc42678062099c26190b70afe2e2c5a8803d1c823c8c7d5826b1915099e85b84c3006213f4325909303ee0bf413382b50282307418942fd85fa00c2189cde31296246217ec26f1f89)) (q (ReplayFast.packedGroup 6 0x7540e98370882312ec744429d956210440588451053a1644385853f1bde099429e453f8b3640ac2128fe68a7b20dc41d884510860b1c7ad44cd9bde02c2228c5830b0e157c7a1429d88a2113422884d3016209942ee84d70576177426b8d4f21620a745ab44518162163c269853d099a114452d85910e1621347008fe70b3a2862228cd290e1609942cd84d30b1e02c4266853f1fce3d14142816f08a20e1c0608adf17de13645ee44cd8a02133229ec0b1081e177424482650c7e14cc26485551fc6333c25b42878a7a0a1a208c5b910c90996208858104ca02c42458ed0882309940588c8701621e7c1178411035e0a942b0821f00ea34ac29b84071e9d104605885c91bde29bc2088fd910f6161c49f84110b9b16443858577111e232c43d824111a917263cf840f1e9e11b430f42658b9202c413285cc8c7f163c26985088b9b10442af8fcf1d7d17260588265082221922dcce011099157e700898e85df3b141778e6889b7221482d888289ab06bc6e9866f043e0b6a208c411099214cc858814f09f510462ef8411016234a4385859b0aee136c15c84d71bde13547ec86da89ab02c426d8def045e1044694870b0ce6197426a855f1d7e20340ad8b9d1e22068488c88208abf08bc2ef88711a521c24642864710e5135605885df057237bc26b822f1a521c2464287110dda157c2dc8647141234a438586b920b608bc2ef8709190a1c4437686471df227cc50e890f09aa103487790548b73134c50b890d097617d482a89d70a4a06bc2d1c5c90cd9157e4e386471389136e2088d290e16166c058857709a6136c36d84251e2e31f2212cdef2035104605884250822103c2998f4e882302c421284d30b1e103c2088426884b02c42f084891a521c2c370859b0aee134c26d86db081e109426485332162157c7f18593036e005403b83d706763c5c27144cd881e33141c38508884b136c26984cd1e2e40ac212455f8bc20ad426b8def0a7d155e2928d508a7f173477044db89a6147c266c837106a3c5c75f446d825224b2213c79f1e9e06ec7208537025e01fa058c4270162090c0ad8ebf10d9109e0588856884b3f2c43042fd886e00fc68980bc816302c4121815b160102c617e8865109e161c28e84250486056c13680b11ff2404a058c5810486056c71d80b11d55109647d814310b90bf6121815b0a3a34a438586e109c60d0c2dc8c7d1c72207c42a844d1ff1090e0188243045a22e2175c5d11c790b0612584cc845b08b41218031084a3ffc17e82c11e8a238c17588cf0763167480e42c18582090c0188fff0762090c018811110ea109c21f8e70884f1dc46ed4425887208b621282fd084e090c01888c5045a11243d54427888a109217ec0310582109c17e800f0062090c42f85970e2a1a24236888908d62ac4471446d848a1562235ccd11e9234da213c2c1048600c417e800f10ea165c38587150ce61a2489488891e2206bc2ac82170ae2418c86d88e282333c4408c81d51249109612180311c8a109208cc119228e15c400b81a8884b217c3f88fd711890b0608880310486226a133c00f0575036606c8d288487109413382430581099e1218427084a099c236912508d6167c322901c88d73dd423585571cae377a236c9d51ff2354a133c2670486109c2128111112622dc45f8d81057a3a0421f87e888d73bfc80e859d14c9109e21c842485830b043a344258486157c21388bf0e6210947d4824309b6109c12181110a3e224c45f888110ae08ec6c085971eda0af4385816302ba3bdc3398cb11b29109e2128fa908d91096121855f022211ac6d28e471c0218fc2d184251c92169c44088b30e4e14fc45d84271ca9168e1228118884b34a43848c850b06168c2ba8881116608ec7b888f5084a1baa235c2430abe11b4235824502321d1e477885682330f9c8a38df51ba63c440d18013023203f488e8bf488d711ac26dcd53110111ae0a1846a88db090c2af85831e8a147c236824509b515666e98cdd1e21136e0888893107e374c78882bd1fdd11b67a282678a3e090c0888d290e2a1a24385865d1126220442b8d3719a244ac6728d228487090c2af87310abe090c122851d04ce11b426d8e010ab23c0c12282c116ae21222acce0108fa0d0c1608845089a20f226dc51d10ca3fe4694870b0dc2156426d84b91e7915661a1891888db1d1c6f14267848611b42ac851d0582155c19d8ddf0166222c7008f4504ce40722acc51d126d11b640f851d1e8a44942ab834712ad090e28e8243224a11b42ac84791bc6191441585810161156628e8243224a155c1a388291aa6155c19d8ddf0166222c892901d0b3a24ba236c2430a3a156463e815d224a208c0dc846d08fe1d2441087630a3a449441080310b2e1c2c38486e1190a136c8a288f599a20b1448d4763867610e47fd8f051ada3dc23a4ce4911061d8c3b2858319a20b1455785f103de069439486fb0c760fb4084860e88db147489285571bbe0cec059846d111629bc80e446d8a3a155c1a38b648487156441181b9103a2ac428e8851126e11cc755874b0e92219469482c5155e1c2c38a87290df619cc34483ed021234dc236821b01d6183c85482970c76090c0d2482382220aec47a8ab10a3a449440f85811046219247ac8f51c02206a47ac11105762ac440f8581122e208e28e8f4508e6) (ReplayFast.packedGroup 6 0x1fbc2878f4e8eb31d64066828d0f691d6674f82370372056c066828d15aa219c2cb870b0cba094c3ff89f6873701a4077810102d60e6c83e42ad8b0a2a420d3c26f15a904060778069066e0e8426180930116024451e81a7103e040471041a781de0cdc1d081a71ede04020d3c3370742022c07784c300d2024451e8093036e091c79e909282030ab476d40ef9b02141408084eb09ce1d64077871b1b9218f41d08091034e2b543bf836e834f15fc0d3436f9b6a3d1445840ef8a0603bc142882306dd03be0dc810109d636040dd80ef1f4e06a4430886d8a96074486e40ef837606e408084eb1b0208c44338089010e022c1d0801f01de21a615b81af1b39218607788668eb304042758d810a061d6404583a1066e06e41188823037621842a48a891252219e62a8c3318ae2dcc624802d03e20dec0cb8eb090c3140c28287b490470a24142812b1e451d6608084eb0a06141427e87590e3618f44578b6b0fe321e4472817d10611ed656a88ae8eb3040428284eb1b0213f4281836f050a1ed456a8a3b1526251453a8759151d1ed62828fa70afe154c2a483ef08360a9486e8e6b19760c621b7c5050bbe127411782b91e46143c7d08f210f6a1c8a080cd810a0613f401890b71d2e326404583f31b8604047328b8b050a24a43f88c5d1866315c5b98f8106fa0dba080d0b70a060a6c0d08031020207dc849843f051220c460e821711a61bbc431884b117a057c6474101a16e140c74b83f30122326419980311ede0404009835f055a034c4118f21050a20de60e883090471544763844509190ab604580930b5e0ad477941018116024c1568b531fa903fe273881f01fe007c07e8101010e3e9c0d4c2b703ca06bc2a581e681ff0e840d480fe903f1c6c6e48ff507411ffe85e89de8ff705ac0b480228ff3166c3a88ae68fef4294069429f89020a7c7ab47f1984a2de461d8c6718e206544b547ef9e460ae434644cd899a24ec4f3815f13311fa64d48fd31415151e2a385b682f705ec47941f783ee3daa39dcdf50ae205da2fbc5670bee1cea177c70b0e121b0c64282ee874b0f6c1d28d6a8fab2a7c51f82c714f10ef61de85b68f93004c5c147c79d160e823d5c0891b411dce023804b16ed1dc61f683eb18d11d8e65c85ad1c7d1d2661b83e918791d1e6f28d3b03cd1a866e581ea831738d40c590f90112320a155ce35211a0aaa2dcc6a117110c862dc83208e4f0ae4188868c8e43033c01146a1970e0df41bf8c78898f131c0b484ec8d1b386c641465f890a3832329cdc91a6518fe24283990cbd07de286850f20dd051e0a381f68c5f3e9427145cd8aee35a22dccd71063d05ee0b1816112e905160bd81448a6b14d43fc81630ffd061612282d9056a06122d1c25d173d157e1a289f88a9b147c2a64559848a374a2a6c16718ed14fe01d87208a7b309c614837d16c5077e6c580951eaa077a29ac1670ff50a1e0b3828689b7028469842878aee0a1a266c4d311e112a6346834a88d70bdc6c543d5862e3d4215fc48b0ac20d341cb81d907a90a7e04e8700853b0e5c01142878de239cc63b42659e3214540da80228483128c395422180423d620e5c16f0221068e28f8772816315dc28f81670395018e1ca851680a30adc0d78f1107ce1584031807520763a1452881a2806b2ac414e82650162134c29e84cd006a1604245805104420cbc52a85910e12321414382bd04820a7c2f882171e22056c75f887110f60da443b429f853a14f4266803509a602c41328051044209042c0848b050e0af41978a550b221c2c32e829f1472203449e429f8e52124444b4241816209942c0848b050e0af41978a550b221c2c32e82410be2085c788815b1d7e21ca143c1af0ac20adc5448dd3055e153414f4241946a203449c422189a6099414e853d099a014401a822111ba228413280ef1d0210fc3fb422184ca06e4110824101de1ca47408491087e1fb2120cd290e12321413280ef112e170443442219a521c54344870b0cba099415f8ded0e521bec12983ed02c62264184830b03ea04246d9822119a2194c3e487c70d4101467a185910e121c5464280511e8616443848c8510ba136c4324035899a099429e829d0162134c01a82b7035e0cbc729856114aa16443848715190a1a24120828710f63afc450815b080b0f9c2ac807520750a1e1328a550b221c2464282b703720a1c2028709190a11ac460902510dd11ae3848c850e161b0c32e846b0922107429a857105dd11ae43887690ed623447bb880d1e7614a425444059fb23d142cd85910e163f6443988cd11b2230c75f84bb083a13643ea4287912e22642488ec50c5e1ca2120c26509a601464328689035e0adc4298051109e409442d4051938e3ddc8318525042e168a01ac53d099a3f6414e8241006a21ec2c385cd00a100d600782651fb2163c7a28287006a03bc74084050fde112423544059a521c54344872909460c2a143c265112e2264248840484832194266853d1e8609942c8870b0e123214537828709b615dc5098a09138e09044ec44db81de213c2e0885a88d7134c6858d290e161ae429f8d290e161ae47ec8f45001e00d4661887110ce136a01acd290e2a1a2438586b90cba37b41298c4302b611ac01a453f84ca225c82d8cc314fd14f6058829d08a2110431f4451881e177429990b10aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x398c0168329017a097401c8bbf05b2182c1d78c39074618f461d40278e9202fc61e810901ae2f9c05480d5001a045c84d8a8d00ae009c5df405780ca031c02b8d3507261802013cc370152009c07a8c3919d6069461a90e30752370207ac05b022e02a4023800d19d6069461a8d9b0d2a34346828d0f1b2207b46848c3a817f035c5f380a901aa02fc5df813b04ea09140d28c370e9203d46de8bfe81eb30f408480f4836f34346cd40f581d603d2035c05b036e143c0dc8c3f00d608042f741a58152082209dc0bf177e30f408480d717ce02a406a8d5b213630dc3a4820901eb084c5ff8c33004e016c61e804705b2366c61c8d0d03f2343c61682010bc902fe06a80d717ce00e4659409989d63072006c099186e021c044808b017e30ec61e84a31816372c5df8b69004e027461784cb01ea30e409d83a3075e003461a8c3f066607d40d28eb11b7630720d2cc3b075e30d461781b9038606f460c8c2d00863c9209dc0f51872021c044808b017e30ec2518c0b1b962efc02d8b69008e027461783df099604ec0de8c2d0a1e30fc0fa8e911af212546bb86b28277021c044808b017e30ec2518c0b1b962efc5b483df099645ac37f40f5817e30ec2518c0b010e02240458dcb177e0f7c19680bf18760e9c2658eee813302fc61d8c3d07be132c61b8099177e0d94605809d16d230bc01380f518720e9c3da86c10432359a07acb69013a30bc07a80bf18760f7c265800d07fa1abc68286ff037a0e12006c09d185e2da402d804b017e30ec1ef84cb010e021458483af0a1e142c61a8c2d066607bc00686490c7617f430791050662043406a804317fe02b43fb400d837a07bc02581a51c3204ec0068c1921d63c24161810d015a2ffa1b2cb69021202fc61d83df0996022c1b286b10d960ff41d183a7075e30e461a84991d2d0d9626580bf187634342fe910501aa035c5f380a91746084e6758c3481eb30fc1098c2f013a302c02584cb017e30ec1b2871f0d621ab420186c90a5203d2296c4571d2d100e2658d0d0a590d96605805b017e30ec2658c9a8427016c02580bf18760f7c2658b09042e07d435b86b10d5e1ab42fe8d050102084c1988c3317fe2da43da8027187202b41b283af186a328c8754099986e30f42018c3916d202fc61d8c3d0ffe026461a47ff874a1abc3518ba4813330e419680971816042404c8c2f009602fc61d83df09961ffc6168f0905851ffe01e8c39013202fc61d87ff06620764792433196d230741988c188fff0cb405f8c3b07be132c75b45e58a1e30fa201c0bf18760f7c2658403012e302c02580bf18760f7c26586b10d5a34343ff85e51b591ffe04c8c2f03ea07bc1c28c3e8f6b2da40138047185e016c05f8c3b07be132c04483a70d820ff46b381b9037a1ab460e8c2d042602047108bff054e30ca3bfc37f16d1132e05f8c40870b143c61640bf817e152461f420999d6398a05fcc3d017e0284617852516d2011c04d8bbf013e302c1f681091e7e34347318209186d0d9603781bd1c5230b205fc09f181602fc0b8c109187902fe61b83eb014230bc0fa852516d2011c04d8bbf004e016c04f8c0b010e3cfc30785fd1a0a02fc679831b01aa1dfc5f380cf19d502fe1c2809b177e02840428c1d09d6010c1b2801f02e2132c0dc85091a962f9c209843d089602fa1b2c36512be0e8c7738be68eff302c5b480d71aaa2f9a342c6851e611c5e0af8ed88e03398479846cf9fb237bc7d4468b9d36229233fc5711b020a8c86d425784ae3e9433184e1085b1afc216466b8a4215ec378439d8af619aa1c6ce7d006a35921b9c4eb06c10cae281836085b30cac1d4838d0d1601b2104cd9b06e631942788c34836704ac38041839f5a38540d9824521560b6415a81830a1e08241ce811719950e762ef8f211a0e0c8a155c20107da35642dd867e8413060c7d6839d1edd060e15a8e15036a091488b82ab227a1c940b785df1f5a0b640c2828f04b6060c2b6850d019209f47b78457224229f4060811109aa35945ef8be317c23564367871683070ad470a8245227a1c940b785df036642ac7d682d9030a144c29b818301ee448466580950646082404f8dcb01823ba408884d51aca2b8c2b94725848a3f1226ac8fd09aa288c8118982841304ac10444d592ce288c4dc447b898606bc85b8927020a3992215c13517ad0f6611c817d0e4a40ba156c47b016e03cc32e86b905590f4e41181ba84c70b3413142ad84aa15a421541fb858a0f645578cd11c021bec39485f1021207ec657414b856a06bc1178b9d054a19b4796822100760534125814b0e0619bc26a8ea2831715dc2bd89f481ff140c28280ff006222ba07fc50510aa141428188af0efe139c275815b0a0a360427e82ad0e1619743da80ff04b2051c059810111160f4c1b740ff8bba13ac27e857f02d20adc0c58d5f01fe3a7c07747b59b0213f4282877f09d601a45e4836f02d605a415b8dd3031640ec1cf839a8eff141443f877f02b63604281850509fa348c3328715055a22ba3bfc50510a91d664fb8d2314c10e6e07781011b02140c28280ff1d3e056c2bf839b0eb2152486e81a103ae36342578f23046e1ed43bf42ad8b2234a415647b58b2e1c2c32e867304a6214c432907110a11dfe43188e9111a3dcc44f4759820221b40778d810a06141407f84eb0eb2) (q (ReplayFast.packedGroup 6 0x109a07fc5dd09fa04c406e8503028604cc20c812f1d4e41a41428129044a03fa099c5dd098643c48a4813309661552099c5391af504c66f98549018a130c0bb8b5b09fa037428c81910a06111414481290a0a13ac4838ad5114504a60188836824b004c00f8dc91f5503762bf80c5098609142b940c5898615fc2ee84fd018a13b40a380dd1a02049486e8df31c4643c430c80d10ae638741cd4125898603142a585390a6e050c2ee84fd01ba34046eb84ed028e45242bf81250a1e0e840688573066e02541cd800f05fe1c9c1358326824b130c276914902920ce43fd40dd8986031427684fd028e050c28185050afe0374133828505f6249407785191be60524711854903720bec09f886681bb130c06284ed09fa051c2bf81250a9243746f980dd01de3bd418c40dd8afe120449290c501ba32ec6e48f4a824b130c06284ed0bba049424084c501ba3722092c4c30bba3f8c06284ed0a0604940488129088a0a2472081490e360e82092c4c3018a13b42ee84fd028e050c8a4830301de37cc0a48537044e0c5a062c4391a020a6c275909303ee003c28281430a0603147d98031024a152c786822f1be63a5c048874701fe11146b2828d1db904962bf8d01053613ac84981f7001e17b426185050286140c06285dd1f663f8c01881eb0d0e11146b281250ae609bc76e88ae824b021c18183d3051224a45f64123a226240447681671245044e25289691376057c512410d81c22502006c5350019042e3628675045103d622d803081bb15fc73a40db898605dc0b4816b22960e7c01140c7883a0bba05fc0391f0d029617a85d10aaa11ac2e3409982fa002a036c5850d0213ca032c4890bb1014e5be819718a100de8648b7c80530b1437d40278af605fa00cc4bb03450036400880902be1ff2005cc37001630e40138be7003200345b48c410052014a006c037181612cc01b8c0b022600340728132806f003401b80a5177e019461a806d0746370a036c06d006e30dc620800b18720cb4686803710fa30ea036c037187a30ec251800b18721ac464e4065806e30f461d84a3001630e400c80c716d100de0368bff006e115c7b74037986e01b45ff8037001630e41968b69008e30f41f2810900c2183c3518390806f045c032800d03da02541f88c3f03ea00da036cb69004e2f9c023800b187230f41f2810900c2006422e85eb21c2189431080830c56048c10d80378aa630ba005c0bf177e01b4605802717ce02940058c35006e006404c83a316d2398c69e40bf81b60efc61d806d181630f425183df074602fc6c240db81b601b404c8c0a80db01b45df80db07de0efc06e40db9876002c61a8019017e17e48618b68817f002c61a8693017d01b65b4802717ce002c61a80370032398c69e83a301e9002e036800b177d014e6b18052814b30ec0138be7005e00645b48da9186a310469e83a7001630e2036c00d204d002e1c3800b18760fbc1dd80991362302a005cb69021630dc1ee802717ce00bc00c8ea100a6186c31285f90bf61a4c682836d001630f40528c0b024a2ffc0868ee51d2a01b438780f10846115c1d181b9051e0d8c1b080db1ed5029625180a4824b30dc0858019004e2f9c01780530bf2045c61e804b00b601a400680e5024a0fcc04a807f03da02046194125986e0f7400c802717ce00bc02985f90096016c61f81251866080404041258032009c5f3802f00a6180c35a85fd14d630bc35b8f3f1562125440a410b87ee310207acb69003230d46d48c3b07de03761c489b081332da404c85ff0c620fbc00680dd0712106a06ec019093e05c40924099804e2f9c01480190636014c73183331b760262063d0c31aae0e92013c027088a125a052c019220a17fc7768c3c8133154c60e40278132112401380c0813302640138f688133009c070845480d700d445740578a12154c04c4033974600cc1d784a8804f10ec02b8c3b004e10f421f806a804f015c61d8435186a1dfc211801916d200b401390c280d710d461a80b300320eac1d68b6906fe20146ef881280af00640068057086a01ac21d841b187a2e6c731843f1b4e203a035c057001a0fbc21d841a80af0e8c2118435186a2da4731802d0032014c013c5fb0d1e0d2c61b4019803230ec0138c0b01aa003402b8eea803300640138c0b01aa003402b84ad0265006606a800d004e302c02b80190261015e01381131815006602b849f186e0f7400c83f7004e302c620806b0caa3a341d1803d07fa30d40db86b080d72c2400680d5004e302c02b81291e0d015e0138c0b001a0354020c113026500665df80271816044c06a80411aaa2f9c01780f500ae0fdc61b804b003230e462091368033009c605811301aa35545f3802f21362ffc06980a5003e004c00e800d003230cc0858613185a080c0358b530261006608980d300320c44713813715522942020c0c7186a03d40208be7019e096c0138c0b022603540068b091ae204c42218439060a0c448248d65186636dc5ff8627185a3c9c34e82428083031c61a8041004e037460540f5818e30d41c3800d01aa031c61a802718162c2407a8c1d09d6044c0998131095a39d40b740f587ee310441240c78efe2efc02b83af07fe1abc6828d90817f2e8c61b405787be30f2013cb69187a035c5f380a901aa30dc0138bff0182108c21a90d9186a) (ReplayFast.packedGroup 6 0x413c39b40779bee3ce2035c0b71bcd00260a9877d00120a7a01ec44b0fbd0026004801308461b3c7df84850ede111c030805b0e961d743b080b707f60d0421786a90765004e21e87648013141c14e85030bb615f42cc84ff0ef200241cc852f00d6004c2a48cc5007a455a009c59300ee004c31f406b80c2016c02f8bc71dd2324c2a48bcf17850026004806b00f6055c11587ab066501ee02d805f178901ae32a8c7f00d601ea004c05d00b6017c0048bc500fa3002004c009011e055a004cc9300ba016c886906d019203ec39c8157175a00247f1429d8a060ae432f85991c8206ec0d68115053a2e2c225891c853b017402d8f2d03b203ec5d641538efa1d2c0a982bf053a1d4a15fcf39047619d466690330e7d054e2ea87450572192c890874f0eca054c14fc44b0e6d054e14e87531efe054c79c429d85be3e0a13bc1211c0509d62c7801084df217489288f8827f160c2cd851f205604fa049ce010a3e024c1378e3b02b637bc121426f9bde3fe2049d01b0762216a037c2e116cd01ae677831c8067160422a402f85c20b8a00fc29f10b9004600f84390021007e0018285003e000c21c843f04e9007e0358bb5003e10ec0dc802f182e304c5cb8c11087e030a017c01f001e16042198d8c803f000c21d8ab1087210fc145813504ea2f5c0358bb51826007c60a8033065a0f8c01781b90126305c1d38efd00dd024e82c80d2806709d4145813508461a4460883a90066305c82c87ab0602303c3ea80351179007e0018439087e09d409a828b00d6304c5da843b084609bc049801f0d2218f46088033182d024e001843b156210e4137843f04ea04d4145806b18262ed42118093182200cc60b90590f5621a45388d1881273a5c64c8093012221a45188d1880d7000c035843f051501ae21c843b000610fc09a827704ea29c403588aa84ef1a446e1808701a509d61a580351ce109be21f8a8483d332940f141ad845e1a347204173804213440d6414d82e605340d6c1ad0089069e11787ee817b37c40b940698a7a2d8c1bf8810802310fc09a4003887e0d741248003002202f200dc06905390046001803f0072003c0f585810aa210cc2db400386ba000c2b88f5305f2005c21e8011008a006c0e88043086e10ec2d68bfb21e20e8200dc35d0ae2000c00b82f9002210f421c8243003601c401e843b115e07a4289907f034d07a631e81a6808b14543f285188037000c00d84310089006e21f8439001e16046f08135000610dc21c843f05f20d74121843d002210ec4578571002e003c1a581e90c7a09bc518401186ba000c0088249048e003c2418b9b01a2222c5fa8ff7003635cc0f541e984ea144a001c35d048e092400181e9212e10ec105843d17f509d62c084310a8d07a61ae82470492003c00181e9004610ec5cf8439086e10fc2d6843d048622bc13b80d104ea09bc1904277826a0a341a58a7080070d742b8913106ba091c124800306a205ca001c35d04ee09d4123824900460afc00190d90ae20ce41cd817286c7094c42f400381a20d74124800286bb10f421d8b571e7a130c28443559aca2f5a1a5cf1b0fe90896112885c837f064c0df4335887e12320dfc95d12aa24d40df8914810b021c0448085046610241754333841e1552198c00d1cfa2b7c0b081f8864f2b942db431b970a31140cb8c52862b23dc7db42ff86ce00f40f542fb8092441a17bc7e110de02dc42742f58b1a0f62174c22f02dd095e28e834704ad0b763678c7685b30a8404c42c38afa39d42568e4085432b4c797831e853f349c443419392c2064c0cc819717b10a6e0cc8c2284bb3b5c5bc422d8fba3c7c41d42298b323072113c5a91a3e199489f42259a46221a111c4bb0a99086e25d880d02c6393a10cc21d02c21c02109c685208508360b182590a3610b433142098af60cd46a085a9042e056c33c90ad03c5080e15c84d683f320a405b881c826f452409b403386f200ca04dc1070d2d002604d8008800b150400241f781ce11520f7c57705d1074e10a820c83870b142fb41bd848a036c31141b78b0e0b1c2f841a5849619b207ecf2d01f9068e16e8a4e8323140c46d84fd11b2161442e8191057a21cc87f85d2832306440dd819f81d23c8a0c8c58f051213f487f81bb15a6002a0bfc223118505de69a855882e30bdc6b941658a920f5a09fd013084a3fe209dccc5013639b209cc5c503420d546c0413781b611ea099c59917e504c60b1821d0fe6067a097c6f510a504a66fc803081ff0e8c11640bf9cda222c05f8dc481ef12246ee40ef830600d206eca4312a6283481789aa811703a456a40798bba01e420780dd0aaa12242bf85b7011603bc261834f06ba45242368267207615ca077c08b0afe01e424485dd0b6e130c2768d3f0271037606e808b00f212242bf8315098617742078fe3199d03762bf8079091217742db84c303a645d2062c3eb09e2390a045c61f00f301e484f84c300f2428c06291490116120486280f717ea136c14f408b80f203742bf80c5098645242ee80ef01160244205866f147a13f47538101054615ca077c4c307423a5c19b886d09d901e606284c30bba43c409880ef01fe0e8400b833700f206a207fc4c3229215fc49290c501ee0a8451e40ef81fe177427e8131098643c406e85030286106475390bf01de0e84834833702ca))) (q (q (ReplayFast.packedGroup 6 0x1760b7824280b71644385865d1a46221202cc50f07a1011609088c280270a3400940238af6167c11d8e990af2325432d84d91a45004e060813506960d52004c4930a4e3222000c0c9011e1d2c009800100d619cc004815b004602c41ac90b6804701ac0008013001219cc79c802280130e8c3398f390012108c361865d00ba018412c82530166159c2b4855d00ee02c464885a71bde11943e24013800219cc79c806b0cba1f040098791008a3ed400187b6808b19cc79c80010012056c01880b10047058c3c240138ce61934004805b00be2e4408080b102b6130c094400180d61b0c32e864d00ba018402d805f02860004009802302b6096412980b30ad2222c0228101039e03cc3e8404580ba01843c980fb0f31008e00080da802700040a1800900d6090c32e864d02b605d47da900d0f7204043c74001828601ac000801306b205ba009c06b0cba0114000815b04b202cc12985690286193402d805f1116004c3cc90890f11004e361864d00ba018402d805f08ca169c0e78744800301ac0a1800106b642dc326805b00be1dd45c88744800301ac0008397099e0d3419c400180b219740358153091619cc79c86c30dc20174030805b00fa159c2b482390026008c6fe843706760d4c07c806d0002094426f8bbb174e1f5c28782a708ce2ef41558bb880db122c009843700ba01840aa83c317a609445fe402380b2054c00981b50152008a009c2390ace002402c80ad0302004c27480ab1b0e008c094806d02b1060602c805d00c2017c60185190156361a009c059078642dc0ac806d004602ac00982b282b3060400440ad891602b40ac83c3086d060601a87be82b3018402f8c1b04a22fa2056c05b00be2edc128800080db002402c801d058213440ac826502f21de4292806c80fb01ac32e804500120954059848b02860c142c78437015a06041e1917d008a01740308c051d1a0a9c786807c8303016432e81530b02018402d8181179614442b9418180b206d4011804500121604182858f02aa1b44073851120ee0a2a0aac059036a28a2056c06b0916197412a80b3086e02b432e82550166122c21b80591bfa0d4c07c8f6f09d102b602c805d00c2017c1e18c030a3202b46c34153846e09540598b9f05f240ea0a1c04500d61c54344865d00b206bc0a98561080a0adc6f78143035e056c12982371bea3c2c07e41538cba01ac022800902860c1413a414388f6056c12c8253016608dc6fe81370c4501ae035876481e7169c232406b80d61b0c02e80611b9a1d846f7876a80d71a9c32680090aea018402d805f074603cc0a1847f00d6054c018879b0a4207341da86db042e0fdc2cd82eb0fb1054e326815b02021d12035c3a301b6056c03540db84860022035c3a30cba054c0358fb50e9d01ae3618673008a016402f87af0f3a01ac64080db0f41054e1d181530ce6016402e805f0f5e15fc26181bd0f42344414c4153874619cc79c877500b206f43a94143874619cc32e864d001201643e9803102b604043cb87a51f6a3ce43dd81bd0f85040602d805f22bd03ce35380f30ec903ee23c846481931c2c047c597001101160478757008a002402e805f019200d40778d290c9603ea064c0c9008a00240808d290fb10406064808f0eae017402f87af1ba240dc3e5408f8192002408080450eae002469481530286023c3d941538012011469480c90eae1f64047c53b011d050e0b18009008a34a43ab864b0f19032602280c90011040601a80450f7e161c2c8800881f71ecc6e887cc819313f4047cce30ef101163ab870b008a1dd4064808e81e7018402d851d076d023e047874a819303bc00440b18f5e3ce43e5404581621c2c3928045019237bc09b40c98e161b0c2bf85df1cf211cc03c8045032203ec00482b50192135c018815b01e503ee02e80610f52118c24890370f6503ce361865d00ba01847da87bd1ef21192064c70b008a1b0c32e806b0e9e3e8c23d40458afe177c73c82b50d861974004858f206e130c0228def09ae01ac3a78fb502b613b47e183cd07823f8c2898d9701921b42022c4c30afe177c73c805d00b6017c5ad80f3066e03ec0228469175503ee0798b5b206e15fc2ef8e790a1e053c27e80fb1a4211a408040fb80ba016c5d78ba9176503ce004858f16b6130c81b85131b2e1b4429c80c98a6e34842ef82b50a960c7c75681b3051102c63a9870b0ce60322035c05d00c201aa047c6731f2901de3e08dfd0f8501ae3d28dcd0f510026035877d00b6017c3a280770eca1d2c004873f02be07240c0864f0ac6333412c80b70e6e114c36780b1011d0026004875700d61d1410e873e80ef10f43be406b8efa10f43a5877d00ee1dac3b2806b053d032679c874a811f140c3ba40778e9601dc064877d0f021d4c2e782b7224200243ab80c90f02050c3b7877d0b9e1d94156815280ef1df43a58077011e1d9405b829e811f032404787810e963ce433981430ede1df42e7844f01e61cda064c0090eae03246f78761026e1dd407d877d00c20cbc3bc86ab0a0e1d72064c0fb0ea603243398683058a336c0a9c73708961df207dc77d08861dba064c00900ba017c3a982970ead023e004875680fb316460a8307189d01ee0aa90a08027017402f82711801002600484430ef90026004877d08961dac009874b00c201746e686c50d76) (ReplayFast.packedGroup 6 0x64403284d714fa21fc45288a722020b1411d841d055105860b1858a826315dc36d86691bf500664128131115605844ba812b172600620b0c0a90a0604ac5c988ab044620f2098c503015104ae0958a58825b197411b903282572154095887f0152140c455823b104a169c7cf81631d6504ae0958473015215f42eb8ddd107904ae09588550152140c45588251e621ba4332908510fe02a428188ab1e621ba43329033046e058412c84731f7e21ac44882130262061c10c82bd01ae05e414087e682572094054812b0a0622aa095c4730b4e02a4798821b0c861b7c333826313be3efc4e940ab887a110c36740a9837222ac4578035037222ac45785751726165c38681f90152296405586f10a3a04ac41e88a308a2023a095c8ab0a3a2ac441e88af0eb621544518891025621fc6f7855922023d7a095c58302e902ae45788ab10aa454c41240a9915e06e40fc88ab1562177c05580a9025a04ac458412d88e61b3c2c08cac825722bc0dc8ab1115607e405588a9037222ac45785750b2e1c345c986f10a3a02a411781b90bbe000c096827d0a1206ec7209117216204ac7d08e6e825b02a411788af037222ac2ef85970e1232143458647104a14248078533099227b476189f0815322bc0dc8ab1115607e407785970e16197405440ab81de165c385865d01561f9c13e812d1c8202a60bd80a883f3165c38588ab0fe621520dcc8af03f206e4558807910aa08245e4836e84132ac403c8def115e165c385865d104a40cc2b484c31162229c17788a883f3015c41e41e5857a429a0f0c24b0e9907365168ee11c022f320d4c03510bd05ae1218fa310e905a60fc87da82cb161c1c141399982129a09bc72b044903167ef82fe8177090c0ad900480cf0b14007820880af059402b81ad00ce04dc0f281a922962ac429c8fa7010e21a2033cab10a0606b402b815b0a0a13f403388e50176223444f88e90b1233547b985250342311a05dc50310c6019e0d68503027213f402b81691b8e059427584e702d6056c282900b0e221c2438a869f190a1a240f0885100ce0a1452a800b039a207442a886500920b1469b908b1d8212542df81f1032e128c062838080cf45242bf806713c2277c4f583fb1986279483b8efa80cf219401480bb0a4a216c83b806683c3402c385865d0afe344412941398a0606b402b84e702b613f403c885d110e089432d86650ce21c5409c900b047623945418ab920e216242ab8cd482cb078415b81650a7239aa0f0c05709d615fc0f081d103b201646f9820f0a9e09a2107c3bd0aa901662a4805883c3015c273857f0a2a365c2a58547078a079a0b2c05709d6139c2da8cbb03c2059428a40a58aa6152405241cd839a24120edc9cd02fa24520c6c2312275015e0c680570afe003c36e90b70a9615446398df2831b015c282857f098642dc6fc83cd0786076c2a38df282e317442e381710aa9015e02b800300f206b40188503019a004a02bc503035a0a1403c84fd0a0a015c71a869b031e3cbc72c909880af141403c80310a0613f40c6800b034620c400588e502fa015c51d8a4107f609720c6c4fd098e063428181ad050a00c43f8800a8407348c44741ad840606b411682b900f215fc6f080030919080e117820f1e42080c10f80730a1e2e2c27583d08407177c0d6879f0a0a080c14b8079005e094214bc22f041e14dc790420f845e177c2a48297041e3e846f9420f8a0a01e4391820f1c810a5e2a485df057215fc1de8df2841f152428281ad045a01e42bf87231e4609ac3e38df2835b140c0d6819f833e06ea0d6c5df0afe0ae42db820f1e9e06b42828ab100f206bc6f98cef150d09d6708896c84cb10fc1448762841f140c10780e70511083e55881ad0a1e083c11681bb1c8229cc08a873b0605067e0cf8288835b01e411685df057215fc2818265035a16dc19a828884cb0ae411781e70bbe15fc2db83c51b2d09460dd8ca11e4508b628285df0afe0ae42db825103a629f4558879f045a2e7424e816b09ce021c09b8d9706060e7c852422d845a09942ef857f057216dc3088503045e1e7c03c8537064a1152132c57f04a2099413586d684cb08b455882511a42143c238422d8bbe15fc15c807914fa3d3c82c8f4f0bbe15fc15c85b704a2074c53e8ab10f3e130c09b8a37060608b40b590a484a301e430881bb1e461414650422d97162e6485b421d8bbe0ae42bf8243171616dc1e690b683f7148401341cf8b3a368a030c16700c107364f489be8137041c0f9809b0c62020a0e4cf35006106f66f7805c8367165c3858575181a1b6a064c2d70cfa03220c8cb93048a377415b84731032147445181af14fa2bfc803886880030004306418980020bea062c001018906060008cfc82eb00040fd415980023a4a0aac00103110206000808082a700048bf414380024452080c0010bcd03ee0008d5c81f3000471540f38002185a041c0010105036e000860e81b3000468740c980021852058c0010bd102b600085e2815721540558163104902ae21c80d5156202ac4fb89ef155627b434580d91bde27c2055c0d5015634a4385868b1d9902ae5588a8b016e3d8a054c9750eb21e0c4c8408f80f2142203fc22d012639c203ec85d1b26221a03bce41045e01fc7378f4f081a1a32036c69900d70d0c2af40618a3e1bca02fc5990585)) (q (ReplayFast.packedGroup 6 0xb1c73381090a561bdc079804904c100b6163825b0b1e13bc01681b7042e177437d85251eca1552016c035058e161c2c887290e16197446b8491119e37bc0b5885e80570f6c8794021868e347a003c0330b0215fc010802b0afa001c04683608043001c015803300aa01a40168081013a008400c837b15e5008600c837b0afe160420780210a923c3c0848019093e0dec0238b4d03ea0fb40c0402180422c9204ec033005615f42c081f6811b103c0fb40818afa16040fb849f00aa2bc408480211646011c5a0854907d22d1c0fa80f30da62bc4084857f0afa1604073849b0b762cec06f8271071a2ba2034c033003200ac01680070afe15f42c081f700d22d2a019c389000d00ae003838901022bbc59b802d000e15fc2c080190056103c1b08b2d06f62cba015c0190212011c2d8857f0b6616ac2be8581006603840659133064e2cbc1bd8b2d06c20eec1d1802b1b162cc477381ed1c5a1812040c00717420084371808101ca105401086e3013e16cc2d58cb681030084371857d010212cc019408180420394371406986f6103c1b08b44805b2b3c003857d0b021824016838908a900b656583e900960084560857f0afa160420a840f09660d8455d8ac902120ca42a48ad102b234344738374800f001c56180071596012c5668acf07be15f4073802d15922e8c686828904e209cc04e8ac6805b001c0738acd159e0f7c2d8857f0b5615f42c0838708aa0d843e4849f096e0e8c68e840101c62b1c3568abf021e0622003c0210b5615542bf857d0b02011c0348007005a0ddc1be837f011a0d843e483a3029a2d2c59284551a3a0f7c24f8b3d01021002016c01900420e1c0508b2f165a2c74194802d0c6e06640cb8afb1afa002a050c0210afa0a24138827301422d045918b4516762c3c1ee81f3021e065c0aa40a1804200b40508b4b164a2cf458983df021e07cc0cb80fa814300b4023802107ba2e8c1948d0d0c6e028404e8b29032e2c5a050c021161a065c590409d8042043c07c80d903e62c1a003c57d169e2ccc5a483e9000e00641c38289168609c41398d9b167e2c5468680f8800f2d3c1f48b3300422c9c2d8857f0b5615f42c0837706f611545a184b70f92038c68e8b15167e065c0f8810f11ce001a034c44901ce01a2040c6ad03e60202046cb4116860df45644069829a006202ac57d0b0212cc64f402b965a0f2456d4021805615b4010854b09f5008601080550afe09cc03482e915f501a60108055005613e4172815b045e02a2010c055005615b40ea8233011a1514280854b0aa6027427d8055061e00642bf816f0ade15f42c0814f1a5e130400a802106ce01a456e84d50246044c1668035132a24cc0af89da813b00ac28080190aa62ccc597837d1585015602a81d51a5a15f4142857f02de2bec26681231562419408982c7165501562b7857d00aa081c10290a680ab07547d88ccf019a15fc0b785b10afa0a347bd8aef099a02b4006402b828a00ac2be81d50b6215fc0b78f7b051a00342668055013a028457780ad82423d5c39540558ada428c11a402b8ada08cc01591310a8900ae2be81450afe07540b7822b0b0200ac3fa84d5157a2bec7188aeb01ae3f02015c1d5015a15f42bf816f0456085c0e583a300562af457a8af915f6011c2a585091c620c3c582837715d62bf40ff818680570754056814502e615fc2c0811302f200ac7f88fc6805705e40a2825b015a15bc0bd805504f6002c188802a80ab07542bf825b045602b42be8e3100562bb42a9850908822c541208b16805707542bf800d0b06072c18281950056322437d810f03fa04f430f8639027e19ec475872f05a900ae0ca802b03fe3b7c68185f90afe15f4284837700a905ee2bf81d503960e8c115857d02f505e60ea857f03960e8c2be822b015a05e40bdcabf15860124718830f0aa6152c2848abb158e2b34568837714ee07f4000417983aa15fc0a2800d0b021fa42c181cb074608ac056804702f238c418780d102f6013c0ca85530a962c345768b19162a08040c3c107000105ee2bf81d503961e2c4888ccb1efa0e4c4ad41798afe15bc13d800b057a065437d8b2f09e225920b9c57d0afe05bc2c0828915862bec00584d5024600340ca803512a237a4488414d96660df459741458afe15f4095c4490a1102b67198205031e0754558854b015315fc139827915f62ce45958b370b76044a032cc5700320dcc62a837b16e5006605484ff003222b2011c4ef05b1006652c812b01522e4c28188ab097601940ad8c77015205e428188ab0a3a008c45380a90032197c451402388ae21540548503115614740328179044200643cf8e0d029608bc15c882502b612ec2bb85891726008c52f87cf02e6053411d8d230cda0094330865b03421b94375856b028a02b2011c0a90a0600640bc879f1c1a052c455848b114a12ec2c4812b083a008c43f417980ca05e44484065904a13bc00c8065112202a41178b9d1c6a08a2032c0a90a0622ac00c812b17262154412817b1032003c28e8065114505ee42a83050152140c4558163087a112c3f3813501821a2c68d8bd482f32094054817b02f20c1412d84ef1e5605f4005844b050505ee007801882f321ac0548503115612ec2c48019156204ac05485031156056c5c98c770a3a3cb40c585d7060a20942be88551146) (ReplayFast.packedGroup 6 0x1f747eb8834817f168c21d8bdb017d06261a1844d0031061e0e681b282f311140bc843f012621020bdc4d3037905e621185750b2e1c2c0bc824302b609b40bd87670303369436d417b8486056c7008b01107d05e601585970e161ae46f7805520b6110400c402b812605942ad883f0b2e1c2c35c8ab1109a37bc02a905b1b9e3be40158cc282eb14744634173956201542cb870d0aea1e8c0d98a95140e11dc8a9894682d7045471386a08257163c09541658126211205dc501017505668a0886282af0d0400c407d80fa258c42e41559bde0152003c007041d054600381e8829b001c0a84145800e37820a1c007124904fe0038d5e827b001c25a4131800e3972092c00706e1048e00386508227001c2554105800e17b2081c007221903fe003815681f7001c87240f9800e429207bc0071d9d039e003831881cb001c73c40e3800e3632070c0071945037600385b68197001c2b9409b910602dc428408b8e16197409b4039a0fa00e42584065890a0152012c0bb00ae026c05d84fd011642dc2c78ab100ca040c02a815b003201e40b285910e221904385865d0e1a33fc2ba80cb039e009413a8429144e26144e7817d033a066c524837b038e14fc5e0402581760194045810300aa13f40b285910986031c01240cb90ba3ed44394025813602ec27e808b216e163c07080650206015400c807902ca164438986d90e12321438886ed0e161b0c32e83a309861b3c46180dd1d8a43dc66182ef1c0614a4292837906fe15946238df309ea350c6a2838b009200945aa86351bd5026e05d84fd011642dc0708065020601540ad801900f205942c8870b0d72197477c88c30136330c24883f70b71026e55880e68117006405d807901c213f455881650b221c4c36c8709190a1c2c36186b90cba0cec04580551df2230c065809b01c60394073ca111f6a291a072c0bb01c2006403c84c309fa05942c887130db20cec045870b0d72015477c88c30d861c2464280cb0136038c17785691eda216204dcab1131625e43ca809b135d038e0af88588197015477c8ab121061e1c485891f0137039c76a408b9bde019605d80e100620dcc00380bb0062130c07080570b1e3ee4092914900f2006422a8ca30ae6035412781f701ca032c56a877314e2022c2a98c4718d62db4151877101360192045c5490a96022c6ea40e18176163c00c80e1098604a46e480f701c63a0c7c440e389d61c6c44580e30a9218f46f940f781760384261812909d6163c03c843f0ca63b8a071ce1715a9038602b80ba81bf031c41440bb806a02ea06cc9f90fe6268a05dc0bb005a21d205dc1a901b202ec01a8ab101c21c2c32e8e7d1c9621d205dc439006a21d400c8035035202ec06f805501c62ac407087130db21c243338c850e161b0c2c3823921ea03dc07c88e301cf124470980e681f319747da8673156a26d444391190dfa384c0e08459073903de00c80350352037c02a80e311ae0a3c11c8587156200d407087090cce43d438986d9190a1c2c36188e301cf11d424885c11d8a380c37c82d305a243dc0a180830d4a18946a38deb08c2107c1c740e3956200d4070870b0cba294c6938ed500aa00d45258a4d145e40d424882b50ad208dc67040df81b202ec6f780de81c334a45fc40df8906090c6c482fc81b3037c6f780d881bf2ac401a843f088a238c06f80550922163c644852501520e2c5e8850881b3072c05dc1a901b200d405d40df806a235a06cc0d9006a235c558803511c634a438986d90e12321415c887501be33dc02a40df800e12146f040d9800e178415c8035156200643d685b71f36122402a88e30b06231482588b8815b235c054c8e31b9e2312050cad5003102762cd8130811b001c0a58ece80ab015404e88d281030d1400c4055800e02a404685970e1601540508ab111aa166c040849f04be1da446788c120560f2c42188b5091239740ba888480ab020405680a11dc201544f28ab111aa02042cb81b30e2a147c28e868912f627ec2ee840f091201a44eb8faf2115033638a86890e1619cc69b8db320e102b603c8a14815301e404040a18872020204ec44301032334046809d0fda0484040882b00aa04d42838019009e3d9a04ec44b0101023602a88968103015444b88cd11a6020404e808d110a091405088431ede37d2050c093119d027604088850986216c04e812902b63afc8068870813b216c367809d00ae210a04ecab111aa3d143928871036e071475f408190b602040ad907511a5020611d80811eda234a040c8d301fe090c18684d30102141427e86cf1562006480588d507f21c541628aaf094235d437d86890ed20c2408f81f50a4603ca040d1271bf901a600380f680b7452404e40558142216c02a81830102234c55888d50b0601a402d40a190b601540c1808111a62ac446a858300b6056c10e830c813b375c261848b171e0a42040c44b087a030442d805504fe141c00c87ed01022d74027882a810302dc460405580aa234c040808d806a233a040c05511a6216c0d688711d7e01a6421815f10550156221844b087a1b3c3f6885b0a0e006443888c104723f441a28594808f0bb407e40338e6200b401a8874803b134400e81b5049607840828f98805b096c01a889b1562096c01a88e3005a0b1c2c385910df61ca438487150cce1a2418481f507da)))) (q (q (ReplayFast.packedGroup 6 0x4b43854039848a032a004c039001200ac0c1852f00b62ac42cb8079098621344228841018e0552004c0790072130c558802b001204a438d805a80131b3c00283a300022134424883b0e8621147a2800900fe18cc16482cb01b500e6121815b09860014558900b0e1619741298237019500d600088750bea222200dc4890245001600284fd0175001627e801b00ba006c00284fd216214cc88b85dd009a022a00dc005008e091c122800788a242c429985dd21423492002c083000a132489885330072001c0528170800f13f42cb870b0cba011c12280830a66029c02a8039006a0924123911700360e2c11b8709190a0004003822f00d6095451289e713b61244760406b800202cc17c80a8800f020c0238249048e445c00d803900ea14cc11b85970e16197427e806b001e001a035c5af00d607aa01cc0830a66029c02a80470492091c88b801b07163c6485884c92262091411b85970e123214385865d09fa00a409b81032142172c04986470b5a16bc01c4093800226ec8198a2480730004071803906b602b201cc00107ae00e4056408b848608840e8863d0aa9020e02382370b2e1c2c32e84fd048601ae000815b06c501360a181d70485011e26480ca806b000446b4029808e00d402b804d02aa022c014849108ea013401a806b051e34a4661872919121c2c38983f707c2080436186d91c06041c049838b08be118c21080f10c4a1cf40414093998e20a2045c029092200d46e78c8907163f6a026c029093e191440d804d104d01ae000882f0a0a207441080470f06056c01880250e82012e26190b703920d3c07c4047956220ca014c029006b0004417402b8a0a0092014c0791059000601a804b006a00a404985970e16022c0ad865d0002011c4fc8d230056298a023c26d0b2e1c2c00085750a3a2c040c040298126165c38586e10116056c558800102ea00a405f8a048053165c385806b0116056c370809302ea026c2ee8709190a19cc00080bf005627540e1802909be1054036402b8056134c15b8245008d02fe2cb870b0dc2056c0ba802b0cba00042698d2304a6220411b82b7008f15646fa8143008d026e00088928127165c38586e10116056c0358001013605d444980010116056c2cb870b0dc2026c0ba8ab1117e160c000808b02b6165c38586e1013605d401587150d121974049885704a63af43af88b7047e08f41a4833f0ab20cbc15e88bb0be21bec185800903ea047c080409390ae165c385865d0125026e2cb870b0116056c136800111861734459408b8002090a035c0010222177c01582b90b2e1c2c32e800109a6056c035808b0a3a026c09f81728137165c385865d02b601ac045826d0b9a230a045c00113f203bc6918a6280d7056c00085970e1601ac00c808b068e03bc42b85970e16197400080939a462202045c6e11d7a137c27184bb0a3a1404500406b80560ae42cb870b0d72197437080010222056c0a280ef08e601ac26f8dff011501ae0358d231cb5022e3708ebd09c614744fc404b800600aa000c02b006a000c000401fa2b205dc1ca8537080e0fd2000c01f0056134c2c7808b0d9e007c00c8ab10002165c38586c30d72197401584d30b1e142488b84c907160e6402a905b1186232c025816301bd022e2288508803f112400f404b9186094c2b4823708ca39a40758df50405007e21d8ab10002165c3848c850e161974015840d0096022c0778def045e3c8402a852501263b3400f81631d8a20ca049cab10b2e1c2464287511d8a024a045cab1000200d4015808b0dea1d44049807f057a0b142ac809b0fc5024e7a688c28117000401a85970e1600ac766815b011606bc1f3856100ea456415b801d0e41022e2cb870b0cba349c44390d31105012e01580498912041409885c904cd00a62cb87150d1234dc7f68028800337bc01a85970056015400180bf0a0200d42cb808b012601540158003017e0ddc558885d009221942cb8709190a0e8c03f8ec5057a08042ac804b0002330a025c2cb059e2742024c0490096295c3d840bf8e161ae400c905b10b1024e045802b091204940988266811700ac2e4885d0572165c3848c85045e177c6f784d700aa191c55885970e161ae4508905b0eee0064224875080c70c5c031407f9eb60552015c02b1562134c03f851f0126072c21c8db9030d01fe2698f17106a00ac07785970e16197469188388067436402a402b8066127c049802b107200cc24f809315622134019849f012620d42cb870b0cba00cc24f80930476348c89580cd107500ce019807f00560aec092407f8b2e1c2c32e86e10486056c136807f0a3a13742718567068e094c0c48da51fce25e203fc24302b609b42cb870b0cba1b8401584d300fe13742b3825312ee3f9c7558a991b4901fe28f89930ecd00ce269802b0116165a015c4d302f605e4049802b0066169c13740338d9e11f423a80550eda02fc41f402b89a605e40bd8035012604ec087803300aa14742cb870b1bde090c0158a9901b100ce03f85970e2a1a2438986d90c3a096c14780331c06266c0648802821f05ec0b240c99d024134090827703e604e438e810f091e032209dc17b0b2e1c2c269809302f215d431486db1c760cec0ad859d00aa01fc09a82431cda04ec678888b15be2b820bdc4d3006610e40bd817909a6061c0e6851f1082) (q (ReplayFast.packedGroup 6 0x26c63640ad815a048a05fc4450872110c05f40dd862a009204dcc6f08ba301a04cc02f0021024e2bb822680b7041c0b18028809b024c04d804d0b360182025c50301e2130c558803900ae141404c80f7017601940418cff01ba42dc0ad802900c6039c03f81570096017402d859b03f5039e031802502fa3ed45888ccd00d619ac03f40dd89d60374035815f00510376031802502fa2bdc0358029205e01fc666866a813333fc28180f101ba0a1404c802481bb140c041405580ca031402a401986f6006206dc37d003103661bf8018809f013c00c40c988ae123202ac46f00a903161cc8054817b0e7c02a40bb89060152056c48100a9017e02f8008811b16d404640a381821fe204bc211029902362d681d28117015c0a040899c96024a03bd05d020d018e03b843900c501de06480631b720362031c0ad1bde02ea02ccab1005901461a180188087348c018402b8a3e01aa00fc0c102d22fba00ec051035e010c0048ab1003a007c02b8010803f002455890b101e237bc06d801f02b6015c08384bb017631da00ec051056e0024015848b003e015c00e80bc8057014400181af216203c4004828515a6002c0828057020e1474045804d00560584052405180a2018c23d8107156202140348043001206bc85880f100c611ec15b81e3042e283c02886cf057a016408386cf03de0012031cab100c501ce1fd801880c701440d7804300ae01a4083808500c501a62cd802c80c7041c85880f10976056c16e4059992e022a028c059035e0adc00485051ca601a40c682f100a20bb4031817680d30adc02c85051ca606bc00480690ae2091433f85150cde41a410a8daa80d30adc2828def1e1603f4158405980b2015c0834059803237bc02a81af001242c407884bb00b2001400f815b09be1b9c35f905a803f0adc0c682f1003e014202cc3450009010e0d7804300b20adc098807903c601a47968b8c80d30adc0d240598086177403481af0a61010e08d8059056e177409881d30085016603c82b705e6369c7298d728087002415b81430bba01a403c88691e5a0462004c22f0bbe010c2aa81ad00121cd2021c2b901ce00240d6822f0bbe01cc02c80090f5641642ef82b9035a0374021879f045e02342848a9d222e3e8468484af17ca09f4316405980b200bc00482b9045e06b42ef80c5002e1c645cc80738e6a155202cc009074600640d68107057201641a2810e80b300240d682b90bbe037402c83c517f501662ef82b9045e079c02c81ad045e0ae40f385df01ba121402181070f3e104c203854500ee01cc0414077837639bc72040738342015413e80e9029e0c8c15e82db00fa0c6c248802c808700bc0048454805f000c15c836b00120ae42ef802f01ba10fc01dc019051210c456a402f845e177c017809f1c2e2f92017c22f00120ae42ef819f156200bc13280f6805f345467784d7083500260218009007606ac0398501057208bc0178f23024e339c21d80c1017e064c041402f807600240d5807301221e7c15c8077005e1124144404380861e7c17340738f3e0f52021c1ad0a020ae40a2847302b601cc2ef822f00760764021809701e206bc0448106812f103402cc0590aa9022606684bb18ee021628e807e80e700ec0ec81ad0e3100ee00482b9028a1e7c11781ad03ce078c641803b078a3cb43814009810a01cc004822f0572079c03881a703c605143cf81ad029619b41108cef09a203e2004c089010e02140d7800906060f4a004c1ad045e177c20b85550a1a025c5c58a9b0e0e06b411782b9028a177c20b850100e615542868e350012025c5c5871900862a6c28780a30c2202fc56c807e814710ec24640978572025c5f2832304d6032a004c1af045e177c2aa82b9028a06b4083879f0286121c189846d017e030405181d90326040c0158347001101ce11785df082e15540d6821f00e601641ab8718821f051403f848b00090006000815880fb000403e410780022382082c00103b5004e0008012820700040df41018002068a07ac001069503c600088e481df000426a40df8002408a06dc001156503660008eca819b00042f940c980020f3a063c00103b902fe0008d648177000481040ad8002400a054c0010ef5029e0008a96814b0004520409b80022692049c0011405022e0008a7a81070004418407f800222f203ac00111b501ae000884a80bb0004522405b800226b2026c0011541012e0008aa6808f00044cb40358002227a018c001111900b600088e8805700044a640298002218a012c00110f100260008954800b2324000c025000200240158875005a2ac44718005001e394c01488df011a00d2015c009005600042cb80030e16197402380310486056c12c84491cf900c600480030002017473e85970e161ae400180011bde01543bb88c48057000442f802580ae0026000800910be00ac07a80252292012c018402b801220d4004807910ba00ac2618005028e2ac42c7804d00b6060c122886503ca01fa02dc50500122ac4002807920161c24642885d10ca05241cc8055000a130c2c78ec5198614941fb90dd1a8a38845c082691fc501360048ab100f23fe443283b91e8900260148009009a016c0af806b000239f47b1406b80120176002812a80b700240008846809b002421d80478b1e001428440098052002426185970196) (ReplayFast.packedGroup 6 0x3944706805f16ba04540468cab027a05ac5f98d8f01b2007a016c4ff000500ae040820c8053110c0014027800600042258e7c804b000c012844b0966027c020402580062ac42818e4102de154c18e80251ade3072012c0030a0639040b78001089603040b48d488043308c610801916c100760278b5c8037000c27f85030bb605bc6748b75045e3b2200bc44b0005001e001844310ba141c003807310ae005c00d801d00ca051200ecab1103a219400088590006141c221885d01023be435e86b90dca1b5472f8e03106a0474552401b8006005c2818ab1000e00f422180010d9e112c283800f002213fc051801b009e036447589130a3e3c4a00dc16f000203045ae833116c1005e19e8002802b2d7406d8bf0800f20740018503156200f4283804f0b3213fc00a8b7916f6001c2a48a2514422df42dd8037012e2dca003c00301a21664281844b0a0e110c0008b790aa6005c5ba80c3000e363c5ae83c708260f245c5875500de077a00bc0030896141c221800100da020420984070f4e01bc04a4015800613fc2cc8503007a141c027800101f62de42a98549183a00dc6c78a21141a02045ba40138a0e000a008c599000500265b98c1f03323122003c32b0005001644a80450fd5000e000802901060044004800302be01aa001c0050022002400186cf000e35040184005810601e402d80050052001c03c8107017e096433086e51f3e03c42808063010218ba008c035002200a40358ab1005a000c00d401195620044066802900c6001c01880670059001e00980070a4201aa003c00700fd004e0038057010a041a003cab1005a0074014823b000e0a3c00b81070b4e005400980f12162445c0d0838b018a01f414984910cee19e436387331f16117a00ac01d002a002416280348027162401480150012001c00e828f002e041c28f80130042335c39687330cba19cc34480431b2a00d4184815d02c632c2010c0eb00aa124403a4013803a00a411d8007052a19e4399807506d20552003c01d051e004c024808f2162001c0d880fe803b005c083851f003a000c023401d802200c2009c0130012005600b80148027005c083851f00d6003c09284490025005e02b8155000600c402c8003005201e427e80f1000a08ec03a80a90106005c6bf80b9016a0074842806a803b124420e85890b42169432d8ccd190a1bac08583690b7a12fc25e80ed0162054a00dc0310e2e020a00bc4c30b4e124420e8ab719b20e2c19d814909d9004600e82b7035e0abc08b8a890a6e360c18b8d73054a06bc366824d056e0abc5d8808700e2443c05e903a800700a4008801700f2041c001801b004a00ac03c810715620082001c01700f2041c55880110052031c00180250043018c01a809d0059000e00b8079018e041c0088029000202fc056859d004202940538089083a198432d86e50822000c078402180f201ac2ce80c7020e018c0008167004e159c11c802100b9009e0838167017e018c00082570009005e01780170002009c06380f7019213f4025402780522ac4008802500d2009a017c0290022005c012802f056a0514032859d004f018c0358027010500be0148011004a01ac28f810709fa020c17a80f0802f00440128ab1005208e40358035005a0b1c6a68082802b00ac08340118052018c0358ab1005a166c3928061020d000e28084fd020e03bc04084e2800310f40008009087a10fc21c8001001e00cc21d8003051604d400880f50916038c5af801701b6304a000c03302de10fc000802f07ee005421e803308761424004917716ae14cc03d8f20802b406400a4001887a000c1458439026a03d4604843d00660004083402f887a00ec03b848b005e00cc0838003081e10fc09a828b01ea3024071800f007100ee03b803b096202cc21e803300c6041c5588009203201ac066851f050e00a201dc033087a018c03b802f020e0cec1dd8ab100124064066911701e200ac7894015887a00cc04c8ab1007e041c21d8063002a0144026401580c6177c5588107002a167406680bb01c900be21f843d00060a2421e808b184a00bc01d408b887a000c21c801680ef10f40198077020e10ec001807f00d6014406e802880ef00cc21e8098807f00cc21e8099018d00ee21e803301dd00e606f8028806710fc001843d087600e421c8dfd09fa00ec84d828909ca032c05780fb0066034c005809120b20404296809b00e601fa01dc039086e10fc6fe8439087610f4001803f20b200ea01fc05701a6372485b4039887e00e401f80570a8500e621a90b6802f0a2c09a80f5182d00560778ca8800700e428180150072000c10580e102d9005601c835f216e00e4001801500ee177c0c180171be202ec24584c318ea201c0458fa080ef00e40738439087e01dc07a813506be0a346088b5f0032304a073c03901ce37f421c843f00ee000c03180f5156203a4035807f00ea00b429086ef1f1d03a603f807300e9039e0678f888127318c5bc801918cd01de2828039887a00e42458003018e041c014806b00fe059c05d859d08e6039c0494039887a00e4001807700d500e60148003007212e407480b300d6041c28f900881d310f421b81071f0a0cec55880e90a3e018c03b8039097200a40b384e10dca3cdc016407780c600a455880cd00ed03a621e800300d5039e21d80508137))) (q (q (ReplayFast.packedGroup 4 0x2b4c7978f2b0011001601780c10d9e005400e8031000a00ac3ef402f8182008c0b4802f17ad00d63a882f7058e00d201bc00b00a600dc2788ea4800f0a6c6264005800e001201ac007025d00ce003889c8063001c738402f800e2a02001ce090005009e0038d16804b003c6ec401b8006141c001844b000e000c00d84430269006e00184430006305c000802517e6006c3f580270062318a013c0030002140c003801b0fb61f7c6c78e7102c63092012c0010181006e00d8b788047001c09a401b800e035400d8c17005204d200dc00301ae2fcc0868447012500560018007088610aa003c0030b32000c003801b002e0004060850716ba00540278828802b000c2ed8507000e006c00b8001018200b43ed8817002a04cc01282b5030a008c40540078006000400b81690036141c55880bf0d9e00b48b180a3000e007c013822310820ae472084f70376363c08a813d0141007e28180028037000c28380030156000c00f801700022ac4051802d000e00bc05b91630a06009c04082230fba0ae427b8d8f003500c604085c2805f000c2ed8017000203040168b5d002a04cc01282b5030a0a84005819717d5005600080170182005200fc0030a0e000c281801f002e00040b480c102de352200fc0030a06005c00080c102d20ae4720822f0376) (ReplayFast.packedGroup 3 0x19642a98c1d1c6a1c1478b40058006001c00f801301422d842a98f17001e044c36e4003800a033c00f8007002e004c0008ceb1b1e2d745b08331002e2d74000801f0026363c5b0917102fe003c00186570046286a003c01700260004013804f000e006c06d801f0142363c8ae8c23032a0034012800a800f001401380cf002e000400f85490aa6001c303816f01c2003c3368e35006e0022003c013183a001c71a814d00321eac00a83bb0a2d005600a8020804f005c000802e803b005c00280d1004d00565ba819918950026011916300662f5a002c001003e005c009802d005200bc558800522c60bdc01a817d0016)) (q (ReplayFast.packedGroup 1 0x40b7877316ee2dd4050800f0a92154c00e8b7d16e22d7c1f581f516f605440848e3501e636c400540018006007c0038013000200145ba80a116c2) (ReplayFast.packedGroup 0 0x88029005a000c00f80070026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25017 : (runProg 6 (evenMask 217) (s25017,get4 s25017 0) p25017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h8 h14 h28 h30 h64 h68 h75 h78 h84 h90 h107 h108 h116 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u75 Z2219 75) 107) 108)
  have u111 := (R u108 (R u107 (R u75 Z2222 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2224 75) 107) 108)
  have u123 := (R u108 (R u107 (R u75 Z2225 75) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25017 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1149 7),(R Z5368 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z7333 u28 28),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,Z3357⟩,⟨⟨(R u7 Z316 7),(R (R Z4968 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1430,Z5616,Z1430,Z1430⟩,(R u126 Z2377 126),Z3613⟩,⟨⟨(R Z650 u78 78),(R (R Z5073 u84 84) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1604,Z6382,Z1604,Z1604⟩,(R u120 (R u116 Z2698 116) 120),Z3835⟩,⟨⟨Z940,(R Z5203 u90 90),Z940,Z940⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6849 u68 68) u99 99),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4119 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z5403 u90 90),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u57 Z2102 57),(R Z7523 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3441⟩,⟨⟨(R u71 Z370 71),(R (R Z4990 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1481,Z5752,Z1481,Z1481⟩,Z2458,Z3661⟩,⟨⟨Z777,(R Z5095 u84 84),Z777,Z777⟩,⟨Z1655,Z6498,Z1655,Z1655⟩,(R u62 Z2792 62),Z3876⟩,⟨⟨Z1023,Z5257,Z1023,Z1023⟩,⟨Z1919,Z6896,Z1919,Z1919⟩,(R u62 Z3181 62),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4927 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),Z5462,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7605 u99 99),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3512⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5013 u14 14) u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1555,(R Z5986 u68 68),Z1555,Z1555⟩,(R u121 Z2535 121),Z3715⟩,⟨⟨(R u1 Z821 1),(R Z5128 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1723,(R Z6602 u99 99),Z1723,Z1723⟩,(R u117 Z2863 117),(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨Z1083,(R Z5316 u90 90),Z1083,Z1083⟩,⟨Z1955,(R Z6964 u99 99),Z1955,Z1955⟩,(R Z3234 u64 64),Z4379⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5531,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2318,(R Z7742 u28 28),Z2318,Z2318⟩,Z3568⟩,⟨⟨(R u108 (R u75 Z576 75) 108),(R (R Z5045 u14 14) u78 78),(R u108 (R u75 Z576 75) 108),(R u108 (R u75 Z576 75) 108)⟩,⟨Z1584,Z6111,Z1584,Z1584⟩,Z2585,Z3776⟩,⟨⟨Z877,(R Z5172 u84 84),Z877,Z877⟩,⟨Z1759,(R (R Z6796 u28 28) u68 68),Z1759,Z1759⟩,(R u57 Z2943 57),(R (R Z4079 u14 14) u78 78)⟩,⟨⟨Z1119,(R Z5341 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1987 7),(R Z7092 u111 111),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3306 126),(R (R Z4736 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4793 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1165 71),(R Z5375 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2062 120),(R Z7401 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3375⟩,⟨⟨(R u71 Z321 71),(R (R Z4973 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5653,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u126 Z2388 126),Z3619⟩,⟨⟨(R u7 Z714 7),(R (R Z5077 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6410 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u116 (R Z2716 u84 84) 116),Z3858⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5211,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6875 u68 68) u111 111),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z3029 57),(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u120 Z1212 120),Z5419,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2157 u44 44),Z7541,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3449⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z4995 u14 14) u78 78),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1490,Z5817,Z1490,Z1490⟩,(R (R Z2480 u44 44) u64 64),Z3675⟩,⟨⟨Z794,(R Z5102 u84 84),Z794,Z794⟩,⟨(R u1 Z1663 1),(R Z6522 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2843,Z3880⟩,⟨⟨Z1051,Z5271,Z1051,Z1051⟩,⟨Z1931,Z6919,Z1931,Z1931⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4932 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),Z5481,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z7688 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3521⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R (R Z5019 u14 14) u78 78),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1562,(R Z5998 u68 68),Z1562,Z1562⟩,(R u121 (R u117 Z2544 117) 121),Z3750⟩,⟨⟨(R u65 Z843 65),(R Z5140 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1732,(R Z6634 u99 99),Z1732,Z1732⟩,(R u120 (R u116 Z2910 116) 120),(R (R (R Z4057 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1097 u30 30),(R Z5321 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1963,(R Z6993 u28 28),Z1963,Z1963⟩,(R (R (R Z3260 u111 111) u123 123) u125 125),Z4395⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4953 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5544,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2330,(R (R (R Z7751 u28 28) u99 99) u111 111),Z2330,Z2330⟩,Z3574⟩,⟨⟨(R u108 Z591 108),(R (R Z5056 u14 14) u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1589,Z6138,Z1589,Z1589⟩,Z2596,Z3783⟩,⟨⟨Z897,(R Z5182 u84 84),Z897,Z897⟩,⟨Z1764,(R (R Z6808 u28 28) u68 68),Z1764,Z1764⟩,(R u57 Z2947 57),(R (R Z4089 u14 14) u78 78)⟩,⟨⟨(R Z1127 u118 118),(R Z5347 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1995 7),Z7112,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3321,(R (R Z4740 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1172 71),(R Z5381 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,(R Z7445 u28 28),Z2071,Z2071⟩,Z3385⟩,⟨⟨(R u71 Z331 71),(R (R Z4979 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1461,Z5701,Z1461,Z1461⟩,Z2404,Z3641⟩,⟨⟨(R u71 Z733 71),(R (R Z5082 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,Z6419,Z1640,Z1640⟩,(R u117 Z2764 117),Z3862⟩,⟨⟨(R Z969 u67 67),Z5223,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1897 u53 53),Z6888,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),Z4199⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 Z1224 120),Z5429,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2173 108),Z7583,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3472⟩,⟨⟨(R u65 Z430 65),(R (R Z5001 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1498 u125 125),Z5831,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u108 Z2497 108),Z3691⟩,⟨⟨(R Z805 u78 78),(R Z5108 u84 84),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u1 Z1675 1),(R Z6546 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2851 u53 53),Z3885⟩,⟨⟨(R u117 Z1062 117),Z5285,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1945,Z6926,Z1945,Z1945⟩,(R u126 Z3205 126),(R Z4293 u90 90)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4938 u14 14) u78 78) u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1296,Z5493,Z1296,Z1296⟩,⟨(R u108 Z2286 108),(R Z7696 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3531⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R Z5031 u14 14) u78 78),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1571,(R Z6026 u68 68),Z1571,Z1571⟩,(R u121 (R u117 Z2551 117) 121),Z3756⟩,⟨⟨(R u65 Z851 65),(R Z5151 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,Z6686,Z1746,Z1746⟩,(R u120 (R u116 Z2922 116) 120),(R (R Z4064 u14 14) u78 78)⟩,⟨⟨Z1103,(R Z5327 u90 90),Z1103,Z1103⟩,⟨(R Z1973 u118 118),Z7026,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 (R u120 Z3292 120) 126),Z4523⟩⟩,⟨⟨⟨Z285,(R (R Z4958 u14 14) u78 78),Z285,Z285⟩,⟨(R u75 Z1373 75),Z5571,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),(R Z7762 u28 28),(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3589⟩,⟨⟨(R Z620 u14 14),(R Z5060 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1594,Z6318,Z1594,Z1594⟩,Z2632,Z3813⟩,⟨⟨(R Z913 u84 84),(R Z5194 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1789 u43 43),(R (R Z6829 u28 28) u68 68),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u121 Z2962 121),(R (R Z4096 u14 14) u78 78)⟩,⟨⟨(R u7 Z1135 7),(R Z5355 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R (R Z7130 u28 28) u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3333,(R (R Z4745 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4896,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1183,(R Z5396 u90 90),Z1183,Z1183⟩,⟨(R u120 Z2076 120),(R Z7491 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3412⟩,⟨⟨(R u71 Z363 71),(R (R Z4984 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1472 u30 30),Z5725,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2423 u43 43),Z3647⟩,⟨⟨(R u71 Z745 71),(R Z5088 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1650,Z6446,Z1650,Z1650⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3868⟩,⟨⟨Z982,Z5241,Z982,Z982⟩,⟨(R u117 Z1905 117),Z6892,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u116 (R u108 Z3117 108) 116),Z4223⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4923 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1239 57),Z5442,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7591 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3503⟩,⟨⟨Z460,(R (R Z5006 u14 14) u78 78),Z460,Z460⟩,⟨(R u126 Z1541 126),Z5852,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2507,Z3708⟩,⟨⟨(R Z810 u78 78),(R Z5120 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1706 u99 99) u105 105),(R Z6566 u28 28),(R (R Z1706 u99 99) u105 105),(R (R Z1706 u99 99) u105 105)⟩,(R u120 (R u117 Z2855 117) 120),(R (R Z3976 u14 14) u78 78)⟩,⟨⟨Z1076,Z5301,Z1076,Z1076⟩,⟨Z1950,Z6950,Z1950,Z1950⟩,Z3211,Z4327⟩⟩,⟨⟨⟨Z194,(R (R (R Z4942 u14 14) u78 78) u90 90),Z194,Z194⟩,⟨(R (R Z1314 u28 28) u30 30),Z5509,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2299,(R Z7735 u28 28),Z2299,Z2299⟩,Z3550⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R (R Z5037 u14 14) u78 78),(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨Z1580,Z6046,Z1580,Z1580⟩,Z2579,Z3762⟩,⟨⟨Z859,(R Z5165 u84 84),Z859,Z859⟩,⟨Z1755,(R Z6735 u68 68),Z1755,Z1755⟩,(R u57 Z2939 57),(R (R Z4072 u14 14) u78 78)⟩,⟨⟨Z1108,(R Z5333 u90 90),Z1108,Z1108⟩,⟨Z1977,Z7082,Z1977,Z1977⟩,(R u126 Z3302 126),Z4691⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R Z4964 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u75 Z1384 75),Z5602,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u62 Z2356 62),(R (R Z7800 u99 99) u111 111),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3596⟩,⟨⟨Z644,(R Z5066 u84 84),Z644,Z644⟩,⟨Z1600,Z6358,Z1600,Z1600⟩,(R u116 Z2646 116),Z3824⟩,⟨⟨Z917,(R Z5198 u90 90),Z917,Z917⟩,⟨Z1819,(R (R Z6843 u28 28) u68 68),Z1819,Z1819⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4103 u14 14) u78 78)⟩,⟨⟨(R u7 Z1143 7),(R Z5363 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,Z7158,Z2035,Z2035⟩,Z3351,(R Z4751 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1158 71),(R Z5371 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2055 u8 8) u56 56),Z7337,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,Z3359⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4969 u14 14) u78 78),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5636,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u126 Z2380 126),Z3615⟩,⟨⟨Z705,(R (R Z5074 u84 84) u90 90),Z705,Z705⟩,⟨Z1605,Z6383,Z1605,Z1605⟩,(R u120 (R u116 Z2703 116) 120),Z3837⟩,⟨⟨Z942,(R Z5206 u90 90),Z942,Z942⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6851 u68 68),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z3019 57),(R (R Z4120 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4908 u14 14) u78 78) u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z5406 u90 90),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2136,(R (R Z7524 u28 28) u99 99),Z2136,Z2136⟩,Z3443⟩,⟨⟨(R Z386 u68 68),(R (R Z4991 u14 14) u78 78),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1484,Z5762,Z1484,Z1484⟩,Z2463,Z3663⟩,⟨⟨(R (R Z779 u8 8) u14 14),(R Z5096 u84 84),(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,⟨Z1656,Z6502,Z1656,Z1656⟩,(R (R Z2795 u53 53) u56 56),Z3877⟩,⟨⟨Z1044,Z5258,Z1044,Z1044⟩,⟨Z1924,(R Z6898 u111 111),Z1924,Z1924⟩,(R u62 Z3182 62),(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4929 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1253 57),Z5468,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7607,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3515⟩,⟨⟨(R Z490 u90 90),(R (R Z5014 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1556,(R (R Z5990 u28 28) u68 68),Z1556,Z1556⟩,(R u121 (R u117 Z2538 117) 121),Z3735⟩,⟨⟨(R u1 Z823 1),(R Z5132 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,Z6610,Z1724,Z1724⟩,(R u117 Z2864 117),(R (R Z4053 u14 14) u78 78)⟩,⟨⟨Z1088,(R Z5317 u90 90),Z1088,Z1088⟩,⟨Z1957,Z6965,Z1957,Z1957⟩,(R Z3235 u64 64),Z4383⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),Z5532,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2319,(R Z7743 u28 28),Z2319,Z2319⟩,Z3569⟩,⟨⟨(R u75 Z578 75),(R (R Z5046 u14 14) u78 78),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1585,Z6114,Z1585,Z1585⟩,(R Z2586 u52 52),Z3778⟩,⟨⟨Z879,(R Z5176 u84 84),Z879,Z879⟩,⟨Z1760,(R Z6798 u68 68),Z1760,Z1760⟩,(R u57 Z2944 57),(R (R Z4081 u14 14) u78 78)⟩,⟨⟨(R Z1124 u118 118),(R Z5342 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1990 7),Z7094,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3317,(R (R Z4737 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1167 71),(R Z5376 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2064 120),(R Z7413 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3380⟩,⟨⟨(R u71 Z322 71),(R (R Z4974 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1445 u84 84),Z5671,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u126 Z2391 126),Z3620⟩,⟨⟨(R u7 Z719 7),(R (R Z5078 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6411 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u117 Z2757 117),Z3859⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5212,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,(R u57 Z3031 57),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u120 Z1217 120),Z5420,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2159 u44 44),(R Z7547 u99 99),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3469⟩,⟨⟨(R u65 Z418 65),(R (R Z4996 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1495 u125 125),Z5818,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u108 Z2491 108),Z3677⟩,⟨⟨Z801,(R Z5104 u84 84),Z801,Z801⟩,⟨(R u1 Z1666 1),(R Z6534 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2848 u53 53) u56 56),Z3881⟩,⟨⟨(R u117 Z1053 117),Z5272,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1935,Z6920,Z1935,Z1935⟩,(R u126 Z3200 126),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4935 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1279 121),Z5482,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7689 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3525⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R Z5020 u14 14) u78 78),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1563,(R (R Z6002 u68 68) u99 99),Z1563,Z1563⟩,(R u121 Z2547 121),Z3753⟩,⟨⟨(R u65 Z845 65),(R Z5142 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R (R Z6642 u99 99) u111 111),Z1734,Z1734⟩,(R u120 (R u116 Z2911 116) 120),(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1098 u30 30),(R Z5322 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1965,(R Z6995 u28 28),Z1965,Z1965⟩,(R (R Z3261 u111 111) u125 125),Z4399⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4954 u14 14) u78 78),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1368,Z5550,Z1368,Z1368⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R Z7753 u28 28) u99 99),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3575⟩,⟨⟨Z599,(R (R Z5057 u84 84) u90 90),Z599,Z599⟩,⟨Z1590,Z6294,Z1590,Z1590⟩,(R u116 Z2602 116),Z3784⟩,⟨⟨Z909,(R Z5185 u84 84),Z909,Z909⟩,⟨Z1771,(R Z6810 u68 68),Z1771,Z1771⟩,(R u57 Z2948 57),(R (R Z4091 u14 14) u78 78)⟩,⟨⟨(R Z1128 u118 118),(R Z5351 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1996 7),(R Z7118 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3323,(R (R Z4741 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1174 71),(R Z5390 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2072 120),(R (R Z7446 u28 28) u99 99),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3386⟩,⟨⟨(R u71 Z332 71),(R (R Z4980 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1469 u30 30),Z5707,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2409,Z3642⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5083 u84 84) u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1643,(R Z6422 u99 99),Z1643,Z1643⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3863⟩,⟨⟨Z971,Z5224,Z971,Z971⟩,⟨Z1899,Z6889,Z1899,Z1899⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4211⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 Z1228 120),Z5431,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2175 108),(R Z7588 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3477⟩,⟨⟨Z440,(R (R Z5002 u14 14) u78 78),Z440,Z440⟩,⟨(R Z1499 u125 125),Z5837,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u108 Z2498 108),Z3694⟩,⟨⟨(R Z806 u78 78),(R Z5109 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1692 65),(R Z6550 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u117 Z2852 117) 120),Z3886⟩,⟨⟨(R u117 Z1064 117),Z5291,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1946,Z6931,Z1946,Z1946⟩,(R u126 Z3206 126),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5498,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 Z2287 108),(R Z7709 u111 111),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3545⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z5034 u14 14) u78 78),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1572,Z6029,Z1572,Z1572⟩,Z2560,Z3757⟩,⟨⟨(R u65 Z853 65),(R Z5152 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1749,(R Z6713 u68 68),Z1749,Z1749⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4067 u14 14) u78 78)⟩,⟨⟨Z1104,(R Z5328 u90 90),Z1104,Z1104⟩,⟨(R Z1974 u118 118),Z7062,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3293 126),Z4567⟩⟩,⟨⟨⟨Z289,(R (R Z4959 u14 14) u78 78),Z289,Z289⟩,⟨(R u75 Z1375 75),Z5586,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2348,(R Z7769 u99 99),Z2348,Z2348⟩,Z3591⟩,⟨⟨(R Z621 u14 14),(R Z5061 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1595,(R Z6322 u99 99),Z1595,Z1595⟩,(R Z2635 u52 52),Z3817⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5195 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1790 u43 43),(R (R Z6839 u28 28) u68 68),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),(R (R Z4097 u14 14) u78 78)⟩,⟨⟨(R u7 Z1137 7),(R Z5356 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z7132 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3337,(R (R Z4746 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1187,(R Z5397 u90 90),Z1187,Z1187⟩,⟨Z2078,Z7506,Z2078,Z2078⟩,Z3417⟩,⟨⟨(R u71 Z364 71),(R (R Z4985 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1475,Z5726,Z1475,Z1475⟩,(R Z2426 u43 43),Z3649⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5089 u84 84),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1652,(R Z6455 u28 28),Z1652,Z1652⟩,(R (R u117 Z2771 117) u125 125),Z3873⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5246,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u117 Z1909 117),Z6893,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u62 (R u57 Z3125 57) 62),Z4231⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4924 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1242 57),Z5452,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7592 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3505⟩,⟨⟨(R Z462 u14 14),(R (R Z5007 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5970 u68 68),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,(R u57 Z2509 57),Z3710⟩,⟨⟨Z811,(R Z5121 u84 84),Z811,Z811⟩,⟨Z1712,Z6570,Z1712,Z1712⟩,(R u120 Z2856 120),(R Z3979 u84 84)⟩,⟨⟨Z1077,Z5302,Z1077,Z1077⟩,⟨Z1951,Z6953,Z1951,Z1951⟩,Z3231,Z4331⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,Z5514,Z1341,Z1341⟩,⟨Z2308,(R Z7736 u28 28),Z2308,Z2308⟩,Z3563⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5040 u14 14) u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1581,(R Z6062 u28 28),Z1581,Z1581⟩,(R Z2581 u52 52),Z3763⟩,⟨⟨Z864,(R Z5166 u84 84),Z864,Z864⟩,⟨Z1756,(R Z6737 u68 68),Z1756,Z1756⟩,(R u57 Z2940 57),(R (R Z4073 u14 14) u78 78)⟩,⟨⟨Z1110,(R Z5334 u90 90),Z1110,Z1110⟩,⟨(R u7 Z1981 7),Z7084,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3303 126),(R (R (R Z4733 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R (R Z4965 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1389 u123 123),Z5606,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u62 Z2360 62),(R Z7809 u111 111),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3610⟩,⟨⟨(R Z646 u78 78),(R Z5067 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1601,(R Z6362 u28 28),Z1601,Z1601⟩,(R (R Z2665 u99 99) u123 123),Z3825⟩,⟨⟨Z921,(R Z5200 u90 90),Z921,Z921⟩,⟨Z1822,(R (R (R Z6845 u28 28) u68 68) u111 111),Z1822,Z1822⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4113 u14 14) u78 78)⟩,⟨⟨(R u7 Z1145 7),(R Z5365 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z7297 u28 28),Z2041,Z2041⟩,Z3352,(R (R Z4752 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4787 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1161 71),(R Z5372 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,(R Z7356 u28 28),Z2058,Z2058⟩,Z3372⟩,⟨⟨(R u71 Z318 71),(R (R Z4971 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5637,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u126 Z2382 126),Z3616⟩,⟨⟨(R u7 Z707 7),(R (R Z5075 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z6398,Z1606,Z1606⟩,(R u120 (R u116 Z2704 116) 120),Z3840⟩,⟨⟨Z943,(R Z5207 u90 90),Z943,Z943⟩,⟨(R u108 Z1855 108),(R (R Z6860 u68 68) u111 111),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z3020 57),(R Z4135 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4909 u14 14) u78 78) u84 84),Z35,Z35⟩,⟨(R (R Z1207 u8 8) u56 56),(R Z5407 u90 90),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨Z2143,(R Z7526 u28 28),Z2143,Z2143⟩,Z3446⟩,⟨⟨Z387,(R (R Z4992 u14 14) u78 78),Z387,Z387⟩,⟨Z1485,Z5767,Z1485,Z1485⟩,(R (R Z2475 u44 44) u64 64),Z3670⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R Z5097 u84 84),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1657,(R Z6506 u99 99),Z1657,Z1657⟩,Z2825,Z3878⟩,⟨⟨(R Z1046 u53 53),Z5266,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1925,Z6900,Z1925,Z1925⟩,(R u62 Z3188 62),(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4930 u14 14) u78 78),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u121 Z1274 121),Z5471,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z7609 u111 111),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3517⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5015 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1557,(R (R Z5991 u28 28) u68 68),Z1557,Z1557⟩,(R u121 Z2541 121),Z3737⟩,⟨⟨Z833,(R Z5136 u84 84),Z833,Z833⟩,⟨Z1726,(R Z6618 u111 111),Z1726,Z1726⟩,(R u117 Z2865 117),(R (R Z4055 u14 14) u78 78)⟩,⟨⟨Z1089,(R Z5319 u90 90),Z1089,Z1089⟩,⟨Z1959,(R Z6972 u28 28),Z1959,Z1959⟩,(R (R (R Z3258 u111 111) u123 123) u125 125),Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5534,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2320,(R Z7747 u28 28),Z2320,Z2320⟩,Z3570⟩,⟨⟨(R u108 (R u75 Z579 75) 108),(R (R Z5049 u14 14) u78 78),(R u108 (R u75 Z579 75) 108),(R u108 (R u75 Z579 75) 108)⟩,⟨Z1586,(R Z6130 u28 28),Z1586,Z1586⟩,(R u116 Z2589 116),Z3780⟩,⟨⟨Z881,(R Z5178 u84 84),Z881,Z881⟩,⟨Z1761,(R (R Z6799 u68 68) u99 99),Z1761,Z1761⟩,(R u57 Z2945 57),(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R Z1125 u118 118),(R Z5344 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),Z7096,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318,(R (R Z4738 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1169 71),(R Z5377 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2068 120),(R Z7434 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3382⟩,⟨⟨(R u71 Z324 71),(R (R Z4977 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5686,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R Z2396 u78 78),Z3632⟩,⟨⟨(R u7 Z720 7),(R (R Z5080 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6414,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u117 Z2758 117),Z3860⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5216,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1893,Z6886,Z1893,Z1893⟩,(R u57 Z3033 57),(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1222,Z5424,Z1222,Z1222⟩,⟨Z2161,(R Z7568 u28 28),Z2161,Z2161⟩,Z3470⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4997 u14 14) u78 78),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1496 u125 125),Z5822,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u108 Z2493 108),Z3689⟩,⟨⟨Z803,(R Z5105 u84 84),Z803,Z803⟩,⟨(R u1 Z1672 1),(R Z6538 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2849 u53 53) u56 56),Z3882⟩,⟨⟨(R u117 Z1056 117),Z5275,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1936,(R Z6922 u28 28),Z1936,Z1936⟩,(R u126 Z3202 126),(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z157,(R (R Z4936 u14 14) u78 78),Z157,Z157⟩,⟨(R u121 Z1280 121),Z5488,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2279 108),(R (R Z7690 u28 28) u99 99),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3528⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R Z5029 u14 14) u78 78),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1566,(R Z6010 u68 68),Z1566,Z1566⟩,(R u121 Z2548 121),Z3754⟩,⟨⟨(R u65 Z847 65),(R Z5146 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z6650 u99 99),Z1743,Z1743⟩,(R u120 Z2913 120),(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1100 u30 30),(R Z5325 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1968,(R Z6996 u28 28),Z1968,Z1968⟩,(R (R (R Z3263 u111 111) u123 123) u125 125),Z4419⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4955 u14 14) u78 78),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1369,Z5559,Z1369,Z1369⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),(R Z7754 u28 28),(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3578⟩,⟨⟨Z615,(R Z5058 u84 84),Z615,Z615⟩,⟨Z1591,Z6298,Z1591,Z1591⟩,(R Z2611 u118 118),Z3789⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5192 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1787 u43 43),(R (R Z6811 u68 68) u99 99),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2951 121),(R (R Z4092 u14 14) u78 78)⟩,⟨⟨Z1129,(R Z5352 u90 90),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z7128 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3326,(R (R Z4743 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4848,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1175 71),(R Z5391 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2073 120),(R Z7447 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3388⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4981 u14 14) u78 78),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1470 u30 30),Z5711,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2411,Z3644⟩,⟨⟨(R u71 Z739 71),(R (R Z5086 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1646,Z6430,Z1646,Z1646⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3864⟩,⟨⟨Z973,Z5229,Z973,Z973⟩,⟨(R u117 Z1900 117),Z6890,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4213⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1229 u84 84),Z5436,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2177 108),(R Z7589 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3498⟩,⟨⟨Z450,(R (R Z5004 u14 14) u78 78),Z450,Z450⟩,⟨(R u126 Z1530 126),Z5842,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2500,Z3696⟩,⟨⟨(R Z807 u78 78),(R Z5113 u84 84),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1695 65),(R Z6551 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 (R u117 Z2853 117) 120),(R (R Z3973 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),Z5292,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,(R Z6936 u28 28),Z1948,Z1948⟩,(R u126 Z3209 126),(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4940 u14 14) u78 78) u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5502,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 Z2294 108),(R Z7733 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3546⟩,⟨⟨Z546,(R (R Z5035 u14 14) u78 78),Z546,Z546⟩,⟨Z1574,Z6030,Z1574,Z1574⟩,Z2566,Z3759⟩,⟨⟨(R u65 Z854 65),(R Z5155 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,(R (R Z6724 u68 68) u99 99),Z1750,Z1750⟩,(R u120 (R Z2928 u118 118) 120),(R (R Z4068 u14 14) u78 78)⟩,⟨⟨Z1105,(R Z5329 u90 90),Z1105,Z1105⟩,⟨(R Z1975 u118 118),Z7068,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3294 126),Z4624⟩⟩,⟨⟨⟨Z292,(R (R Z4960 u14 14) u78 78),Z292,Z292⟩,⟨(R u75 Z1379 75),Z5596,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u62 Z2351 62),Z7771,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3593⟩,⟨⟨Z625,(R Z5062 u84 84),Z625,Z625⟩,⟨Z1597,Z6350,Z1597,Z1597⟩,(R Z2637 u52 52),Z3821⟩,⟨⟨(R Z915 u90 90),(R Z5196 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1791 u43 43),(R (R Z6840 u28 28) u68 68),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4099 u14 14) u78 78)⟩,⟨⟨(R u7 Z1139 7),(R Z5357 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2024 u99 99) u111 111),Z7146,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,Z3339,(R (R Z4749 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R Z5398 u90 90),Z1193,Z1193⟩,⟨(R u57 Z2089 57),(R Z7512 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3437⟩,⟨⟨(R u71 Z368 71),(R (R Z4986 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1478,Z5741,Z1478,Z1478⟩,(R Z2427 u43 43),Z3651⟩,⟨⟨Z758,(R Z5091 u84 84),Z758,Z758⟩,⟨Z1653,(R Z6494 u28 28),Z1653,Z1653⟩,(R u62 Z2789 62),Z3874⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5251,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u117 Z1911 117),(R Z6894 u99 99),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4925 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1244 57),Z5453,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z7594 u28 28) u111 111),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3506⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5010 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1553,(R Z5974 u68 68),Z1553,Z1553⟩,(R u57 Z2521 57),Z3712⟩,⟨⟨(R u1 Z814 1),(R Z5126 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,(R Z6574 u99 99),Z1714,Z1714⟩,(R u120 Z2860 120),(R (R (R Z4049 u14 14) u78 78) u84 84)⟩,⟨⟨Z1079,(R Z5313 u90 90),Z1079,Z1079⟩,⟨Z1952,Z6958,Z1952,Z1952⟩,(R Z3232 u64 64),Z4339⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1352,Z5519,Z1352,Z1352⟩,⟨Z2310,(R Z7740 u28 28),Z2310,Z2310⟩,Z3564⟩,⟨⟨(R u75 Z573 75),(R (R Z5041 u14 14) u78 78),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1582,(R Z6074 u99 99),Z1582,Z1582⟩,(R Z2582 u52 52),Z3764⟩,⟨⟨Z873,(R Z5170 u84 84),Z873,Z873⟩,⟨Z1757,(R (R Z6738 u28 28) u68 68),Z1757,Z1757⟩,(R u57 Z2941 57),(R (R Z4075 u14 14) u78 78)⟩,⟨⟨Z1113,(R Z5335 u90 90),Z1113,Z1113⟩,⟨(R u7 Z1984 7),(R Z7085 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u120 Z3304 120) 126),(R (R Z4734 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R Z4966 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1426,Z5609,Z1426,Z1426⟩,⟨(R u62 Z2362 62),(R (R Z7824 u99 99) u111 111),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3611⟩,⟨⟨(R Z647 u78 78),(R Z5071 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1602,Z6366,Z1602,Z1602⟩,(R u120 (R u116 Z2693 116) 120),Z3830⟩,⟨⟨Z926,(R Z5201 u90 90),Z926,Z926⟩,⟨Z1825,(R (R Z6847 u28 28) u68 68),Z1825,Z1825⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R u7 Z1146 7),(R Z5366 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u8 8),Z7314,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3353,(R Z4762 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4792 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1163 71),(R Z5374 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2059 120),(R Z7357 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3373⟩,⟨⟨(R u71 Z320 71),(R (R Z4972 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1443 u90 90),Z5652,(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u126 Z2386 126),Z3618⟩,⟨⟨(R u7 Z713 7),(R (R Z5076 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,Z6406,Z1614,Z1614⟩,(R u120 (R u116 Z2709 116) 120),Z3854⟩,⟨⟨Z958,Z5210,Z958,Z958⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R (R Z6866 u68 68) u99 99) u111 111),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z3022 57),(R Z4149 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1210,(R Z5411 u90 90),Z1210,Z1210⟩,⟨Z2154,(R Z7539 u99 99),Z2154,Z2154⟩,Z3447⟩,⟨⟨(R u1 Z392 1),(R (R Z4994 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,Z5788,Z1487,Z1487⟩,(R (R Z2477 u44 44) u64 64),Z3672⟩,⟨⟨Z790,(R Z5101 u84 84),Z790,Z790⟩,⟨Z1658,Z6514,Z1658,Z1658⟩,Z2842,Z3879⟩,⟨⟨(R Z1049 u53 53),Z5267,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1928,Z6918,Z1928,Z1928⟩,(R u62 Z3191 62),(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4931 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1276 121),Z5472,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7613 u99 99),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3519⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5016 u14 14) u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1560,(R Z5994 u68 68),Z1560,Z1560⟩,(R u121 Z2542 121),Z3739⟩,⟨⟨(R u65 Z840 65),(R Z5138 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6626,Z1729,Z1729⟩,(R u120 (R u116 Z2909 116) 120),(R (R Z4056 u14 14) u78 78)⟩,⟨⟨Z1092,(R Z5320 u90 90),Z1092,Z1092⟩,⟨Z1961,Z6976,Z1961,Z1961⟩,(R (R Z3259 u123 123) u125 125),Z4393⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4952 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5536,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2321,(R (R Z7749 u28 28) u99 99),Z2321,Z2321⟩,Z3572⟩,⟨⟨(R u108 (R u75 Z582 75) 108),(R (R Z5050 u14 14) u78 78),(R u108 (R u75 Z582 75) 108),(R u108 (R u75 Z582 75) 108)⟩,⟨Z1588,(R Z6131 u28 28),Z1588,Z1588⟩,(R u116 Z2590 116),Z3782⟩,⟨⟨Z882,(R Z5181 u84 84),Z882,Z882⟩,⟨Z1762,(R Z6801 u68 68),Z1762,Z1762⟩,(R u57 Z2946 57),(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R Z1126 u118 118),(R Z5346 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1993 7),(R Z7097 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319,(R (R Z4739 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1171 71),(R Z5380 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2070 120),(R Z7444 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3384⟩,⟨⟨(R u71 Z330 71),(R (R Z4978 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1447,Z5700,Z1447,Z1447⟩,Z2403,Z3633⟩,⟨⟨(R u7 Z725 7),(R (R Z5081 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z6418,Z1637,Z1637⟩,(R u117 Z2761 117),Z3861⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5221,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1894 u53 53),Z6887,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3071,Z4195⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 Z1223 120),Z5425,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2162 u44 44),(R Z7578 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3471⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z5000 u14 14) u78 78),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1497 u125 125),Z5827,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2495,Z3690⟩,⟨⟨Z804,(R Z5107 u84 84),Z804,Z804⟩,⟨(R u1 Z1674 1),(R (R Z6542 u28 28) u99 99),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2850 u56 56),Z3883⟩,⟨⟨(R u117 Z1058 117),Z5276,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z6925 u99 99),Z1937,Z1937⟩,(R u126 Z3203 126),(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4937 u14 14) u78 78) u90 90),Z161,Z161⟩,⟨(R Z1282 u90 90),Z5492,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2284 108),(R Z7691 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3530⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R Z5030 u14 14) u78 78),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1569,(R (R Z6018 u68 68) u111 111),Z1569,Z1569⟩,(R u121 (R u117 Z2550 117) 121),Z3755⟩,⟨⟨(R u65 Z849 65),(R Z5147 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z6678 u111 111),Z1744,Z1744⟩,(R u120 (R u116 Z2921 116) 120),(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R Z1101 u30 30),(R Z5326 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1971 u118 118),(R Z7016 u99 99),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3291 126),Z4469⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4956 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u75 Z1370 75),Z5565,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R (R Z2346 u105 105) u125 125),(R (R Z7760 u28 28) u111 111),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3579⟩,⟨⟨Z618,(R Z5059 u84 84),Z618,Z618⟩,⟨Z1592,(R Z6310 u28 28),Z1592,Z1592⟩,Z2613,Z3811⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5193 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1788,(R Z6813 u68 68),Z1788,Z1788⟩,(R u121 Z2953 121),(R (R Z4095 u14 14) u78 78)⟩,⟨⟨(R u7 Z1132 7),(R Z5353 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z7129 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3328,(R (R Z4744 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R Z5392 u90 90),Z1182,Z1182⟩,⟨(R u120 Z2075 120),(R Z7448 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3390⟩,⟨⟨(R u71 Z362 71),(R (R Z4983 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1471 u30 30),Z5715,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2415,Z3645⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5087 u84 84) u90 90),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1649,(R Z6438 u111 111),Z1649,Z1649⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3866⟩,⟨⟨Z976,Z5233,Z976,Z976⟩,⟨(R u117 Z1903 117),(R Z6891 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z4215⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4922 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨(R Z2187 u105 105),(R (R Z7590 u28 28) u99 99),(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3500⟩,⟨⟨Z456,(R (R Z5005 u14 14) u78 78),Z456,Z456⟩,⟨(R u126 Z1535 126),Z5845,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2504 u111 111),Z3707⟩,⟨⟨Z809,(R Z5114 u84 84),Z809,Z809⟩,⟨(R u65 Z1704 65),(R (R Z6558 u28 28) u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 (R u117 Z2854 117) 120),(R (R Z3975 u14 14) u78 78)⟩,⟨⟨Z1070,Z5293,Z1070,Z1070⟩,⟨Z1949,Z6947,Z1949,Z1949⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4315⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1312 u28 28),Z5508,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,(R (R Z7734 u28 28) u99 99),Z2295,Z2295⟩,Z3547⟩,⟨⟨Z557,(R (R Z5036 u14 14) u78 78),Z557,Z557⟩,⟨Z1579,Z6031,Z1579,Z1579⟩,Z2567,Z3760⟩,⟨⟨(R u65 Z856 65),(R Z5156 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1751,(R Z6734 u68 68),Z1751,Z1751⟩,(R u57 Z2938 57),(R (R Z4071 u14 14) u78 78)⟩,⟨⟨Z1107,(R Z5332 u90 90),Z1107,Z1107⟩,⟨(R Z1976 u118 118),(R Z7072 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 (R u120 Z3301 120) 126),Z4627⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z4961 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u75 Z1381 75),Z5597,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u62 Z2354 62),(R Z7777 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3595⟩,⟨⟨Z641,(R Z5063 u84 84),Z641,Z641⟩,⟨Z1598,Z6351,Z1598,Z1598⟩,(R u116 Z2643 116),Z3823⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5197 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1818,(R (R (R Z6841 u28 28) u68 68) u99 99),Z1818,Z1818⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4100 u14 14) u78 78)⟩,⟨⟨(R u7 Z1141 7),(R Z5362 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z7147,Z2030,Z2030⟩,Z3341,(R (R Z4750 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1203 u8 8),(R Z5402 u90 90),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u57 Z2100 57),(R Z7522 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3439⟩,⟨⟨(R u71 Z369 71),(R (R Z4989 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1479,Z5742,Z1479,Z1479⟩,Z2454,Z3656⟩,⟨⟨Z768,(R Z5092 u84 84),Z768,Z768⟩,⟨Z1654,(R Z6495 u28 28),Z1654,Z1654⟩,(R u62 Z2790 62),Z3875⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5253,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u117 Z1914 117),Z6895,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4926 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1245 57),Z5458,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7596 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3509⟩,⟨⟨(R Z488 u78 78),(R (R Z5011 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1554,(R Z5978 u68 68),Z1554,Z1554⟩,(R u57 Z2522 57),Z3713⟩,⟨⟨(R u1 Z817 1),(R Z5127 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,Z6582,Z1720,Z1720⟩,(R u117 Z2862 117),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨Z1080,(R Z5314 u90 90),Z1080,Z1080⟩,⟨Z1954,(R Z6961 u28 28),Z1954,Z1954⟩,(R Z3233 u64 64),Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1359,Z5521,Z1359,Z1359⟩,⟨Z2316,(R (R Z7741 u28 28) u99 99),Z2316,Z2316⟩,Z3566⟩,⟨⟨(R u75 Z575 75),(R (R Z5042 u14 14) u78 78),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1583,Z6082,Z1583,Z1583⟩,(R Z2584 u52 52),Z3775⟩,⟨⟨Z875,(R Z5171 u84 84),Z875,Z875⟩,⟨Z1758,(R (R Z6783 u28 28) u68 68),Z1758,Z1758⟩,(R u57 Z2942 57),(R (R Z4077 u14 14) u78 78)⟩,⟨⟨Z1116,(R Z5340 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1986 7),Z7086,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u120 Z3305 120) 126),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4967 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1427,Z5610,Z1427,Z1427⟩,(R u62 Z2365 62),Z3612⟩,⟨⟨(R Z649 u78 78),(R Z5072 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1603,(R Z6374 u99 99),Z1603,Z1603⟩,(R u120 (R u116 Z2697 116) 120),Z3833⟩,⟨⟨Z938,(R Z5202 u90 90),Z938,Z938⟩,⟨Z1831,(R Z6848 u68 68),Z1831,Z1831⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4116 u14 14) u78 78)⟩,⟨⟨(R u7 Z1148 7),(R Z5367 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z7322 u28 28),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,Z3355,(R Z4768 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25017 ok25017)
