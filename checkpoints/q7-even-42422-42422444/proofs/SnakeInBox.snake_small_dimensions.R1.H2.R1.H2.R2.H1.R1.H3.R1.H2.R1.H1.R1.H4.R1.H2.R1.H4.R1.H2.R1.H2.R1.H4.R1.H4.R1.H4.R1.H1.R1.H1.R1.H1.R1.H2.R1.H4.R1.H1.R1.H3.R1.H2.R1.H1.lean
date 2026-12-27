import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s40131 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211559) (lf 972878683977744396) (lf 90117)) (node (lf 11476967587) (lf 981884780365135883) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 126459138850916) (lf 14161633475) (lf 14161633475)) (node (lf 17248821471) (lf 1144037459110920268) (lf 17248821471) (lf 17248821471))) (node (node (lf 9740205143287027277830) (lf 3375445) (lf 7305676347593705472022) (lf 9740205143287027277830)) (node (lf 97318390292645) (lf 981901276328181844) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175202411205714526218) (lf 9371972904725949218860) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1621353597059760200) (lf 1103492969447112726) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1450129) (lf 3408255) (lf 891800694129475616) (lf 1450129)) (node (lf 11363716796102272647188) (lf 102258474123288) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311307530437) (lf 7822284278442500816950) (lf 119311307530437) (lf 119311307530437)) (node (lf 958517) (lf 134703328591940) (lf 958517) (lf 958517))) (node (node (lf 14832378011) (lf 15301640199) (lf 8781541985277836836906) (lf 14832378011)) (node (lf 69823350956091) (lf 13422362676) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357895706) (lf 7822320312737077985344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061708849987774) (lf 7969885227341442498568) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1597573) (lf 3309873) (lf 1071933684510949388) (lf 1597573)) (node (lf 125905692565667) (lf 981886979388424203) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 7379517379178834346028) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876195) (lf 9371981933915436531796) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 3162463) (lf 882787997316579350) (lf 1155085)) (node (lf 7449485359) (lf 1026940571136852058) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 900825483422728244) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 134700912672800) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 102263909990424) (lf 101166076461092) (lf 1220629)) (node (lf 135802102669479) (lf 981886979388424216) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716441) (lf 1026920777310109750) (lf 16577716441) (lf 16577716441)) (node (lf 2089207) (lf 7305541231908302716936) (lf 2089207) (lf 2089207))) (node (node (lf 990895282853200012) (lf 837764092583575563) (lf 972874283515314224) (lf 990895282853200012)) (node (lf 140200686117039) (lf 126456051843126) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241869909) (lf 9150539929242110165056) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 7453223277486374420500) (lf 4630585349)) (node (lf 127005875298467) (lf 1035933476472012864) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736542807803314182) (lf 8265006130714777223212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076773038304034852) (lf 1103472077786349576) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 81605370723245044590002182) (lf 3457383) (lf 7453232287984164061210) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1117018061242564708) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 119852807847988) (lf 16040845519) (lf 16040845519)) (node (lf 17114718415) (lf 134701315325990) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256632915856606773254) (lf 125351036649479) (lf 7969786164642314584102) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 136347495530520) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568620961942) (lf 8486529194683838267446) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1040507) (lf 7010438362724686807048) (lf 1040507) (lf 1040507))) (node (node (lf 12819112095) (lf 100064618266676) (lf 111063023288394) (lf 12819112095)) (node (lf 35738356162593) (lf 125357211287616) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393756454942) (lf 1117002666804346952) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195149) (lf 7305604284502109274124) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 7969903248337021779988) (lf 13221798021)) (node (lf 11745468587) (lf 116557561364556) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1116987273641558060) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526599) (lf 1103489670241091596) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187857) (lf 3424633) (lf 828753601639006240) (lf 1187857)) (node (lf 3691421747) (lf 14227767320) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 1035951066443415604) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 134703329247300) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 12483387450) (lf 8781541983078813581350) (lf 1269787)) (node (lf 105015911276699) (lf 11543150636) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 9150485882748046737466) (lf 14564368585) (lf 14564368585)) (node (lf 69826438225983) (lf 7969741112153366380552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87046201075363972919787536) (lf 125351036878859) (lf 7969903275824812474438) (lf 87046201075363972919787536)) (node (lf 141300197630113) (lf 17046683724) (lf 141300197630113) (lf 141300197630113)) (node (lf 17114587295) (lf 9150611991234194735176) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 828753600296828940) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155655) (lf 3326247) (lf 7969849200743446724620) (lf 155655)) (node (lf 12013854883) (lf 1026920779659116598) (lf 12013854883) (lf 12013854883)) (node (lf 42336097181763) (lf 139653412798566) (lf 42336097181763) (lf 42336097181763)) (node (lf 123709890961569) (lf 1144040757645852748) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 900799099506311300) (lf 3490133) (lf 7453277321781414592534) (lf 900799099506311300)) (node (lf 103915728511141) (lf 1035944471588290644) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 900819985864507444) (lf 14698504387) (lf 14698504387)) (node (lf 16040681643) (lf 134702523695130) (lf 16040681643) (lf 16040681643))) (node (node (lf 5570207763) (lf 9059893259) (lf 8781623044573571514400) (lf 5570207763)) (node (lf 11437260579116744491030) (lf 123151745187864) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510599237781) (lf 9371810780636921724982) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 134703462809670) (lf 2023543) (lf 2023543))) (node (node (lf 12684845197) (lf 15436144742) (lf 855785096081817648) (lf 12684845197)) (node (lf 69823216705591) (lf 15033172020) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733373595) (lf 8486403099391829803072) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249067233) (lf 972852293282758664) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597575) (lf 3473717) (lf 7969669061156398088212) (lf 1597575)) (node (lf 1026915284114751620) (lf 1116994971229945914) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 8486322023603420708908) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 8486529214475047567450) (lf 15504007363) (lf 15504007363))) (node (node (lf 11611021453) (lf 3342687) (lf 8191246163922941165590) (lf 11611021453)) (node (lf 4228243495) (lf 1144034160575987723) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 1026926274868150324) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 101166076616740) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10182981044251920580612) (lf 109960491499544) (lf 8191210142822503530532) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 900825483422728216) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577667223) (lf 8043735279319965663286) (lf 16577667223) (lf 16577667223)) (node (lf 2023607) (lf 828743704423596040) (lf 2023607) (lf 2023607))) (node (node (lf 2214846491) (lf 981879282806915079) (lf 972881985465417790) (lf 2214846491)) (node (lf 140200551866551) (lf 116560715481146) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 8412724209487914467392) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 8191020978444014092300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3309887) (lf 7969759133148945661972) (lf 2483200005)) (node (lf 1035927981061849222) (lf 109960491532360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503777987) (lf 9371810775139363586092) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 1103486371437723656) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433745) (lf 3244399) (lf 909828290133966874) (lf 1433745)) (node (lf 11215908654132681342992) (lf 1117019160485757030) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1646737) (lf 136347495530548) (lf 1646737) (lf 1646737)) (node (lf 1958065) (lf 1103489672254357546) (lf 1958065) (lf 1958065))) (node (node (lf 12282224791) (lf 136348502523928) (lf 909828290939273254) (lf 12282224791)) (node (lf 16644571321) (lf 1026937269984591896) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769429) (lf 7379562422871689527354) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007709) (lf 675614717875765256) (lf 1007709) (lf 1007709))) (node (node (lf 14966579355) (lf 102258474123275) (lf 7969885257028256448574) (lf 14966579355)) (node (lf 106115691421881) (lf 116561655005256) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195727) (lf 8412670170690432434248) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211535) (lf 8781343810401557757964) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3260743) (lf 7305604289999667413014) (lf 319495)) (node (lf 12550791339) (lf 119856096297036) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 8412670155297269645356) (lf 13490512069) (lf 13490512069)) (node (lf 135805726941351) (lf 1103478675661520916) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731785) (lf 3539321) (lf 7969759139746015428640) (lf 2214731785)) (node (lf 3959873587) (lf 15435874328) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1144040757645852724) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 134705074077790) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897410068490) (lf 13422878792) (lf 8781650069469870669862) (lf 85232590957989897410068490)) (node (lf 855787295844221082) (lf 109962706092076) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885001) (lf 1116994970222952506) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544365527102) (lf 7305703361494888349704) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15100813457) (lf 136348770959412) (lf 8191327255104513048646) (lf 15100813457)) (node (lf 9445602263833815416992) (lf 126458065109076) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332690051105) (lf 981901273039798348) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195163) (lf 8781397853597086302220) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3260715) (lf 891789699013197836) (lf 286739)) (node (lf 1351717) (lf 1116992772206690358) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 94563100688428) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345441441) (lf 9371927890719907987540) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 106507) (lf 3277145) (lf 972878684648833046) (lf 106507)) (node (lf 792728653582860428) (lf 1117009265149542484) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51132458688525) (lf 864793387331960884) (lf 51132458688525) (lf 51132458688525)) (node (lf 15973564586) (lf 1103473178908606496) (lf 15973564586) (lf 15973564586))) (node (node (lf 12013707411) (lf 1138712) (lf 8781397866791225835556) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 139646432870424) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834406036) (lf 8265042165009354391606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 1103512765085892696) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832378005) (lf 16643981323) (lf 7969849220534656024624) (lf 14832378005)) (node (lf 96114251522628260181950494) (lf 17046683700) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 120410684874907) (lf 981890277923455040) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 5682263784414951669772) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335443) (lf 3408183) (lf 6051252713483388846100) (lf 1335443)) (node (lf 1368103) (lf 1144016568389681163) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 7822257251347178405932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 9371981940512506298464) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 3490145) (lf 8191264178321450680342) (lf 253969)) (node (lf 11879702695) (lf 1035951068658057312) (lf 11879702695) (lf 11879702695)) (node (lf 1695943) (lf 954873077803057204) (lf 1695943) (lf 1695943)) (node (lf 1958095) (lf 1103500666968145956) (lf 1958095) (lf 1958095))) (node (node (lf 116558232961156) (lf 116557292929048) (lf 8781541981979301953572) (lf 116558232961156)) (node (lf 7010591510958326464662) (lf 981894675969933336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716423) (lf 9150539923744552026166) (lf 16577716423) (lf 16577716423)) (node (lf 1693419988264583256) (lf 7969660047360073564168) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2080595991) (lf 1008900883859898412) (lf 999906881764573252) (lf 2080595991)) (node (lf 140200551833759) (lf 126456320278586) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 9371972915721065496640) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 7305586270103599759372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 7305766418486741418004) (lf 10000343173)) (node (lf 25841543503907) (lf 981894679258415176) (lf 25841543503907) (lf 25841543503907)) (node (lf 48933166964805) (lf 8265042159511796252716) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 1103503963624030216) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695883) (lf 3482023) (lf 7969903251635556663322) (lf 1695883)) (node (lf 11879702701) (lf 1144050653250650123) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1026937269984591924) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 134702523875376) (lf 974947) (lf 974947))) (node (node (lf 48929945346069) (lf 11543085067) (lf 1071957877524906022) (lf 48929945346069)) (node (lf 11585104751532957909034) (lf 1026940568519524376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526426865689) (lf 8412580091001303466042) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105589) (lf 6125039683181291503624) (lf 2105589) (lf 2105589))) (node (node (lf 8191210140627843104918) (lf 109955995041803) (lf 972881980096708670) (lf 8191210140627843104918)) (node (lf 141300197744825) (lf 126457259802696) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114603743) (lf 8265123239698251857992) (lf 17114603743) (lf 17114603743)) (node (lf 3326223) (lf 7969714092754625363980) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1368199) (lf 3457353) (lf 7305631311597431685142) (lf 1368199)) (node (lf 26941055131685) (lf 125353386082380) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512009) (lf 8265123224305089069100) (lf 13490512009) (lf 13490512009)) (node (lf 1108016365720846502) (lf 134700107366420) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10805715085) (lf 3391869) (lf 891813892027105312) (lf 10805715085)) (node (lf 12282388643) (lf 900814488306286616) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 837769591349788726) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 1103489673596534846) (lf 2023603) (lf 2023603))) (node (node (lf 14698111123) (lf 14228185172) (lf 909828291207708714) (lf 14698111123)) (node (lf 12953559227) (lf 123156845821996) (lf 12953559227) (lf 12953559227)) (node (lf 1117015867454554312) (lf 9150539925943575281722) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 141304358887647) (lf 882806691161735176) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2617548835) (lf 837769590141796363) (lf 8781650087062056714310) (lf 2617548835)) (node (lf 5033746499) (lf 125358956118106) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600517664) (lf 1117009263874179148) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178785) (lf 7453250294686092181516) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 909804097522712588) (lf 1106053)) (node (lf 55528894341157) (lf 900822189115768890) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1035922479140732972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 9371954912317672259668) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155211) (lf 3440987) (lf 7305766419586253045782) (lf 1155211)) (node (lf 1433647) (lf 1008926172627337306) (lf 1433647) (lf 1433647)) (node (lf 12249052438445024641036) (lf 981886979388424244) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315693613) (lf 1103489671583268896) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 100064618266648) (lf 792723701350400036) (lf 14161207443)) (node (lf 105015777091751) (lf 1026920777309929496) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967054547) (lf 9371846809433940754486) (lf 14967054547) (lf 14967054547)) (node (lf 16712130791) (lf 5682227753418909384712) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832279693) (lf 94561490010123) (lf 7969885249331675054128) (lf 14832279693)) (node (lf 140200686117051) (lf 116560447045686) (lf 140200686117051) (lf 140200686117051)) (node (lf 990912328639266970) (lf 1144019866924712000) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3391803) (lf 7969714097152671875092) (lf 1089541)) (node (lf 10846928735012479320070) (lf 954868679756480523) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56629748359235) (lf 9371783753541599313964) (lf 56629748359235) (lf 56629748359235)) (node (lf 107598678076773038304280644) (lf 1103458883646619656) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 385035) (lf 3424613) (lf 999881587628425238) (lf 385035)) (node (lf 12819226795) (lf 1144037459110920203) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1035937872303685684) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 134702523793446) (lf 17114718415) (lf 17114718415))) (node (node (lf 84022336846697872777953286) (lf 119856096296984) (lf 972867686445547556) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 1117002666804314136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621060294) (lf 8486484158687564480566) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1153058410315284664) (lf 6051207670890045292552) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6375596055) (lf 1116987274648551468) (lf 972886383511928902) (lf 6375596055)) (node (lf 9371810785588751483038) (lf 12885524544) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690034767) (lf 981894675969966152) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260681) (lf 6272586616372495335436) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 7969885233938512265236) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 1117002667811340360) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933166964745) (lf 9371846803936382615596) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029808136231) (lf 1103472078054785036) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 3506547) (lf 7305649331493499338784) (lf 1433759)) (node (lf 11879686289) (lf 12482723864) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 1008926169741606964) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 1103500667773452336) (lf 1007699) (lf 1007699))) (node (node (lf 18143619751945) (lf 1138740) (lf 882796793409601574) (lf 18143619751945)) (node (lf 105016045559979) (lf 1144037459110920216) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426767385) (lf 7822320309438543102010) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007229) (lf 7305631303900850290696) (lf 2007229) (lf 2007229))) (node (node (lf 53330676293657) (lf 116553870114823) (lf 8781541999571487998020) (lf 53330676293657)) (node (lf 106115557171361) (lf 14630469708) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070879) (lf 8412724213885960978504) (lf 14967070879) (lf 14967070879)) (node (lf 3326229) (lf 7969732107153134878732) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9739988966106397196292) (lf 3342667) (lf 7305649325995941199894) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 136347495530507) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270217) (lf 8486511174787770613804) (lf 14564270217) (lf 14564270217)) (node (lf 66527500755045) (lf 134702523662358) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456905) (lf 3506557) (lf 7969849211738563002400) (lf 11879456905)) (node (lf 837769598262853778) (lf 1026915279751708696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632852) (lf 8486340043499488362550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1108019663920054450) (lf 134702925938750) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8043618172539877081226) (lf 14630871130) (lf 7969849217236121141290) (lf 8043618172539877081226)) (node (lf 1581245) (lf 139649520484396) (lf 1581245) (lf 1581245)) (node (lf 52232909905947) (lf 9371972912422530613306) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310257855) (lf 7969849198544423469064) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3422871587) (lf 100060658843659) (lf 999917871512141912) (lf 3422871587)) (node (lf 14161584323) (lf 125359358771296) (lf 14161584323) (lf 14161584323)) (node (lf 15101321437) (lf 1035947767908483148) (lf 15101321437) (lf 15101321437)) (node (lf 3195173) (lf 7969786150348663422988) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 101164465848332) (lf 155653)) (node (lf 12013838499) (lf 981884783653765174) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 136354743648356) (lf 15235375299) (lf 15235375299)) (node (lf 15101321377) (lf 1035953265466703948) (lf 15101321377) (lf 15101321377))) (node (node (lf 110510650499205) (lf 3391829) (lf 7453250300183650320406) (lf 110510650499205)) (node (lf 103915728511147) (lf 1008922874092453972) (lf 103915728511147) (lf 103915728511147)) (node (lf 12175256455500754599946) (lf 9371981911925203976236) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1621361843598295112) (lf 134700241584150) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1204243) (lf 3441023) (lf 8781541979780278698016) (lf 1204243)) (node (lf 1387172460461588500) (lf 109955995041816) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 119311307530389) (lf 8412580088802280210486) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040053) (lf 1103512763743715396) (lf 2040053) (lf 2040053))) (node (node (lf 10403094669) (lf 15301927012) (lf 7969903260431649685546) (lf 10403094669)) (node (lf 35738356211743) (lf 622644) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584816600607743361050) (lf 8043681241621995257920) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061708313116862) (lf 891787499989942280) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1138823) (lf 3375413) (lf 828744804740546580) (lf 1138823)) (node (lf 125905692565637) (lf 1008908580441292858) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 819749695282135084) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 9372062998708729348180) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887652990688889487364) (lf 3211615) (lf 8781532967083465801750) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 1117012563415990362) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 105558217064500) (lf 5302214727) (lf 5302214727)) (node (lf 1648386740300070958) (lf 1103475378200330276) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 46732801122323) (lf 105562176487448) (lf 7305766427282834440228) (lf 46732801122323)) (node (lf 135802102669463) (lf 1008908577555300376) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967054487) (lf 1035927976699068470) (lf 14967054487) (lf 14967054487)) (node (lf 17114783927) (lf 7453115184498247565320) (lf 17114783927) (lf 17114783927))) (node (node (lf 990895282450497676) (lf 94563100622859) (lf 8781623053369664536624) (lf 990895282450497676)) (node (lf 140200686117023) (lf 136351656640566) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241869901) (lf 9371900858127027437632) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 7305577262904345001996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3162431) (lf 828753600833699860) (lf 1409392645)) (node (lf 127005875364007) (lf 1116998269764829248) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106405347334) (lf 8412580083304722071596) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 125909316706469) (lf 1103473177297993736) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187979) (lf 3309929) (lf 7453250302382673575962) (lf 1187979)) (node (lf 1450033) (lf 1144039658738401380) (lf 1450033) (lf 1450033)) (node (lf 1695945) (lf 123151745384500) (lf 1695945) (lf 1695945)) (node (lf 17114718383) (lf 1103478677137915946) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615985488019) (lf 125353386082328) (lf 855785095410728998) (lf 100615985488019)) (node (lf 136352328261814) (lf 139646433067032) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568218308758) (lf 9371972910223507357750) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007707) (lf 7305586267904576503816) (lf 1007707) (lf 1007707))) (node (node (lf 14966595743) (lf 100059182432267) (lf 118759604682840) (lf 14966595743)) (node (lf 175926223028272) (lf 126456722931776) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357932668928030) (lf 1144024264971223112) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244301) (lf 7453178237092054122508) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3162439) (lf 972858890352525332) (lf 1105927)) (node (lf 102815948431523) (lf 119852807847943) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333745161) (lf 1144008871808434220) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526567) (lf 1103490769752735756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 3449251) (lf 7305658338692754096160) (lf 1140957193)) (node (lf 3959857203) (lf 14630469656) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 1117015860944044084) (lf 1728659) (lf 1728659)) (node (lf 111830139851395718072385586) (lf 134703463465030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404224882845061103626) (lf 12886007872) (lf 972868785957175334) (lf 10404224882845061103626)) (node (lf 105015911211163) (lf 100067101294636) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 9371846811632964010042) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544902529118) (lf 747672311913824264) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12953329823) (lf 126452897726516) (lf 8191264204709729747014) (lf 12953329823)) (node (lf 9445602264933595545776) (lf 119860995244116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9371954918371161129118) (lf 9371972920119112007752) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293463) (lf 7305658327697637818380) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 7969876222341210996748) (lf 155659)) (node (lf 15235080355) (lf 1026920777309929483) (lf 15235080355) (lf 15235080355)) (node (lf 46734143692867) (lf 139654620758136) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101304993) (lf 1144050653250650188) (lf 15101304993) (lf 15101304993))) (node (node (lf 109960357789828) (lf 3539285) (lf 7969786155846221561878) (lf 109960357789828)) (node (lf 97318390243469) (lf 1035944471856726100) (lf 97318390243469) (lf 97318390243469)) (node (lf 981897982089117834) (lf 954863182198259764) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15235375275) (lf 1103486372645683226) (lf 15235375275) (lf 15235375275))) (node (node (lf 1812127763) (lf 9060319243) (lf 828753601907441700) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 125351036878872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 900819986133090358) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 1103512763877933126) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832328845) (lf 15435874315) (lf 891813893100847152) (lf 14832328845)) (node (lf 69823216705567) (lf 15301640244) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245066955) (lf 9150485886046581620800) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249067201) (lf 8781623031379431981064) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1204363) (lf 3506485) (lf 675621314945531924) (lf 1204363)) (node (lf 125355399856260) (lf 1116994970222805003) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026937276696404162) (lf 7084387488397454164012) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15504007331) (lf 9371981937213971415130) (lf 15504007331) (lf 15504007331))) (node (node (lf 11610988677) (lf 3375457) (lf 891795196571336726) (lf 11610988677)) (node (lf 7449468967) (lf 1026943869403299936) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 1035933474257109044) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 1103486373316771876) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 83418980840614172431630340) (lf 9060319256) (lf 8781505953182282924068) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 1026926274868150296) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005383) (lf 8265096208204882935862) (lf 14967005383) (lf 14967005383)) (node (lf 2039929) (lf 7010429355525432049672) (lf 2039929) (lf 2039929))) (node (node (lf 2214846487) (lf 981879282806915083) (lf 104465953521726) (lf 2214846487)) (node (lf 140200551866543) (lf 119859250413626) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305051) (lf 8486511185782886891584) (lf 15101305051) (lf 15101305051)) (node (lf 3449251) (lf 666609717644263436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3326271) (lf 7969786154746709934100) (lf 4630683653)) (node (lf 1035927981531652230) (lf 954873077803057159) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503843527) (lf 900814488574951468) (lf 15503843527) (lf 15503843527)) (node (lf 134155788124324) (lf 1103489669972656136) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1695889) (lf 3285391) (lf 101165405372442) (lf 1695889)) (node (lf 1369121227842879504) (lf 1144040758250029158) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1843345) (lf 139646433067060) (lf 1843345) (lf 1843345)) (node (lf 2105521) (lf 1103490771766001706) (lf 2105521) (lf 2105521))) (node (node (lf 819742003734659206) (lf 136347495104523) (lf 972878685722574886) (lf 819742003734659206)) (node (lf 1531963) (lf 1035944469373550616) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 864793388137316410) (lf 53332287332377) (lf 53332287332377)) (node (lf 958573) (lf 8781325793804024987656) (lf 958573) (lf 958573))) (node (node (lf 12819095703) (lf 105562176487476) (lf 891817186803892286) (lf 12819095703)) (node (lf 106115691421857) (lf 119860189937736) (lf 106115691421857) (lf 106115691421857)) (node (lf 140202833862875) (lf 8486457146985404858440) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 6272613637970259607564) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3293511) (lf 7453178242589612261398) (lf 581639)) (node (lf 12550758563) (lf 123151745384455) (lf 12550758563) (lf 12550758563)) (node (lf 119310502125765) (lf 8486457131592242069548) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143297191) (lf 134702523645972) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473609) (lf 3187075) (lf 7305703374689027883040) (lf 3288473609)) (node (lf 3959840803) (lf 16643981336) (lf 3959840803) (lf 3959840803)) (node (lf 48933972369429) (lf 1144050653250650164) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007219) (lf 16443179112) (lf 2007219) (lf 2007219))) (node (node (lf 12550660251) (lf 13422362635) (lf 7969786166841337839658) (lf 12550660251)) (node (lf 855787295844155546) (lf 11543347244) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709622493385) (lf 1144016568389828666) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304358953199) (lf 7969786148149640167432) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15101075617) (lf 139647037456436) (lf 972886378143219782) (lf 15101075617)) (node (lf 1597507) (lf 136353669906516) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 1008922871206674508) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 6494019602851450667020) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3391789) (lf 8781541968785162420236) (lf 548883)) (node (lf 29140078338083) (lf 1144014369970962486) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042054213) (lf 954857684640104492) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821409) (lf 8412724220483030745172) (lf 17248821409) (lf 17248821409))) (node (node (lf 221195) (lf 3342681) (lf 999900282413105174) (lf 221195)) (node (lf 846773498580123788) (lf 1144030862645379156) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 59928551710733) (lf 900822184887795764) (lf 59928551710733) (lf 59928551710733)) (node (lf 15168258218) (lf 1103478676466827296) (lf 15168258218) (lf 15168258218))) (node (node (lf 14161191059) (lf 94560952975371) (lf 7969759141945038684196) (lf 14161191059)) (node (lf 105015777091763) (lf 864791188308672536) (lf 105015777091763) (lf 105015777091763)) (node (lf 9002984002601856041108) (lf 8412616117599299239990) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 134705073422430) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684894349) (lf 16644137080) (lf 7969876242132420296752) (lf 12684894349)) (node (lf 106115691405495) (lf 102266795671606) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253867210) (lf 1008911876090331200) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105569) (lf 5903624713299868942348) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1597587) (lf 3424567) (lf 828750302298767380) (lf 1597587)) (node (lf 30239724199971) (lf 900825487650652224) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026937276495052932) (lf 8043618180232095678508) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930162520133) (lf 9372063005305799114848) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 385041) (lf 3514795) (lf 909809595080851478) (lf 385041)) (node (lf 12819243183) (lf 1035951068926492768) (lf 12819243183) (lf 12819243183)) (node (lf 1827023) (lf 981894675969933364) (lf 1827023) (lf 1827023)) (node (lf 1958063) (lf 134701181108260) (lf 1958063) (lf 1958063))) (node (node (lf 1237015) (lf 116557561364504) (lf 7969903257133114802212) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1008916274136809496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966907031) (lf 9371900852629469298742) (lf 14966907031) (lf 14966907031)) (node (lf 1693419988130267224) (lf 8191020976244990836744) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 4228112411) (lf 1026915282100977708) (lf 107764488405060) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 136351925076026) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843421) (lf 9371981922920320254016) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 7453160222693544607756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 7969849205141493235732) (lf 11074084997)) (node (lf 32438747504683) (lf 1008916276754251848) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259987013) (lf 8412616112101741101100) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 134699302060040) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302663) (lf 3359091) (lf 972862188887408666) (lf 1302663)) (node (lf 12953460911) (lf 11543085080) (lf 12953460911) (lf 12953460911)) (node (lf 5704933443) (lf 1035944469373550644) (lf 5704933443) (lf 5704933443)) (node (lf 974931) (lf 1103486374122078256) (lf 974931) (lf 974931))) (node (node (lf 18143619768329) (lf 11543863340) (lf 7305766428382346068006) (lf 18143619768329)) (node (lf 11585104751532957909018) (lf 1026943867054456856) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526963769417) (lf 8486367067296275890234) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105565) (lf 828750301493461000) (lf 2105565) (lf 2105565))) (node (node (lf 1318945) (lf 5100699655) (lf 7453376426261984362564) (lf 1318945)) (node (lf 106115691323553) (lf 136352864600136) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321375) (lf 8412697192288196706376) (lf 15101321375) (lf 15101321375)) (node (lf 3178773) (lf 6272631652368769122316) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1630343) (lf 3162443) (lf 7969714098252183502870) (lf 1630343)) (node (lf 26941055131661) (lf 125351037075467) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270277) (lf 8412697176895033917484) (lf 14564270277) (lf 14564270277)) (node (lf 1108012517094375590) (lf 1103469879702585366) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879456909) (lf 3416479) (lf 972878685319921696) (lf 11879456909)) (node (lf 12282388627) (lf 94563100622872) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076821) (lf 7822257256844736544822) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859795) (lf 1103490773108179006) (lf 1859795) (lf 1859795))) (node (node (lf 14698373275) (lf 14227767307) (lf 972878685991010346) (lf 14698373275)) (node (lf 12685107373) (lf 125355869110316) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 9371900854828492554298) (lf 1794139) (lf 1794139)) (node (lf 141304358887615) (lf 891813890416492552) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2885984291) (lf 837769595577647158) (lf 1071965570348154950) (lf 2885984291)) (node (lf 6644392003) (lf 126458467762266) (lf 6644392003) (lf 6644392003)) (node (lf 1585320401457348640) (lf 1144030862041055308) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211553) (lf 7969759128750899150860) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 8781559983183671934988) (lf 1138821)) (node (lf 55528357404677) (lf 102259682131979) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926681115941660810297348) (lf 1116987273641361452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913024067) (lf 8486529211176512684116) (lf 6913024067) (lf 6913024067))) (node (node (lf 1269899) (lf 3473755) (lf 7969849206241004863510) (lf 1269899)) (node (lf 3288719403) (lf 1026940568519524359) (lf 3288719403) (lf 3288719403)) (node (lf 12249124504285601153036) (lf 1035930175722176564) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315497005) (lf 1103490771094913056) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 100064886702104) (lf 855785095276511268) (lf 12013756563)) (node (lf 105015777091735) (lf 900822184887795736) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352199) (lf 954863182198439990) (lf 14564352199) (lf 14564352199)) (node (lf 2040055) (lf 6272523563778688778248) (lf 2040055) (lf 2040055))) (node (node (lf 846764701211852940) (lf 94567328546860) (lf 891809490222497840) (lf 846764701211852940)) (node (lf 106115691372719) (lf 119858981978166) (lf 106115691372719) (lf 106115691372719)) (node (lf 999919527894007962) (lf 8043735284817523802176) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3440955) (lf 720657311219318804) (lf 872488965)) (node (lf 10847144907794593103878) (lf 981890277923356683) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 7379562415175108132908) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076773038304280612) (lf 1103463281693196296) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 647179) (lf 3457381) (lf 1071939182069088278) (lf 647179)) (node (lf 16040452267) (lf 1035953267681312868) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1117002666804314164) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 101166210834470) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256524826167014998022) (lf 123154362794008) (lf 8781623046772594769956) (lf 10256524826167014998022)) (node (lf 9076653868811560468630) (lf 1144024264971190296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917878626533526) (lf 8412724203990356328502) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 9445854497302812229816) (lf 6124994647185017716744) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6375858207) (lf 1116987273641295883) (lf 108864000032838) (lf 6375858207)) (node (lf 9371810785588483047582) (lf 116561118134336) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825498701915) (lf 1008916274136842312) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 828747003226963980) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 8191246162823429537812) (lf 13221601413)) (node (lf 10994520702001000833034) (lf 1144024265575612488) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 57729259986953) (lf 954857684640301100) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798918) (lf 1103475376589717516) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695903) (lf 3252619) (lf 7969732118148251156512) (lf 1695903)) (node (lf 12953460881) (lf 12885426200) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 1026940568519524404) (lf 14295916739) (lf 14295916739)) (node (lf 1007667) (lf 1103503966308384816) (lf 1007667) (lf 1007667))) (node (node (lf 48930482233365) (lf 12214919222) (lf 7969885243834116915238) (lf 48930482233365)) (node (lf 105016045559963) (lf 1144039658134208536) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691792317210304249880) (lf 8043681238323460374586) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1810621) (lf 7969714090555602108424) (lf 1810621) (lf 1810621))) (node (node (lf 53330676293649) (lf 116553870114827) (lf 8191327254005001420868) (lf 53330676293649)) (node (lf 106115288670369) (lf 15033172044) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612367) (lf 8486511190180933402696) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162391) (lf 738667311682322444) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760533807327459983364) (lf 3391821) (lf 7453223278585886048278) (lf 79791760533807327459983364)) (node (lf 59926672416805) (lf 139646433067019) (lf 59926672416805) (lf 59926672416805)) (node (lf 972888033719779464) (lf 9150593961442522431532) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731273498697) (lf 1103486372377247766) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187977) (lf 3539325) (lf 7305793446681575456800) (lf 1187977)) (node (lf 29140480991253) (lf 1035922479140667416) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 9150422830154240180278) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 991349) (lf 1103490773510832196) (lf 991349) (lf 991349))) (node (node (lf 10805797013) (lf 15033491552) (lf 7969876238833885413418) (lf 10805797013)) (node (lf 1548461) (lf 12214255668) (lf 1548461) (lf 1548461)) (node (lf 52232909840411) (lf 9371981919621785370682) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 7305793433487435923464) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6644097059) (lf 954863185621057590) (lf 1071975465952804952) (lf 6644097059)) (node (lf 15235326147) (lf 126458870415456) (lf 15235326147) (lf 15235326147)) (node (lf 15101321433) (lf 1026943867054456908) (lf 15101321433) (lf 15101321433)) (node (lf 3227941) (lf 792710507210866700) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3260711) (lf 7305766414088694906892) (lf 286725)) (node (lf 15235063971) (lf 1008906378532012043) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 139653278580836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490593) (lf 1117018059967332428) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 79174032212100) (lf 3424597) (lf 7969759134248457289750) (lf 79174032212100)) (node (lf 97318390292621) (lf 1026937269984591883) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198019) (lf 9372062976718496792620) (lf 13893198019) (lf 13893198019)) (node (lf 16040878283) (lf 1103472078994309146) (lf 16040878283) (lf 16040878283))) (node (node (lf 1543675923) (lf 3506559) (lf 7969903254934091546656) (lf 1543675923)) (node (lf 1499191) (lf 116553870114840) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 8486367065097252634678) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 1103492972668338246) (lf 2007269) (lf 2007269))) (node (node (lf 12684845205) (lf 15301640203) (lf 972870984980430890) (lf 12684845205)) (node (lf 69823350956087) (lf 14227767348) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610379350219) (lf 8265042170506912530496) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249067257) (lf 7969903241739952013320) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1204359) (lf 3391797) (lf 7010438369321756573716) (lf 1204359)) (node (lf 94569074278532) (lf 1026922976333217799) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111478853765) (lf 7822239236948668891180) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 8412724223781565628506) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887797105876965343236) (lf 3277151) (lf 7453376400973216923670) (lf 9887797105876965343236)) (node (lf 4228243499) (lf 1117012562409111563) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 981890277923356724) (lf 6375989323) (lf 6375989323)) (node (lf 1648378493358686254) (lf 1103478676735262756) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 46732801155093) (lf 109960223064088) (lf 7453340379872779288612) (lf 46732801155093)) (node (lf 105015642841255) (lf 1026922976333217816) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577667271) (lf 1116992771199696950) (lf 16577667271) (lf 16577667271)) (node (lf 2023655) (lf 7969624018563054534664) (lf 2023655) (lf 2023655))) (node (node (lf 990895282853150860) (lf 954857684640038923) (lf 882809992917844030) (lf 990895282853150860)) (node (lf 105015911309487) (lf 109963645616186) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321749) (lf 8265123235300205346880) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3244351) (lf 7010510426915794632724) (lf 2483134469)) (node (lf 819750800901554310) (lf 1144019867529101376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106338197510) (lf 8486367059599694495788) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 134155788370116) (lf 1103478674856214536) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1187975) (lf 3342697) (lf 7969759136447480545306) (lf 1187975)) (node (lf 35737416622125) (lf 1144039658134208523) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843407) (lf 125351037075508) (lf 1843407) (lf 1843407)) (node (lf 2105583) (lf 134702523826218) (lf 2105583) (lf 2105583))) (node (node (lf 10671546515) (lf 125351036649483) (lf 882806693175001126) (lf 10671546515)) (node (lf 16644513974) (lf 981901273039798296) (lf 16644513974) (lf 16644513974)) (node (lf 1777753) (lf 9371981917422762115126) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 7969669054559328321544) (lf 1007675) (lf 1007675))) (node (node (lf 10671579287) (lf 100064886702132) (lf 1071975470918910040) (lf 10671579287)) (node (lf 175926223028256) (lf 136352327729216) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913288357382577569822) (lf 8043735289215570313288) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260685) (lf 7969687071156861091852) (lf 3260685) (lf 3260685)))) (node (node (node (lf 73735) (lf 3211591) (lf 8781623037976501747732) (lf 73735)) (node (lf 11611234467) (lf 119855827861580) (lf 11611234467) (lf 11611234467)) (node (lf 12101532535098123534404) (lf 8043735273822407524396) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 127008828350631) (lf 1103500665357533196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 3473785) (lf 7969741125347505913888) (lf 2214731789)) (node (lf 3557187619) (lf 15033171992) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 1117018059967332404) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 134703731900490) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033136959498) (lf 12885426187) (lf 8781623047872106397734) (lf 10404368998033136959498)) (node (lf 102816351084699) (lf 102266124582956) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 954865381221695546) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529086) (lf 828755799051681800) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15100813471) (lf 136348502523956) (lf 909835983359918150) (lf 15100813471)) (node (lf 9445602264933595545760) (lf 123159530176596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843297) (lf 9371981927318366765128) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 7453232280287582666764) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 7453376395475658784780) (lf 286731)) (node (lf 12013887651) (lf 1026920779927552054) (lf 12013887651) (lf 12013887651)) (node (lf 55530236715075) (lf 864785690750517292) (lf 55530236715075) (lf 55530236715075)) (node (lf 17248821465) (lf 8265123246295321624660) (lf 17248821465) (lf 17248821465))) (node (node (lf 109960827576454) (lf 3178841) (lf 855785094336987158) (lf 109960827576454)) (node (lf 103915728511117) (lf 1117009264881107028) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551710789) (lf 1026920777309929524) (lf 59928551710789) (lf 59928551710789)) (node (lf 15973761226) (lf 1103492969715548186) (lf 15973761226) (lf 15973761226))) (node (node (lf 10134659219) (lf 1105944) (lf 7010510435711887654948) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 126450682724376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 7822320307239519846454) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 1103500669518282826) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747853) (lf 15436177510) (lf 972878686393663536) (lf 10805747853)) (node (lf 96111964126363120197550110) (lf 15435874356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 9371846814931498893376) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105593) (lf 1071931485487693832) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1335435) (lf 3522869) (lf 8781325800401094754324) (lf 1335435)) (node (lf 1026915284114751620) (lf 1116994971498381370) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 954873085387358340) (lf 7379535393577343860780) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859779) (lf 9372063002007264231514) (lf 1859779) (lf 1859779))) (node (node (lf 774698310208405636) (lf 3408225) (lf 8781541974282720559126) (lf 774698310208405636)) (node (lf 7449600047) (lf 1026943867054456843) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 1116998268757737524) (lf 7449862223) (lf 7449862223)) (node (lf 1958119) (lf 1103489671851704356) (lf 1958119) (lf 1958119))) (node (node (lf 14295408787) (lf 5100470283) (lf 7453376408669798318116) (lf 14295408787)) (node (lf 135802505322663) (lf 109956263641112) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967005335) (lf 8412670160794827784246) (lf 14967005335) (lf 14967005335)) (node (lf 13872496543863466164312) (lf 7231790284410349322248) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228128799) (lf 981879286095626284) (lf 891820490707484740) (lf 4228128799)) (node (lf 140200551866527) (lf 123157785346106) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832853205) (lf 9150593972437638709312) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 855785094202769428) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 954873077803057163) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 7822320301741961707564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 1103490769484300296) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 3309935) (lf 7453376403172240179226) (lf 1302667)) (node (lf 1369129474381430800) (lf 1144040758518464614) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123159128375440) (lf 981901273039798324) (lf 123159128375440) (lf 123159128375440)) (node (lf 17181819056) (lf 1103500667370799146) (lf 17181819056) (lf 17181819056))) (node (node (lf 18143619768341) (lf 139647037456408) (lf 999900283486847014) (lf 18143619768341)) (node (lf 34638576115739) (lf 1117009263874179096) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865737) (lf 7822284280641524072506) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 7453178234893030866952) (lf 893021) (lf 893021))) (node (node (lf 14966579351) (lf 105557411659787) (lf 8781541996272953114686) (lf 14966579351)) (node (lf 106115691389105) (lf 123158724870216) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195679) (lf 9150539933640156676168) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260687) (lf 7305631306099873546252) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122439) (lf 3342663) (lf 828750302432985110) (lf 1122439)) (node (lf 6862972516324592599178) (lf 123151745384459) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 110514274869385) (lf 9150539918246993887276) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805189808295) (lf 1103486372243030036) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 3219847) (lf 7969786161343779700768) (lf 3288604689)) (node (lf 3959840787) (lf 17046683672) (lf 3959840787) (lf 3959840787)) (node (lf 51132995625029) (lf 7084387493895012302902) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023651) (lf 12349038696) (lf 2023651) (lf 2023651))) (node (node (lf 14698143899) (lf 13422911560) (lf 792726999885283370) (lf 14698143899)) (node (lf 846779546229620890) (lf 116559775957036) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136904298930389) (lf 8043735281518988918842) (lf 136904298930389) (lf 136904298930389)) (node (lf 141304358953183) (lf 792708308187611144) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1008911880453079184) (lf 139646432870411) (lf 8781623065464292442182) (lf 1008911880453079184)) (node (lf 4765294659) (lf 139652204838996) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800609) (lf 1026937269984591948) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277083) (lf 828755799320117260) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548899) (lf 3440941) (lf 7969903243938975268876) (lf 548899)) (node (lf 55528357404707) (lf 1144014369366392843) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042086981) (lf 981879282806980652) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191840) (lf 8486511196778003169364) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 352267) (lf 3359067) (lf 101165136936982) (lf 352267)) (node (lf 846771849111306380) (lf 1144030862041055243) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 102259682132020) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857051963562) (lf 134702523744288) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403111059) (lf 94567328481304) (lf 765702103586127908) (lf 10403111059)) (node (lf 101717107957927) (lf 900819985864507416) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 8486403093894271664182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 5460866824533992112136) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832377997) (lf 17046757502) (lf 882802290967740464) (lf 14832377997)) (node (lf 106115691405487) (lf 109963377180726) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867162) (lf 1035933474257207360) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105537) (lf 6051198665889813790732) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597603) (lf 3522871) (lf 7231844334202947633172) (lf 1597603)) (node (lf 56628540137507) (lf 105558217064459) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026937276696404100) (lf 8412553061706957799468) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 59930430971941) (lf 9371981942711529554020) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 647185) (lf 3375461) (lf 972859989864153110) (lf 647185)) (node (lf 16040468655) (lf 1117015861950873696) (lf 16040468655) (lf 16040468655)) (node (lf 1958095) (lf 1008916274136809524) (lf 1958095) (lf 1958095)) (node (lf 17114718439) (lf 1103478676869480486) (lf 17114718439) (lf 17114718439))) (node (node (lf 30238247673875) (lf 119855827861528) (lf 8191264186018032074788) (lf 30238247673875)) (node (lf 9076653869361651925142) (lf 1026930672914726936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716375) (lf 8265123229802647207990) (lf 16577716375) (lf 16577716375)) (node (lf 136905775325369) (lf 666607518621007880) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375596059) (lf 1026915279751708683) (lf 1071964475802632260) (lf 6375596059)) (node (lf 9371810785588751548590) (lf 139650460008506) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1810645) (lf 9372062987713613070400) (lf 1810645) (lf 1810645)) (node (lf 3211529) (lf 7969669056758351577100) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 32438613270563) (lf 1008916277022687304) (lf 32438613270563) (lf 32438613270563)) (node (lf 40136939708425) (lf 8486403088396713525292) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 1103463281961631756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433735) (lf 3391859) (lf 8781623041275036631066) (lf 1433735)) (node (lf 106114751766673) (lf 426008) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 1117009263874179124) (lf 5704933395) (lf 5704933395)) (node (lf 974899) (lf 1103489672657010736) (lf 974899) (lf 974899))) (node (node (lf 48930482233367) (lf 1105972) (lf 7969849215037097885734) (lf 48930482233367)) (node (lf 11585104751532957843482) (lf 1035951066443415576) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287234073) (lf 9150449853951027707962) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105533) (lf 7010483398720960593928) (lf 2105533) (lf 2105533))) (node (node (lf 35736342749209) (lf 9060319284) (lf 7969885260326791331908) (lf 35736342749209)) (node (lf 141300197744801) (lf 139651399532616) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967070927) (lf 8486484168583169130568) (lf 14967070927) (lf 14967070927)) (node (lf 3195157) (lf 7010501415318493364236) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3195211) (lf 720658410730946582) (lf 1122313)) (node (lf 59926672416811) (lf 126452897726540) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490495625) (lf 8486484153190006341676) (lf 13490495625) (lf 13490495625)) (node (lf 1108016365720617126) (lf 1103472078725873686) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187981) (lf 3441021) (lf 999900283084193824) (lf 1187981)) (node (lf 12550824099) (lf 954857684640038936) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 8264979114614571089974) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 1103500668712976446) (lf 1859763) (lf 1859763))) (node (node (lf 120409073901723) (lf 14228217940) (lf 101166479114282) (lf 120409073901723)) (node (lf 1548475) (lf 126455380754476) (lf 1548475) (lf 1548475)) (node (lf 52233044189211) (lf 8412697184591615311930) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304358756543) (lf 972878683709308936) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6644080675) (lf 900819990092513334) (lf 8191327257303536304202) (lf 6644080675)) (node (lf 13356277955) (lf 136354072559706) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 1008926169741606988) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244321) (lf 765688909446594572) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 972854492306014220) (lf 1204357)) (node (lf 55528894275589) (lf 954865381221548043) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111478853827) (lf 1144008871808237612) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913024035) (lf 9150611997831264501844) (lf 6913024035) (lf 6913024035))) (node (node (lf 1400971) (lf 3490139) (lf 7305793441184017317910) (lf 1400971)) (node (lf 3288719399) (lf 1026940570868416602) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939107644646129676) (lf 1116994970222805044) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 1103500666699710496) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 102263641554968) (lf 891813892295540772) (lf 14161240211)) (node (lf 135802505339063) (lf 102259682131992) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564352151) (lf 981884780365316150) (lf 14564352151) (lf 14564352151)) (node (lf 16712130743) (lf 828739306377019400) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889287708812) (lf 819749693805658123) (lf 8781541988576371720240) (lf 990879889287708812)) (node (lf 106115691372703) (lf 123157516910646) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 8265096213702441074752) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 828743704692031500) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 6125057704176870785044) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1008911876090232843) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027628456416746422278) (lf 864785691555921964) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678058756990325784612) (lf 1103464381204840456) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 647199) (lf 3506533) (lf 7453223280784909303834) (lf 647199)) (node (lf 12819226791) (lf 1117018060974129252) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1144024264971190324) (lf 14966972615) (lf 14966972615)) (node (lf 17114718439) (lf 1103486373450989606) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256632912558071889926) (lf 123151744958475) (lf 828755801064947750) (lf 10256632912558071889926)) (node (lf 136902151184567) (lf 116553870311448) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568621060246) (lf 8486511180285328752694) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1121531563521802424) (lf 6493929528659879837704) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805829787) (lf 1116987274916986924) (lf 1071965575314260038) (lf 10805829787)) (node (lf 9371806279240076607646) (lf 119859653066816) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 69825498701903) (lf 1026930672914759752) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 7010456379322219577356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 891794097059708948) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 1144024264971190283) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57730333745221) (lf 981879282807177260) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 1103478675124649996) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695919) (lf 3375481) (lf 8191093047033168429088) (lf 1695919)) (node (lf 864788446912544912) (lf 13422362648) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 1035947767908483124) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 134701986414640) (lf 811091) (lf 811091))) (node (node (lf 48929945329673) (lf 12214255627) (lf 8191246172719034187814) (lf 48929945329673)) (node (lf 103916399648939) (lf 1144040757645852696) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900403601361141784) (lf 8265042167208377647162) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 140753864720572) (lf 720650714149552136) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10625612834976808763408) (lf 119852807651339) (lf 999906876395864132) (lf 10625612834976808763408)) (node (lf 141300197695665) (lf 15301640268) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202699612319) (lf 9150593976835685220424) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 8781388846397831544844) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205138888510980100) (lf 3457357) (lf 7969732112650693017622) (lf 9740205138888510980100)) (node (lf 11068532859376786292772) (lf 981901276059746388) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1663051) (lf 9371954890327439704108) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 1103489670912180246) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879587985) (lf 3359103) (lf 882793494874718240) (lf 11879587985)) (node (lf 1387172460461703204) (lf 1116987273641295896) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 102762974726246480931749908) (lf 7379562420672666271798) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958565) (lf 1103500669115629636) (lf 958565) (lf 958565))) (node (node (lf 10805797005) (lf 15033171979) (lf 7453376411968333201450) (lf 10805797005)) (node (lf 1564735) (lf 12482723892) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 9372062984415078187066) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061708850118878) (lf 7969876220142187741192) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 3422904355) (lf 954863182198259723) (lf 1071978764487688286) (lf 3422904355)) (node (lf 13624729795) (lf 136354475212896) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490649) (lf 1035951066443415628) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309861) (lf 855785093665898508) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 7453340366678639755276) (lf 548869)) (node (lf 11476983971) (lf 1008906381418037302) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 1144039658134208588) (lf 15101305049) (lf 15101305049))) (node (node (lf 900799099506311300) (lf 3473749) (lf 7305703369191469744150) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1026937272601968724) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 864791188308672564) (lf 14698537163) (lf 14698537163)) (node (lf 16040878251) (lf 1103478676064174106) (lf 16040878251) (lf 16040878251))) (node (node (lf 1812111379) (lf 3539327) (lf 972865487422292000) (lf 1812111379)) (node (lf 34638307581975) (lf 119852807651352) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 9150449851752004452406) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 1103500669249847366) (lf 2007253) (lf 2007253))) (node (node (lf 14832328853) (lf 15301959780) (lf 8781623050071129653290) (lf 14832328853)) (node (lf 69823350956063) (lf 14630469684) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610379350171) (lf 8412616123096857378880) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105599) (lf 909801898499457032) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1335431) (lf 3424565) (lf 7231799298206673846292) (lf 1335431)) (node (lf 125355869642914) (lf 1026922976333217803) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907571875973) (lf 8412535047308448284716) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892579) (lf 8486511200076538052698) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 7969885235038023893014) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1144034161180262490) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 1008911876090232884) (lf 7449731147) (lf 7449731147)) (node (lf 1648386740299874350) (lf 134702523777060) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10182836929063844724740) (lf 109955994812427) (lf 7969849213937586257956) (lf 10182836929063844724740)) (node (lf 105015642841239) (lf 1116994970222805016) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564253847) (lf 1144014369366573110) (lf 14564253847) (lf 14564253847)) (node (lf 16577781943) (lf 630578721601978376) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 954857688331354156) (lf 891817192172601406) (lf 1302559)) (node (lf 105015911309471) (lf 12482871354) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 8412697187890150195264) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 7969660049559096819724) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3277119) (lf 8191102047635353419796) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1144019866924613643) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503794375) (lf 9150449846254446313516) (lf 15503794375) (lf 15503794375)) (node (lf 134155788370084) (lf 134702523547656) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1302673) (lf 3162479) (lf 7969786158045244817434) (lf 1302673)) (node (lf 35737416605713) (lf 1144039659006836836) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843401) (lf 126450682921012) (lf 1843401) (lf 1843401)) (node (lf 17248936113) (lf 1103486373719425066) (lf 17248936113) (lf 17248936113))) (node (node (lf 12282159251) (lf 126452897726488) (lf 891813892429758502) (lf 12282159251)) (node (lf 136352328261814) (lf 1008922871206674456) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332425) (lf 9372062982216054931510) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007725) (lf 8191029983444245594120) (lf 1007725) (lf 1007725))) (node (node (lf 12819095707) (lf 102263641554996) (lf 7453376422963449479230) (lf 12819095707)) (node (lf 175926222913568) (lf 13422395464) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321435) (lf 8265096218100487585864) (lf 15101321435) (lf 15101321435)) (node (lf 3162383) (lf 8191048000041778364428) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3227975) (lf 999880488116797460) (lf 188423)) (node (lf 12550774955) (lf 119852807847947) (lf 12550774955) (lf 12550774955)) (node (lf 12101532535098123517960) (lf 8265096202707324796972) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 135805726941383) (lf 1103472078591655956) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 3506553) (lf 7305676353091263610912) (lf 3288473613)) (node (lf 3557187603) (lf 15301640216) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 1144039658134208564) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 134704671424600) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426299748362) (lf 13422362631) (lf 999890383721447462) (lf 10404369013426299748362)) (node (lf 855787295844221098) (lf 105564659515436) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16711950553) (lf 981886979388571706) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902398014) (lf 7969759126551875895304) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12953329809) (lf 136347495333899) (lf 8781560015069509140550) (lf 12953329809)) (node (lf 9445602264933595480224) (lf 125358553464916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332690051161) (lf 9372062992111659581512) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162395) (lf 747674510937079820) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 7969885229540465754124) (lf 548875)) (node (lf 15235113123) (lf 1035927978913873974) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 900814488306352172) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272225) (lf 8412697198885266473044) (lf 15101272225) (lf 15101272225))) (node (node (lf 1138699) (lf 3227993) (lf 891813891356016662) (lf 1138699)) (node (lf 846773498580123812) (lf 1117009263874179083) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 42336231399437) (lf 1116992771199516724) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973761194) (lf 1103472079396962336) (lf 15973761194) (lf 15973761194))) (node (node (lf 10403094675) (lf 196619) (lf 8191102056431446442020) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 136347495333912) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406084) (lf 8043681236124437119030) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 134704670769240) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684894357) (lf 16644104312) (lf 101166881767472) (lf 12684894357)) (node (lf 96114251527134608588390430) (lf 16643981364) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245001371) (lf 954868679756578880) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018081) (lf 5534689831825006821388) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3359031) (lf 7453178241490100633620) (lf 1597579)) (node (lf 125355869642884) (lf 1144016568994218042) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026930679425286276) (lf 837764093791649836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 9371972933313251541088) (lf 1859747) (lf 1859747))) (node (node (lf 139275) (lf 3440993) (lf 7969903249436533407766) (lf 139275)) (node (lf 11879702699) (lf 1026943869671735392) (lf 11879702699) (lf 11879702699)) (node (lf 1695947) (lf 109956263641140) (lf 1695947) (lf 1695947)) (node (lf 2089199) (lf 1103490771363348516) (lf 2089199) (lf 2089199))) (node (node (lf 14295408773) (lf 9328754712) (lf 7969885242734605287460) (lf 14295408773)) (node (lf 135802505322647) (lf 954873077803057176) (lf 135802505322647) (lf 135802505322647)) (node (lf 14161600663) (lf 8486457137089800208438) (lf 14161600663) (lf 14161600663)) (node (lf 1693419988264583272) (lf 7305577260705321746440) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6375612447) (lf 1008900880973791243) (lf 972885284000301124) (lf 6375612447)) (node (lf 140200551833775) (lf 125356808634426) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810651) (lf 9371954901322555981888) (lf 1810651) (lf 1810651)) (node (lf 3547567) (lf 6272568601973985820684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 972878684514615316) (lf 9463472261)) (node (lf 1400875) (lf 981894675969933323) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8043681230626878980140) (lf 1646665) (lf 1646665)) (node (lf 57731273482279) (lf 1103500665089097736) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1433739) (lf 3342703) (lf 8781541976481743814682) (lf 1433739)) (node (lf 106114751783085) (lf 1144050653854679160) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 1008922871206674484) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 134701583761450) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 139646432641035) (lf 101166210678822) (lf 13745439023113)) (node (lf 34638576050203) (lf 1144030862041055256) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 8043645209526441345082) (lf 48933972287513) (lf 48933972287513)) (node (lf 1711434936395595868) (lf 693629116385280008) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14966841503) (lf 109960223064116) (lf 7969903271426765963326) (lf 14966841503)) (node (lf 106115691389089) (lf 125357748158536) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321423) (lf 9371900862525073948744) (lf 15101321423) (lf 15101321423)) (node (lf 3293455) (lf 7453205258689818394636) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1237127) (lf 3408201) (lf 7010483406417541988374) (lf 1237127)) (node (lf 1417261) (lf 123154631229516) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 9371900847131911159852) (lf 14564270279) (lf 14564270279)) (node (lf 1108016365720846534) (lf 1103500665894404116) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9731940489) (lf 3375485) (lf 855785095008075808) (lf 9731940489)) (node (lf 12550856883) (lf 94561490010136) (lf 12550856883) (lf 12550856883)) (node (lf 51132995624981) (lf 7379535399074901999670) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023635) (lf 134706147819630) (lf 2023635) (lf 2023635))) (node (node (lf 12550627475) (lf 622603) (lf 891813892698193962) (lf 12550627475)) (node (lf 855786745484361882) (lf 119858310889516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930377) (lf 8265096210403906191418) (lf 136904298930377) (lf 136904298930377)) (node (lf 141304358953151) (lf 855785093397463048) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1335331) (lf 837769595309211702) (lf 999907975907491910) (lf 1335331)) (node (lf 5033730115) (lf 123159932829786) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348696) (lf 1035944469373550668) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293467) (lf 7305676342096147333132) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 8191264172823892541452) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 864793387331960843) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 1026915279751774252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 9150593983432754987092) (lf 1859683) (lf 1859683))) (node (node (lf 614411) (lf 3391835) (lf 1071957876451164182) (lf 614411)) (node (lf 846773498580074636) (lf 1008926169741606923) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12249124504285601153092) (lf 954865381221548084) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315693645) (lf 1103486373048336416) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 9060122648) (lf 7969786163542802956324) (lf 12013723795)) (node (lf 101717107957911) (lf 100060658843672) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834291348) (lf 9150485880549023481910) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114800375) (lf 5534653800828964536328) (lf 17114800375) (lf 17114800375))) (node (node (lf 12684796045) (lf 17046683659) (lf 7453376415266868084784) (lf 12684796045)) (node (lf 106115691405471) (lf 12214435894) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253801626) (lf 1116998268757835840) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17248821441) (lf 6124985642184786214924) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7305631310497920057364) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 105562445021248) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 9150422824656682041388) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 134700510175258) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 253963) (lf 3391845) (lf 8781623039076013375510) (lf 253963)) (node (lf 11745452199) (lf 1117015860944044043) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1026930672914726964) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 101166210785318) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 119852807421963) (lf 8781559996377811468324) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 1035937872303685656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577519767) (lf 8412697182392592056374) (lf 16577519767) (lf 16577519767)) (node (lf 1153058410315284696) (lf 5903633718300100444168) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 4228112407) (lf 1035922481355735084) (lf 909835988728627270) (lf 4228112407)) (node (lf 9371810785588751548574) (lf 109964048269376) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826911) (lf 954873077803089992) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 6125012663782550487052) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 882786897804951572) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1035937874518523976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745223) (lf 9150485875051465343020) (lf 57730333745223) (lf 57730333745223)) (node (lf 56631493189671) (lf 1103466580496564236) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695879) (lf 3424627) (lf 7010501426313609642016) (lf 1695879)) (node (lf 12953460909) (lf 12214255640) (lf 12953460909) (lf 12953460909)) (node (lf 1745107) (lf 1144030862041055284) (lf 1745107) (lf 1745107)) (node (lf 1007715) (lf 1103490772168654896) (lf 1007715) (lf 1007715))) (node (node (lf 48929945346057) (lf 425995) (lf 855775195645329446) (lf 48929945346057)) (node (lf 11585104749883086422042) (lf 1117015860944044056) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526963769369) (lf 900822185156345914) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007261) (lf 7231844327605877866504) (lf 2007261) (lf 2007261))) (node (node (lf 35736342700049) (lf 5100699659) (lf 891820485338775620) (lf 35736342700049)) (node (lf 106115557171377) (lf 14227767372) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114587355) (lf 9150566955237920948296) (lf 17114587355) (lf 17114587355)) (node (lf 3227925) (lf 7453223273088327909388) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 8781370837496880168982) (lf 40133852274697)) (node (lf 24741897609229) (lf 136348502523980) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 8412724198492798189612) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870067985174806694) (lf 1103478675795738646) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 3473789) (lf 101165808025632) (lf 10805715081)) (node (lf 12550824083) (lf 1008900880973791256) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 8412553067204515938358) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 1103503967247908926) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 14630469643) (lf 7305766430581369323562) (lf 120409073868947)) (node (lf 12953559213) (lf 136350985551916) (lf 12953559213) (lf 12953559213)) (node (lf 51133398278171) (lf 9150593969139103825978) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204310388927) (lf 101164197412872) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2886000675) (lf 100064618446902) (lf 8781623067663315697738) (lf 2886000675)) (node (lf 13624713411) (lf 139652607492186) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401323098144) (lf 1026940568519524428) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3277089) (lf 7453277316283856453644) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3260721) (lf 8781623033578455236620) (lf 1335429)) (node (lf 10773348923200854310916) (lf 954865384912748602) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 6863008545114027376684) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 9371972926716181774420) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 3539291) (lf 7453367393773962166294) (lf 1663115)) (node (lf 4228259887) (lf 1026940568519524363) (lf 4228259887) (lf 4228259887)) (node (lf 12249124504285601103884) (lf 1144016568389681204) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826438291535) (lf 1103503965234642976) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 102258473893899) (lf 972878685588357156) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 954865381221548056) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967054535) (lf 1008906378532192310) (lf 14967054535) (lf 14967054535)) (node (lf 17114783975) (lf 7231754255613330292744) (lf 17114783975) (lf 17114783975))) (node (node (lf 990895282853200020) (lf 819749699509993516) (lf 7969903263730184568880) (lf 990895282853200020)) (node (lf 140200686117047) (lf 125356540198966) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321755) (lf 8486457142587358347328) (lf 6510321755) (lf 6510321755)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 7010501419716539875348) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1026926274868150283) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 8043645201829859950636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 1103469878763061256) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 647215) (lf 3539301) (lf 828753601236353050) (lf 647215)) (node (lf 16040452263) (lf 1117018059967332363) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 116553870311476) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 1103489671985922086) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632915856673923078) (lf 123154631229464) (lf 828759099599880230) (lf 10256632915856673923078)) (node (lf 12886417590) (lf 125351037075480) (lf 12886417590) (lf 12886417590)) (node (lf 1108004269683425430) (lf 9150593966940080570422) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1153058410180837560) (lf 828744803935240200) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10805829783) (lf 1144008871808172043) (lf 972888582535184458) (lf 10805829783)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 69825498701855) (lf 1035937872303718472) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178765) (lf 7231817308207136849932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 8781541973183208931348) (lf 13221666949)) (node (lf 102816082665643) (lf 116553870311435) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 1008900880974053420) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214755541699262988326) (lf 134702523580428) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7600842271574581133446) (lf 3408249) (lf 8781388857392947822624) (lf 7600842271574581133446)) (node (lf 1466419) (lf 622616) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 1026943867054456884) (lf 1794259) (lf 1794259)) (node (lf 811059) (lf 134702926594110) (lf 811059) (lf 811059))) (node (node (lf 48930482233353) (lf 12482723851) (lf 891803992664358950) (lf 48930482233353)) (node (lf 103916399583387) (lf 1144050653250650136) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272277) (lf 8412616119798322495546) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 828753600028393480) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164884619280) (lf 123154362794036) (lf 1071964470836527172) (lf 10625756950164884619280)) (node (lf 141300197695649) (lf 16643981388) (lf 141300197695649) (lf 141300197695649)) (node (lf 17114587343) (lf 9371954905720602493000) (lf 17114587343) (lf 17114587343)) (node (lf 3227927) (lf 6272640659568023879692) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740205143286557491204) (lf 3490125) (lf 828753600967917590) (lf 9740205143286557491204)) (node (lf 11068532857727317475340) (lf 981901273039798283) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99739700883462732043010058) (lf 9150611975841031946284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738633) (lf 1103490770423824406) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1319057) (lf 3383707) (lf 7969885240535582031904) (lf 1319057)) (node (lf 1387172460461703188) (lf 1144008871808172056) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 102762974726248130400518164) (lf 864791189114060854) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958549) (lf 1103503967650562116) (lf 958549) (lf 958549))) (node (node (lf 12684894363) (lf 15033524320) (lf 7969885246033140170794) (lf 12684894363)) (node (lf 35738356244535) (lf 12885426228) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357961242) (lf 900825483691229248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061708850118846) (lf 882780300735184904) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 11208532131) (lf 954863185889493046) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 139653010145376) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 1117015860944044108) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 891813890684928012) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p40131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3246ac8f311aa1b8a9c7c065007e01e29c6c34f07194e2e995881ca713054c074829d25ad4e1e032804108c201ea9c2c3c105994e0e3b086a8a5af019498688a7100e08e4008800525ad4c3603287bb0fc64c32981d30304794e060328153027d4dfe3b0838e908f232c423537da60e1faa42fc8db10bd4dee113822b26f308041495377821a4cda436c84d10d94dd619d8344a6e701641439371840208923e4c7c901814dbe99681dca6db0c641f3536b85ae0a4a9adc15326b54da603280e3014601ec9b3d32b0f854d96085813884af0d3c12b52c380e24b0a9b1c09504ad4d2e37d934aa6c30e041e1535f837206dc957835326bb240441cc8f310714d6e03280e90356077409c9359a60e1fd2408c8cb10214d5e4708852a6ab01640d15353914e1e929a8c2b104894d3e397934d8e9e237c47988f08e631bec26885510b421cc23d6c7ad11114b0e15892c2a4d349a42f8534b8e161cba9a4c901112f23cc44b534785864a6e34e86cc906f4a6c41b48e191c623829a2c7cf0181220e4798882a6871c040a682fea4b31c0417182fe9017202c92c82c8a5470f0c9518836a6830b8c17e533f8cf2484a99ec2e907120d4a47ec8ff11fa4aba3eac7d511da1ed299dc4b501bd4ce626085e2a64b1c04992533780de072c18d814aa64b0b8c992533580d21f3440280c10d3e08fa973c259101b0304973880ca66723ac40553318bf614fa997c8db10054cb63fa932b91b61eda963c069258d4ca6033813aa64f054c0ee52ff80ce4bfa992c2fd25160d4a991c8ff106d4c8607f860f03d94c7e06d83bca63b1c0417e92ad0e5d4c2e406930b0595021e0288086a58f00f403c47c191da1f0295bd2c70595485e371874f242e234a3b3d2b70ecd4c6e37d92b7255d1ec63d888fd251d4c46476880ca6074c0c40152fb83d60fa23ffc06926211ea6027805103451e9e43680c10f521f423cdc7ff100e1e6c3d387b310d64bea98cc7cb01811e8606087c70f961e6c3d087b310ce4bee97d807ca62f236c4335315900e229c435531390420b2a988c1f704754c3e1f88444a61b01e40018138a61723b440d408580a20212984c09f095e037a982d30501814c0698080c0a60f236c3ef53058fbe4c0e46d87caa6031f349268138a5ff03043e592fd8f421f7c0a048218f4e208297dc007087d4be647587daa5bb019c96e52f780ce00fc074815325eb01e4962c0c1258a1eca979c8cb0fd94bc6234842ea5a74b4c3ff52ef836204e2976c2bd066d4bae47587fe8fd323b43f4486391d6218a974c0c10fd24b9e47687c8a5cb1e6c971c7f103bd4b863ff88eb0fe14b7e06382dca5bb042c96dc0c10f961e843ef813aa5b304340a547e18fc2232c40252d7827201e496ac7db25a723ac3d952d18fe64b3e47687d4a59b11c429c52cb8f4e201a117c80701821e9c3e74227844e007c1174179813605e2964c1f7047105e608a8178a58f030440c92c591d61f1a961c1ff0489022e036808aa58301c415e81ff048d4afe903872ca57b008495dc0350449489602a9224a5731d9495bc8fd0f6223be477874ea413026c0bc43b78e1648221dac3b701b20ed241ac7870d6a1dfa3d7c7af10694a2e9458836a56b1c1c2b1873aa567082410586f88e6313e444487310f5b1eb447352b18e1a19f439652af8e164a3a93dd27b106d4ab646f882591e620923d5c8e10f56214c1e152ab85860f0a948c2f1006d17ce3a785f3252223c2954c71d0e061e4419e873aa54f1ca439bc7030f1a1cda952d247006d4a8e3d8884ea5430164114529f8e261d9a94ec1d907894a6e3d8884f07894a661e2830d252f213c417c8ff105d4a562f7929391064a4647988aca51f1d043b34827904e0f143d58852a51b23f4945c8ff10454a262da875ca50f0bfc924c74f2492209a942c6fb0e614a0e3c8927891af235c371488591c62212940c7170efd49fe44e88b3107d49f6440889591fe225293dc8ff11b949e63818736a4ef1eac419830ca4eb238c413527387ce49c616d82d301bd49be1bc875ca4db0ae4136526b8bde49a647088e3115d19163828644a4cf1e1439c52658e260e141855263803a00cc2165261840608041b6525f8a6614ac08f525d80da03e4042523387fa48ca92dc7ff24b323ac40c525786e60db292ac71b0e79210e4758842a4a70ddc3ae525180e61c94226408780da03dc043524f90d2493646587e0a4971d3c45c924991c623d2923c203040a1be229dc7250a7601cc25b844ca48b1c6c39b524380da03fc23c8086a483130406f523f8dda1bcc29e473f8f221cfa91ec0f7247701b4042523981ee01b423b8086914323ac45052378e061cfa91ac06d01f20222919c09f096e122a2a0c5410dde14ea309c6130c161d72918c6010bf21d72917c53d0a761c949165223813e0fdc911522d896201cc23483f5089948ae0e18603245312cc2f1522780da12c4238844ca44b01b407d8475010d488e257848aa4431d3c1e188f111e6214290fc70f0aae1cc290ec37b0eb9486e2be92198e9e225490bc8ff11dd4856103826ca4271bec397863b2423237c45bc8f3116d483e13e874f102e234447b520d8cd647fa905c59f0afd48263978765240f2374902c8ff11f9480e37d870f0e61137626d84dd006d48063a282e906fe0d428ffc207056e0932396c6fb0e59) (q (ReplayFast.packedGroup 6 0x4c2c12c540f8e9e215c1e2540d87f60fe437c540b80f24b54977477385821dcc1dd54098f121c842e8877ca80f01e4a02c7b325f24ca2a01c82f10451fee3fd880ea80306443ae53ff81ee4ff6028923aa7f723d445885eea7d70dec46b53df81fe13329edc497278721fc47a53b58f82028a9d2c805249a05029d0d32f27654e7e0a992eea7331ca419d539184ba203c3f6d30702810ce608387ec86630cc43788338a62b4c5421f53898076028a9c1c10b02811f2e03887caa6d312b49c1535f836a4b72405c29b101508be034822ea60701a498147678e821d9a99ac2ab26694cf604b93a0a64b0a749cf525b853a496a98dc1b126bd1e6e035879aa5ef06ac97b453b8a7614f23f6c2a50fd94c3e03493de84af025412b529f853e4e1292ac097276949162569398a4170aa49d248ff894a4c3a47dc741263523e60489368876f1d041db48f78e064912479c70324a923c60d593da91db01cc9e1413b835604ea475c1ab2711238e3a2932491b71d1499e48d780ba0892468c741253d01f6032807c80f3019403c407f80ca01fa03dc06500f5020603280808b031d0c2c0457d8e8615f231ec6fd0c7918fe37e863e82c7024c0b1423980d208e2053c091014d096604a825882cb024c0b24169812605a2220c06b088110fe035843e814702440514481812e120221ec06b087911160358444888701ac221423f80d208fa11dc069047508f6034823c8283019c0a0413d80ce04f209fc067027d04e6033813888ff025c23f40a581220292180c70106010bfe38082fe86071c0418144fb8dfe13ea27fc6ff09fd13f637f84fc89f31bfc27c42fd8e020bf212ec09504b9120e04b84828e5f1bec39747638e821d8a1a8c74506a1160e3a185828aff1d0c2bf48cf8e86482a1abc74506ad0d563a2835486a71d141a947338df61cca27bc6ff09ed1d963a087648ed31d043b4425b812a096a0b3c09302cd190637e86408c731bf431c463b8dfa18ea466c70327d5021603780849197238c46b483391c620ca45cc8e31171231e47988f090f723cc43d481391e6204a3cfc8db0f3d223e46d888e8ff7236c3fd47d791b61f5a459c8eb27211e66475879890e723ac463485991d621ca42bc85910ad210642c8840905b216441648b1916622c244ec8b311392226459888890ff22cc43f48c191a2230243ec8d110f921c646888709177234445d47a591fe1e92426c84d119d231642688c4915321344544893909a224a430c84d10c1229e45388cc9187229c46147fd914e1ff2452c8cb1149224646588908fef232c3fb479d91da1e7242ec8ed10b91fe647687f88e9f23ec3a748f591f21d3a478c8f10e9d236647b874e91a723d43a746e391b21b8a3d2c8d30dc5005e3d280168f471e8c00b479f8f3e005a3cec79d002d1e663cc8016a6df03a4032936ea7f30d3c0d982a507194ece03493b2a5df042c03392eea7ef06a49e2535180e24d429a0c70126814ad638d92b4a4db027493652678e06499a39fc7030e7d122e04f848a815b026405646478e0a191a906c071241909160388244849b01c4126424980e20922123c071048d092e038824a84db02741365215813a4852288c7070a211136039844c829701bc0a5408d80da0232325c7050c95192638286488a2f1c1c28b45138e0e144a287c7070a1d14563838514811301b404447398e061ce239ec7030e791cee381873aa7eb1c6439b523580a648d291cc055247147fe03891fea7e70b0499d536fa6de01e29f8c1bf25b301bc96c53c581264f129f7c62d006d1ede3db88db103a0b3240bc8d1102d4b1e07592c6a7db0ddc147419d80de06fc0a5419b833a1d6c0cd53eb8ad249129f4c29f01da0f0416447ed812a06cc1a787ed02c54bf604981b3069e042c03482a903ee0c1c97e480b901609629f3c0ed27814d960d98069060e4d929f2c04f01de48ea97ec25d25fa203a3f6c7ed04b94f8e2f193e189be16629c6c6af10231e1c3c147ed90221fb2964d30d1093229c4244803855201a40d9938d10064b229efc2a903660d3c96483911007200c46d884490f3213443c53dd80a649723f3c8eb0fcd4d4e04880e704f201140514807802e4d4c40353db820a053409c53d9806610ca9ebc09b03924e529eac071037e0c7c0a553d3837e037a9e8c03508654f3e0ff822a8f9b111c29f40c181821f3446588a50b812036406825ca79b01b40298088a797013c91e53c98f9a03029e3c05324794f160838162a787040425880dea72b04043efc4b301bd1f2e03280c100ca1f2c46d87df272a04e29e0c3c103b94efe3b08c08a77b17fc29f53bb812a4bfa9dcc8630f654ede3f48864a4b7019492d53b587e2120a981d30301814ece15192c8a763057c0ef53af82024eaa9d6c86510eb23b443a53ab813a0abc06f47c780ca03043e388eb0f6601f4002822ea5cb0b6406f47dba5ca1f6a433c0c10f8e1f2c47588db0f66219c03d800708794ea603882b101bd4e960d9809327494e9e18392d6a74b042c9d1c30725fd1f3e06087cf114e233435453a181d6128c9c9525ba4b64b229cfc0eb095219549c9539ba73603029cec0f5052d4e6e3e5932b00f91f463e880c0a7331d842e253978ec20e4209dc06502a604ea9cac30504894e4e22d87a180ca1e823d3c7a708854e463e380c0845f08bc11d525ba4b6) (ReplayFast.packedGroup 6 0x4d12afcc1ff048d57de1bd9416abeb128c1f88445275a120aaf9c06903e21e62af8c0fd07b60b72af7c4a707e2196422255ed8cb2110aaf5c097094a22caaf4c2a903764c62af3c157027d03ce0798285015957963888764abc703f4af0c1c101bd577e07e95dd8386037aaedc2af05025766100826c91fb23f446e55d7a4221cbaae3c06f2b8d5756add80df01360db2ae9c70f0e59572eae58346aba31becae7d34d2405572e38d81c12b955376a6e843cab9b3e9c0ab8f8eab9707b42b3878f2b930cfc39d55c780e61502188d4f108850c2618486d5062150e61e79438ab8b017409855c38cd60932ae0c2b305b956fe45888f4ab7b180c266545180965142addc09d0572037aadcc45f2b6f13d42ad54cf832a533a3eac45f09ea1f5403d55b5820a042c7c847d58faa04a2ad9c11b241156c63ce87b4a76b4ed43da52db80ce4b6aad7c061006d56b60f9827726c556ae14d81f304e20962ad4c4ab0ca210faac2c4b72b094c160d59305027d569e0e3836305720ecaad2c36324d9568e2af85650859568607980acab3f49d4429559d87260bbc1b3559b8712480c903928eab33522c1f455978c3218eaacac5f12b2722c448255918f221d72ac7c5b10eb956362d8850eab171e3439c55698d2e55a2ac4c2b90775561e26c850eab071c0cac1558587fa113221ac3010dbe18fa215c42b004210d2ac1c78d0eb9560602d957f87ee10b2abed2790dda191aabdc2e1105a0bf2abcc88911e955de0e98614aaeb21f424e55738b76167c2f855718b5a1364288556f8e82231aab6c883116e18e436e84f6aad716a4ab4c4150939559e26b855f0a21559626c8514aac70e041aa5561880e528aaafc7290a8555763948334aab7108c289c4d70a255566170838506190fe637986470c8a01841fc842caaaf135c2885555907649d492c55538e0e55463c9875caa9f099c92b554d8b6e1652aa5c6210d1955260f583e4aa8f0df41b455458b5e05cc2ca55438b6a143aaa0c5bb0b0154fe44488e7250954f604980972a06134444c953b910a13e2a9cc6e106ad54de3859284aa6b0ae41dc55338f2a1d72a98c8ad115e220c47084f90da64a12a97c1d90bed54b60978514aa5718943118036aa53074c2fb552782e6549626f8594a5cb0b44972552386e61d72a81c5a12a05541635d86b92a09548635d80deaa3f4d5c1e2551d8abe18520f2c1e903ca037aa8dc37d07895466133868eaa2f1d3c3679284aa2b1884323551391de0b8c9918356aa234d34396550f84ce0d9aa86c6af0efd542e1718356aa134d3494247798ef20da2a83c4b32a0b132c06f550389a2160aa80c06910d64c5c9659319001a08eaa7fc097094e22caa7ec01d044953ee1a78390a9f3017411554f78f822192a7ac3f108b653ce21f94f1a77201f2a77c1c301fe1f7aa76c06711fe493c0a054eb853e0f041c654e98e0a08aaa73c04101d6118403e54e58c4e1a32a71d34510920e32a70c0e7091e011c05354df8b660692a6ed3b900f5536e80d8659201953662ea84df0b25535e3a985870bf2178c390877ea8ff028ca3f81dea9ab1be492380370c4608b2a69c1b7060e04e2a68c4df0b56171c2c95313a6261f8aa08c2712821533e0c9875ca99b11e404654cb807e01f29f7c62f27dd532633086670df1203604a82a5069e2032a63d31104b94b4e969823aa6cb0c1c9b287e104715316a06842ca98706540c9948ca98312c422654bf826216d40d054bd89ae143aa5dc37b05b952e60f8938f25a608e289ad135097a44b2a5bc03b00f152d630181eca9670f5c3ae54b18e421e242e88780a95f01ec9b3d367014952b60e6814aa9571b1c3ae54a98d821df2a53c0f927f9529600e923aa947188432254a18d5e1a42a48c3b907760dd4a48549f8b3e234a9e9c06f27a552761539318a9370374266549981fa184c26654978f161dfaa4ac34f054a1f9c999949300220972a49c34f0366058aa48c2ef06d9523e1cb80dea91b1b2c3ae548b8566073c9ca5489839e49023fdc1f304b21fec10f54878c4e1a4aa42c3ed0879520e1bd8294a903213440453f3839601bc9f9547f8f821fcaa3ec5a90e9d51ee182823ca8f30cbc19386f8a8ef0a7432986a4a4830b0492054758c421a4aa39c7d70f8546de29391b6a3eb47dc25691f4a8e31f9c0b2546f85c60d4223bc477011551b618283b2a033403432a9018a8d74be4a175469a652519e92687a2a8cb12c42665419a8321ecaa31c3f50859518601a842ea8b722cc3e887b310da516aa2fc7b90fee077aa2ec3d10eb9516e03e8007087951664718126a8af17ac0ef9359a6b24ca2a2ac23b28a720244368440a8a313d409452e391664b8aa27d32926fa0592a26c8a70d4d50eea1d83b2a897009c112544983ee4bac999823904ba0c14a23c34b0765511641082cca887491c116544180fa50fe96993b2a87b1c0c1a153a1a742203aa1dc2c10ef950e6182833ea86f064c30981eca86b0f3c19f54338e421df2a18c1cb25b150be0d8810b265150b6160942b897e037aa14c0430145509e11282050d2550969269328a8471dec16083baa6170a6c9855421a49618faa0fc0310459507697c92eea8370d2c1df83b2a6df06a401e936ea8334be409d541781ea02b2a0ac3f50861202e04a827103e6202aa09d3072651504614d81f32617))) (q (ReplayFast.packedGroup 6 0x167c3b356f78f66218c21e56498e3a0cf4b2456f5824a13fab79c30712b54a0e38d9282ade34dac17e56efa7160b2ab6fd6df2ddb1c6c39b56eb80e601bc26b853eadd31e4446656e1adc201bc03696e79eea055479f56e3a0665b8c794806f00da5b960a68f3eadc701bc81996e180da3d4a819d03302a605648115033a066053c83656df8ad247f29d2d3a5047d5b760128019026147f606b80c5099945a606980c522cf0de40f6515da3fa459c8ae865122d147f68fe91ef0ca647c28fec6550cb247f2b6dc0d501a601c403783310e3a0cdcb2482ef07715b661c288d12daf0f0cb6ac857120d294e2d78173033d2496529892503b228ca33ac07300e21ad433a56d3ad82250ab68c6af0d995b3e1b883e6ad9b245c9a0891cad9716bc3ae56c9ac724962b63c07300de01b48478f7302a643c2933c71724cd5b1611796c3802a1112b60c07300e25afe30f8672ad7b48ec00f8244ad771a24345866ea9d706b4a7556b9a5aa04fab5bc29d045d1e6e3cd823aa53306c40d99298ad6b0bbc1b98368ad6716bc0d256b187da114421e56af83e25ab6155823aad57550c0985685809e5a1223bc05508ed5aa625f844cad4f1e1ca5456a581b6032c0f656a38d7e5a86313866ead3f0fdc245569d820e0592b4dc7230efd5a6615080e7263116362c69208ad2f4acc12256958af605a29cbc1bb055a4e5a9c1c1b127055a4e03381b926895a461e783d906cd5a3e27084030df15a362c79232ad170a8c11f5689836e0502b43c1b102160534a27568581de0222b41c65903ee08ec404884d0d49280e50186a4ad030764a8f8732935b1744a0494b10f12157c5119621135a4fc419384d70e0e14e4287922d0cc21be2b3fc16106a556761b8959cacfb01c4123802d01bd59ee46f88b70c7159e61b8875cacef1ad438f877caceb1c3439656738d36125ab38c4d72cdf1ca437c56658d2e5992929c79724a559b6028808a886b104c21a84fb0dba1b8431f936b05fd10d6443888b117620b421a566b8dbe0c02b34c6d30daa58f2b19c723073e58cab33c4df0b2656142a15665882219fc31c5663838256eab30c70b0e5913c636e84f10c7d597e30f864490ff19ec30c86970c72125c43f88bcaaff191c32280612afd597631082610d1d127e46c887d093d596e3948538acb3167c2dd857cacaf107c2138036a7b300749ec5655870a0f12a43c09f013a521a4bfc70112fd594e7af914508aa451ab28c61f2c9f111c33946e3a4921b8ab26c7192c931e4439c561d91a654a693a82fca7c3231c36c84f8a5a74b4c03e46e38dc6258241ac71f1069246e3ca86cc8dc71b8c4c9891b155f1e44543c71b0e712a0e30c86fd242d2a0617c86f8940f56fc2f849158ace48da371c9150dc526b626b85d10e4214f2371c99b125e2a0c50382e90e1e1bec3a2893f0aa226b42ce85af14de2a64268809f013a51d43498aaf0c2e105437189b1911213da4d6c37912430264015801b013604c40d14915922a24844cdc5b506f25922490c9210b3a16942cf93e1150124862f28745135a24842a4899a9243027c04e89210d3251d4543499b83a6266c45885f6935b0de4a5f49a78d3a1d924cfc6ad0d99266e37d874511ce23d4901961c922b267c48a899b134d24ce2d5893293371c3c1bc892f136215242d2928511be239c44188b12a5226b248ac99f0b6a245437d809901360de449781a31362048490f899b2c97237c4129258ac931c1ca99564785fe591641688e9250926b604c809b0342066c2d78121138a26b2b21c09900360274016822b0529590604c809d0525559e2b5850ea6d722ec414524986ee4daa530c2e105fd24be1bc8099013624ba3e6c7250f99288e2d89566943f129c3e74a03914e4d1248dc91b068927fe4c38679131925fe924934092f3237c41293409267027c04d85cb0b2d24be2d981eb0341248637d893313fe2a0c9a6921e92371e441bc94bf03d6246c4ac8379297e07ac1ed87910e064a2404c802b0036027404d8131034616742d7829312f20b844978921143e288c09282ff2c7227ca497ca03125e25fa501d25912ea0494488492f8e861c044168a03125e04945309641134d24be4168743125e2454b20c69b0e9d280e488882b111225d44f9c54b138b134427c491b813200ac00d809b13e6246c4e28a0705c6590417f882b1112590c09889ff0346152c2d285af09f2134450156438e064a22b20c0990136048409281a30b6a27fab1fc09f013616b4b1b563d89f258ee17f9639905a222aa5fc0990056006c04d94bf033558de26c8598ac6b026404e8294ac671e2c3c0563191b222ec31c54f5894653d2b17c61f0df158b600d802d04554dae04c809d26d558ae3a288c6ac53027c04e94a0ac4f1c3cb135277a4ee240ab12d6250619582e416960aac4f0c3494296258f5e23a2b11c88911ce480ab10c5d10c29587604f809d0d325872b0fc5bb0afd4f8604f809b27c15876a3a8a0cac371c3c17482ff28060c32b0cc70f05d20dfc94c5617805603340a556159196240ab09c37705ae0fa2a9dd53b11a55846abc84f6ac1f1d6c1f4560d8df61cb446f88b7118e1b5c31d560b91d21cbab04c2b7040e091ab03c4610c6e2f3ab02d3872c074b5409c5601856257e2affc05b015957f65f38bd708222f22106c20d041e1be2afdc0950536) (q (ReplayFast.packedGroup 6 0x1452306c4531eb90d661ac91eb00e601b43068f711ee518361ac8f6700e601b479685b31e3e3cbc30691949e3f16cc78f505d80e601c439286729e3f47ac1ac8f671e5a3c7c81ac60d0eb93cb6036802500321c1c0988e3a9e3f3c7c0368453220e3cb278fc06d2e723cd21acd0350082118478f8f6706b245642f2860f22d206bc82e806f00e6423c074909ca0bb183430380731e1241748cac75d220f441cb6e516980e644028acc44f206a118478f91eb1ece0d6403991ad00e641742db91590ac65b728acd73f00e601bca2f50a1860e23aa84ec1531efd415e3928542a0ab1c844a640a784f2029a81ac07323d63c7c82a806f213a3bec81a890d02a6456487d503580e647ac78f8f6700de427430790fb02a62432813c67d0cfe251cb2f89429e3f415c78f845523d63d9c037860f2142409c0a99034a1433d9cb9c90579e3e116c22a91eb00de415c8b48153214145a6b9f90fd22b306448b44f1f86b247ac22a845b25ba06e4254890900e601c403191591556465436497111e3e477aa2fc5710a0614242a197010e520d0a96ec06f214147ae7b3844f0052006406b80c52b4613328edc06f00da06bc0dc8f3687bb0f74a5951d790ca475643a84808f5b1eb439951c980e601bc37986ed0a85441e2b6972ea0b3034c012837524113e3641683029f071bdc37885429ecf0d647a7c5b72b8d3c1e95682fe955703ac14e89b791664b6c3d9800300f1180630091d508c6475a300c45f20b10d662278aab2e425cec3008f0708aa11644db8359089e115422c89b71e9e116c3c9875d031e01c403780271ece44e48839163216a00fc074815300f21ecc97586c923f61964b5749b7936e17e48ed4f6383ee08ba1accaab2e425cec30087931e0e11647b1818f0c2a116c06a80d300e601c4037971d220e458c85a91a101d2054c0d588eb053a4e9c18291d12e0e0f241d9877b06b247ec8c284ab2d053dfea2f80789edb4dac3204f63889e115422c95511e9f5d0477e4f0795565c84b9d86011e9e1e4c069807300e201bc2fc86031ec646e4853915b21fe3c1c0748153035647ac3ae8f6d23320a7447593a7060a47241e494230d993db603980271ece44bc01f807300e2456c03c87b325d61b248f686532d5d1ffe15187fe9ecf0a2446b4f63ae425cec3008f4f0c063d8cb63890c9ec7180423197212e763d3c30185f90f2601cc037910121563c24074815303563d8c3ae806f00e642ac038915f1ece5ca48e54f6787925c1c7c383409ec701bc03990ab00e2457c18288eb233601cc78480d5018a52341eb94ba9e9f01cc8f4846323dd3c9e47e934a936f00a400c850d08591806b90973b2b8e01cc038806d0c02180c4db8f731ebe3dd4b7084570ba224544a689490e164d2c2a688dd12624814b9387631e3f19644a349b7ae422aacb9d95c7089e01cc0368029003226dc78f845708ba3dec217806d00e63934918860125ba191cabe898f0c3e19f44c44f1f936e113c30085f900e601b47a78f272e8a5d2479084511e3d3c9e03697412e923c9a7a7c07100da3d8c4db807300da3da47c1844f2e8248c4048860300de01b40318f491eba05540d580e51e9e1b247c682ab095619647b34f4f80da3db403686031eba03940378f4902aa06147a785c724453da6039806d1f0611447bf4f67a5b65cd40098444936f01cc0368f8120ce01b42fc8601089e393cba48f25005200642178f890bf21804ba5837b00da17e4300974b1c9e035406289b72e860b747b449b780e201b47b080731f02195406a8027136e09cc7b3837504d926deb8a89b6ae9701b4727875cae930064afb875cae8f4cbc11d574580e601b47278e4d08a2392a9f5c4d72b194b7601393ea9ed301cc0368f689f0f1c5c93c4f4f80e201bc03684571e923d8c7ae8f871e9e0a740d5809709464b72ba1c07300da48c41eb8f699eda3da422b8f6aae8300a400c87070e0a10c2b9fc02500321c1c098573d82e60bbc1b449c58b422712b9dcaab2e725c82b22d64524b15ce62af96dc9ee33ddc2298f70a0cf3df42298f88a0b311848f54ab591be2ac64128a6095572ac4b69806d00e63cbc82d905d08c641642fd96df156a19f45554ab1889e035c0628ab108b6116483190670bf61332b9bd6df1e671c6c2b3878f24f12ac603697371e652aae33f8ab12e2a2aaab9bc06d2e6e115c79a573780da3cc42fd972083f307ec0fc87a4ae6b21a498b924d2632002c99456d38bca5c82958c949250a4ac43998709128e19fcb6957338c3e191ab98c6f30dda14fab97c37906915cb61bb9532ae57186431c572985524e9ab93c7252dd55c963ca9678a2d35c7c8b49532ae4720941815721889e47f2b8fc0d3018a07b2b8ed71d08c611648dd571da372116c8e151ada35a118422a91baa35b46b422d91b2ae3745bc139918aae334cac03c57178e0a1d7281bc07300de41c40a79036ae2b1c94b6057138e161d8ab88c7250c4e19da33ac71f0ce95c3e1c092aeae1b0dd41dc447f87e211fab85c1b125b95c1e06a80d32e0d5c2639096eaae0f0f241dd49b99372279410c8abcae0b237cb81c82505f9592eb258732ae031e5493756ff81a603140f696e2a8e70294a398128adb7499cb6d56fd8b4a17c2a79c015000a53cab7dc78d150d294e1ba8a528833106442e87b4adc701bc03696e2adf3) (ReplayFast.packedGroup 6 0x472448486488beb168426884f683f3113c031828906b2048406b80c503f217d40a78a8914461332544c029003210c4b8a807100da3cbc54486550c123d42544ca89024a278a797c06d0c123d722fac0630bea159cb6f45f5889e00a400c842d03f2018c2a28359020a01cc03785070a023dc449d92b111be239c41c88b10bea17dc2db81b91e42167c2a187dd126a1ca439087e92a4e24644a68165123b236c48e41f9ada607e2484c21106ea5b320fcc359029a018c49d856706b2053449d844f0356101c0318545020a0a24014801912923dc4218893126521f944548f2f12124a1425485c111be168426881f89e5f1c2438696c1128d2426227806306b205344a48f71126200a400c84311e5e24240d584070a8a0414144807300e24a1446f88e511ba220c43892051efa253494787630d3a12ac156971125b6251c074865108cd3df6039806f0e421744b6085432cce133c49a85a109ed3dc67b083589ed71d8c90392849ed307c4b5b4f618242288a7abc7ab0e653d3eadf85f69e871ab4b884f258dd21b942a14f1983563daa1afc2250c91009e0498091012a035403680270ffa3c6478d835f06f609b23fec0192bed1f6e0ef81ab020a4d62306c3052b4d182e036860d1ead08ce0d581050fb63c848ee41f9910613da031d72106b208cc0a7828908aa00f422c8105024201c4031860b12123d3c3fe8a230ba2171c498894d126a1bfc26887410b4213dc44088950afa15fc25183f103624ca43ee87e50fd21e7443684450e2218740fc87a521ca0bac9fb47fd8512116c22c91f8851b01bc039854101ae034cab897090bc508ce1ac823305120544090844f0ffa288c847828c8ffb24ecb6f8553129110ee090819a851b115c7b4423386b20a24090844f00da0a34119843b0946251c7c2972721c624c47be840f125508ce146806d06b204843058f5b1c9e01c47b082330512113c06b80c51e4a0c141838f791f12114c7be87fd099a537c0cd83c91e853dae07692da9e4b24240d5806d1c9e041422780631ed64c040728f711e493dae038806d1ec20a741558f6b0d923e2a305c44f01ae031430584cca0cf1e1c3ae4855916221527b8c7fd20cd0a360368359089e034c062814d1eb60a3430581ec851b07ac8fe423386b201b4119828d1ee2053c0a88f749ee30a34144806f00da3cfc22c9090851b08cc1ac8121051a5b8a478c1eb2dc508ce144806d11e208cc7b848f186b2048422780d7018a00a400c90988ffb035c0628019099a57dc3c98f2f0eb908ce144844f01ae0314039845b046603a4b8e840b21ed18063fe821e846708cc1ac803d00f108ce22780d7018a01cc8d6971d08161ecc97c87b506b200f414484590242113c038806f00c6242430090f32122452c87188f1035604148df84a307e208ca82cc1ab206f0414994423384661e72300c44f01ae031426687b90fee01bc2f285fb0c0241b48498f7b835e077a300c3590f664be4082860121ea3c860dc93288c0341641ac4233846622ca144cf7b05110a36227860885133c84039971d051a3c841ac807305123dec300919908c6466a300cf7b0c020a341ac8f21206e053c0758121089e035c062807300e2018c87190e708c6457c8f2829d258e1eccade907123dd439e0a780eb01ae0314039807100c6456c8f0829d258e1eccade907123d1438e01480192157488c853d571085942662668a23085941c60dc95eaa06f01cc03790a708c642aa7bdc44f0c120a3278fc279014539fe0dc81388c030a347908073089e182430046118b6a3c7a305c6032b8d182606b80c50817183c2664289881601cc090844f01ae031401480190c1218042669499085a10bc30585110de6191c1448f588c130f6cb8f86090c21242e0db97288c230f6c06a971f0c221d741bd95f08817113c03997411ef510262308efa851b3c841ac80731cfe102c875840912160a3488080731d36113c06b80c508c643fc7e6cf810999242e062801901591026039806f20e2041403890e3024240dc01e844f00c600a400c8fcd0122038c48587c3014602941378f5921b24e3c0f887b50f3a4b3c204812921f613a4216490b80e63f340718121206e00f4b8c440b86b239fc790807300de41c40828121206e01c487192c70f661ed496787c101d600f42278063025213a484790fb081e102c05291951f9a439c9b990d9121657ca847c029003210b2834c4e90251416608294189e870354069835b076539fe06a80d300e601bc0138f43035606a40d681af211e41a484c90a91cfe41641e4835b0b1e0ee43bd837b04da1a4273fcf43035601bc03981af215239fc91897209e87113c06b80c51e8613327bdcefb08c23c227a1cf7b1e8540d608294129f03181c81a4f7b9e420d640ac80e9007a5c643fa4f598032512a7a1c5e51e420d640ac80e903bd3c86039806d06b201bc00c8e4d1e8604147bd8f8122b23d640a681ab26524c1c3fa97210c0e477c0728f212bee40d28efc5e500da01cc0378f43035605340ef5195812a07dc3ce5169808603940525159889e035c06284cd00e601b47bd860f1f013dee227915909d200a400c807300da13d42168f7aa2b301b4039806f1e8605442a281211262441e2da9556a13b010c0944f6782521f5c3f54f2f805200642d8842c9e5b010c072947286b30d64b904f1f89ae)))) (q (q (ReplayFast.packedGroup 6 0x5e82bdec2192f770b8417e544b8b5e0dd4a254f8d9f1a1d3abdcc3712b210d7e01a802106bd5ede36682b12f6b040416e57b38b2a1ba43ae557baaf61d3a201c37105de0e4c1b4435f88060fdc1af57b185860a3abd7c5492ebd59d633c9674aebf59a4baf52118ffa4844b3056adaada5ab2a98d5310bed5eb627381770b2913c627884f6af5719e439757a9905620b4444874f0db213f2bd3c4152f4b1a5c30557a387521c8c3c057a18e025422bcfc2ef074e0d9a925d24b0c753f0617097049f6f02440498fc91f825d5404980911316582432c8fb6af3b1c9437c51efa3de1502bcdc67d18015e6604f84dd0a1e14441fb812d006d5e5ebca8dd90ab22d4abcac5530aae2cd2bc9c0db07755e46369928eaf1f1c8437c578d86ee5642672c6fb0dfa3392bc5c37f2dc159de3c29676af13009c52d4a59804e2962519c02714655e1e1c296e0af0b1bec38089e490ab071c1dc43c790aa0f1abc1c12105fd0c061708300af03049417f577f82c2540abbec3491d4d5dee38983850ec95de60b081a2aeef1b44396577581fe0682bb9c89d120a1d8abb8c78b0ef95dbe3928676aedb159c38d8538a5174a2ca37576b87024d2c93d946ea4ff49fca815769911222f2956d259255a4d2a90cd2192a055d9e38f8676aecb0fdc3225763841e080432356ddadba240abb0d28d0ec95d7e942962191be20944419620aebb1b8427c575b8a8a58f2bacd7050e655b063a096c0aeaf237c39957558c3e5d42abcd57909f95d4e38d85690a715d4638c866eae9f49d4181574d8296150aba5c03705ee5d2627186f8ae8b1c5cb53527d89a249f4a815743822a150293ed27d09ed5d0627181472abd5ceeab688deae731bcc0a3811eae5f138c08f57218cfe3c9ab8ec02104555c662a484feae2b0b5414b55918e065642a85d50b25164d02b83c8fd25092ad655a9202adc3547c90156dd91c24d2ab69c6fb0dfe3352b66c1bd01bd5b0646388df26954c1603393049ee319547b856bd8702238ab56c8df2cc1273e01389cead33151c2a48de0ad2b1c6c37c568b91be1cb2b41c4ff2c720c0ab40c46f2e2159de38b8780ace30e2446d9667a6ba1d92b10c4f90dc20bfaa89c7452a25584e3a0870b2a1157ce9a68732abdb151c2a48cba961f15242a58b0e8877074c21d55e98aae5a02acdc7132b3551fe072947ea8af06bca2b480d83662032305c6790c153c7e0768f1eabc70244b4c487f882221faa7dc0692bd14ec607493b0a9af0724a6b54ed837253b29b2c2a529f54c6e1549364a4b703ac92d509d8e824c6a847c099211d029e083909c808b011405355cb85625af24f9c5a113e5570e0da9694ab7f1c1cb3855bd895657b2abec2b32bc5559e3c49620aa83167caa0536f82b24dba12bc2a504ad4a7e076929eaa7b129c241552789464952922c1bb248923fe03588fe91f300ec47c43b78df60edaa6ec5b12acd49062d69240a33708248cd4f3d83923cf2146ca23051952f63ca9612935b1c844d654bb857e570aa59c38511a1508e0e79422a93316bca9354978b4254f290fc6fb243d47a63c591e88b1b07242c64f878f0a3e1a48ac78f122951ce3c39676a5031e149405215856e4852a2fc6590f35512e0b994198b2a1bdc1b653e98ac252f29bec093012a542a9acc4c125bb0aec06f52c78e82236295fc7410e862aa2958c21904fd49060b98f84a42f07fc12251f985de0cca8f7d65b27e147ae2b584d92b1947a61cf969aa3bf0ac412551dd80620074115486790ce000400794dca3b71c84a4b51ad86ea0d9a8cdc315049146560ff8248a2bf1bd4339515b82a65ca28acc0eb0f35440637b8336a1ff0f3cae550fd87b63cea87dc3ed088143de13893e88f3753cc3cd50eb8982073c3bd85e2a1cf07dcb4550e58bae5492871c7890f0142e6393861f0cdd42663948533066d424e20a8413178d3d4601d8f508b1b04742c6508f80da03bc92050718fc204fa813c4792d093e2e0f882a9047108a610082289f1316ac7c2c4d90b293dfe37c940d1efb18ac01b4f718e164afc3b14f59877a0eec1b8836c9ea3038c9da80789e8f04742c892089e7b12e42c785e29e7703f40f682dd1e7316cc1bd95509e6f00841fb96aa9e5f043418b814a9e2f1c943374a8984ce0a3a49dc2b1048d24269be81688ffb1a5c31c460b8e1a1864b3d872e8c13169c24c435985c2485a144c6190cf21cbc46f88b711aa1d1c31c41f992761524b6f894880c71964b56402780de0a24031802703f2116422d90b483f301bc0368f4508ae3d22013d72100c60a241ac802708b617ec307806f03f218240d790b88c1301bc83a41f988b6183c037907502b203a401e85e51efd009e037806d00c638f47c087fd004e3c5c037806d00c638f47c0860f0bf63d1c8ed8f3701ca3d241bd806d00c601bc0388f3b051219542548f591e7207c47b4822f1e7a0aac3648f4a80c7018c227860903f1119e30782338e0e1c0c2b841f9889e035c06284cd06b2119c0a7828908b611540fc80630bca17ec87e80e90465119e0fc806306b20a24233814d1212183c30549098242113cb6f86110ae1119e0fc806306b2113c23389092dbe15c2484c1210c2121c62da851488cf018c23385671291119e031854503f2409c39988e510e2237c41283590242288c49884670826250c3828f810bf6) (q (ReplayFast.packedGroup 6 0x52e2c9bd85d0e5964d62d085a91a3964ce2d9993186ea5542c97c2b3077564b61d48834b2570e141e1591b882a646ac94c5d128e5649e10c8b6c83d31e3c2e881e929616496481977ab247171ca4c592186ea647e2d99582a1ff407c13c913a83d316cc2b389150c2a07a487f456f8e3a15bac53d8a711dd6476b6a8764b237104c6e0591987561aec3bf55058f1254143be59178b6a1442c8ac79507cd643e170990f2f41644e2d79724b22316ecc11590f8a8a14440909286ade35bc431d590d8e4a1be47bec6291ef9642634c9908b1ff1bf434c98feb2171344c01c8df11ba225c90298030afd608e3ca88dd11ce481445892af0be20df40e99822ae0f1c2cb83590786ea05ccc839498b2131bf410c88d331a722e493a830305fa048436f98d30a29641e2ec9588b20b1584aab590385c21c4c46559018b4a16ecb0f934911a1602e2dd980b110163fe10c9516aed35da42fa58fd8f0e1ad4a39948b0d9963ee3c3877eb1f3177c3be58f78f0e5a6ac7ac67917f563ce208860aac7358e427e58f18d7649c4c77d83b01bd63b620a84131b7563ae3c698d8b1d3111cb8858e797b6168c5f758e58b6a636abc0c2e12f01638e10c8b78b1c30dd4c4e58df82c2067ac6ec8b9115d636e2b19556ab2b5654947541f80ba507ac6cc71b0ac649e2c6bc6d3119d5d762a5812511a64a1c442975c8e7b15a439e58d58b4a04947c658d3880e18fac68d4b3319f4a34bdd574f84325d3c13f58cd81ee0692c65d29d3193567c17f542b80e650aac63d36b0c7d58de2da81732c6d621e0929886b18b076457c58c381ee0232abad575113563060cf81a1317f015c09858bd824a5a0ac5dc2e12c7562e609297dcb16f19140308224b16b4a149038764b16715546e658b181b61332be6c6ff0a965f32bc7c4e12f1d62be37d9612b15b1e3446658ab89c21be2bbfc47d2efd62a69678864b14f22542bf58a5881e151cc51d2950be96286078989f80b6068ab1dc1252c7627cac4ec5af2b05626e2079610b133595c322589780c24aee95d842cab130db4ac48368b12b0b1c16293c8b127169c2d28cbea7c316942f788ad11064f82c48c8c712021da2c47c5b72931623647288c10cb9621630f9884b11704944f9527386ea49cab27c7252c9d622615f8244b10f0b84943575f8aa25d7ac42c4471e2d620e2db8780b0fb0b841864e0d820e61f26facdf51c1949ce0b5818124e562062a3840f09ee125cc3fc87d110d54fe387953f0be961f60b192f30f4549ae935928481e3067c0d180f1015947e61c991f89c1b38342d3859f1bd138366f585a31c1961ee3699610ac5f1c14b1758799b6e169c6e35517aa2e20b417e86db0daa5422b0fc4d12c3d61de5f4867d179161d62eb9498b0e361c45ab58738a9215342a88b32b0e3152c2a78ddcb0df38642a98dceb0db38642ab8b4eb0d734fc2a38d16b0d30b84387830ab0cf4fc49175863b0c63672c32c70d19d157b6af68cbb19c6151c66a55edb0ca57b42a98cb0b0cb32d42a68cceb0c7154c6c04d2b9a5615346884b5796ae2ce42a38b4c8047026c0119854b0c31694b8c527d8b4249f2c2fd85106cd6176385870f0e1a3512c2dc4b909765f0ac2cc37530920da40e0819eabe71becaf958578b4e167c660584b8b6a612ac2ac36906d60274c285853813602741b554bf818603340f694beb0a30bd417b8036b09f026c04c81a2b09b0f0488250dba1b60f0488b584b86ea610a943c701250d61260cf81a301e207b2a8bc8e92a2d611e34386f8a5a304a496881deb08b1e2c1cc8780b0871c1483358418e16591ac1fd3c32ce560f62ab8553167560ee0f383e6a3f31ca48fc5783899e1b84bc156d7adae1d92c1cc5b5304b135cc125783af061452ba7d74f102960de17783a906d15e8638797a0afcf1d0cbf358358c3e1922be1c7852f8560ce9a59831a426237c36f9702ade31b54b78582f8d2e23d2c16c8e9240560ae34c860ab0431a64c1058298ac64fd2c13c21916e160962b1850eb0470d141f2582184326002c0fc7270c561be2c0ec21916ed336666185a319b1573e37d95cf1a85606e37d9508b03360646c985a31b4960662cf85a71b21544637d9510b02f1bd41b35815a4d24a12c09c2ef2b7d604602f842eb01f03b47b4580d870a60342f685e7078a5b54468580d870a480cbc388dd0bd2602e90288d09eff1c9c7bf58099c5e169c70358078b5a1364c02c06100ba1452c01d2af2a8f0584aa358018e0255eabffc38524415ff638182ef0e3a1be2bfdc701118d1eae3d5872eaff349acb3057f78d32231a4d8c9b111795fd610c8b66afe716842d48cc0afe3229c43557ef848a19da27cc12509f15fb641697e2afd7151c20984f6afd31c34bd057e789a25842bf2c4152ad95f8e36a82fc9beb16842d485a51be95d7e092975eafc3152469d57df8de21bd4337561d8e025872ae5c0f92b955f76b1d84feafb7230c435417582ea0eb42ca86ef0f015f660e9951aafaf1a64beac219267f1864386933eafa70b8438a87a499c3152467057d186fa4aaabe7c7410e165e82be6c1d91e9d5f2e30b82110c8d58be394962eac231bfcb0857c984323f067e09202ae0b5c1494257b386ea05ccbd957c78a9a480abe2c4df0a715f0e38b877caf831c5437e8679269d15be2b78736af571c34bd557bf8a92) (ReplayFast.packedGroup 6 0x620424b86d9278540068b9918d04e640027a7c69b0b4e3d3a8c7d1a523621d848da4e19a31e38642d48e00a073027c81c5113839e0da27fcc7550d993f667ec916b1ff209dc88b4fd99fb209c413c8ff29fb33f641399112983f0e141c08c1eb3bf0e041a959dd8c4255fc8c459db8b4a17dacecd9472cdd61960b89864acdf137cb3759d7a7c6165ace3c0dd338d675615782b50d1d674e31097330d5a576c34759d18e5233d2c58c0c731616706ce09514a3131884ce84ffda3123ff413c911ab3a3191ccc5996eb0ef61ccc3b52df81b24b7ace7d37133496736cd299cbb3924dc2b09c6fb0d36584ace4c6213315671e06582dcb36f1c141bc99490f2a0de438292890f2a0de438299b70eb96706cd199c720e562de37a8203316d66dece081e70f2a66dccde59c78d6212bcaa559c18f2a0de438299c105ae52f41f38621068a0c7418983f90df167160e281150295670e0e39208b3835454a7e95c50b5e6704a8a83790f2a65cc0cd94fd2412071c1f395db334953f601894fcb38300a4cde59bf8e1654dc46e920525361d92cdec6210b5e66eea8a99a533734dc4cc5c0610c8940e61fb8036a05312bc2454f458a92662a798cf4520723cc40a99028b34b188434786930d6241ce1af848a9eb70b5c14b4b1f8a922c7a7a2cf5b1e8a05648394f5b829a053c7ad5973b2e61e541bc870525126694325805b30dd6696cb983790e0a6524cb98795336a16bccd280a9336f0b5ccb859a580b2089431299a4b36b1e541bc9716b367100424559a5a6e601641128035334a1a4acd8c6210d8d34ae69585531a2d209e41382fc8af320e446a857906a55b4e38096d2b35f0af412359ad897a1132aacc7132ab166ae6be837f1a8d66a61c083c4b34f4a349a059a5815a032c24559a38c42552c3498201330166861a78ad8b2e71884cb98644b33f188c3225403af76500caac599d82da1652ccdc37502e656fcac45999825a61660b79858b32f1ab4aa54d179a1a34442a48d16b2e365c436656258e165894a9b5995977e16ec5de5953b2a6414acc9c727328e1be2683ccfb1a0d66461c08ceeb31f00f403d598d89b2272acabd95717ca662e2a98d58a24f4644893827122f136866d083811ae1662619b81190df1661e0e78540b30b032406383b8a23f463488f827122e5660e3949748b2e765cccbe59818d2665fe359826cb2df188434993710c8d651e178996eae8301c406a9946a5235d0494895beb2fb016ca0b597b862e1be2cbccc5718f6151c63659778a52147437c597589be272acb9d515050e190c363c6c70d1d65c625a84ccb2df0bcc01b596d89661332cb5c02712d165a615f8246b2cf658c59785571b8d658e2a88549166562d638598b4b16746148e8834f21a53dae3858f6a955701a4555587183b2169c2fb528ba5166122683cd550712341a5abd87116ae62cc70b58cf82e216629aec381251e4d741aa586f885a188c323518f8b4a169c6f94adb86f61ac435686c70d120994130809d049e00a4310826f30de191caed8287315a191c10887053292463cc6786450846658ccb289c7178a2efc2ab8adab2cb2e245878b84b2c72ecccb0cad90aae2eb2cadd4ef0a81463e32292250c8a091c8c7922d069211cc800918d237e452c8dc8f7501ce195401d94f4a31f091c32287053292656ccb08349229e48b48c7829d00d2400c07391c1012e46ec26484a301be069c95b59618a8a034c2f195c6b2b7656c322595facae657639484e305e61be2cadc34908e6470ac37c70506f661bc2da86c50eb965662da84dd006e04b4288586f8e0a0decca486b10d8e00a431086450c8e0a1cc3759578a9a15246ae586fa4c661ae26680c701fe4824ae2819a9bcf379ccab986ea73343ac2f181cd2731618e6b88d69081e3582b33c3812cce0d52a89c7012a2534c6c358d309b17618c6c58da10a8e36b2c31d8630a9a15246c24de79bce388c2a38e32b2af15342a48ddeb2a7654c84d595587020d42ca9c14f1ef1219e0358866b2a3017c0984d4d9a9a0e246804cfb870a0e0467d594f8292557aca5c8331205044e08881130df1633e5ff8aed0aae302a9f0c6ff27c14a2e0e1819e9433273cbc480271466271c50c4cf586920cca4f1d2090335272e2d78592880b138420249c7a6820e04945495b85c60b8467a46c78d3a00a41bd86210e0a1a4c04f84bb3296191432383f700c2084411086ad0d66091c4e5848b0b5e1d74363829312b602a401b80df02e2139c2ec859492b7271c4ad8349328d26564bc934a92b726544b1895b13bf633cbbd49cbab0616bc24549c793be271c4f589cb13c60e04af2890710ae0f140ec8916b29b05240e8480d83ee2032ca5c37b0e0a65262d99550b28f01bc06983b9066161962738594aecb153466b54198e5e4d2cc3246578cae1e92014c37b0c42099c34780292eca05cc2d7941906d60b043bd81cf29215d9631082670d1e1a4c25d9765091564061c29900adbb5b74b895945a6661fc2c89c0a9052500a6382991304ce1884349868f0976650c1bd809f091600a4a47836b02d61acc06f548f872a523a929c5b324a5650e1bd80a905aa0a4aca0d9410a9a15445785941989a156457a58a789a21684c53593f8e4a19c27b6cf6d05f964f629f94ad0a7160ce10c9832b2770d2419859398192031c1dd54b9829e))) (q (ReplayFast.packedGroup 6 0x3d72cf1c07100de1bd43768336b3bb20943a282e30f4a231c2ce9782ab6356c403e59cf85d20dfc18559c18d5e66dacdec6af2a9566de3ca82d70d9966ae039807100de1c9c50c999f8dea0ceaa87c3732a1d6666a8c8267302d665e3359968b23307c44038f8a9e3f010c78f54d78966535a9b2c1b326c941660a69058b0cb1e1cc8c508f839e423a544c373151101160738044a8530394a144f618b563d82ac3c5af30c93cde2d6958699cb1c04672440188023cda1acc70106b1504e0a89412a6d30ab49b442898dfa0a2250fc097143d4c060339300a53306a494c5449854651229afc09326bd5cd60339734b32b012422b83ed0c6e13d420d53158cb24c5403157f7900a1ee403c800504755c2e049970aab271bf4bfb42d58bde564c94742cf85aa0b3c06f58c98b46234a4d6c5b11359577e07f933aaa3f547c39755218d7254821d1c2b52bbd0e861d183a101bd413ec6499a89eeb413c7ba814f212123f647e9660b2e716ec468571581525c52cb7c055011562ae34792150ced625e04d809f0b3161e60a38336b0ef651ccc1586f863a1be2c35c6f72ab9618e1718381104d616637786f1023d008e1ba809b013a03340679491004560f607780ac99b3615c66c4d9b8c461084322443b887636442d48d9a9a6316bc69857e7b0de192a49fc5a12fcd24a649f85530aae24a249fc93f0ab22952bf9c6f50dda0cd2bc4c7e90f695d8633486f8adcb0de40f594dead7b134427e56a58b6e18529a3c1cf077134c64e5859929b2072406f4d2bb0f216942d48dba95b712bc2664a198e4e19ca4f1d8512d491b1e6958d3086bf0d7c1bd870532920d7c9a38adb0c960844cdb89e31432188412786c693c70d7c1bd8adb0c960884cdb89e3297e088c2da84dd0a2a04b4ccf803695b70d7c1bd8705329266dc1af837b13c652fccb5835f32e60dec2da84212ce610a4cdb8037025a068c0b8922315b55a962da9999006d59ce31282210c8d4a4630f957f332d278e1af997306f666dc4f195150e0a4a44ca496a527bd55de0de9208a52306940d0810f2b89278ecdb835f32e64d1c2d785b313c64a4456d8485006661aa4f1c64b24c665444f1969f15b5278e06d96a513c536d6cd58db4aa1307040cd53c3806e05bcc2a534780520d7a956d8b10bc54a462d7902915b543be39498aa95b72b6caa5435f86be597cb99861f00c2673a839c3812ec24d0267dc5571bd5307e2db957707890d7e382835f0f26307c2a299bd19f665240bfc5c71ec205fc30a4f618b8e549267dc7052ce60d7a46bd7f3199a168c65f443b8b42168c6c7435f983e0d7c605983d17fd0d7e1af99b7183e1514cde997311ae33ecac38d8b2bda10ec26f99790e821884324821133465af423e8d7730c6665221dcd8b2bda61dc9a588df11d220e442b843b32ad33ee46b835f336e307c2a299bd0e0a1884a84963f09b255c4210842902420d240458f61030a063c2cc85952b0a16dc8398a59178a67641da8cfb234e3dbc877815f08b22ce2839c6210c8e08449b8868f0d3a5c4c4808825060640ce5c0855317113d8646b9509085266f4cb784872b0a307c2a2842109b258fc31099731ec24f7c0d04f619e7a571c29d92913389235ece0835fb37a66dccb9835f02e63d821afc62106ea06840d1835f0c92498446b435f80be65bc1af842d2e3e61627b0d9b7337a1884322950908526164cb780d720e5307e3828c1f32664f0c7b04ffda0663d4cb728f289f134d1c1e1443ba55a0b8ccd4843b33bd3d867c48c0b33ba307cbc484d91f121c14ca483750c423d8432398b704221be4384928511be20947fe934119d219f465e4ffd9af619f46b14f61b3ba307c7c4870532920dd45c8873311be20945da8f6124b13e26cee9973336e66f460f97890e0a65241ba98971f122e3c10884d90c422f14b5e8bb29f1318843828649084210a45bb8b8f14b22f145d982e30702301c3888ffd078621444278839240a3e24cef4ffdac7e0b0c7fe4f89a51e05842db8f88b12f18843228c1f0e0a65241ba996b33ba5e24b1f862108525454cd19371090e1a3c34e86b31ed6132c2db80df02da3e22bc4c7052ce765241ba99c0aa131884c4b8646a9ab09c41e14c1f8c42191460f99b733ba5e24cde842930b259cc6058b7909b258fc31097890e0a191c10894fd316e5354384928511be20945ff950919964d046b555098df61a6c2d395172a121d1464f5673ace6677226dc42109b61452ce7d371334b1ab4347583f84e251ba60fc6210c8a307c8c4840708fa2ddc5fe8741171e1c04c1f8bdead7b0e044e396bd2682093c0b088230d1e1654902869d0b6e1da2ccacc9d1ad21c04c1fc69b0b4e60fa7fed9d906920ed47fe56738852665260fc6210c8a66dca9b99bd33ba59cc60f842911ba48143108705332a191cc5b93710d1e1a74c5a977b070259bc5c95995b39e5452b39d96b30b1307e20399b733ba307ca9b88df2ce611f4aa5869d1ed616dccc69994ace72efc43d8bb90b4e59cac2cc42908420dd4cb7809f30b26144cd2817306d9307e31086450c4210a45b38647316e4dc4ce7868f0d3a3dacc5a85b72896307acf0c24f28dd307eadf8c1eb0b3027c135985132b240e42859858ae931c94ba453c38c421ab43479215327d46c604d809d06d946363aa81a48877058421d51738b4a) (q (ReplayFast.packedGroup 6 0x687e38385ad0eb96876be1948b25015c4e2dd9712b437010c07280a30d3645a2968c10503564b42a57c5b5295d60f6027983cb4330164a0b553f8a9254fad0bca230b62157cd0ac05f0a1d684e1c482e906a1669631399a4b423015ca0b5a0f8d5a5392d06c09d0576577a8d3d1a70caa450a6a9c2a9047934166d98d5307123412a2fc4ab28bd106602083ef091e1064c6bc0e300f94a8e900837f25451d8e2dd9205112a635c3b15a0b88221ff2b6ad6d52ca968263c7856d24f1681e0108088a62b3e847cb8fa3095607c41f6845126292b06601981d171d26f656089bd043227a2b73d6e702be054c84843218496091c19092b2b40b042c0b25a0386f20682d00c20d04d967fe25c969eb3fb0fec21759fb841a49b2164d38b059167e61f884a3087d67de01d807ab3e30074cf8435385d20d4acfac821253d67ce04a80931f715c663219718b3e300cc21752fd9f3e3e3c7c88f9725fa3e62cf7c14d1f3967b614d82cca99b03eca6659eb80a6191411559e986f6647acf3c0f733cb06fc0f65229839a48a2ccdc207056e0912c8ad21700a6032491d5911b09206fc0cf590f80a204c2c83c0f703d9634632996af101223143405883aa0210fcc18c00f002a08babf8d7f10d495b1e25685ee861f019c034830ea8cf0c3cb63806728cd608e15f824ab02b0dc42ca859909720fdca479854af1316b487256f1af121b44b785789b0621cbabc2c0eb2dde01f2b96c6b50cdd4f4603093d104595c66030822c8e7b1c6c39e56f38c521124339560d8dfa583436886cf24955b1e185830f036e4ca2b0ad615251d2bde25c848a95eb1bdc378853c9147228c57b854915e9319e6368c7b0a962bf2451c5570aa2319a2e0c5c102ca1fa4451567f8c4e19c2a57c4dd0a1d500e25786b10d194e6e2448592a51b19ac23d527786ee0b5cc8a526980c240e28fec5d732e945663899402a1eb0a748ac505b8e2649dc4685055a9de12c429c404d87de01343d1505180ca4e6a4a9c09d01320a444a95047807a041c07481652f1201ea822c1b9206d3e1625496b082571f74967812a9ee303ec03681cf0fbd3c1e04e82b701bd2b2e25183f108792b2622f848f295d2b0e136820f0d192aee2f581af27611f5601e87d495630f541e5875c954f06e40a04a7588f203ec2fd996c94cb18843474a4594ca2142521c6af0d1d28ce2d68f849423452c18391a893070df4c41492581d601f2324c6491285248e3dc807a923b189ca8c47098dee0da22f6c5a52f5d0a36558890081af1c6c4bd870901ae155c14689230e4225ec38480d70aae151437687292b8e16dc4a68919070a52cc4838857122e24742f683c4923b0e14c688f2711f6084431a86471305035e146897b124a035c0ec89488caf4a3492c40d7851a249437880d701a61c8456786570b6e178c3949907142228a4a5996d533511de637886ef02e655141ba87788e130a3448e89252dbe035406986570a421ca43908a11159e0eec1c283412351195e38487290e4a1c84ae38a591592158432b49258e36290a48ec28d004a006439589250b6e24744918a330e52571c2b0834302625bfa48ec92512f6247452289350b764152522c7290e1225ec94288e910ae1cac14680d3018a01c403781d9253a07b41a190e12de641b248ec5af0e1225ec94288df107224942db86ef0b2a058453a81d9148a1bbc3909545123a253253ac9250e124a144748857078a0df42db938d0dde16dcaa28709250a23a442b83c514ea5e1c1bf8a2e94eb1bbc2db95450e52284c1c089ee94830ba4b3f49eb8b4e231a492c72912f627ac1468a75004e031406981ed0e5601c4012801906865b1cb7181310e4a2a9c0ec8925148215844fbc9f722952a9e87a852121e529d64f5828d12465c1c1c28a458e5224624f5c72b051a1ca41a189eb2dfe41524f5c7210032009409881210e1225ec146928511be209437686f101a627ac522999b14e92a8e0b98a9d86ea0da2522ca45129a2a9c94281d90b3e49a253ad259145d29c623e868c94cb20e45044a0faf4a250a504c2e306a527de32c8f7093ab03a40ee932d00f5273e0b088da936716d4937428d8e3629944d989e50e361ca450882e112f61c84567874101ae034c52c85612b8e0a3453b85e30242169c79b8423157a1a5c94349b394ca1c6c39087250e521bbc4bd80d701a6273c01389b31596283c52b87410ac2571c53a85e30b4e3cdc2d6842315761a5cc8749b394ca1c6c3948721139e47f44bd87210e52035c06985612b8e0a342f181211e6e101c21189d505c226cc5388f072f5526ce2d686e50dde169cbd28ac30e82643c34d972d136527564fb97a51411273e4bd89eb1382245c2ab921f139e1584ae389d50b6e169c1bc982294fb16942a4981494cb035c39080d314ca571ccf285e294cb1c8439287290e361c242908a651592195e4f28a1105c225ec5678a8d2f0a01cc038802500322524098812514fa195ca4c8aa28caf04943a085bb31161344823905b0cae220253eca11159e0354069807300e228a41de92590712208c8229051240a1964af24a6592aa1c242a2897b250a1c6c390872906f2679453288df110629f4549988b129929f62cf991094cb1c242a2928511be220c3768a7d0b4a24d40929719080e191454e841514c967961bc86e50b5e54ca7aec14f029a) (ReplayFast.packedGroup 6 0x1c0c16b83491e8a68ee2308eeaaffb12b497b4f4585ae46c4781c7030692391a730c7050e0e10ac73e47f98e061fe41a48e788ff31c0c383815306923a54773860f0ae1087e92687b90fc6229c3ee87f9089e09bc23197fd1cc20a141458f451d923ab477e803f03e61b2428f8079043e3c0c77f80e90cf64da474c81c11de15ff63ee87c101c64e22730c7050e0e10ac73057cd8c9a1a928d8c44f05b202327a2c05b3495386615386a696cf1c6459ec6ad2cfd0b56ccd99a485075b7c14182d48a3303d4cb6435b8dea1a1c7ac42d58e0648c4259989d25590a0e1bc878d0e3649e42fd84b30e720b5459e828316ce133407a833f0f1a49e429185192dbe0d6a5d3c5e32362037a5b3c78d0e3649e42fd8b670d990a0e3c6871b0e7249e45d382830d992e9e3c692790e721acc35685190e060c82141c70302020f5c15882dd0506669428c832096cf0404cb64b3d8bf603fc1ec81c303d90d6e0cd8f3d06b60decbfe42d58f1a1c6c39c92790bf61514c7585b72dbe1c0c09083790a32148c28f837b06ea69e4d3d94a334fe04c400f9a7d0df269bc16f8315340219cc34786930d3a11f416a8bb715ba2f340ec8ba71702413c5ea42d5b4766a045d382d52fea2d9c5bf8bb917822eec34d843485ab1d1470c87110702338c16a81d90b4a2cf270ccaed16f238645f68be10d365f325d3cba91e8a2d9434d8ba6b50330245748bc317622e341c098cab4772f6c5f28bf934762fead3ec4b30dea69f2d3fc7030e361e3493c9a7906ea17ec291837909665b7c0188111022669f631384cd01926614123833ab4f7017cca88033022618842185a798f1a1c6c39c8379067d69de27a8451165d69d631b8dc8b3230e14cc85a739a6635cc1bf8da2afeb2dfcbfa8bc0b4e31a6c13f5a6fb3aa69b635986ccb4d732d492c8d5cb33f1a5c62543c783b20f1c2f857fdb33e5ff21adc35b33095ff638186f92ffa0bc4cc05a6980aa0222d33c0f901196996abf842ab47716a443f56df9f0e58a43579a3b2f8617ecb6f498dac162632bcec4d72f395cb62348644931b0274cd2898ca4f71bcc377972c9533480c93d920094df00bc37a9a4c94d32a64537859f14d12a662d185a7153127fe04c809d290526364ff898cb4931a5cabc56d5adaa52cacebc42327d146c606880cd013e026cceb402f86e246c2011c02f0036008ad22c2450ce1690e01d868331ae23143de504f85c6413ac8ed317159563be17791b0ae375c6c7ff5827a5e605924c6d60b1319457e378915eb0073e5431b8fa0afe3135c2af853eae07142c218558b8e32562ab50c09d01364ede1b8836a91ff23fc9db95c2931b521c4c653e18e3e1ad4b5049938c4e1be24c6c98d1326261c33d98ad12d93d169f085451e8a151c93c8d6085f300d401982f8859f0dec16756f18c4200cc13382f72a3251d492b84bb02ee122ab05c09d013e51d270ac5d72865338e1c0991d33512d4e160868e961f2c3c66a4b11897e4f4a587c41519912c3645b97030dbe18f2584c6972de12c1e082813c960b1c3cb0597ba869b1b9c1a64b01b04e2fe2279c6df05f90bee431888c85130a24d2184f30aa2155c0ae815b02420bec3838be4928705cc20144f382ba056c2798ce30e0e1c0c5f544f382420bee3818b5303d65b949f28e3e85130a2417d434d8972130434642fb8e062baa144da493486151438286eb0eb21c0c38382fb160a2c3c48b8b0b161213d427584f30a9a38545818b1134ca1c2c2db85c7160e6914586934b1e4e0a2446f9803112e2c041a6857e85f70bec4a142cf859e63ba4a1c70715c10bee2a68add1286690c26384eb09ea151417d9a4516a92d4e1a48eea964b5fc42214943b492690c2a281210eae1c1437587590e0e250c5a484f509d613cc2a68549166a2d4c70a8b5b2696237c44b9a650b6e171c7938b51300615fc59281610702067c0f58b2ab4cb1b943749a550a71698e9dc8acaa69b4d34bd54b3d8b4e2cf2a58c699346538563ab94b12812559c1608e152bbd69860f58614b4bf099cace5a5d8dca1ba42ec81490a790bee30c870d0e5e0a2446f82fb116e18f2d2dc29d047569663e09168b4af1ecc03c5a5588d23c02d29c1b7206d694607e8296b49f177cb535a4d813a027c3495a4b8e0a1c1ca0a4ce38e06152c0928ce29c2b1b9437481c3037e14f25a5ce150aae2d2a5aac5490aa22d52d24c1210eae1d64c275a438a8a1c14d219a490a9a154456e8ae70cf269145745a498a8a690c3819a47971e04945755a458dca1b9c223866f0dd214e4260853f039a1adc264806f02421d5c3ac984f01bd690e38286e70dca1c0c38386e912e22f9c4ba8beb0cfe19e45e48be9088e14fc3378539039a130435b84c901bd6906393833ab47f1d041c492b8b47b189c3475a3b8d5e68763c29a1d0d9968e68a79095060e46aad1bc6270d7a1a3abd8c37f24020f0c12797b0b46b1c1c1bd9288b4670864b785a31aada5a2a33bc6f90cee4accd18426384c6495aa30c01f28c168c615e832504896856d0a9556ad2f0af418c9696b45f1ad438f84470cdd68b635e91e8b0ef61dc01b43a389820e8ad15c7210bc21e02b56c40f0b521a5c33f96acb453130425c94e4a22707248895a278e3e1af43385a2589be66cad11c2b1063e092c3929a218a3a5a5a164c2c9271d60ce38586993065))))) (q (q (q (ReplayFast.packedGroup 6 0xab41508f991f3e3e6c10396630396071c7c98f8f1f22054cd709ae59f2a00fca059ae3860a0912d70d2c3074e576ad2bc0650556194c11788b3000a695aa16c073131a037cadd8299057a0acc7cc8f971f3607dca16823b10122134a3b57fd8382073c7c997fd1f516b7e26193a8b5bb0a6cd6cc1011f356a764c6995b1f3e6b64d4e8f98b2b70a7c156995ab5b30a6c153995b9f363eb408084b527515f6eccd8f98a8ab03e4158824728aa48eaae5c869249a04faa2acf8f00aa3e84326923d1f2603e47d58305299a3e9c22e8155011a11c47d18e5f249e43ea91edad91f4651547d5898d00da53349128fa107da3e749e3923d003e00749ea95cb32b665a4bed8facb2b7090ccad55cba47a007c7d59225278e600ca2a999b2b960924c1a9aa696230afc5885ad981ee681e238808cb1a311c4d039226a8ab3e5c7d580f735b23eb4a2a8f9b27ba023491d8f95089e0154c685455a8aa3e8c7d580f7011a4f1c227846d1f2a6346c0198d0b5b33e5c7d580f70d923e6ca2a8fa335b202349e3846d3006192cd5354559f5653347d392251f420fb422b8655053a4f1c7ca81f128a96b6e2278461089a0fd47d05ad9897e03dc036809d2cc60aec7cf80df27a60aa40de8f8f1f220c1c9c187e325966b640f88238a85b263432a86531f4650b47d65ad9a78e3e5211fc1b700ce0c1c9d2931925fe4cbc008823ea74b002c00693a48f4f193422784471f4601ac3d35ad785320ac41598f971f3e07dc183823f0fc24e0ad6ad41b03c16b4e0d581ad35a33e3c1958f9eb59f4b549c05acd879a508aa0dc15302963e3a9b1c29b04e20b24a0d9362b597110cd64c45b1f556b1e23180eb0f6602040af9ac581fe3e4ad61c44f01c203fc07d846f1f263c547d3815f01016b0633286f8b57f194c7d55abd8026005499487e104756aee434886b249a4b2c9949ab9802208ead5bc06d01f2037ad5ac4590bf63e9ad59c1ad053e22cad58c095054a4c629d7c29d05463e6c9d78f98ab5f5034ad75aaf803e48ead56c5231f4d6aae32a8faab55303ec00f847101116a9e7cc8f951f360a441388b729ee312a47b88fa8b54b0f6c7ce5aa39f4a1a247cc5aa1863e3e72bedc6511f42600c22995a92fb61a02d4fd2171f296a76ccd9a9b86323e727b1c0951ec56a667cc9a97ab4e3e42d4ac0fb352a113c9e65a95855612ac32c9a9311921a92d49c65909564c5c997843f002a018ad48d489351f26347d54f7189463e9404f8f70b51b189cc9f4a03853a01a450147c78ca64b4c3e35a8b9f1e14cc7d452d38002003496953a79f1e57349d35481a90208ead44da831f396a1e2918fa708ae3eaad42c2c10ef60d6ad41da831f26067408a8f91036650d47cf5a83835267147c85a818cb20fb42558444b4ff555450453bda77a150ac39c37b015206925abcb5732ce61cc2ac8553168d69f657c8b3f8d362cfad3cc6990d2e318a879c69715e543a62a885571c2535de6b8854b1aed41b61e090e89ea72fb41c08ba89a0b34146bd837f1a8936c66a18db106fe35e26a8cf531a060e246a84f53870a0e0467b4cf99a0a0e141c08cf88a4b149428d86f88a6314ac29892b29b6b43cc7a9815720d9341e6838db4b4bb480c6a1421f843e19ac15f86852b0a0ff40668071332e092c00f846f24666974cec5a4b8bb246c2993c0e9264d667600f80c72475319e4518c66b04f14bcbbec5370df14ed6ca3955ca4af0524394853ca36316bccce4f8b8f0e68aa781c34f04b939860769410843f665c1058692809b0b5c10f8f030e060b5c1a4804d299a3b9a026ce61009a1c1cc874f4587da56a2777ce611dcd3a2638293ce9cd70084226421f843e1c0c16b8348843f087c744804d0e0e0b5cc5f8e6b051246c272fc1ab027d087e10f8e89007e0b5c1378e5f01c64ed4c6b4ee580c210ca762c7031dc9397e38183491cbd3a267628e889dcb0d247704ec585021b9c364868e9d130b5c564c7032ef91fe60208ac88f8f0aac3e3404d8e060b5c1a48f450ff2013407480e31d2a063472f404d804a00ac02692e509423d140868e79021e3a240d880930ff21c148ee8ea7020600c43ab86eb0eb20b6416882d71dca3a540a99a4b03420a1492b8ec529220ecc35c83051dde0a9c9804ee5898a07b2026c7f90e0a4774753803f1e8a043473c8025005600c437286eb05a209bc06d804d02a63a54abe818d066a3b7c72f824501c6028c75c87c3060e4cbc7c5404d81b63d140868e79021e3a240d8870523ba3a9c3fc8065020600cc00e8025005600c43ab86e905a2692c0e7957d1dd2165474480930eae1c143ac870703420a147628433091607cc7708ee5009a15ecc135a4b9cf21b9437583351dbe091475c81f126353d163fc82d70e060d24735870523ba3a9c7a291b19dce0b5c3818349043e3bac8d8814f02b239e474a9a45837e4c828d8c70515ce2b7431b84731dc13d1616b82891cd71c0c1a48e6a9cc30a2473547f985ae0b6400e923b1e05087e7a2821f0ff23c0477d845708b63bf4a668e4a8ff3087c16b8703244a0d247718eeb08b6391a10fcf45089e1b9c372870305a20b5c364821f06823b84d25922d003e691210fd1b105ae3c0c1689a79131a23b4d3c8463034e0c147a2844f05ae05243fc8e61043e04fad3dc3492ab969e67a2844f0e0a1c1c2158f009e8b) (q (ReplayFast.packedGroup 6 0x1ecc2528fa507fa020403e820b007201042378fa12b4662c28adc13f1f2e069c0e681cf03863e3c8ad8f9ea81702d405f813f1f2e069c256919b1f5207340e79393a74e3e7a11ec0bf027e3e5c32a84a9047a3ea40e681cf1f1e4da61838f9e9e074bac97c80bf027e3e5c781864d0ffe08ec11e8f9900224da47c783071f3e070409d8f92a6d307347d484a5260b1a247d24f03a5f24ccc05a813f1f2e069c9828f9f1e063ea40e681c31f1e456e8ad8f92a60b07040e581c71f263e3cada813a9e0702d405f813f1f2e069c2528fa52b0a11bc9d381c51f221a247cc81f71e054bde07680eb1f2648f478a4669834e072c0e395cb1f1d115e15082cc83a301fc230845b1f4248b47d14143837e06f47c792ef1f2104fe09f81431e2a6a8422b4143827e036472a814300ee082c7d68f9d063e092c3349a208287050c09f81bf1f2603a403281cd1f52072c7cf81a701b201e43dd932b10420744122999b03fe3e647ca90f735623e6c256838f8d923eb20e8daa1027d050e09f80d901a6033472a803f00823e547d081ff048e09143938329028656ba09fcf8f027e3eb41c78f1503a201dc9c992f6871f0e3c7d1936926090e3e22b813f01b26aa412394550e4e19947cd8f9d1f5a0a8491e8f93060a069c72a8319062a3e7c37c83c1253e2064421838f0ec214ac7d4530588ae0c1491e8f93027e3eb47c7999d28aa3e6c0769305280f6a6c7cf41d1827e3eb47c781a71e2a01dc97b80e903a23e9caf38257a49a1ee4040820988c63eaa09fcf8f01b20824122813f060a4da478a81531f263e740de81c303823e44ada8fa91f3e095c55353699f1e48f47c98155299a3e9a104c0c7003e48ec1048f151f1e054ca03420983fe081c7cc82091f2606f40e08f9106de3e7c1a786c91f323e547cd829104e22d9212bc7dd0fca4c44436936903de07fc1038f951f32095c13782712be23e6a9b4c247332e19347d18fab0952116c22152f79f2607047cf81c31f5206f47c880d925ee091c122813f0c9a0c147d692ef0fc6229c9b452f79f2607047cf81bd1f22082410396051f31074678a80e902a6502c7d6813f03fe3e5401f80790f664be497b81a703a1572eada9328a8173c540a980e9034e466c9c9940b0002000c01f93011f2a0a8415392f71f366b847cc540b82a64e4c07481a7281601e40059602a81701dc03281a701d24e4ca0592f51f220ab40e38f9e88af0364cce824483a34ca40e395b4827f03641238fab332e3e8c12283050c9a069c063813f08ae3c5422d81d11f5212a4d508f8f2b96110a0e8c1cd039e070c7c781d11f25115e7d5923b08ee014cc1a980315cd04feccb8fa301b2091c7d58fa708ae0914182864d018e511409f8fa9039a070c7c78f9303a2397c91d87e500aa21b487d8fa0827f665c7d180d9048a12a409f81491f1d51160e59986a80f3c540d381ff1f2a00fca228f9f0382072c0e38f931f1e56d40749406a88b081c7cc820906fa51147c981bd1f2258161b799a0a88b081c7cc82a506fa3c540ff80951f2a00fc03281a701d24bd4a228fa91f5607340e88f8ea88b12a410f8fa2827f069c06c8247048a665c32683051f463eac09f84570fca21b422153659f0a170c354c8a510d1082e7d395cd02be06fc7c940779f56082c7c981bf2b9a01dc7ce420b82be3e747d38077a3361a7406c86a91f2e01dc7c7831f048a092c10585271e2d466e25584ad1f46147c7d446a98ca60aac0d386a91f1e06fc7c980e90f8e116c2938fa28d530aac0a98f93038607047d48f9f060e08f4404884d26d101de0a98f9303823e7c0e18fa90ec212b47ce81332b9a1a7403386a900ee3eac408919b288a232498b844317aa11bc7d146a983823e7c15681c31f521d8425681bd1f22024c0d380d927921f44423884d0d5219341259609060a4d947cc544583823e7c15681c31f521d8425686a92337036472a864d0ca2091c8cd8fa3041614929c9c305018e0364122999b03fe3e647ca8095054e4e4cbfe9aaf1e294e4e18280d9048a082c125869d25ee6aa478b5305834e0ab42559735260a0254986c00f1f3211143269608a5ef3eac0e8d2f703a23eb478a80e91f3e069c06c8065261a0c149618f95007e608c122999b00f219ac0f78f990f664cac7d182a535624ccc2548fa903923c0c7c8530d9e2a03a40d3930d1f2a00fcd678078a61b07447d68f1501d23e7cb028fa308b64e4c0408fa90f66072497c939f1f214bde0e88fad1e2a03a47cf81a701b23e6c14f83c105920c14a22930c85933c547cf83c1053e03a490b8f95007e0b241388f99241a47fc7d1864d0d1253d47d241d19e2a03a47cf81a701b26b9c0e88f9103923ea43b092f71f364b2494f8305103a485c995938f1f294bde78a80e903a23e440e49ae71f5212b4d72830525863e5497b9ae9b33602547cc5ae59f3e3ea43b084ad0d3a03a40d3930d114e4da432688112c02265c97b8f94a59303a41e092c9071d581606c866b2bf14e4e07481a708b612a443382ad053e3eb43e5c6c91f350746d7381a71e2a024c0e88fa30ca212ac9c941d183a604cc0b081d11caa14c40859ae701b23c543e584a71f4a6b941fe81a701b2034c4c68f151caa485c18296051f4201849169039328e1994cc147cb8216024c0d380d90f956b9e06d80c701b2034c78a80b3054e) (ReplayFast.packedGroup 6 0x6afcaf38f97280e00ac01280770906037c07085371f460d6c7d28119022e39547b18f990d165df229bc32f1f5a00ac01280770906037c07095e71f2e04547c88093280e196425580ff1f2606a4a8096c486b70cbc7d6802b004a01dc24180df01c2579c7cb8069022a3e440499407094e0d6c3af85371f46196407f8f9303521f3a29bc35b0ebe0cbc7d684a70056009403b848301be0384af38f9700d204547c88093022e501c92f8fa9036a20321adc32f1f5a129c015802500ee120c06f80e10a6e3e7caf38f9700d204547c88093022e501c081835b1f46051c92f83bd1f520d2c0da92e92b850d6e1978fad2bce3e5c32c881e865f01dc29b8f9f022a046408b8e550eee0cbc37c814706b50cbe3bb84831caa01dc08a8117023214dc7cf859b1f4a00ac01280df01c23e44a038103065e0ef41dd834b077e49c47cd82cd10361fa4ae185351f51166e34286890b361be240fc02b004a01dc24180df01c214dc7cf95e71f2e04547c894070206128c40f8fa910f206a4d624879b50e620a40fc069012606d498193c9060a4bcc1de834b2b851dde015802500ee120c06f80e10a6e3e7caf38f9700d204547c880930232045ca038e550ebe1ddc3bd86f91f5206d43428fa5094a20362bd93c9114a17122cdc777065e3d62241c4832bce045408c96b7096612bc2cd8f91095e3e942598fa90af612c47d697111f2e12c47d1865917e5120e29b8f9f09063e7418d9a8289071284af38f9700d204547c88093280e4d143e888a710f220347d68483096e207a241c1151f22024ca0384a12bce3e5c03487d110f220347d28fad0942024ca0380690fa221e49a288a7090615ec7d484bd103f3e8c32c86a48907128424183f109623e8a406c4a1097e130425d8fa31f523e942bd92548d53531c40045378d5214dcb5b81151f22579c7cb811702325aa40348e550a6a1be4343880c8a6f1aa4b5b81151f22024ca0381b32bce3e5c034811702325aa43e88879103e4bcc0818e551f525d847d2857b2b860d3c7cc86870df2120c1f885371f455d867c880690d1220364068f98ad533954b548fa9095212947d18fa52e6b1a14bbe56a99caa14cc7d196a909463e92b54c6850a6a1be29c2c5331f45207e019811702321aa43dc81151f2206cc04994072bce3e5c03496b7279200ac01280770942037cb548fa9103e03fc9ca8f93270a3e6ab54ce5509523e8ca649ac32d515ade012802b00ee038499d46a9822a3e44af38f97004a00ac03b8fad2d6e038406f84b1096612bc7d18fa91f4a15ecaf786a924895ade7d681151f2206ccaf38f9700d2024ca03960527924c6445293172d6e3e8cd4095bd1f42113ccb79ac91e295ade08a8f910a663ea492285730af648cc7d25605822e045425684ab1f52497c7d155e7b542579a336c6650cda1be2b01ce552b463eb4255864d01263eac22d9a890f41502e07f80fb1f263c540a9845b0101501ea059603280e0bcc72a82ad054a3eb47cc86873305580ea0582992bcf00c412255cbab863e92ad1c6632ec1502e0128f97275f0aac7d68077096a4eba9c9c777308d4da63be86ed0d194c6ebe18346a59306ecd41831b1f3d456e25584a71f463e9404f88eca0e31d7c7c981ab060a030c7cd807702a63e7418c8f9f32b64b22781c4bf00ee0ad4d479ab69cbf0b04036807701f20f34d4783bb0d72037a340c2b5267519a6074815f00f50e3e9ea8f9c847b0a9c12c422f860e41c46a9420ba596439a0e8c2a9047d04fe04a8097354501de03b8f15247a3e4c1c78fa7047a1f940e88f8f02aa04fc7cb8e5f0cd24da20e8c1d11f3601dc78a822f1f5604fc7cb80c703964f747cf8f9524760aa40f88021041608ea1c7c1d11f3601dc78a847934cd08be0e88f9b00ee3c54404886d045e699a11ec86d045e3eac03b8f15027e3e5c0639225011208f4010820a847b01dc78a81d11f3621b41179235118a3eac7d0980308ba1a02117cfab00ee3c5409f8f97089e11c423a8fa31f42195487d41d19f5601dc78a923d1f2604fc7cb81a7053a03b40e8844f08e211d47d18fa10caa0fb4c4194530479082e3268655244e3e8a0e8c0771e2a031c0464143a49a04ea03bcfab027e3e5c10580e91f2606fc0de81c11f1e3e447cf830700ee050c98d87e3249a001496587b903a219346a94077841603ac7cd8077071d082e781813f1f2e069c1058fa30caa116cc4182a91f3e502c33492d50101082e09f8f9722b63ea478181a727263e9404b822f0416502c7cf94fb265e568c2938f8eab470aa4183823900224bfaa05c1c103963e4c0a98f8e845f4e4c7d28097027e3e5c8ad8fa91e06069c06980cd1caa695c7d6940b1f4e568c9c3938f00f23e847ca8039000a0fd491687250a36193433086f9045e5adcc2882a31f36576c7cc55a3827e3e5c03481a70f66568caf5540b827e3e5c8ad8fa908c602043d9932b25f253ec3348f9ea72704fc7cb8f03034e502c227846f08d23e8402094551f5a4e4cad1c29d0f954e4e105813f1f2e01a40d392f501263e440e281c72725515615587c6a8170ff409f8f9701b65614928864d28163e84020846100fa1ecc97587ff1f32189c3448670a8175614c588a230c4e6992781c0b528163eb48ad8fa9095212947d18fa51e06113c35695849e07502c7d680b522b63ea42548fa31e06))) (q (ReplayFast.packedGroup 6 0x8ec97587b30102147c2cd8faa85ab0dbc7cb802b00c63e3c09e83071f3e501c11c864d05aa204403b87ed11da3e6a3f6c0631f1e04f47ce83071f3e120c78a82390c9a501c08192f70fda0f3c7c98153284a5fda3f6c23910361984333940705aa19340318f8f027a0c1c7cf8811060a00cc00e8025005600c403b8e550fd9206ea0392f705aa08e43268f631f32018c7c7813d060e3e7c1828fad1406206c04983bf352d206e97b8a03059a0034ba3881c90230acc15c8f9b1f324bdc7b1436f85aa04f418280631f1e019c0189351333609147cd8f99057a4bdc7cf81b706de57ec1bf882133d9120e11c8447003a022a16ac2d509063e7a16ac239027a0c140318f8f060e0b547cb448389063c542508239004a01dc07d880dab766692241c239027a0c140318f8f00660074012802b006201dc72a84832b9a054c8cd8f9d1f263eb4a5d86670cc23e5c1838f9f05820f3c3f6d74b0765120e24180b5017a08e432680631f1e501c081808126524934bfb8f970cd63eb47d5919b0b35120e05e80631f1e040ca02439180c63e3c012802b00ee120a11cc0631f1e040c01984b1089a11bc2388f152b9a0e4405e80b526524b5411c4391806612c422684711e2a11a47d0804108de018cae6844f1f1e040c1c88fa903724ca492687b900fd0e46258813d00c63e3c012802b00ee0e447cd8483a91604047cf93a9060e3e5a1c8c033096211342388f151f56018c7c78025005601dc97b8391035606dc7c98f9f01fe5224a168fac872300cc258844d089e018c7c7940702060e4499492db249a00044914391827a0c140318f8f02a63e747c983911f2e0c1ca1c8f9e872300c4124425782a63e4a09ec4b1003a120c09e808b1e2904f61c88f9b0066120c271844d00c63e3c081813d0a3e3ea40dc8141249a095c0a98f93081703fc2054257a5ee19340318f8f280e3954bfb8f970cda19ac08d8fad1f2212b4b85413d87223e6c97b80330906138c92880631f4e14f4ae682570279120e031844f0fda49343dc84711e2a0e447cd880d2b9a11ac2418fa0901b4bdc040423988de11a4ae68fab270e3e82002c925000a08e23f6c0631f1e1fb40dc81ab1f523e4c91e8f15027b018c7c781030a3e573409e47ed80c63e3c08181408fc34b4c981439180c63e3c081803307220ad415882b3055e3eb47cb8f9f1f321f842378fab0ca6439c96584710fc63c54ae694d28fc3113432696890a6f1f848734391805601dc476436f812a018c7c79407020600ac0188077036e0dbc7cd83911f2e0ac429b93a9356e03f478a8f9302a61fb4980915b1f5a19ac12347ed85621aae0189ae28a6f0dbc7cd83911f2e0ac40318f8f036e025403394070062128425e84bf27924d147d48fad108e229c9cb8761060a1aac326824c8723018c7c7830703ee06dca03810327210dbe0318f8f036e0254033940702060dbc7c885371f4a20347cb83070fda211498c839129d612943af8f931f5205c4915480d86de3e4408e811b00c63e3c0db806700623954336880d01ba128425e84bf049a57ec7d48fad060a21249cb480d9caa0dbc7c8811b023a19b429b8fa5012a00cc018844d101a113c25388111f5a0c14a5d453786de3e4408e811b006600c472a84b70a6e3e5c336844d089e1f3c408c0631f1e501c08196890fba1f8c926931110921ee4a758f93247a3c5412e800500f914de0318f8f02060c1c9d98805249a5a221b7c06306fa093c0b092fd012a501c0318f8f036e019c12781610a6e4f2492695fb114e00c41b78fad2f9a20360318f8f036e2006a03810300624bfc3e7c30504910dbe15f866b06dd14de03180310a6e52ec354c2f32e5d14de7d684ad1f521a3c37a925e8907539c7d5436f849a0c149c1435b8fd64cbc0fb832f860e08e2031d4070206395408a811702323e44049832f0906018c7d682b505820aec15f8f9b1f3e3e647cb92f7069e01a41ad8fa30a663ea4b9a8fa52b861294974435b865e018c7d682bf1f2e0d6c15d8f9903ee501cd55823a86b70cbc0318fad057e3e5c08a8f9105823e7c15d8f99069e07dca0386a880c70cbc1ad8f9b055e0ac47cc8f970a6e2004031864d0ffd018e29b8801065e0d6c7cd82b11f2e0abc7cc81f706de018c7d1436f865e0d6c7cd82b11f2e04547c882b31f3e0abc7cc834f022e0dbc34e925f10223ea47d587610ca635ea29bc1151f220cbc1ad8f9b05663e7c1578f99069e0ac47cb81f7280e531a1adc119022e00c472a835b1f2e14dc7d1866d028e092229bc35b1f2e4bdc29b8f151f3a04547c881170232501c018831f2c06092229bc32f019252921add2f709060cbc08a8f910126501c1ad8fa9095a14dc78a9abf247a3e4c03492f7268a20847b18f9905724a7c7cf4537890601a408a8f910126501c98c9317268a4b2c29b8fa30cb21ddeb6180628a6f120c29b8fab0a4e166e2318fa68a6f51547d5435bac0a01a497b8483065e04547c88093280e4d1441092cb0a6e3e7c1ad8f15247a4a7c7c9435b890601a408a8f910126501c98c85331f460d6cd49453785723e640fb80632709120e19780c9022a3e44a038025005602c40da81a903663ea47c98f9f291248f415e8fad1e2a3e5c2998fa328be0d6e22c9aac865f00ac01280770906037cd62832f1f5a581408a8f910352579c7cb832f1f5a) (q (ReplayFast.packedGroup 6 0xef209fc0772a0d04de045807711d642847ce83051f3e1deca1183bd07a20d2c09b95b51f22541c09ec0bd21d615cc484813a826f01dc72a950721d6161cb3c411fadca3cf2045c2bf05823e5c8508f9e80c700cc09b8fa3023e3e4403184a10952128c7d48fa50b1e122a031c11f1f22018c7c7940702060094015807704723ea4105808b1f5a04fc26080df01fe4f5c07d8f931f363c540a98f18811704dc7d1808b1f2e196411c8fa9041609240318f8f280e0094015813d035653bc7c9420b81163e5c09b8fa300c63e3ca0382d504160cb47d68659047e3e7c15c8f990ffe202443695ef35023e949118fa0841703740458f9704723ea409b8fa300c63e3c08180b125ee3e6c1c882b5055e05047d68f990fc61964105432d81163e5c0318f8f280e040c16082bb1f3e3e640db830727750b560458f9704723ea408f8f9100c63e3ca0381030b1e3e9404b82d5065a3eb41608f9f036e4e8a196c11f1f2208e47d4858f1f4a15cc0458f97026e3e8c32c95f485ab037411c8fa900c63e3c08180b125ee3e6c1c881410fba21d41b7408b81163e4c91e8f15065a19340318f8f00ce0b541588f9b25ee501c15b8f99012a0af47cf81b726324c5c09b9acb1f45022e16a832d056e3e6404a940705623e6c97b80631f1e019c15e8f9f036e4c649838103003a04ec78a87a701150dbe08f8f91026e3e8c2b9858f2a4e3e92196c2d505623e6c97b80631f1e0af47cf81b7056e3e6404a880085ab08e47d4824900c63e3c012802b00ee53bc2598f9301be06ac07d8f1502a608e47d4811f1f2204dc7d180631f1e501c08192db10ce025c22a8fa51f42163c9114249804a00ac03b80e10fbd08e601882391f2e092415e9ae304723e5c12482bd00c63e3c0dc81371f46047c7c8811d0236501c08180311caa2a9c3f2886d05aa4bfc04a8097001e3e647d284450c9a0934345832d0df10b5601882d4849308e47cb803104920dbc97b8f9b05620b5616a864d048d0dbe7cf836f026e3e8c08180631f1e092455387e510da4c1c11c8f970372047c7c8811b00ce501c01892ff3562003c7cc8445056e1934aae824c86df04dc7d1810300c63e3c1248aa70fca21b498382391f2e06e4033940706de4bfcd58930c86df047c7c8811d1caa4bdc7cd82b10642193416a424984723e5c1828063026e16dc08f8f91023a00c482b82488473018c7c78239060e14dc7cf423984723e6c09b8fa306de3eb432c848300c63e3c0dc940702060b549d292fe8a6f08e47cd81371f460dbc7d68659090616dc03b83051f3a0f3498d83ba8907018c7c78103055e0acc7cc8f9f060e14dc553436f84723e6c0318f8f0372047c7c89407020601dc15a96b7027e4bfc1b78305060e3e4c7cf83d302de0eca1b7c2391f360ad4b5b80631f1e06e4a03810325b64bfc0a999ef060a0c1c78a8e5f1f3d0d6e32c813c84734bdc0318f8f037204dc7d1940702d36aac09ed5013062111208fc11f04723eb4012802b00ee0ad409e810101bd04f611c84b51f59047e11c8fad096a3e6c97b80631f1e06c4a03809300ce0dbc3e888a9023e3e5c09e83071f3e0c140b482391f5a0584c2c8033003a009401580771caa120c7d4859b06b6018c7c781b100661d7c2e285730af6122c7d2459b80c63e3c72a807702c2616411c8fad1f3605a409e8305023e3e5c1838f9f09063ea497b81b1280e024c033836f0fa222a43e487e90206166c3af85c50af64c122cdc077077a1a241a595ca890700ac0128033003a00c43bd9a852e960ef21b7c0631f1e047c7cb813d060e3e7c1828f9b02d208e47d68161026e3e8c019801d004a00ac03b84a909463ea47d2877b0d120d6e1de98511eb104f67cd8169023e3e5c09b8fa300c63e3c012802b00ee0d6c7cf813d09423dc406f80ff1e2a23ac7c9413d9f364bdc09e435b82d24bdc08f8f9700c63e3c90580631f1e009401580770942037c07d80ff1e2a42847c94169a5ee08e47d6811f1f2e018c0b098591f1e06c409b8fa3280e040c03b82c105763e7c7cc8307069e0d6c09e8169095215cc7d486c32672138c9984239823e3e5c0318f8f036204dc7d194070cb212ac1b784831f364bdc11c830710223e7a241c36f026e3e8c08f8f970cb2018c7c782af35ae3e621b7c1371f46047c7cb865900c63e3c0818025005601dc1b7848301c24bdc16a80df1f360c1c25984af1f3e3e747d48fa5079a511c47f4483826e3e8c255811f1f2e19640318f8f0362024c0339407268a1f44965886d0eed08e609b82391f450dbe09b8fa30956047c7cb865900c63e3c0d88093280e040c18292ff05ab04dc7d180631f1e040c012802b00ee038406f84b3095e3ea4a768fa4823f00c408f82d525ee24ec7cd42d582c2047c16a80310f9e04f216ac1371f46018c01884ab1f5a0afc354824c823f00c408f82bd3536091208fc11f1f5508e6255813d80c63e3c04981b10206501c97f411f82c204dc7d180631f1e00940158077023e0afcb5b813d0942037c07f940b020203ec7c987b31f363c5497c939f02a60c14164413d80c604dc0b0811f057e5adc7c781b10126019ca0393c9249a1aac9c1411fb0b25f7c33786f3023d04de2418f150472193409e830500c63e3ca03836f1f2e0c1c7cf8f9d05aa02c40dc81ab036204dc7d48f931f220f3cad38f9903ee) (ReplayFast.packedGroup 6 0x25497b82911e2a019403b933310b221cc4599ab30d4e06ec0d98f930ebe0e2c7d48f910c06178c12e8f3d0ae60054a9e8fa484af0afc7d682b71f320af47cf82911e2a12ac25384ad1f463e947d484691f563e84a7387b3292a5a347c8413f84920adc7cc822f25ee04fca088f94827f092415f8fad1f560a4478a82b700e2018c0ff813f24d23e8423099a52b0a2f443288fa2827f07fc11782911e2a092415b82bf05320374067807100c63e9409f94e71f42018401b83fb0d290926038807726123e9412b82491f45095e03880770962095a124c07100ee09247d484b304af6a3c06f424980e23eac11782911e2a01dc4c680df096a3eb432882a1267a09247ce422f9f3608bc7d54249a59206e47c74239a8363e4a117c2911e2a2634117864d04723e5c2989601071e3e5401f84b11f46194422d8fad00fa12ec3d982491f4908e6117898d00ee194c32a8fad1f460ad4a15422f845e2624117807300e201bc8af82390e4e0cdc0378f8f01aa0a4478a80771caa095c48642399f3a08bc11c807300e25c4406a8077359a0f34a3983ba84730a4478a80711f2e01bc16a8f8f00c601dc7cf99ab05520e440db972928363e747c983db264108be2cd8fad131a0a4478a807708d60c447cb971105560b249d580df1f3208bc15980950ffe3e7c402932f25d6211c45287b3065a020411c8f8f2b9a06dc183919b0fc10cb61488f1508c63e9c28f919b29f63ea2188c46b0b363eb44c682911e2a018c03b93a90942112c7d184af09666a747d28fa9065a4b0c7ca831102960b52196c2911e2a0fc41058869108e025c22d82b100ee395418285370f4203a416a8f9306560cb479d446b931a01dc2358f970a620ac4b008f95071e0c443bb438f85223c5403180e905aa0e3c7c9479ba566091a188c2911e2a116c01f84a1062111ae2cd8fad131a0a4478a807705560b249d580df1f3208bc15987ff1f3e20149758847114a1ecc2358fa309561a02235c2911e2a6b6c1488f15010201f402082391f4257341fa846b08990b26155898d05223c5403b80dd09420b24340877791da3e8a340c45b0f350b261488f1500c601dc16a82c910d64b2ca3d814a8b37263403b811e84af43f412b429181f6166c32686811f460a447d68fab131a01b403b84b5244a037c7d082bf0576114c1f68f971f32514c3ff459b81f63eac3bb82911f5a263403680770b36047c7cd459b9f2e0a447d68fab131a01b403b933b1f561a047d1865505223eb491e8f9305760b047cc8f9f0b361ffa3bbc2911f5a65a400f80fb24751a0607d86808d57014c9b8468185223eb47818f9b097e3eac4c6923d1f2601b403b80df05320afc15d82c11f2e3e647cf81f7087e193411d859ba65e207494f42919f560a4432686511f4610fe07d98d08523166c91294cd1f4e0a4421f93151f2910fe2cd8fa305226a547cb42918d02262c2e2859b1f4612ac7d592251f42114c1f6843f10da03ec035898d247a3e4c03b96091f320a9c1489ad30fa24bdcd6f8f9a852358247cc91df232a3e6c1488f9504e22dd2340c59b1f561a744c6806d00c65c44340805303fe00dc3148f168d031a742cd97110b8a489407d806d00ee60d434084c31e0d1aa615093188d033eac91298030b8a03ec4c6807735be6a9a2e2c0fb0119166e07d9a068b0f06bc7c94537837206ecd68453180ee04049d44483807e0ffe070807c800b0a7497b806300ee4cac9978081000a5734182814a87233e3c0db93a6870f5614a6083ff0d190dbe0a5851d0a5265ea196cf9f077e4dfa16ac2d51f1e263497b8f9b00ee01d411788ed1f46116c05a80b101660cb47d4939500e23e5c32a9abd357610fa196c2d51f1e263497b8f9b00ee01d411788ed1f46116c05a832d0592110c03886551f2d0cb622d886910da49343de8f21000601fa16ac0e91f264bdc7cd80772b9a6a94990422f9e2a4bdc7cd82b505620abc7d68f971f32194c3ff880910da08bc7d1845b2b7908be78a92f71f360ac47cb82b51f5a194c1578f990ffe2014452884705663e7c117823980c601dc0a58533060a3ea43b09397248a4c3c1a58573047108be0748f9325ee3e6c03b8f8f1f3a0f6c11793212b9908be97b8f9b05623e5c1598f9f056a3eb432980b1045d0b2603b80e1131a4bdc7cd86811f5a23b406f8fa3095e082c1f88fa48493218c5654239a4123e42105c45b2b5104fe03b80711e0e3e643dd88210f6621cc032898d01be4ea415f82bd1f363eb47cf92f7094e53fc22b83871c3104f60d795ea826f01dc7d5898d00e612b47d6811f1f3612947d280b508d23e84020844f00fa1ee43fb87b3017a11bc7d395df1f26057c2f5868903c23e641df83c128923e7a08fc1010d01022e7c98f15023e022c3e5411fb51e01dc09b82b52729022e0458153016a02f4031807700e201cc7cb8fa311d642842518027060a3e7c7d2808128461dec3dc83bf023e0ef43fb95b51f220d2cd6a85e5027904de7c98f151f36022c250807701be04dc7cb813f1f3e08e48389507060a3e4c1e08f15011602f425080771caa178c1058f9127021f8c42493f91f321a1cb3783151f3908e678a808b02a60b247d5420b9caa08e209fcf931e2a04dc7cb808b1caa1dec09f820b04733cf47d284a31f4619ac2988246841701dc3bd808b2b6a3e4409e834b3536)))) (q (q (ReplayFast.packedGroup 6 0x54c09f8f9b0272001c07080c900ee4e3c3d987bb266620840b48f9921ee00fc7cf41698f7620843d98873027e3e6c09c800101163e8c00380e123fe48343268fad08ae4a7c1df8f9f32721d7c351413f8202001a09cc001060a04e47cb80051f1e001c1488f1501fe04047c988eb1f3504e618280bd000a3e3c00380e105223c5409c8f9501fe3e4c0a996b9271d04e600380c901163e8c7d581ff000a0a4478a82470cd63eb48cd8fa72b9a118c2648adc811700147c78007052212ac25480ff002b3eb40458fa8800304fc7cb8015000a3e3c1488f150002054c7ce8f93063250d2000c23f000100fe0f993628003005409f8f97000200147c7800701c20a4478a806525ea000c01f93011f2a0c141174001800a3e3c00380e101920a4478a806300ee395404a8097012602dc000800b1f323e947c88079040e0d8c3d995a524124be42c4813930e62ac4a36413f800a3e3c00382911e2a04fc0a99ac4827f001c070813f1f3605a41df87b7000e03841488f1500f208fc00081b682d300540028f8f000e05a411c81b6847f001c0028f8f047306acd6241b7827e3e6c0028f8f05222aac78a4169800a3e3c00380e105223c5404a8093016e3e647c8860d25ad04fe00a80051f1e001c07082911e2a03f47c981ab25ae3e7418283cd027e02540499a98827f00147c7800701fa3e4c0d580e105223c5403289b6802b001c07082911e2a01940028f8f1f3e06dc09f9319265e4c1c00a8f97060e0cbc0089688802b00541488f1502d200fc7ca822f83fe001c104c0c9048905a600a80051f1e3e7c0db82911e2a019400380e1027e018c03b816925e907861488f150082001c07082911e2a018c03b807902d303fc11c413f802a00147c78f9f027e3e5c183895c827f6ba400ac0151f3d04de09c92d5271d00560039ad9002a002c18280051f1e001c1488f1501fe3e4c1e0935a802b00147c781b7000e03841488f1500ca22cc3f880051f1e06dc00382911e2a03fc0808f931f360f04993400f81fe001a002c0070202001c1488f151f36003c7d185271f4e0014d638faa800b003c7d185271f4e0a4478a8209001e3e8c29382911e2a3e6c09f8f97000a1fd4450800f1f4614cc7d485271f4e3e6c09f8f97053a0a4478a800701c2032403280ff1f26057c0d785eb027a07847d28f9d077e0f047cf831b32721d7c2e184ad026e3eb435e9584801f3e6c09f8f97053a05a43d9886325d6003cd55823b002a1102007c1690f663e6c09f8f97053a0a4478a84591f4e6aac291800f1f5105a6031807702960a4478a8f9b027e3e5c00380e1018a030c0318e550e5205a47d4852d0a463e9c22c848300fa3e5402082c9248e56bc7d04169853a001c2548169035e6b120b4c00701c205a209fc06300ee6a840a5400f8952218c00380e105223c540328445001e03fc2c388b2800f095c0038fa300e608bc09f8f97053a0a4478a92f700ca01dc258823f1f56263406f82bb1f32025415b93191ec64cac32694e7245a3e8215bc23f000e3e8c03984b100ee3eac4c680df05820ada11fcfab047e3e9404b8fad000e3e8c2588257045e04fc7cb829d05223c5497b806500ee194ca168f9f056e287ca7f9303070a206422b42b79f3e06dc0dd9a8a847f3eb412b80071f4608bc09f8f97053a0a4478a92f7056e3e7c11f9585089e11bc7d583910f8e14cc0dd8fa8847f193409f80071f4608bc7d682b71f3e095c7cb829d05223c5497b823f1f1e149c2998fa71f5206ec7d584630f8d0b26031807702960c5c7ce42b7800e3e8c258825700ee50b47d54257800e3e8c039822f027e3e5c14e82911e2a4bdc03b84a104ae0adc1c895cd1f3e56ec7cc82c905aa3eb49168fa1008201e43d98fab25d6194c3ff42d580ee001c7d18073094208bc09f8f97053a4bdc1488f1504ae0adc1c8880d1f3d0b261648fa9045e04fc7cb829d25ee0a4478a8257056e0e447cf80071f4601ccd4842c9845e04fc7cb829d25ee0a4478a8257056e0e447cf80071f4601cc03b84ad094a3eb47d282c126110ade0038fa300e601dc8cd8fad056e3ea42528fa508de4c2435b9584856f001c28f8fa284af001c7d1807305223c54117813f1f2e018c03b8e5502960c1429785270a663e9c7d484ad094a3eb47d28fab351e0ff4984846305763e649d992eb0f662494a7380391f42651c7bf922c800f095c05e800684af0a4478a822f25ee04fc7cb829d35561a047d5400784ae01bc15b84a309523e940038fa8856f08bc09f8f97053a4bdc0b4400789660a4478a80772612001c2279ab50999001e117813f1f2e0a741488f1525ee517c7d68fab057619547cc87ff10124bac43687b30882001c4924257845e04fc7cb829d05223c5497b8f8f1f3a095c32682b71f5a3eac4c6845b0d0212a47d4808b0c060b247cf9489079e5c7a164c3071aa62014975924d0f665a240018924856f08bc09f8f97053a4bdc15b4257845e04fc7cb829d25ee095c7d682b789560d6a12bcf8f045e04fc7cb829d05223c5497b8fab096a195422d898b21ea4cf49928fa51f52022c30186891f321ffc97587b30102539cae68fa108e61332124c06528b504fe124822f027e0a6415f8fad056e3e6415e8f9f089e037497b82911e2a018c03b825705921ecc40c8081253e0b347ce8f93077e4c849ea95cc8593) (q (ReplayFast.packedGroup 6 0x456e3a0915a8ceb19d441a447f894611fa823c46f208d3d8e2d88f629e2b1e5c78a459b8f2a166a2fcc7872a190c76392831c8a3317e428c52c98c4e689a961c2052e314ad607199f6a5670b5c9f652b18076635a952c7252de54a5e0a89044a5131584aad527388f259b2937c721349d497e04899f2a4ab135cd0b4179838a05e2922c79531e115e63a28578a47b1e5493951738dfe45ca909c1052825482e1ba93c29a63137c69851e985e666228efc78d2b91466e2609398a31b1c04a8b516d8dfe5ea20bfc75502fd456e3809902a2331a6495851158d325d3a33ac67531f944062d298a4a1fb1694c4050f78b6a5e6287ac0eb29e93d6e1bb8f5aa1cf1684b0f41758bba05d2850c2f1303d21fe2d3887ea0e316bcbd950578cfe5e6a823c4b1081512fe3468693097e4b72811c46928c93feeac2851b0cda64fa7d6c05d25493eae07281de9f5309cc9c44fa780ba00dcae2822d084252ba7d2c2ad26fd3e8e0e395ba9f430554a2b4f9f88de48cc7b094649e8b114c7a24f9d8dde44027cdc12f025a3df27ccc3f525e13e5e2d384150a9268c2246c6fb0a921232457c6fb11a6544445c86d12cc915f62a9886b115a22bc45b88e12eee5992246c4d111ea24fc44e848d0af93e56cd4935711491b5e45b86fb0b4e599434b86d7118d3e4eb9d873287f7158c1fd92b487471e2c1d145db8bb65a9a7c8c2d726f63d6a7c7c5b527d13dfe38c97552d7e5ccc15f92169eeb544439686d72cf53dc61bd95829edb07642a596fc9ec715b428842918f2e0de4acc82909eb30484c6f4f3f8b525f9279dc5a931353cbe223872509ae14e2794c6fb2d813c562d99a609e0f12d403144578e0e115a781d3573351397e2a696ac84af0ddc3ca82569cab182c20397ab11be677446e4e198e4a14fa47ec1af035a23f26dacd31090e692c06f4d538d7a53925aac3750b5e05cc0784b4b8dfa1bfc6e44aab812a4b9a553c05f2e05287ec33861481fb03f40f64a038a7e0434c9e49b780be142c93181308f370cd419b82bd0f35269e870907f02a63d7a4c4d13d069e450a491c2bd049924762b192a8921318641c548ff8dfe54ea1d1c3a30f010fee26b95570a1e017c217803307f60fd429c853f039a052c79795be878f16dc1e348fba52e0c2a475c6fb269d22a63808741118e23ecbe788510bd60f1231dc70111b21d3c45d882d0c75228634c8219116e209431dc4f30c75185e30b86d1134e1a3a2f4c381315e54dcb8388e90bd22282452c5572a6d228642b99a8911f416c4808907104a20e442b925933525a1ccef488d8e02635243cc9792a6d21d62d297be908f1694380975c903f154ca9b4811a4e21e5400a480da7de1a4a402c2c1039e1dec40688110136211ca8382c10ef620340e78811103e0de40d28847100a21d438287030e0e043cca884c90ae22d5c3db8efc90eb2034b80881e90d7169c2f74847901a207c1bc81a52e7e5c02422c79724dd207e40682c10ef6073c1dc8375102205cc87581a5103e5cfcca4481f8582073c3bd880d10220ee40b990eb0136541a40dc1ab03bd20460d09a032e1920362d785b321d520163bd81cf05821304a4495bb01365244d01892f0b5e4ce2400c15b28a11fb60ac90468fc3118431b9a428fbf1bd417982f131311f561718f6c8f9f154c2de97f88f8f0e847c5952087cb19e4386931c87471e2c1f283e307461dfa3dbc7b70f8e2f723e5ccb7195e105465847c7abfa1edc2078bce8f6f424cafe47a78c421e86cdc86468d571abc8f4428185021aaa3bbc55b111a223c43187f5087a02f405a81de85f712a42f5843d05f6156a3b7d43b0f011aa66ae81d91a911a8e1bf83891b19123624693fa8d03117c55d932d0cd118a608387d48c1b068402b819e8b9b01749aa45c391a61b5c31c459b86ee687a2c4c6af0b0f1c84c7d45378d361a5c63945318b9a46c2241c26706e60a52235c8b7104a59ac31d44578f26563a222d9c92a291106380922087a3683ccd292332d750e46356891c871f1acc99d438b882a1ff21adc6d724250cb61bd819e863b18a4224866e86232d545a542d5813e12e4aee400f801e3fec7ed82711fe90b260e49208856f3dd415b902302ba3cfa15bc15702a23ca2148c79706f2552212bc2d707c50916aa599fd0d1908feb738db484731a74532422f81da4ada0f0c10b289d06de37686f104ce050cbbf836c82d3236c1c481612a9a5c1a0a1c2670d2504fe18e83d10ede0eea09dc37502731c1c944408b8e861bfcc5340778dea1bb419940638582578201fc0ed0d5100561bc83e6801f003c8b682772231003e13c82732229001e3a9918c800b071ca84400380b640e2000c003060a00547cb8001000e6b74bed4003802a3e5c0028f8f05223c540078f9302a6000400380e100c601dc09f8f9b05360a7c0018f991f3e3e8c7d5820708b6020401f87b3283a3e4201fc3632b4a48242d79872802b000400380c5275d000e000829f1f3e0a6c7cc82a11f5a0a747cb9a9b2419000600380ff00020a4400380151f4a3e4c0458fa3000a3e3c78a803f1f2e000c3d992f925d61324ac2864d357204ea00ac0051f1e0a4425384a50029000e7c9803f1f2e00147c782911e2a054c00381390002022c7d180e100f207840018fa1245a19340a197f6807f04e400380c9353e00147c782911e2a) (ReplayFast.packedGroup 6 0x4facb9399d71256101c507894683f3034c06a893132d6035e2b092f681ab0354069891681ab034ccb5873901aa035c4bd807300e201bc4a481f90c6616dc324870b0e1e1c344a68919128e0cc4cf1877b2edd19262d2926a8c67169437f807300de28bc2a191c91232133c26f870f05c23f0490189350422237c3a1953f118e235420386330c9103562b2807300de2524ae397310ba216dc4a6905d128e53d4039807113ee46e2069d96b00de01b4012801901a613a406a40d3b2d601bc03680250032034c06ac131056e1594b7f40d381a665ac2b0970881a765ac39c896301a60314037806d01aa27945468acf0ac208fc15b96e703da04840c8818f02f6413c51489b914b256224dcc70713ca01c403783311f3a0df4ac683c5084629dc4298abd0d2e634c3c9952313710356cb5896300de01b44fd80d50ac208fa06ad96b01aa034c062807100de07b42b589c1060a0eec4f78a11212127be06a80d313820c141dd80c500de01b4cb581ed0ad60adc0bd818f03a6258c03980712fe21bc4ac489f502ae3dbc1838f5e9383034c062806f00da65ac0f6856b056e05ec0c7812103a6258c0398a571382284c82789ef2b121bdc37893bc94af678cc09974093f701c4037806d004a00640988a93056e3ff4385854503a64a14bc388e913f6215ca8d8330945f01cc038806f1f3a557a4fac06f2c3242341c28a2e8e77142cca84739adb61ce238cc7190e751ce639e80d501a6499c1dd896324ce01cc038802713ea296c1c2878d29d61ce438c91a714ad53d62a484c712f553b630c988ca9d701c40379a38a98f09ac1b654b780be627aa5ac2672a9e0dac37586f505de073c3ae87732a310d9637c8365340152965e98c030cf6301aa4dc68d0d260aecd00516da2da0bfc36d86e12af1524634e89dea8f71d34b41546d8d9a516cbda545f8e0e044c2828faca8b70324a4d46258c4a07fc323545787623e2a9cac72130ca1e1c2c386cd0efa0eb49ca47c78f8e0e842c3545585c620949a097cb11a92c065808b88a8370dec147540b81365b329e7c37b2835485ea059978a17312dcd124431ae6610c2104c06d00a607fc74492170112082406180c92bf242e433293cf07ea61da85cc053242e022406495f90d5a42e27e1c091012e3f0aa29c58b097266ca8d6d1ad2411513e1b98366a8931ca429f97310dee42a2877c0950122025c7f850b18b62145a854d0ef30ed429685890a5094a42a2858c4a9094642c26aac34f1aa9106e27a804b0835511e37c943b89ce139401b53cf80a608ac30f99eaa42f014c91d80c92bf2485c0ff93cf0cc667aa9e7d3cf21736454029923b019242e4afc53cf80a648ec06495f9242e07fc33299eaa17307fc85c822aa42f014c0ff822b242e014c061923aa42f4f3c15f921703fe014c744806d2cae65a4331995ca79f014c74481ff00da50ec9e78247019e08ac321995ea87707fc8ca846d00a608ac3218f16a79f50ec02993cea87742e4236965ea61f1e249875439828612eca8c543580b208aaa16c7410e8a35f2a15c6972a25509631782650d1d50761b982670525506e3aa97b6a6b302749ac4e039b7e37bc2098e02a82703acb7794e692f325e43965207a406481cbbd540b8a9a152462854078e826002104c20901115016c718b90a7f3015421953ed89be14f2824c001209209cc82553c38b2a1bcc34753bb9c46152c71953b5876a6144ac453afb28e61ba34ac0d1090e165c2cc94890de61a529d6c6f30d194e969d2819aa753066c0d285af33854e9e01e80e902b201e29d2d6b302f14e8e04a829b26314e665ce8ba30a922e627f7c09501223fba23fc47f275a2b2a52cc6f10dee01cc52c85650a7d4e463c396d0a64f4c9cb3996568ce31bc437a867098ff4e44702869b18fd4e4634c869718c14e3e34c93898d2e2daa9c2c21126814e0625d969ea6ff19ec30c9a0aa20316ec880528f8e2216ec94748fb91f60f129bdc6af2f854a4e9499572a6c711f4d07483786fe20dc981535b824a4c129abd9911ac54d56ca380370c5e56fa457c67f0d2e22ba973c3812661260e456885103b2260c94e47ad8cfe1eb49734983930617c2522ca4507894d462a2955716ad16e61bf82e924065b84b1388df11d205340d7810520b220e442b930724020d4c1e187f5012a0a6cb4380ed1e3216e40ef534fa5f2416299ec4bb09154c363ad875510a224041e2930d2e1d4c4e387837f05d2586c17f8823104a20bc991885130d20d4c1e283c3053a4a64085815501da4c4c9944f2b9e56055c812533b85820ee2998c3c526ae4d2a993d3270c894cb637a9738a64f54ac111864aa64b59ccc4c5321a46666cc29f52ed819e651c976531b812615ec25280c0a5db1ca497693b4a62b038ca5b530f8f023c1cab3530d83a65a92982d6c913890cd61be8334a6070dfc1a95075a40a579281dd03b1eba41d267dc55119f54c0609290529e073c0ca9b488f86fe0ba444794b2a5ff1a2c37c52fd85520a9489e52f781ae5baa32bc6572e1d4bc638890729b630e04b834d519aa236c270ac6af1c294ba61c488d09f5706a47d54f3f8d2e3cfa783c0ff1e0d3e960dd8fa49f2b07647ca47ed83521fb2340c0410d010cbe154832ea5cf1694bf552dd8e0e5e7296dc37930754b5e0758080a5ab070ca5a52d386f25c520bfc5b302fd))) (q (ReplayFast.packedGroup 6 0x6de4d6817586a205d41cc96a1091a0b6c0db448d87325a843c592db036f49bc3e3417597925b7c0ba848d036e57b200cc01928bd49c600c9358a4d30064a05526780325122922c019288d48f600c943aa1530064854521b80324d527d6c0191f59485e00c93268d2b006434a520b80324eba8e4c01925d946e600c93b4897f006425f51a780324c927cdc0191f3536d600c8db49e0f00647834fa380323e8a148c01905210e8e00c83a29f4f00647d3480d803220323efc0190fbd0b5600c82d49efb00647be50f780326432408c01910210e3e00c838e8f8f00643e350e380324c22001c0190005424600c95aea0bb0064934411f8032047a031c01900c50b3e00c82cea0ab0064cc95039803254aa5d3c019174d3ff600c974a9f3b0064d0e4f97803252ba798c01934193a2600c985e874300641d04e158032577a6ebc0193029375600c90549ba70064a904dd18032482a698c0191a61278e00c89e29b9b006481c4dc5803267626dfc019291d36e600c99589ac30064ca34d5b803249126a9c01930a134ae00c923c9a2b006487b4d0b8032595a65cc0192cc52d2e00c93aa96730064add4b3780325752596c0192af92b3e00c92e483cb00640f24a93803253ba53bc0192911296e00c948a94ab00649eb4a13803249c206fc01901bd00de00c803689bb006426e41b794aa284c1a88b4b00e237742d28dc10d2e23d444e88d324ea1c841ba98751bae17e40db83a9242e5ef43634a5594260d442a48a551a5636ecc7686972f4a28a455e448d891a37841a88dc10bda1a5c49f98751bad12360ba8351169634ac56787210f0e0dd4c3a848d0b96296a246c0711526234c47092032cea29dc2db848d075260dc41a816101163752246cc891a1612346874a93b1da2a4a567c7210f0e37646de8cb730ea374c246869b18a6172e35782670b95123603897a12fd212342db8a76945301c4be08a28957b3444c968dda94ef1e1ca3997a31a2905d60ba83510e2e1e1c2e885672f46477a0dbc7870d5e099c0db85cb818a1df20bac351157a16cc1ba892102ea64a42e58b39165a5e9c59b45cb94ee2af42e58cbb1bae04942688b4b00e237042f69a488b9729dc5674175803216cc3c385cb0ef205d4a824acf8aa25d7c65c86790e1a28bc6574abd9bc22af459a975f196d2af62d089331ba5279600c87170ba2159c4f24a93927e3742546c62d2f1d29de2d085a91b71296e34c999e94b31abc3c3938d0efa1bbc37687230b2a569c5214a578d5e1e1c9c6877d06fa1c8cb708d1294a3006439190e307625412499c0191266172c26f87210a6254121a8c8f106a129261bc85af2b2126c6b0886d330351ff623e94d081ab16a420a80d50da21b4c4d887fc945f3cfcb4549fb8aa227ea514c6751bb5284eb4c8dd893df189cc5547a58d5e502238fc2b9158627bccfd4677ad2e5c421a8d6df06a10316a5080c514850d465a583511b6e36e46ab87a5003251cc41a81cf0d6a1c7c3c38627341e6694d14923313de122cadd9767315619dc01082d91d121d649ce47a580e237046de84d11b7e1e946858a490f0e283e3578a0f27211e96386861905d21e924fbc0192c5249bc3e382db272127d633c8bd086a32d2c03883511ba637146eb86970b52234c47086af281237442a4967513ea37521a8cbcf0d2e168c4fb8b4b00e2284c6e6874f108228a46e59473341e20d4cd285b708fa0df412780270dc20d42514c0712699284e5e784150d2e168c5a58071142211f49ed4a1180321abc3c393912c524da4346948b0dda17e2507c0190e465a6ca45877c93ef357c6b08d59082a1a5c6ad8d590d5e27dc49f49fb9e7e5d5a4fbd40932ad27d69f092331aa527be37799b328a652a23d2c7a511ba5eaa4f2d30f2811263e1b994b480e31d040388bd492f7099cc0b814292e31a2c1b6495580320dd40b9963709126152486c3752d9523c63c38e148bdb3734c8d8de0856f0064a1d939b006d08e637c80d780324fba038c0d730ea01c209bc4151b01035e00c87430d5e29449ca8070818b18b457b4073849e08e2038c745174901bebaf8b1a80db55dc0d240278e86486a012c0eb026d0066b9b806d32d6009c012801901ae04c2036c4c732d5009e486802700da23c40368073004e01c403783cd056e03143759374856f01b437280c480db263ccb5890d00e625ec2ab806d0ac225c44bd85a5121a263c4aa81252f5d01b6013806f00da0adc1ed8f3080e7009c037806d004a0064cb58073131e24342f682b7047e04c40f592f68bdb25544868027004a00642a28561026225c4b718969024a074c4bd85a52a6101cecb5898f12aa24341a280730ac225c409285650bda25ea039c90d098e25ec2ab92f700e5270634b86489373084443c49698f2e0de497d49638f2a68d21e7c1252c8901ce394802700e601c403789630a7e1bdc1e78f9c92c701bc0368025003204c479843cf879e0cea4a6c153029a38ea062c027018a0064b7289499e7202b24a3c5ab2aa124d62d6956492630dd4b9e492b86fa2a8a48cc5730915034e2b98164804f009c4b480d3123215a44c74919adda034c4c7491786fe535490040d381a61cac1a448d5833e57dc0cd473984225452324c743319118ce058807a83f31524b11986081ab1a5c7cb40d3b2d61ce406980d5129224c40fc85b10ad6) (q (ReplayFast.packedGroup 6 0x1c9c19983310a66457a265c67f098b15345f343cf9966090c2a28727131a132c26280df02920f3c1e84cb38e4e2cf2658c70b0b3e16ec9354caf8ea61b32650c5a92ebd324e92a855f18af10bc9f54c539b9e19fc70f4c4f96b619fc59d4b35839e037a529d7d914a52ca63a29592963716d437b8d61084a54b258ac14724cd2c0e9a0959f26c12bc62e484870b2529f61d489309433090450c4a57825a00da520c5a70b4a37b250fc741257126ce1ce80de904f0dccccc44e189c243da3fec5bb2482313a3e5c5251e2d1ec6055842e8dc7053496846a980de2f4a2e9c5a109a258e492c45cf8abe46a22e3c55f27d50f3e2e393ec826b12b495b406f80de266c09a41698f2a04e209ac13532ce04d41e786a92a6e23749028ba507122f34cb98bcb0b5e54dc46e920507122f34cb98bcb11be20e426f8168879f04d4037817500e234646898cef1a1a345c68895370b4a237c1e7837d2b26308493b81d31a2e54dc47388b10e1634446868a7d2ae616dc68785af0a77549426f853b32e90f3e0ba8d191a2e54dc46f88391a225c1c2db85bb1a1e16bca9281611412322209ac06f06f216ccaa9813485230d14148413580de1b8c5ca86a9174a07ac3ca81350a8a3c542e785d3099620445098a770d9904d659a838905d2179437d959b2a6e62d4b1288df11c212b40dc8839079e2cbc6db8cb1026a1a5c50486490b810f3ea9b88df110621ec41c83890e1e1ec41e788792f9251bc1088af1049e4aca3d8c7cb195e17d434b85a919661ff424b47318e4a0f42354c17517a90d0e244868c80df05d435189b300de0d0c35487310f6236145948557114a566c46e85bb157a360a3d8c7b10a8a16d4aab8121104e2ccc58186570bd6413a413cf95196a586c0aa904e8f630ba49018f0314ae589c46f814d1f2a2094d35473193661aa417481750d4601bc1a185b50e1e1e4c39884d71446157c9f58ca102421ec450f47318f260ba42da87310a8a135c51193eb0242287c2db905b2daa195c0aa8b028e631e4cacd8f030b6e1cc2354c1750d4626cc03783431a92209c6ae8b1b0d52155cb7048279a9216d43878793104e151426b8a2327d6324c0908a1f05c21ec617f85b70f62208a413c7930b6a5c1c2db97870e63074ca8e434382ea358c6f18d8d0686377c398855716751cc6bc581d916750d0e6b182e916760d0c5118cbd0242586c98981550432209a1a1c2e90e1e589cbc5814d2c8e32f2037c9b30e1e05d43518b1500de0d0c3988d8b1b0a566c94285b70b76237c6c188390b5e2904a9247318e622f22616c5af2a491cc6cb182e90e1e480cacd92071e06589c52b88df095a06bc0a68f95026a20e439885c133bd0d0e0378175076a1a8c4d98b150e1e2cd41a18d8119420f3c594434385d230b46588343165e3b7c79c8c4d04325f248ac8155104d295e17492032b36481c781962711be23a4256883910ae684ccef93610536295a616c5b30bca0d0c76f95511e7230b42a2855132824c3458188252f7930b617492032b36481c781962711be12b40d788391106677c2dc810b138a170259ac70f1b9232dc1e78b3480df26cc0378d588a7715c4ce285410a761124ac2406f992630b43a6806e985b30b42a88b1a985b1c3c038981b0b52355a58ac1751ac6373c3878cbd16760f3e2a883ce936705d468c8cef19fa26cc6888f95162926ce68c8cef136616d467e87931912135c511855f0242143c50f85b70cad26ce3858c891a1a26cc1e78b14957b0e24902932311a216dc55e8352981f16ecb7c4abd82c228ca52bc0ed26bd28a6ccd993e936734342a88b14852307ac49782911e291a8e4d98cfd13661a8c6a446bf8d7e5a8c25b94e493674d5c1bf99911a3106de84d8f7902a643e20bac1b702ea1e1cc6c471f8f0e1abc38f85f892531e1c3e341b7836e1e1c0ba87c78e0e26ca1a8c72106a1172e30c870d0df639521e3c787346906de0db8adc86a31e1c2e541b7836e0f1c2ce878702ea1c1c494932706a237742d38dc086a31e1cd1a87c70e9a0d449929a328f8f1c8461d8c0f18a230b40ec859f0f8e313a494c1b7078e37642d38dbc8f8f175cbc487c70f010f1e0db878702ea68d41e38929027628a497b869918ae155c6284a2994ae1a6461d8c5718a228a46164a579b0e37846ec8d5f14530764bc54929878e05d43c39a350b6a295c97b84d725f6155c4948a2894af05d43c39a3519ca01c452b874f118e20b446f920318ae5ef465d4a5780e257446f043c782ea1e1cd1a8abd02760f1c97b86990b124c9461d8c5718a218d61be95e8878f1e1c1e386991876308462b8c0f18a230b4357872313065a6c412837d268218d4af443c78f0e361c6f08d131bb232dc6298d5f0e4607644c188252682295c13d83c6957b05d43c39a350b6a339403892e50a8a4bdcaab84d702421d3c463882d11be4bec2ab97ab157a69aa97dc07118ae642465d52e582ea339497292faa64f0dd43ae52e58f0e68d42da80710e42135c99392e5321232ec99295f2a64f01c461d990919414b9603892e518a14c964c687210f0e1abc987c58927224c2652d877ca5f71e1c0388d871a26376439192e48e3f1c7c06252f79bc25e546ec52ed8bbe037a036c06d034529165228b80a5cb231c4c14a4584322da23e3c16106fa29121a8ccb50b4e32ba16dc1cb0a85) (ReplayFast.packedGroup 6 0x38c3fc452b8e4a14aa037c72b00dd03562a480d48cdf19bca52457d8cfe15f27d4c0e31f510d6e367835a92f70dcc4bd50e981fe4b527e1c0931f8517be2cf85eea1331c04cee45c38dfa170a846c06525e941b603499189baf625c6eb50578e825852827c0652b61356e1bc8d5a880300cc20043fb8e360fea6eac0d11ba917060da85c09b6b103c8b94d2b94de34aa3a3c4df1b690d6e3a3835a8c5305743144fb781da6aca744c4a926c92d3e38097d292ff1d144bf4b379f6e497a2b5d8531d110eb62a68559169d0eae1d683ab166d0e868ed85df07410a462b582908a4b14945f285a717ad3e6e6ee988931093e463aa828e9f1705ccac4417182e23d82145c28b2b413df65c4854917093de69f985409e5f2d6c58c838516553c5e84681571edd3c5614e97849e07071c3b94d058bc250ca67cccf91a09161e3c39a2b1ba6161a3b7cc4f0bae1dba57ac3ad1f1529065208af51bf53b1670f855116b5351603b8d430cf2351272acbc10cf22f0a713ce210a9238c2670cce119a5333e2da8725088e158426b8a033209330ec498ccf0b52330a701cc4f09be561cba64de3b15e573a6f0c0c9018e032c0f383bd10211ade35b97109bbf1524c574ddd8e4a59426ecc5a30b4e389a6e4c40f1c053706c21835e9b7b135cc844db7b1620ef26c6c70b0ec9361e1c28bd4991357446444d839abe26c26c0d97d2dc9358e411882f24c934a669485a31a35357e36c84f69abb263433a4d598f261b32117d20311d2215c90384ad2f0e64ac0d7822e9aaf1c3c17081250aa2591a6a4ca612ab20534bc34ca7994e169c65145018e0a190c280420984125afa68cc05900ba069268bd17920da45aa507c5b533ad1aee685965e80ef283c03b43af875e1aecc7b48458b662112689d23d0b2534465e5935b17492fce01a803300422fca1e4c3c928b9343e382862132b934360e785e297e7263468590390c8901de686807717e626343ef87290e0a263431094a332ba469c37c842723124dc4d1284bb0d1d3436a8a807699fb091ccb4965c8a03140437c4cef838e4cea65dcd612b7d32de3ca837d079a66fa65ac6f5316e191a659d4bd131a095ecdb8f0704ad0c86158832097e71cac1af807694a754dc474885711be20e41c08879307e4d824f5c12113d50826104847a941f1e1c4c68a0e93d7294c49845ab883a36e21d2c69713d501de03b866f098e0e921e7c5ab0eb90e961d28ac300ee2fcc5fc8cb315ce0f3c5e081d90cda229447388b12ae60e9465a8bf097e701dc3368cb3079e0e9433c98f515d22f0c0ec88a511ce22c4ab98bf3196b24c41be988f2e0d2b0e1d485f78e4617e21d2c07715860e941e780770bee1abc33643a580ee19bc26383cf00ee19bc4c68cb7074a32d265bc077079e63dc65ac66d0bef32cc65a8ae717f22f7445285a711ce22c42fb81d9178132d633c98f517622ba47ca8bc2996732cc33c98f50aae2ba2659cae70aae2fe21e7c0770cde0f3c1c984032b3a263426184c904d205ac93488109587131c337466d958630121e7c98d0cda01dc1e7866e98af284c96d466d80ee19bc33686c90992315a629cc5324ed315e3ca898d002a314e0f1838e95eb16a47094ac38cf23022336c79500ee263433784c30cda19bc26484c3336e03646298ac30de61b9c57a4c5383c60de42d7816d0c1a02b4d014c4f89be692a57ac6ed0c5a6804245869095871a34347848b13eb00d413647cb862219e435fd0e915cd19be82b89f520ae2f3a332cac30d2101de03b87270cca100c0b5866e8ce31e5409d466f8f2a263435f86ad0cdb284c366466580ee1c9ccd286ad167a66dc90a4663899e272a292c5a50b522f6a265c3771f210f3e1ce839b06610e9e2b08f2e874b0ec41d78330866b1c1c26c86f88663130c26480de86530e941d380de80ef01dc192c6ad088e19ba120c28f286a0a4a03bc32509ae1c1c1e7872704821a7435a84cb1ed616dc03b866b0a860ca4ad14077864a090434e83cf0d6a132c3958349316a0df426b8727131a4a94199833100ee457c29385b5197509064c687cb064a0c74649872b131a0d2433183352fbe358419485250a3e0902292c4d715ea16d409793cf0a2a016c82381a4866b1cac1a48325063a324c1e787270a4a16dc12097070a460cd2292c325063a324c33184d70e0e1c9c336866f0e0e1994292466d8cda14e2331c4d70e4e5c443388cb70cc60cdc92b8147196919be3138f168a571bcc295866e8f9719d4265c7cb17a90c96192872b0ae2132a3e5c67f18090c96356842b099664a439583490f6e3b142fd86630e4e313c19583250f961bcc3328542989f10ac3db918f1722313c6298ca117c1198e39397110ce2149c19b44cb879e10ac39583490f6e46ba224d25518ad0f3e2a2872b079e132c22482410d6a1adc38384d70cc60d2465946638cd6198c70c8149065259bc99c4cb3931a32cc0e790eb077255c47cd981284830c7426b898d069232dc1208e190896199465d85ad0cea4ab265dc707342a4152120c241063a135c4c68147065600dc41a9a150b5a48a265bd7110ce24262224c3cf0996135c38385450e4e263492b853d0a72051c2248cb7196a198482a85b5342932de3938329358132d622584d7131a64fc7be8cb501be68543a98caf05b251b265ac0c928c9132e26599669967)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c0f1839d002913f63ca872b07c60df494d83b688d754545c54311862211ac27e8aef00ee52c45bc4aef89fa2e4229bc35b249623aa27ec99b062201dc9a588df0e8211aca8a84fd30662dcc29b44fd95de13f403b934b11be330c3a0959289fb01dc27e4aef80ee1c2c6088c13145e1544577446baa2a11ac6024a299c3e16a41d1ce1f16b63b141d1446b8622266c03b951508d50c4618887978c4e28a2396c4ad264913f65b987970e824d2c46f83790b6611ac29b9833170a2e0c79f85a9082a13f4144875c8a6f2dac5b08b6d0b525fea235cbdd17ce16a49c443119336545437d831108d619b43e587412a6e237c2928b73118d11ae188985d2a2a1cb462d95d70a6e11ac58085491efa2fb4c198b6c88d71904acb8ce11c4e4d2c46f983308d613d463543e386f20f8a396c31130ba545439688df104a2e5c292938916f23014bde8b9087c70d141f14a419bd637ea188c3112a2a1cac1a28a41098e19ba520d515098e1edc8d947fb8136027c2cb45379482337a188d3af080e54546c08df5062219b43e587fa8623617429b95d718b61afcb9583109b0354549ec99511b012cfed3e8b3f21e52dd610c8b7499bf3ca46024c5b98b61cbc2a488df16024c7c41292572f76337a3fdd53711be20944418de30ff619e45cb8b752f7a2e326f1cc5b271e41ba29bcdf530ba1cb446f88b7104a220c29b87fb2e5655b46978cd32f7a31aa3fdc7fb1bc514de39688df1106316c2fa85370d324b229dac3792d954ebea8a842b098e101cc2e872b275e1f2c35f831118ce575c34c972aa75f1cac1a2842b0f2a0de4b6584731dcd37e61bd8df8a75758fc26c90549a273734689479b828e1e6a7abc37d05863d5a538c69d14e1457e3108693270229925acc6fb16b2237c39686cf30f52d664418b5899771bcc8af88708843555c0968429084232ea9cac5b5003a04bc03643a3824a4e521cfc39f0e460e8a9d4c5af33694e7613589e2964335b40928b20a7370ba41ab5395acd258843964ded8d5e29925dac7451769373e1be946e8ff71b6427b8dec85470a8c3fd4d5f8392037a5accd5f118d2cee2a48b58875b0eb46e7855116754e362a685f4a71751343f14b73a71e2dca9c4c70b0e824d2c47588df16e6564c9c44b7396e61a6c5ee53758d5a189c3aa8ff934de5ed24a9c0a92ee9003e04e898d0132003c4a95369a7ca4f7414953658ee20d0a145c05905152c7e2ab8b1e972f2e5c5cf534da69a639a99dcbc117732ee45df80d517752c8e2a88b22968337fc6f8854b16812e5e5cc8b9d172e4cec5d0534d8b3e169c5ec52c998ba28bc6324e1782021332701ce17082a37fa29dc7250b5e380c223853aa1ef4d3496443b181be43dc1d8994ca6ab0b049a34d4d8dda1bbc9aa93468bdb35342f6535f8dfa508215ec2bd0b0d248e3a187451a9d1dfe379862d085e1452126c24d12461dfa9adc42512694d6634786910c5a122a8aad54f0306120a152c2a5054645529abc38f0d1d3206d3c8c80a68f21549a3859486874b4404e80d7068600da9aac2c105721a3a7aad63f1ea9492e368924aa69b4854d1b471f8f0e1abc39088f10e3d4cee33c80d48efb1e1c357871f8e3e1df2993c6970e9d4c9608585c0a63f1a5c34c8c5e9903381c34d8c809c5b1d043a18e2ca0df17d429bc5371bed40ae34b869918793d5606b83349e933d240af81551e813d267aa815720dd14c629880de9e6b0d9c1dd8367038e0db2702d02b1e923cd26e4cd4d1c0a19f46e44f758d9e3dd2679cd51082633ca989d31307120e146a5531399e20e0467f515382e616bc27284890b31387606e97929c37194c32891529c0b19f433f8e1a9bdb1d043a18e1098d30e146c54c5b98d21a5c34c8c5a9a9b4c4c7028e1c98d331a434d8dec99e769cc6a68381070a33ca702c40f08263812989c411082637c278bcf1723512cfe34c8b3ea4971bf4925530db3021a32360c7210d8263e297dc6f10dee073c16d50a9b49a42a25acc55116b14bde9dd8b5ea5eb121ca6c52dd8ea60f84d014e138a5e0cda6fdce13081e37ea6f5c411082637aa224c55f0b8e0fd422444e1a90e138281dd9a52b0911fe247847e96632cc459d85bb166540ae81d815902a640aa270c6272e92138401b412b820a04ac81b4c6d8c4e4b7257ed94118da153c57e52eda5da2bac2a98ae4a5db15642aa8bfc9ebb001c9d483e6995f1e546578f0787d23c1c1f14f499eba3d22514c6ad1452669212bc25729791c663c88718a5cb452c0ab907ea5b74b6c329865523794b6e8a3865122a14b5656d868ca5a31a3c348809f01ad4ab614e92ac84af492412b52b9a2163f8413b913ca55b03ac166938b00f1294606e931e91b366bc19b46398dfe236445d84130c721b74b0845d18ba229426fcc5af2e2d32ee81c8cba9bb337646fc859f1bf94a960f2860ca4d705d465e4d9d9b2610546ce476fb0ea1dba694d9351a51499e3c986148eff0afc3bf449f880e127a92bd7e11a59170e39788df11c222dc2e144fd916e220c31c86dd09f948a6b428f5e8edf1c843b74137882204da4ffc9ff159e4e7406f51db84225ec2534d63f14d123f647e980ea31f01741145179849e684a8b9c08d2d0a59b4c66515f825e04b481c51598f0e548a87bc5e125d9360e34d85a9081e360a875c1751b9d375606e8dd48ff3) (q (ReplayFast.packedGroup 6 0x437429990d89fb706b49a280e51fb540c681f9041207a000481882ad012e01a497bc1ad01ca538a95dd59d34be1e9a91dc12f09b942860e78b38a1371d3cbf688ea87f716d41fd430b8e260c2cca588d0a0bb0b841c298ca93071694092854b130613e6412888309f127962d989e489f30bfc37084f89f3b1abc7ce4135870219e4973976b29620edc79387ab01da06bc153813498b7294462d505380ee60ca826c37d1b020902812c5c7075939fe9898cca9aef30dc34d8d6896bf088c11080369637041473f4af5867e1c741a443218dda1bd419097f28e4f0e245048d770e4d27be1d192f692f337140a5433595d62b644bc8ad4828b528c4f7847308d212bcb4f8335028a5f1252cd5db0d9905164f784c90c42528ca8a84af2d3e0cd404f86ef028a08048d89356828b11a43778473095e5a7c04f905d2e8616543a99a6f066205142a049efa94612bc38286212a2a5a7cd3284d9066a28cc1e885890e360d7a393cb5f07122c9a1e8c6f9248e046c82e43358b120cd4141835e866b0cd4a8a8621013e1324198838f26ae59745214335895e528c2ec969e863b2f145d983811815066e035809709464c62028c0fb033648ec028904d02b653348d4419ba99a4a9c0cd410f834a0684087990e83374f940e9819b294e0cfc3c880148337074c18e99c503350c7618e814d02aa414a18ed02502b6426a16cc31d006d001e003862730261e5a003c7970e4e683c318800709120f42003c7270c4e69340038b1b066a1cc2003c7270c4e6934d0799a50b6a1c1c39584d721421be46ad82f3025e685428a800320ba05a44f78261346a0dec7ae8297000e46cc24382d924d127be39387070d5a669490a89ef33f6149cc9d4a43b396089a368c6d10eaa1d4c5218dc1044d290e3c686d1844e1b4409d94a3088a4aea368c20104da576cd3645dd8d5e1e1cb148a112722040425786d10bba290c37693090bf117765a585dd0b5e2962368ca11095e4e4408086af20524d6401a82af16962bd413646178dbe1b4430b4f8d8e023e329c6d38d0aae15445f2538d95c2152457245358a5a14d492343b38192031c1d94a7191be237444b920514e14e2607393a2a6b708fc56e4f4986c256ca0dbcf49036d3d0613082949e57654c795815d02a23d027b9d68f091531de032806b1ee5310e62198c518ed4c963a9960ea637451c254914ca39301dc1db4427884e107c8e48d0a9977108c65d8644a52b5824cd783668f371c1437986230e5235843cd8036a393051c8f791c9048d27162dd9295138947be39491ee8cc711f42db8662a617108ca6e45019ac21402585cca903b22c2a969c70117154b2637f870119a10e9637e83a4a5671c9ccd2921516794a4e949988a911b08644464c398e821d1461c529b86f662725dac7411769495e56f841515c140468088ad2a4971474a3c51ef85e661e28e5c149038661acaaf45ab825a08e2212c561084a16aa8d9c5b5025e52dc4384425825e10944385157825e4d6a879c413197d41d6177950ea0df382c20a8e22a0ab0bbc1d4950ea023086456a4cc38d32330a7f3c69d29c93e5e13289f69ebb02ac9ca4f59882610446c745ab8b563e5a6b7c7970cdd2de61168201284d2cee0b7836c9647491c01b44f1882a13c4c3049f78b5e561c15b43a3967661b20f5c1eb0e5618c44fb83a31f1127de0f5898d0c623e244fb8795346a66dc7f3869d0d5a0e3c0f1927706fa1f2cc5a8b78963f3eb4528c0352e39282658f8b231add255692c8f591411000ea3099f1000515ae2b58dd0925f16d40b98955025e52dc49a41eb8c6207ac27ed9c11ee907ae3ca872b0c6207ac38385b502d23dd4b1682d72e4a0f8c27e8a51336e018c1a294bc83d718c41bc8f892c860b5c3ca872b02d20f8c1be81eb1fce65c47ae869d076e24ba7aed1dd06f2590c16b9425098608ac1208dbf0156017465c8f5c9fcf3784298c267328507ae8ee83792c8616cc0f58f391a321ba437394e90996500c01a942504ca02a4359880d0a62122a703ce071c113e263188f74986352c46184f75844e05a2762cfe70cb24042713d1cb0cb2455a2b5c26b0ad529c6b898a712cb1381e71880d51c4137ee209938c916b565c83a88b49bd72374474920510ae3e243b24de385de378a6e1c1751b85378ea8797d11511360616187aa9ab7189c82a45c38d2e10542e146d1849e65522e1c6fb0b861b44367963099bf03b43714235846a4c2a457c5530d2e22ba661c2192c1922be45784111ee932de66b80d5199532cec578ce897271a6434b8c1095e31684c854a29836a4c6a35cc6b91ab50ade3fd82b68f5b15243d6469581961a524b4c4d723dd0c86190833a89fb0de40f3834507d111ae390977082d327dc0b4431185c20b8c5c94169aa2a0c440b4846b16f201dc3958cb30f2a0b5ccdb87c707c61ab43e58cb68747131ccdb86ad0cdd05a627e831106ee0e8c2358169125f2f845f680d517fd11ae188872b24a61b9c0f5837705ae4acc93b8969280609841ce89fe874713f42359515125e60243ca87c7074524be27e95151c0e0c44235837708ae28a2298c92f0b662bc42984b978b522e5a635c2d71511316e0a1943909152e5e34b97fa96f319b4577c6ad336d11ae5c8846b062213f433c99b70d5a2e324b4c34512d113f6188879505ae4b4c92484fd0d9a) (ReplayFast.packedGroup 6 0x56c870818d2086183c8a5815d27ca3d7a39dc1b50a464532333d62d163d1986086873a8a6b149c8a3415b808a14d47af815b20fe05349fe904282b714d47af94cd0a6a3d7c022914b02b6021482145fb808a023229ac1d300ea057c4d3914b0a4e01d40e9815f2296424498d914702b2410c4d3810d01d21cec8a29653008253c4a42438d821a1cec03a85272ca5083e0bd90e081f73ae41a5834f22862ac49aa40e18a6641fa065c5732d3d011607a80fb1fc23d7c1079315041e0e348a880fb1ebe03fc87080f51fc2040489f80e101863ae4022844f019607748a58535208610642fd914508c2453a2fdc50b245a0fd402f86670cc210c428d8fdc88333d7c8a383ff88b6453a0eec463229d032e0d781ab205a453483f914b08b2032a022c38d22a203d407f90e1008a06bc0d6914d100a450a065c533228d01163dc87f70f6a1f043d987e7041e03ec7af80ff21c203d47f08101227e0384064804520863c7ca1481dd1f52442c13783c1227a57641009143069656949fb90be808b1ed43e0838d22a203ec7af80f51fc2040489f80451f52032a088c27301971a2489e40458f6a1f0407d8f5f01ea3f84080913f2292698c8a380cb08d2451424794e10832011413782730c62442c8c7913c81974524d3191470196452c3dc87f701f63d7c07f90e1022217949d8411181f603fc8a590e126b62f3429985eb2299032e07f90e1205a0ffc06591490bf64102065c0e1020244fc07a8fe101fe438407d8f5f071a45441078545205a14d482183ff08de1ed43e080cb01863ae41fe958524a2146ca6481111f5a40c22fdc0ff21c240b407080fb1ebe083c3dc87f70f66019409e81dd020244fc10780fb1ebe03d47f082c51ea114d63dc87f70f6a1f043d980651d6e3aeca1491693436077c0ee8fa90b4e0b1489e868927f604f48a443ffa28e1ee43fb87b325f2083c1c6915101f63d7c03280ff21c203d47f08101227e03841ff84a3263645242fd852320fe50bc85f8f3d0ef64f048a143ff8f66218c9959389227a2b2c3449148841f03ec7af806501ea3f8401d809101fe4384080913f018e030c75c815f134e05647ea914b208604342938523228e4c6c8a681af0a6a0ffc3d9932b10c63edc9c49485087a450c89e914507d6492c107805f006d14d607d8f5f01fe43840af914b134e05648218527021a1cecb29438d81f63d7c07a8fe1007603fc07085351fb6452c1c6914d20ee594c81e807b2123148c4d3503da0ee451c255838d229a040489f82a101f63d7c03280f51fc2024407f90e101c21ecc81e88b3035242fa83bcfdb22960e34820c51f22990e367ed914b0a6a040489f82a10d3a03ec7af806501ea3f8401d809101fe438407084ad035e578c98b932b071a594c84680fb01fe149c4d3438d9ebe4ad44d38527071a451a7edc535228a040489f82a101f63d7c03280f51fc200ec04880ff21c2038422f86690f663f6c8a684ad035e22ca7edc0e1020203ec07a8fe101fe438429a91451ebe00ec22f86691fb61ed43e0815f227e40f485f87f91f52028c3149149227a09bc821805d0d161914114503d8f6a1f043d98535228a040489f82a101f63d7c03280f51fc200ec04880ff21c2038481e8fb71166450c0d5907f014a123c8a4858f02f23ea481fc363227940f625584a7228e5a348a44fdd82263eb27edd03d0f6914d6080913f054203ec7af806501ea3f8401d809101fe43840708eb91fb6451c2558fdd2296116433487b30f6a3edc45987c1228606bc0d481ab229a42fc83f9031022a030ca568729064e14d4848503d8f8244fc818d35322153f7607f90e11fba40b60d781ab229a148c83f4fdd9fb6451c2558101227e0a8407d8f5f00ca03d47f0803b012203fc87080e1018e578c995908d274e269c7ea9043028e1cea7edc46901960fd4928922d0d3a59fa7ead0e11ebe269c0ac92d920851896312988887670ecc59c4e719ce21d722bfc17304ce15fa7d2d23d319e00da7cbc37b052e0a3c0558f969c1b0b0c7fc4df582c25ad22bfc98f28950fce8af94a283eb0b843a1870106b21d3c4779287004e0fcc416889505fa15fc0fa80491c19361e3a9837b01526944c394d478e021d143a7884112fe0844220946f0586093ca0d4d2b8dfe45b262bc24f0422271a298d9b7096a14c46df4b358b6a32ec6e0484b8e825ffa424c7012c5510d6092947b086920466c38b9489231c542484493ac12087a248c7111a8d09462c78af684271f142488493094a025c0729429279207741098251312a483a376c4b316691a9e37e92c88cb31c34a7697aa880741dc0ac902c87270254a4e438da90a110c8da865922890aa6a518228805f5674154868b04d20bbc0178403072605aca0181e79022079c06f42a98f2a0bbc0178403072605ac15486b118ae0e3a154c3712b3a09ac1779a0f252a0e4c3ca87c70806250cd2f92bb044e1aac127964906960efc182868d0dce1bb43ae9949067605a40c581871a5606045608c7f09420f9c1c69111226e44ac7ee90df00d20aa404b92f6871b0b0c2508e2d1bea33941df9031071a44347ea90d7224a01a415580e529ae44a40d795eb0f7e483ca14438d877e0ab4353838d1f4a06b4a6b90dc8d4f0ab4250884b1092213435386a50ec23f6ca6b910e9fb70ab425080690cb2194c89a80971fb6))) (q (ReplayFast.packedGroup 6 0x45140239043020e01b407394510bd61f4c8a688630a66269c8a345c180da0ad4160913f27ce450a282c3f700aa11d4855438d808e410c07380e9157618a48a691450a66488c8a3857308b21fb2073c1a9008e410c083907f01ce3d7c07492130c521fac8a2816504a715cc91140e7808e41fc821810700da48948a2945128d61f4a031c4af0bca027c0239043008a010c12990e10c1e06f4934829901ce02c40dd91430572018c596913d227e09cc051913d2296011c3e187bf262e4ccc7c2914507ee488cab88a652b563b9488540e7a2960244257809f008e01141c680e301ce3d7c89f811f16962cb48a891430ec23a248a283f7244655c453293f8871b12a4035931901824c5c2b98f8524464512129c091095201ac023904300da01140d780e525c6077c14c87f521c64c1c0e2903720fd083e023904300860244254806b0bca01b408381b5041e452c30790e101ca3eaca3f92e30fe609bc14c87e902ca4fdc2b9834b04a640a44fa913c841f011c8218107095201b42e08573244645140cccf85315251420bdd04520fd0546020866880af071c8a140479d7206640238fe1008a015c4a44111a44a3d7a023c17b217e06140a890e102223d7c023914500be066475c820f1f02452a107c09b01c6179403680450322451c22c92b50f6a1ee43e087f703be2aec0d6914d228612cc7d18a5b03cb44f47d4913e832316cc23489151b823e620bdc15121c204447af8047228a06642f2806d1f561fd499592b5089e26dc0ee914a82a304447af8047228a06640bd90bf1ec2038c03285e500da180c3079223229a452c8a48191145215ec8a38299127212c40f24111808e02969129144808f011c07180e502a23d7a023c199008e452c052907f24e617940368f5f0c1e438440d88050fe90296023914b0332179403680450a4645340428f5f0c1e43840d781df0fea4cac1c692b4808f0114023907f0222029485f854503321794036845f0ff24ad48a487b9095e1fdc7d590e10c064fc43949a251ec248cc29c4111808e41fc0cc80451d7205ec0c290e1010a3d7c3409231229902960428f5e808f0664023806d041e21a43e28111014a451c2479149246615cc28290bf03c306c40f04505a466066475c8185128d083e0cc85e500da49343fb942f1036083c85f411187da114402385e500da3e1421e8acb229a02f425591490c064544870947f0d92044489f439fa56a038c9b34199873e45140cc806d294614124d3c4ab2d61141692b8ae6873f1414227819900da017c239847508d23d7c8a389a720fe2ac48a4818f15963f84434924d03060e7a558d14f07ee12bc2198145288a184a4d3c19900be0434098496990c64be421e801326511416b7d8504900b4cac3c1d387229d141628281990ae11cee1708d6314c114168a5819911e62d5a23fc3ff031d0666036804508fe4514282914907de0664a3284cd32da4534cc6873b24e6594c9378b308e7745348a384e900da452c22882fb12d24382286cacb228d066623f85052292113c8a283ef09d201b49f481991fc2011c247841710b6218443187bd15964ad48a384711ebd141602284af099a14142b0914a8a0b12bc23f85451e6e122c01a80211a2911fe022850b0a0a408c23f844f229e143491184af0c26176451981c5245d184e4c69147008a037c1c7829922a24b6c2558b248a1b11fc23a8f5f089e011481191470a16452c286805f229201b475c8acb032221b47f087bd2bee4b5ca46913e88ff011402f98b128b6133487184b504890e7ea1790be832311640c7c3f109465bdc95a415b80da45148a7846115b901b6022815b21c201b47af839f22964b940ae81bf20864fc43948191031e07b49548b5709ae37549ef418f82b643841cf806d1ebe452c0ae9043031e3ae430941919d7201140ad90e100da3d7c1cf92e5037e452c0ae9043098e07b48b381912a650f86364913e873f056c870806d1ebe453c1cf845b208e451a1cfc39f02b6438430783e1208e453cb8892db17a10f860ad90e1096a4f7a1cfc3e11fc201b47af803b02b64384022844f08de11cc8a7898d09860e7c3648063227e450c14f978504de09cc13c913d1486442a1cfd145228e453c22783e11fc201b47af91511e8a21b43de92b080db53340ad90e100da180c8a6914b244a45142fd8471229e451c7c2886510ba4ffc9e39043332a442a0a8d3ff21c101b60ad90e100da4ffc821406da29648948a2815b21c20114090815120fe06fccf391670a2601b43a9839f2292027c2578a13195d0e7e8a583e11fc2123c67d9237168101b6912812102b643848a5815120fe144c02281bf22ce679c8a283e11fc2613c0d18115338a0e7c8fc92a900da2d5c2b984df089e11c4b2d91471e7a11fc8a443e1900a056c870818d2086064c0ca80451d72269c7af815d007a452c823914707c2133425784b5291a45248a8914f227e194487a43e182b643840c69043134e3d7c0a7907f02ba452cd228523229a411c0df8099229e1cec08f83d307c245443c192db2d024efc8a1473b82b643840c69043134e3d7c0ae914b208e451c239914507da453c227814f20fe148c98d817d217e1cec0df803d0126041c04c913f01d6413c82894f30532385496d49a7900a056c870817d031a410c0c981952d0a60f423c914b02a241fc12b9910900b) (q (ReplayFast.packedGroup 6 0x452c04f847d02fa561c87081af025605ec7af80e900f105ee14c804f307a00dc137826103de509489e8259328a1702095c5eb008e410c03683eb07ee0ff48a2914709ea11443bb40d39d72011402a8fe1018a4534257914b008e410c036969f2466122c0be9145228e0fac87084f508a20bea062c09f0b1e07241288033004218b40c49209015a54649188dd3267101568a5804720860114050804300aa438407281a7229a12bc06990bf0b1e072491190e3228a13d4062907f0dc6179479e8721264103162c7817906ea09a4a6f80c51e79034e02a90e1034e453402390432296041c0d480e7039a00fc3eb8801056645143f992230fd2034a01fc7f5007d01568a5809f008e410c03680551ebe038c095914708b24ad40bd90bf0c520794129914482f701547af806d229604ac8a38459256a1ee444887b510ba1ecc431847d0416453402390430b1e488c8a284f507da5ac487d855d083612ac33c8658825711f402a820b229a01147af914b025642fc0e1809f0c063cf46e983a121d104ae1fe80e3008e410c314817b04da451202ac055014f11c42fd4055a28e029c8a58047208601b4022808900aa45142899a76814f451c8a58047208601b42278505228a453c27a812b20fe077c8a68f8510ca21a49678891014e157485f80773389077e874873f0a262d3403b81eb29462d22095d14707da011c82184f500d6074c021809100da011475b8ebb020a077c8a681c304525ac487d80bd25b640dc095946924e21f743f282e5227a217444981f308360f942ae422989ea010c432886910ba224420b855b0b4e12542f941dfa52e493c7c241a788fa082c023914b00da011475c80e5035e17ac0ef85050fea451498b8f85228e11c40d3420b9ebe038c03c41a7896e48cc266817f128d058e8a5816321c2011c82180451d7248ccab881a708d211c48a2914f29463d7c27a80eb227e0a2c885863717cd069e25b84cd0f26533a0b1c3fd096e03a47af8471244e494459e4079a29216dc8a5804720863d7c01e806d008a12bc03c84cd089e01ec3d987b910c64be44398891252e41fc0b19023228e4c6c8a786130886069c0e592db10ce450c34492fc82c712bc02284cd089e452c023904300da4514a5184f51f0a451c919957102c643842f58b4682c7453c04f806d008a4f4c14c86b322a212b4352864d0f96157203cc5e52296011c8218f5f007a01b403c87b91122058cadc914482c7011c9119571098e6994310842a824f698c03d40138222011c821804300da0e7c95a88f90d361ecc3da826f1086218c97c87e7259e10cc89f8013217e029c27492c327a21b240239043020e011453295db055e0d2c34690e3034e058a009d13f00c22634023904300da049c364915114ca3e648a3820b07d6004c8348ee4824f44fc13780610422011c821806d049e08a4aed82012b4a0abc321834b228629548a6873d024e09f440a92752f762c6c9cb907f0c1e454239ec0472086040c0828dcd20fe1a34307c1c5023d10ce137806104e64dc489e43d187ee429c919417b813e01b495a923304a215cc0f290be81f7011c821806d0a4e05ea001c003008e441c1fb805b086603ec2d787a281f7011402383d100b60fdc219873d2296027caff860f01f61e643d1d38114ca4dcca8a4799ab0e2d7c81c864681f70114aff805b07ee10cc04f804700da0944a2999ff217e0cb4872874700520984b2e913d01f62824593460f9d72011479c95fe80070114aff837b08e6560400185630a0e3702303c473008e410c036860704da147c293914d20fe06e481b924d0f724ad423b8f5e8c0f12bc02b840b21c10f468839580871b0114d34426d84da113c1fb84b724a2561402380451d7242e431383d1099a5ccc511842a84db09b422795850c4e48cc5199a6484db113c02292230b1e3d84cb641e5808e410c08387b30f6a1f9c3e081e502c909560239043217e3d7c071803d00ca041c049806d008a4514314914b1f3e451cb2983ed11f24ad48a787b30f6a218c3f387990f82082c0f781e522a2058c34286c506960954d37826d2279079602281b5036645348a184b919722cb40f24213a0fe083e0d580472086041403380e50086025c03680451d6e3aec82c87db0fba4c1c92685e50f824b3c3fa91690252049c24784e9228a015423a842d32da0fac8a682130f45018e82c907e80af451c25780451d72083c02b8f5f08f229d4266914d00c63f84027894880af083c8a380e9071a1ecc3dc88630fee01b40228607228a453c7a291510d9240b42e0913f21c64f9c02b4607895e01b402283f708e60944266914d0bca3dea1c6c0e9008e410c01e914700da0ffc03d420fa28e074c023904300da42fc08381a9041e3d7c01e80e9071a1fd43f9932b0fd201ec0b282532ca50e360e99147041e3d7c0748047208600f485f81a9095e01b402281df0bca1334227847300f645143d9932b10c64be401f942f290a41fc0e6931a841f42fc2578047008a11e453a84cd229a181c1078fe1009e2352159c0472086041c036914b071a51447af8505228900fe02290e3095e011c82187eb27ee00fc89f8b4b0566262201fc0472086041c0d487eb02ca15cc02290e30b82454403680ed27ce077c8a182b90c1e452c01f914707fa11bc3478627298100fe0d4809300d612ac01f460fa446) (ReplayFast.packedGroup 6 0x114032803d01d201ec3d98863027a0a6406f84b10a19010e023904300da41fc9128f5f007a03a403d934f0f6500fe00480032292011c821857b0fda0442004c0032292011c821914d007e452c00484a3228e010c0528f5f007a19a43d992f90a66018a052d14d007e000c8a480090946451c2389225228a14cc0239043229613d4001914900da41fc082968501ce3f82021d14b03ba3d7c9129145002711748a74009807e452c00481dd1ebe029401f914b001207747af914d00064524228914701623f842998212801300248a88013228600fc8a580472086010c7af803d0cd21ee43fb80d2808700248a88013228600fc8a5914d000645240239043008a03940708043053e4bf489f92710502072488590bf020e48948a791450c6e0fbc400841b10c21f62070d14d00d6451c03380e081cb03b41f04043801245440099143035a000c8a4809711661fc402140d3835a010e03693e707c100260099143035a00fc8a580032292025c0239043055a00248a280d31fc2010c0728129022201940794129808e410c0698fe101ca004c8a182ad035a00fc8a5914d0006452404b81291ebe019422c9319228e484c0704129889e00241c6914481a700248a2803f2296034c09480b11ebd04a602d804508b2451ccbe902306f60642069c01322860ab40d6803f2296000c8a48097008e410c0698f5f00ca00f407480f3a58a19a2069c009228a45340228eb9096665f423a837b24621332004c01322860ab40d6803f2296000c8a48097008e410c036840709ea028c7af80d3001201ac8a380e71fc202c428984711495039e2478f2c81a7000c8a48097007e452c0099143035a0ab40518f5f008e410c06980b11fc203942479a590f91034e0019149012e00fc8a58013228606b415680a31ebe011c82184f5080e453406980e501da3f8489f914f01ce216c4318f45228e11c491a85192216192c28b9a7481cf000c8a483ef008e410c20d86370516442a069c0032292025c0d682ad01463d7c1f78047208613d4025806d26321f24a7f87d710be4c443f88417091e3f84027983d04de4f9ca28913f002203cc11e913c8147019422f80e9258a0542009c03f229645340019149008e410c02281cf09662ce489e8013228a012c27a83ef01463d7c032845f01d205443d987b52656216442e8417091e3f8404c8a7722a20e4ca9e81a9035615cc85f907f02f2045419494ac8147011c821803f2296004c8a284f5229a000c8a4806d008a028c8a8908f14ee3f8404d848f1e5a031608390be814745340e7804509662ce4001869d0d21004e088803f229607740748047208600f48a681cf008a12cc59c803f229619a43da87c1018a3f8405192b90026453a062c7b5259e1ecc999932b01d2011c821803d00ca073c02284b3167244f41be806d013265f453b86ed14b609bc8a88299227e08f41c9825b2b5600440d494588163113cb424079a53e3edc40c403f807e453428f914700f24514229914e80f3453401f851f228e11dc1ff8f5e807f00fc8a6405781ca03a49148fe0807f147c8a380032292011c8218523159602c483f4003807e000c03c90408007000c8708057007d01e600190e1035e01e47f08047208612bc072803f00da0114237852720fe1f6c2f284cc8163493c82c40798006438401f80451d72015c2378f9f246651940c489468007011c8218003228a012c01f8eb900f23f8425790470816451c2278479229e03148a880b11e89031636294ce81633d7c036886d0f7a01fa03cc03f299a3d7c001809f00da12bc03c965311f209bc12a914f037a184a03cd047007d015679087e510da5212001c03f0006181c7f0403f808e01547f08079009e02c401f914508da0f4201fc0b107fa12dc06290bf007e45340da80472086041c8a5806d28a21f4c3f3891902c902c601f914d2296451c0239043018a42fc08380551fc201b40cc8003228901e601f914d00aa3f8423e8eb91ebe01e407580e9227e530c870403f8972011c82180c5217e041c02a8fe1229601b40228129228a00fc056983d00423d7ca28862909161f4c058857328e100fe02390430252451402584b9018a42fc083809300aa3f848a5806d008a09bc01f8021009e01642458f5f221615cc032845f0fda438416a829904c244f40f98259101e4cac3cf807b07da058c8a3403f8252451406980472086031485f810700aa3f848a5806d28a21f4c01f90e1032a04aa01fc0472086452c06290bf020e01b4a2887d7007e0734073412b86f642fc04f8047008a3ae4196875d05aa098489e9495228629dc3ba83d50d1e4b4499683b4825301540018fe081a7031402a8fe12296011c821804501a6162c2c28167025213d48a295ff00b604aa0b3c0d30b0a162c06280551fc2011c82180450072012c8a295ff0257375c4c74129808e410c06290bf020e01b47b380d30ae60d2c0239043018a42fc083816681a70d2c25c80c5217e452c023904300da0114b4f9145009613d409490e101a60b52094c1071ece4fda069c0472086452c02a8fe109725a7c8a284f500960d2c06290bf020e027c0368045053209a489e81290fa64ccca4a80d304b6450c0f781f304de29dc8858a652541034e14c834b04d2097489e40c581a6164475c804500aa3f8406291b1008a438c0698eb9008a01547f080c5229a)))) (q (q (ReplayFast.packedGroup 6 0x1154780415b8692236209ec5a7321104ae10c897e82530e9446f4127805e07aa08fc6ab03d5044626c83f8820f041c25284ad23cd041e8f184a723e10416cc5864681f7440c1e091cc81e71a6c46940e79e661e94263835e81cb296453240e1b3a6267a069c6c718d2379a064cb7b16c608645cf40c5a80a3012059cac11d4d02c68088ae6814f2b0489040a582e616bc8ac87790dd6176c55189530755028e0ed99da810718840a1822104465bc4244803680f70dc412f839506d501b62688a7080cf0514273934680c7671c96f8b4a80af597cb998f7f00c2518a02ac3812391013e2d7857e80970e14b6b4047ab2e22fc41682fd0db618ea022cbcd0a962f22021d173021e1ea404192688013010c6ee9515001262b4382844f060a47bc001960b0096011403b8bf3180e19540238b8f00aa3fb478e8fff2766013c97580370f6600e402e807f251200040928bea80ab010c004804500ee000c1828631089e01547b293b3101223143414055808a01dc318844f3485013e39482031c26491a022c04b0086000c1828009089e3ddc0239003008a45d2025c00900865454b0591ef0e521c1402c9039234e4af41128d61248e0cdccbb852f32fa11ea023c0431bba5454b058201084e528a022d43f2561010ea8a8009089e07fc021864d088e3e6c1828c77008a026c04e8099013e26348018f7722ea47048dd90cb01c667e42518869262e49349c19095065646ac0d99ab0808b1c14021861f2a2a07fc7cd995d0d75010ea8a91952bf2033c0ff84270c8a54548ca95f9019e07fc96096010dea5fcc3cd805900ba03640649969098e1b347fc8795252a07b49d2403f8e1a1242009c02b00622c52004c4752945000e0218013000611a48a240038086113c0239043007e3d7c01e806d00061ed403f4003808e410c022914b09ea01b401f8f5f000645241f78043007a113c00490e110ba4b3c20b848f1fc205f40629450808b010c2378012808700fc7af815b007e3d7c009800921c2011475c914f245a010c83f804b1fc2013c23190472295013e0239043020a453c4c6803f1ebe000c0368045256a1ecc97c932934a606e48a1914d14ee5392025c05b0145010e009922d0962453c4c68047208600fc7af803d001243840019149012e01b402281bf0a664f4c8a68299094a010c8a181bb351a047c89f80eb2119010e8a7898d008a4fccd46403f814e004e00490e100064524023904300da451c2518013007e48948a294cd2296144c27a96b110ca453c47992cf169a514403b8103033900fe8a38f5f07fe011c82180032292451c00490e100da3ae40c78acb1fc221b43de998f01d6530c89f40138026000c8a4914707e2128c01f91d50fb900fe0019149228e41fc00980431596113c1f884a3007e011c821810500d60024870809700da011475c8b07285e694c18290bf22864f348858049090221dc3cf81ef03e644f4ad395a507a60f2c1ea94cf052d010e001914907e2128c8eb403fa0fe451c0019149008e410c0368f5f007a10640218aca8027011c821907f000645248a384a300da004c8a2848f1fc200fc7af965300965214021c86910da49343de8633206d00fe0239043020a000c8a484a300124384036804f02fa490c85f914b03621144a2889690fa5004e8a3800921c201140098fe1007e3d7c91c84750a82180ccb6403f80064524036847e802741fc0019149228e128c00490e1008e410c0368eb932fa05f40ca8193217e06c4a61913f244a3d7c01e80eb0026452c239840b096a3dc4b88914f1b8219ba009c45900f625a43d94009801206bc0019149008e410c036803f228a012c021801300aa113c23c846f1ebe451c074807b2656066a02ac013007e451400480032292011c82180551fc2123c8b487c30f824c1c03180fb228d0156009803f00aa451c02b90272ca5015600980430006452400484a5035e025c29380fb20fe493403380552791015e0218009035e000c8a48057323a066a051d4652bee6522031c0430006452400484a5035e025c03580570f9101560749228802700fc8a280472086452c27a80550a26004c004914b0bd616dc0e98dc70b66499a02ac0032292025c01f9145001212940d7804301463d7c023904309ea0fbc036844f08e20bec8a340438166011c821803f228a012c001914900da010c83f80551ebe018c0528527228e594c09340a59ebe45140048047208601b48a585eb09ea117c59990b1165d018e0239043007e4514025800322920024252806d089e01ec3d987b910c62244a42914708de452c2f595b680ab010c83f80090b6e000c023904300aa041c85f81c500c665d40bc4055808641fc02a913f014a44f415386c922a10296021907f00aa44fc14c803f228a00240019149008e410c036809d0d9245441569143039623b48a381992296409c7f0848f229e45a4a7b8f4480ab011414f829b0542450c89e9151013a4fca021c003229200fc8a280472086002482c80431ebe083c7f09685008e410c082800322921294036844f08e201548a34043a49a1ee4059803f228a01b43c1403f808e410c01f907f20b249343dc9225274e3d7a01fc03f244a3d7c021914e80c7026c022829901be12d48a882ad054e40fc8a1404388c6116c29a914a807f00fc85f809b00860714088800322920024023904300da) (q (ReplayFast.packedGroup 6 0x1c6c3c68545051a149457087050c8e041415684f70bea133c57192471bf20892156c883115a0a2c57282a70f1a23342a2828d15be0fe4abf886b0b6e16ec4e58ae2854f5bb4145428db1d60a2e146828b25da283c017428b95d62b541458ad70e723f02145caeb051a0a9c5768ad5055a237c412828b00ee612c39c833485171c3c3868ad715d2187ca8a981305150ab694287330e1e01dc56b42a78ebe0a3448881ac851b2baca8a8211271a1494570870512220a3457687870cea2b54574870d250a237c412888326822b644868ae32ac217d2146caeb2a2a084456f828d15a62b5443c802915b10a36b098aea85174e1456c428186ea16d426c954502e6263cc50427d8e1e61f2009c01d002509b60e091ca84bf0dec7ae425b86ea24ba12cc55530e1054622f815084ab18ac50c41b1836268120e3c1c71e91094e534852484a31d14a2a4229813a4e72109c6fb281d08262a68d8283eb18843bf41ef889e37220f4c7fb1a2506de38393aa83270dec4ff417b870a5c82046c44f15f901ee104983480e7030c6f040518a960e2c20a9768808b03b40f7402f95ba01ec5db8051005e25b402289e517aa0e04c908ba4808b01ec5db807300a20df4017871b0e0625b45e681d9011a2f541c08ba506ea24c41778bcb06ce01142da98250ac6135c288812f281a08346dc4045979a2e045e480452525023603d8bb700e600bc38d8b8112da1e140ba8983179216d4c128563084101ee0399649005d01ce0398051005e01ec5db88110f0a07a43b7934c80f700bc3c8837904522f34292859f343e2f2a039cb9500e602345b44073805e01cc5db8791172a01441be896d00f62f549409a2b0d7101ee028802f0f222b745c0837d12da0e245d2802907f61edc5e4812500f62f2cb5e888b105a0c041088c6a80f7313ca4c85d502e601ec167408d95ba023434d8bc6811b2e04170802f00e24a1cc43812131ca2f22039cb9500a20df45c0802f12ce25ac1df881107060dfc3c281750ede59dc5d28213179616dc5e38bd10e2a01cc5b4869b03ea04ec2688bc880e700a40ba405195ba08a45e6802f0e362e04381896d00a201cc5e485b50ac6135c288812f025a24740908bb731960b7c11c407380a22e041148bcd005e04942d2854b011a2f2c2d780730bae16dc5ea9649176e0764b349594811b2e04017988b1116592442b929d176d01ce0bd8b8080a32e041148bcd005e2e54028808d2cee2f540398bc9024a09445e585af02f75264a928193174901ce1148bcd17022e54170802f0e3616d42b184d70a7a04ccce2905b2a4a01ca046c051005e1c6c0468bc90b6a158c26b8511286214f2046cb81172a0b841148bcd005e1c0c092854b31962edc3c8837902f62f54128808c82f72e040178a4904a501465c08b9505c208a45e6805102f62f24022812531962edc0db85d704a70e6468841b78b6e2e045ea828d11a105ee0db805117022e541708229179a00bc38d85b5304a158c26b85110242280cc6583f5335a2edc109871902ea05ec68641b780a2073c5ca8229179a2e0401780dd0baa177c1dd83bd17962f543c899731202220cc45813b179101465ca802f00a2158c0db8bc884a3602cc4541b784522f345c082e1024a632c5db802f0f220de438198bb011b5b2c5e54051845200bc0db996f2cda0234028851301ee011487c41b784a200bc3818f17036e3cac19f83df07b25002128c229005e1c6c5c0852d0a66280cc8b8bc9008a4c02114cf33005d01ce2dd8bca805f01cc1089515179e29145e38bd300e60844a8a8bcf0d2e05d45ea802f176e1bec114820f11ba23a4470920510ae09445d2970f26c219242db82c31f2e2f2a128cbd300e60844a8a817517aa00bc114820f11d2215c6f18bb684532f4c03982112a2a05d45ea870b005e2edc40886a907222a243378d8083370e0430b407397022f4c5e3807100e62c245e78229047a1a6c5b48029174a4d044ca882317aa4c8c0cd422997a62f1c0398b09179e169c0738bcc80e72f4c03b8b952f763f044118825105e21446b78bd300ee00bc5db807306fa20440a28a1080e72f4c5ca870f005e2edcc3e83c502aa2b72017cbd3170205a4108802f179e08a45d2934110464814991825100ee2e54387819b17aa0e24d0980730ec909465c09341105a23a44ca8b050e5e2f545ca870d345a2f4211ec6fb213508a61148bd50f1600bc5e7870517a62e040b48211178e1bec03892bb00522e54b3c8b690b3a1a6cabd42298ebe08a4017cbd3170205a4108863103d605d403b8bd5132a00bc5d2422986be2f3a109d73304223cccb2f93f53052101c2a2852517922b74c5e8b80841f01dc9a5420b85ae0dcc133820b05ea0902105c5312a1d07be170977b2966501c93284ad035e3da2072c0e52a29079669e8e31070a36aa0efd9b7249207742648c5315de07742649249294611cc91699b714ee3de20eed9b7096a4924a2d98b127be49dc35785310779019ecd282610d5a5094d078627072219d4b2f80e12afe342c3a980670e61076e16f86f8837b3e3c5f241b5aa2a32ec3688dec83671e9c6f641ad99760d7a0d5ca0f06bd06a62928f28834f135c212419b9bda093c6e7858883331c1431087a1276a0fca0c9c16134fd064617c8a8c831f088c31090a882f71c1c2d683c882cf3b1481041639e12) (ReplayFast.packedGroup 6 0xdd40698231025e04b46a982290ad6035c90d8b531e6908c606984d70b6a6414438828104620bc633f802e84631a64c19823084cb0a0449a42319712615c79440d381a601dc292811f0d3252c413240d385e60bc439282f1023e07ac2928699073619fc59e80710462564c41880d331fe3222069c72b01a640ccc3486c68737047c395839b206660cc6f3439b823e149434c8cc304cb09945c442f3864a0bc608f85250d3218c4178933f0a6e149460487cb315d0bc610c8525023e1a645c482650cf2338465942659e5232da08fc11f04de1772131c79503c6079a12cd215043d0916383857116ae3b9a115c39b136504e612c98dd26fd0226142822a810f04e42da837b010e0b64511896331626122043c4d7010e550c1bd82d90b6a04e48d9812d03ee3704d1a837b2c86035cc0883f707e1021e09681f709ae0dec09c91b30b6a0b640ad80871b82258cb2182630c5a050c133954f131e0ff41b594311f05021e1e3815b010e258c1da408792c6142c2a2837b05b216d409c84d72366021c09081f7078e056c1a38dc10d5202246838d51000e19fc67c99370c32237c45b9a0b1cfe4c4cb258d6a811346947b784612355021e043808901de068209cc245025a04bc04d85b505b20dec383813908ae52ac06b92d104ca1a3404d803704ce1224136d8b1241104e6122818306f60a5c097812d01360bc401b81390f1a0b642da8dc114a109162da98db09ae21c41e382d906f61c1c3ae81ab04da00841fb86c5048909b626b88710b6a0b64217826d07d2601424142f1a6f20a5a16ccf8f08460decb2187070b6a069c13294250d660a14a5599130e8d0a1601a862f04ca0faa131c0371aa6098a136c7b110e107d617882f305b1056e02d86f503ea0fbc0ad82f105e6027c01b8dcd0c8a29420fac4d702b6016c17982f107de373404f803707fa60e4d1a85b5034e12240fa84850b8e1bd438383f30d1e09b41bd9533069109b61bd826d052e02a4266426d86f60a140d092dd04da03f21f9c37b0d1252ac14743f18d8a1a321f7c05b0dea1a343629a3482b704bc02d82ef07d2056a1f5c68f267a1a4a1f4c01b06f668d40559395300e361c7a0874682b7288c02d82f305e21bd41bd84d70e0e056cb1a80370c2237341fa869304c216d4d1a8d871a6207d4a99928b329e61220fac2f305de0b24ca7920882b7016c17982f10dea056c1bd84d70b6a21c40d18dcd050e1a4a0adc05b05e20bcc04d80370b6a136c115405b8b6a016c1f5856102b656fc26b851500c207d202dc3eb0ac60fa4636872906f6135c383963500b6051c11c405b87d6056cadf84d710e20decb1a87070a0e016c3ae84831e82520c345837b1b0e34c49ca43eb82b6441a1f4d5bf05ae1884317837b04821a1c48d415b8e5256fc096862106f6135c38386672c6a04bc11c4147828e0bcc018872902b669ea1f2d4a324de23c4b4f99bc87c3188c20243dfa3fa670a1eccbf517d62ecc2e98b8e821726342b88b570215095694382e3176501ee3948705088e01ec6ee861f310a004c12a80091a160c5418c831f019a59bc2a088352671078e0f1801487ab4db41f44195832a4c921e5d28306890f266df8368877b4f949ff810e87774dacb9543abad9e2a021d0d1dd2b890e7e37e92d2834b16d42f993fb03a615140d285130142127a1ccc15901610e4e2098434871b1d3c9af882d09e50ce60928d2a854b4d045d641f78f1a68d2085d1c3013602748699185021642d418f831b22c647440fb82a50672418a152d1c3021642d418b809d230a0c7c18d82a5013662cc04c901d005600b4182838d2b8a16d426b95bf0a1e190ca7c438da2c644e49d095ac821702748c2809b21a6470c182938302161f743f4838d0632524c8e8438d8136434c9c187e3259602748c293b322c506663ca819887070394aa58795076a05121b8c6d5066b01dc397432da4ea1ce4bdd43018e0211044bf874f0586084442099e1051d0bee2cf85bb31210776073964903b90ace14598eb05650b3e1c086170c7d0a2e159828b15ce0ab43a68aeb05f6158401782cf15d263cc56f42fb95d60ab43a6828b15ce0b3c57486190e1a4cfcbd5860b042202c446f88dd080e0acc156859d0e9a2b5484c850f0a2e2b6437b915485670acc57042cf85662b84575828b000e2b9a159c2ad0b522b7a156c2ad05662b841678aeb271a1534172c4c7005d0b3e1458ae70566495c5708adf0d2e2b54695828b15ce2b7c34b82ad0a8a3e1c57687410dfa23bc1598ae115aa13ac3c693f524f22ba438e8619169e2b5a159c28b15ce2b7c34b8ad531d62bac0038ae90cf23ca457683c701622c22156c28b05661e34c5683fb15be0a2c57382b3315a00bc1678741055a1a5c31c8ae0859f0acc5768717055a1e34381828b15ce2b7c34b8911315a279401783fb15ca1044570956d10de119421b82cf15d2562c35a883524f619da167c28b15ce10449bf887f117a11f444491fd0bea2b8a156c2b30f1a3cccc5698d915ca00bc57082ad15da1d0416742ad85162b9cc56802f0cf60ab2167cadf05162b9c34b86fd220236d479d93fb0cc62b8a159caeb15aa0a2c5738adf0d2e62bc576918d01621e1cd1a8ae124ae2d64bd282ad9aba2ba2153c21103250a362a68f928517039c112c28b044a5b7c5764225a946101c310828b054e))) (q (ReplayFast.packedGroup 6 0x4a0c2b189da8257262c0488095025604dc7ef8fe30d1219447f4412b931604ac04880951fea1a240b341378122194c32a90130d123fba095c097012240647f240c18182034e0b985af06f2023c049809701221e54b9290710dd63a3472b84b901ea0f22060d3a9157e279c04b8091012a28ac9be883d102e21f488c89bb0b3629e454785252ad1028e0ec957280df028c04380c10d2e01c4051804500de3144208860b000e31e2037c0c100e2028c02285a700de034c610406f83d618c4037857d02ea30ec62c8007070a315433c8f2680df16dc318812b026e01bc3fe8c58826f169c069412b8b4e18c40ba80d38cfe22ba060c07116d6021c051c04503d601c429280d301462f94c7680c11a3e317c5368dbb2f8e19fc2a688df11ba23a445b8883105e215c08f84f71c021b7437081a702f6481cbc3992b0c7a499432684ad11f903060518be5008a63b429280710c621a5cbd2812b01823142095c67f051903066ed839100dd028e022813701460bc406a40a3826e034c292804500e218c40518dc300de312c1c88280814704dc20987ad0dba19fc2a4873311be22dc31e821101a623a442b88e71162149405188dd105e20e426886e103d601c45b5837b03525ec406081e5025606f20f2c67f070a0edc3e7817b2f0e16fcc9592650d3a16dc0e982c31ed250941148a66837b38241c88d6a8353347408f82f31a4d03061bd84130f5a1b7433f85490e66237c45b863d110613fc02488e910ae239c45888dd105e20e441284d309aa134437086d303d608d418781a92ebe085c0de8a1b28ce04ac11b80c1045e05ea0dec04f17b106a664a8c11009e330209bcbd7035219fc09b41a981a60114038863102ea01bc62681a90722372a09bc525115d034e292804503d601c43958d8b01a606f46c78d010d2e04dc387860b250a367c46f887b26c6125a0dec1eb037a30f451b8cff1afe0dec387867f0f5a3d6494286dd09a2237c6c8812b116e20e42d78c4f25ea013c6cc863d159e352c1089179051d06f60f586310d2e04dc06a860b0cfe01bc61d83911b11034e02281eb0e56362c2928d931b3a2f946c286970cfe3e4a060cd27199635ac8ed97ba808b034c0de83e9018206a4192804483531a5c0f580710df65eacbd2933f11be23a44708415042220e442b81a918de34cc1bd97b11ae6013c3248e10835319e40d44045818214941f481bd0d2e034c022841517ca388469783851152334a022c631008a19b470340459316149434b81eb03e234f40f28b890e821bec220874f11de084c3d79205008907c65d0898b30ba1a5c1c288a919a61a5c2a481f92a6e481c46f88dd116e220c41784f109ee012437084d509a6499418796af03e2201a060c3e9037a1a5c0698071010e16d47c78ccf0182641420381210c16320c6148afb20ba30621f4c1bd0d2e07ac03883e9010e3e3c66784070c1631121f4c1bd01a607ac1f48daf1b46035433c83251b650fa60f583e9064a367c33c81eb17710fa629281bd0d2e07ac20a860b1bbe0c946d541bd8e5607ac06980710c6206f46cc8d93187a33fc16c8d8f0a9254dc46e92050766352c98992e932e616dc6c8853b1b2a19e499d43b386f6013c6c885bb00da1bd457841bd81a601c40de83b3010e16d45798c6318466414608812120b90ece0de80d300e2149419283b317c108d641c837f339e4804051823507850ece0f58b6b050237bc68d86792f560e1446f8f27107216dc2dd8de90b5e013ca9289cf1ac90a060f585490502348c33c82f319623472179d53711d2215c027931319e20edcb8399a926c21a742db81d30586509411442818a92481c34e94252a6e237490294b30b7e16dc47388b12d8e0e14cb988e910ae5b84051992b03a60b0c150822914ce298c95b422986f616bc7cb8d1913ed06f606980711c02317c16c8be5064a069e68f838514d629b46fe86792f563c9c1db88e9095a1a8442b83c3266203b40d792e31aae2e22069c1eb023e034a095c1eb023f1e1c357926f11e21624682935906a20eca069c1eb0bb903060388c5f18f24c7c3058407082a06f2038c0c101a6047c34c86310df604ac0d38281159a38242d382f311be23845948d7b06ea19c4ac986490dae01c4715915722a605cc114839b9aa60db2179cb5d243e155c6a287328503001c06941a78256034c060811f000e38c2095d7d70182034c08f8631199660ac20884071f1e49aa060c0c102d209bc3188226818304ac829807701821c2c3a08699194e23aa095c0c1034e04ac1408bad0b4e352a140c0d3018204acc0c8ca704324d04411882d157a23a458988a5173904ae06081a70d320a04179812b190d0bce34c86fb0e8223bc060870b01a6608455e83891712303c65242818e8233b4c108c908183069c34c80c1315e658437d87410d32231c4808851315e66a4b8785eb02562e22060c0d3034e0a0403b86310e5619fc35485b50ac2555c0d3828100ee0bcc1c0870b02420e6c5c4895b173a086439d9a7f20e62c0c32b8069053a024c94c8575095a0b1c060439b8b4e60347ca8b1685e72eb42d3980d19e10a06385872f11ba481434c874111d660cc0d38b890b4e3254118c5e90bce5c3a0d3c0d3023e008c26b8231006a454c0d3800701a616d434c828119b240ccc5742818e82034c34c97d51bb26422118c11f0046) (q (ReplayFast.packedGroup 6 0x89c31083ea804b04741ba82ef06ce02940c2818b06365e7c1b6871d060a1c0c00580b7012202540bd80011f5e3f4c0cb80fd320e3fac78d814f0049065e8778091000202547e58f73029a12ec53280b083170bbc38e8703012e02548b8968f20510626048809512a2255c88a8984830b638408e417f82e6454c1ba84d904b646cc62791b8823b259408e8093012a257c4cb9563070220e4428897d253a243a0bdc18b2b05050615797b4827351dc3299480823b4dec0a0811d014a1dec09c985b0bae4d6209cc7170e061a24940945333f504763c280a50e06047409c8141014a024c04b809521860ae4357866482831c5c2fc41398312062c3ae411d8e2e1c0c04b8091012a3fc47e1811d2cee4a042c68687293504760488097012a3fc47e1926d00620f7a052c703012e024404a80a5253605ec0bf81851fe23f0c09c96772f86670c0e3811d272504e609c80a5030a3f0c0488097012a3fc40bd8141200e66147d14141812e061404880a5032e406c94d817b1f8605e47d9817f202e002c05d80b701721d845238a3106fe4e2c0a0419782724a6c0bd80a5030a3f0c0bc817f012e024467790070e36065c2a085430ad2138c1364197812e02447e181791f66065cc56844d006609b20cbc0af0176025c048864d0cd607447f24139a53605ec052818502fe5d140488097012a3fc406e8fc301b6482408e95b30e06215480381390d0e5a5209ccfc302f2025c04890172036552ca72868d0ec22b144c5923f0ad22ae45238a7b14ba04e44a7418582fe05ec94d819701ba036cc2d84bb077206140d44197832e02940bf925f02f64a6c0c241978e3605fc0bd929b0d125f0c38181972a6a06a4ad98f4725fd06a60bf97c302f64a6c0528093012e02447e38fc91f7a1d840fb81a8832f1a240bf817b25361c0ccd992332d3e3dcc0c2817f2f8605ec052809301222cdc7df8093012207dc97d994f2ea63ef467986a282ff4a6c052871b02fe031c06d81c9039a3f0c99081918ad22b6a0bfd29b0e3605ec05287030126024404a817f09722bdc2f180332d1e06441648fb91f761a24189928082ff1c6c3818fc3241256cc2c680310df205fc2f183c70f0a065c3108aad147e27845428983128905fe048809701ba130425e862702fe262a0bdd29b014a1c0c0de817b0e2e616c7b9826703ca0d8492f417b837a05ec94d80a50e0607c4002826724be071c2578f73283a1c74c9741f1814a4a6c0de81e5890600a4413868518b506f60528091012e02541338ff082ff536c1238fe482f74a6c0528483050a00a4a7c40a5a53602940bf878502f668d40cbc525012602540de819714ce2884a1589dc832f024c04b8743032e540a0dec093012a297c50e942b13b5065e37e889d032e60bc4eb4197913e210444e86fd26fa60bc50d417b814a05fc3c28093012e05ec5138a9f13c24df441f9a35113a540c542417b814a05fc3c2817b01521c0ca6781e50c421c5c381808f28ea0fac347968f30b61b0c1d882f8814b05fc1bd80a506a105fe0bd837b0126025c3c69a35313a065c0de802902fe29b451a8a672a8216ec44e8905296627e4177954e82ff07c434b8aad147e553c177817e83e307c42928093012e02440fc8a9717ca540c20a957483f31bf404b809103f229fc20a849d10fa4b1a0fcc093012e0244aa085bb1136227443e8905093a105451c94b32a9e0bbc4fe41f181262ab454f8a850b76022a0ded2bf0a4a024c04b8aa914f62a5437f9503112a23bc34b80291589065e1bd989d0f1a68d40498097032e06a65188aa9152a540c44f884126fa27b20cbc37b313a4afc3c69a350a4a06a40cb88ab037a299c53f86ff11de1a5c54f99b103cb0a1ca8a41bd8126025caa0889f108206f450b937d139906f604980972a82227c42085bb012a558c50e8f6d123d06a60498097012a28f454b8bad17ca49fcab141a7839e2e9a0bdc78d02f5065e04980952646065c51d8aa92ac628820cbd323112a024c04b80952a82160ca9c8a30830b05e491987030e363e0c2a18f7301b63d1a0bfc09314162a14c808a9e82f7062c381921c826f67a409b895682cf4c0c4e141378ace647c1ba816702f604940d389a101ce04da0bdc375012602540bf89a502f628720bfc17f0b66636c2e38197030a488c7e1417baa160864073898482cf024404a8913123e4df441e88172232039c4a24137812202540929115034e289a02bc057132203062b3928280af03040bd8057129605ec0608057154a024c04b89e7026e2a3c4948ad12a82227c420937d0ce228aa09bc1250a96525a02bc167035204dc94185690b3e025c04980570b02160c37086d30dba133caa085b70e024a0c3c887030ac61c6c54a984508d658ccb3b8a1d13fa0df42bc8831061a04cc2a186c10d7a06442264057a506025c0488899113622e443e805713165ba42b18a4d14be18249bf840729462a1202bd28300ae15a494185631499015e94180970122113c2b18a5f0c121044b248057150906a60d489d72506151404b809324fa103c2b489d08353025c049950311322214941854524fa622c496840f0ad2249a0b3d2830a8a277449b85630ad2149453f8a4f024a299c04b809102cd069eaaa937c82f7030455b8a97250615142b18b8917ca24f40929496818329240604167881e13fcc3f8498826f) (ReplayFast.packedGroup 6 0x15141a8808b077e013c14282c306e6099c02b869d056a3cd437a81431a2a27f40258a94812f20e40458093012e05bc0b389c8812f020c108817b026e03f441c8001041e025c9be8a31078e287204bc15b13b5020e07e8001012e209404180a5023a021c09b411d93b65eec4fe40af826e0004387808713f9029609b80fd104a000482a820f066a5f8c4f64097830220e4412808b0126065c981937d1385020e041812b012e024c44b950309d204dc41280af014a4154bdd8a00810704ac0bd813701061c14310822304420dec6fc85af13ee1dc43b68a652a960d0c143858f0226068a041c083025624cc07e8825000204740c0c1890669020e095893302f604dc412808f20aa020c08e412b826e022c1df8181009e21ec41c8183030a04aa0c1c4e9026e03f4000808b077e023c03380e713161c34942854912f9060604b8093112e540c27480fd104a00040528aa92f76083c500417b812e024c44b9503026e21ec41c808b077e062c0c08182826f204c09b81a9030e25ba09bc137036a0844a8a80970126225ca8181bd10f620e400086fb02f606042d489b502562a7c34d83750b5e05cc4638e3720cd06f6108813710f6000437d81b52a2a05ec0c085a9136a2b1434d956e836b08444d289db0432545454241a981fa209400089992f760bf41b8899c832f2724bdd89f0831320e44128093012a1b541ab82fd139104de38380fd1072000409b81973266062409541978b6a1c1c07e88390002065c0958aad06ea419c56288a51289065e0008189af56001c4c5413780021cac04781b503550476000806f026d03f60de818901fa0474383993313320004395808f00e2071c4f0418981fa06220b7c83926fa257a07ec83926fa257c08e8897104a204c0498097012202540de816f0352084418182fd02421b8449a80fd030e09fc0cb8a66838f0dd459a40fd8126025c4d180fd135506a60b781bd000204744708897104a204c37d8091012a54542da9783038e06a488c89a3138226aa0e3c375011e24d40b99153025e04b46a994c7006d05be0de808b0002047438388e110f6204c1df86fb011e025c0488095080e05bca8a85b506ea071c88c89a30d2e5e94324849d131626ac2d3862702e6454c92089af296e354c0db911312663e2a0e3c87b012e02444da8a730d361274c9985a7155905be412881304224b0cbdd981313f2061c4ce40d782de035a0dec087023906a6049809714e603f454f41978e9a160a08ec11d12dd060e533804f0305062641c808b012602544e4956326060d544f689c306fa17da0bdca731026024404a817b13450476474885710f6025c048811d031216a40cb81a92a2a26d434d849a8353025c04988972a0620e44128813011608440c389ab13325eec9be8303133a27ac4d04197812e024c44b81892a0620e40c58211032d062e04583bf2a2a062a0cbc839104a065c0d497bb26fa282c01489f08353225c41c808b011e02544f089c3014a480404189c8832f065c44b88390116023c049809513c20294382862104460884014923d1392558c4f683570e46076a0cbc00103123284159418b953e013c09541899072204c54295150422061c4d289db26fa00a450e418781220254d38411d90f606044b9405781160efc1338827009e015a07ec5a30b05034e047867481172594069808b000207ac4c2408b8002022c10789650d56265a069c08b0002039c4be8225114a0f944cb408b92ca237c07e811d1072034c383859b0b5a022cb92812a811720e44098091012a022c0bdd11912ad034e41c80d302f6061c50e937d13b5061e41c887b030b06040c1c9d726fa286a0c0c09701221a5cab5417b8002250c0f540d381a604aa08ec11d11bd04de50597bb13c1047644b811d133602ba095c9e126fa289a057c8971072024c04b80a502564df4057412b912e20e450e937d0149047600081270f2a024c04b8a9f2a061f1c54240fd81fa4aec0cc879500020b5c395808f091a0f8c1af8395072e0cc207ec70511be225c049809701fa04ac3ca80e7175a1aac08e8a308257237c07e870501ce1aac46f883926fa2e243ca88970126025c4f69541276a277208ed541276a288207ec839012602544af937d2736270a057d50314410296049809713b6540c4ee408b8002049c4d0937d1331015e70e9358804b1bf499340019322015c09b8001011e3e72000c97d014a25940c2800112ee4afc08e8093012e167c3c6813b004a022c4df89ed14f62a54380869b2431022e1c28093012e55049a49972804b024c50a8a05133a27f44fc85bb0d36022a000c703023a0bbc38e812b004a0474057836301fa25940528375012e02440bd8001200e060c7e781812b05060e04b809107823fdc03180f91486545479183991fad05ee08e80af06ea05ea057c0fd004a04741778305015e02e40498097153a060c8178fc321920c6418d937327ca430483590bd29723d320c1c703023a0bbc38e812bad1e061481440fd823a009413582ef0e3a1c0c04780fd247604bc2d540fd814a047407e871d06ea1c0c0958fc3030e560a095c121317e044c310818881fb029408e802504d6023c38182ef0e3a5a3c3458113006e017c02e864b02420622012c11d05de1c740c283750e060db41b3818b063200940c190ef1ee648ccb51812a804b02940c28025257a))))) (q (q (q (ReplayFast.packedGroup 6 0x12a402d85b7094a025c0498019016a02f4250826f020202e48de91ed23e602ecd229103020e028482f9a113446404c8b08f4300764b7c0318bc302964604182944114ca19ec5e040bba3e646f41ed83d7079a0f748818f81028a385c227847323b2010405f80bb20bd02fed088509023a404c89881690fc102e625684a900b616dc2528097003209bc29391c50a4e12b425480930d9623dc05c91fb2a2a02fca4683dd26ea39545e240bf8b5e48ca05cd2330b5e04041ee806314ca089a04bc0bf23e9024e78885271e15016e25484ad00b6129404990af04de12842db90a5094a1b2405c9088812712a404980970d92421a049c26f0d5a561423786c90126422a08ed41f2b8902ee0ac89d481231a14cbb401980320efc25284a9095a128404880bb1e2247dc8e291ed07fa0474ac292510a5e04ac83280a1221202dc4c9412b813e3c44137810d34223eb409c901e823b12b405d84a523ee0efc137811d021a684480f812b027344ec13c8277234605048c3412b813e3e9c10082050d1d047605d84ad077e4194050910901f703fc0df84c703d902ee1df84a9095a02d41379a450176113c2378473237a440c8ec804100fa1ecc9758107266e03ec8ce81011e16688c8b0811d060a4ecc0319180823b15a41a34107895212b408680a120bd02ee25485b7017602fe2938106817712a4256826f0a4e02fc809997d343202ea05fc4ad0952149c8de8f0b077e6914881809f04de028482f810d017e57142818af5257a3eb205fc26f226209e413b919d0282460205dd1d9226247cc32596068123006425484ad00b742dc856846f00b600ba00cc4a5095209bc2db86c90032024484590af01271a24842827304e23ed4d0c907c81230244844868901250246250826f0122429405cc0b91f6665f484f846f2166118401740b988de3a04137827904e641ec8418201013a1a1ccbf80bb00c202e205dc2a90d5a39aa05cc3f524a23ff2048c091012f025c3449080812f09bc13982711f62686483c409188de0ff4a6092510cd62cf200cc6c9094a12a400c8091236e025c34480b90a4e5c6a05cc09f077e691407a93f30a4e02e4878409184de46fc34490013432447a00cc6c9094a128405d8019233e02448c1809d057602fc07f9105078202848e7937720c102fe9f993d3309a473a048cf0d077e09cc80a809901ea4fcc8e783c1220a06fca1b40198952129407980b5017e09bc04f8019234204ac07a997d282e68649f99193003e1a2488b912708c245aca6581f30f66047404891408257006476c84a9094a03cc2db86890d0a3f64095904b014243b409bc0b7304d04ae76c810d2b8a48cc04a8a32823b4ccc975825d06fe4eca050c1590565006625484a501e616dc00c868504de0ff4344809f077e48cc08e827101423f64732812b026e40241e08fd1037e561c4bc41378636072c3b980ae8257041411340a1813e09bc07a941734324fcc00e8eb1224e028486d411d813e3b347f980f5282e4fcc00e8d17014302dcb37819c803312a425280f307fa1a2404f80bd094202841398fd9230a1a1491980fd08d20184d32925100320f4207ec0a11fb209cc8bd8f3729ce1ecc3f380fd20920434ae240fd8ae63b34b4e8095218903ce8f0919901e6403c139868922fd03ce137941700b21a24897827122fd02ee36484a5095202ec29386870d0a09bc8cb917d01a709cc138900d343244b205dc0bb0a4e0efcd2284a90b6e3a6c28e80d332ed02e61e080b9238d02ee29383bf0176129425480f3232e0f048e340f3877e02ec25485b701723b5ccbb8ed70dee034e18b8117068e0dbc2b4976d316102e61e080b881770c6c99b943d022e65da05cc26f01724014a0b80590d12448c1389176817309cc3449176816f0c5c08b819c815f23dc1a340a58e0254a407940978a4e462a04ad9c5062e59ba049d089210e11bc81d4091863e52ea047c31f3389022e10386ad32d1020e2598d5e80b7113c2e28f4b00b6428c1fa922d2176263423190b70a36022c84b83450566020c02f8aa703ea58ba045c3f50ac6022c030842c811748b41fa85630b8a3d2c218805f0566020e823840280b7113c2e28f4b08c242ea02bc7132ce1012e3ca862105ae500cd37833104ae0d141ce8262804b0dd40b991530c4204143d0839a801b1c1cc99400b8dfe51f2001d76519790006000804b11be000c10789970002012c46f8003066a1c34069898a80072574025890111be000404583bf0e561c3c3978025070a5dec34e800b0c9a194c02b8a6523fe0d1c001400b8096237c045800124062144418800d001602ec05b80b90d4a2324983932f04760c2499481550789015e000804b11be5eac4c240258002012c46f805713165eac4c280250052022c1df85dd132d015e0478675132d009602b895f0116025401292a305864e444cb4025942a270c9be883d102e0254049950b042221043a280010122545450589f900de009488c8789126634a4d1a899c80af257c02b8093012a022c000870b2cce1a7402589012e1e237c428953726c266a416185eb1ab2281202bc093012a022c000870b2cce012c46f8831001a02ec05c99cf254604e49a5404b826e03f40008083042205ec04b804b20aa083c177805b1529012e0418211026e025c2418a8902f603f4000808b077e013c05580af250a) (q (ReplayFast.packedGroup 6 0x38fa0a7c04d029e01dc0ee414f809a1c143818ac105662b247538e6702b2053c1ed831f1ce5077615887051dd63acc18f95f11c0a02c20edc93b003e49720e8c3810b76009c17d81cd88fa3f9a0e5c33d2c99071e34c888c81af1bfc2dd80d6838b231c3a7890101a50426b1d82b281af134482b40c78dfa1d3c41688c7120220c4388861906b25dec53083852ab2503c42581090d421a7c0a680c6815302a4055907505de0ca4aa780d7287106d697381d3036906f62dd85ee836b0e044aa41b38b6e27da0d4d547181d068e17a94c6833b2e24a378bac82f71c84357962902f5065e21d8923118d005e30e861b0c02005a0c8d9cf122e0a8c54c40a7844e029a0c5c18b009613f20c5c1b309f906262928f8c80431e3401088f6830f0ed40a299a280431e3446681890042061ca518507088a10b20c3d6fb0e6a062c0c48021196a1c14a8a94a3088a061ca62418badf60cfcbdc81890366039ca2d8db7031205148c4402180424af46cd97e683131884c7586450f1a012c08296730e0a2334a318a87067e42a414183171f05061eb058500830b1a74978418397462e3c5e289df18150606bd681e882f71e1c987416f854a2e22025c16f2c924924025816f2c9205d20b7c16f03ba05bc0bac3e506bd05be12b94a308e60f2a0b3c3c70365052e31096f104ce51d48d3957e81a75deca5984ad070a0b8442b882d0f5e0f0c1e297bb24ca03b40d780d280f301dc03c41438e86527a0a0ce1b1c4d04e63139a0f334a1ab438193f52b162d9cba8999b062a11bc7fd41378bc20b6cd154135a50e1b8447f412b86ea05cc5aa85af0b99047604a88df00ee1bec4638f290e862fda04ac11d012a039c19a870d00ee4d2c09a8e35098e04aa09ac11d012a01dc39985452696131cd079487075a1c1c26b8a2324aa10046ad412b866a1c3403b873326963794a0c854d296238840ad8c82823b1e9404ac11d066a1c3403b873326960254718855716b9025603b87330a8a047404a872b00f60d7a04ac12b02b601dc3998545066a1c349a581350aa604dc04a8c8300e238d209bcbcf00e2316209ace2f00e231f204ac4d7074e111c3e6809502920cc4068963f0bc504ae03b873326960e8a08ec0770e66151419a870d075e0f94a2b811d026a2f942a6817502562acc1984135a8ae0f941d780770e66151419a870d269615242a990eb02562a2c198412b8d6a20d4a39844731d214ac1958e18823b1e1c383815b023304ec38f41179862325a03cc23d0d9e1b6c98e4001800201e208ac0010269041e000822e8207000497140fd8002092207ac00120d903ce000905081a700047b440c780023c6205fc0012d2502f600094fa817700043ce40b980021f4205bc001279102d600087c8815f000498c40a180024d1200bc001002d02660009334812b090c35b4091882243ca047c75f2dbe2fda031d28323bd016e2a798b88077153c1c9403998ca01c4707401d824a13e200cc01904ee09e476140199d4609cc75240158032016c01c86c9094a12a4250826f0076018c2938689002a3b2c76b809504e26864757401589521284252803b00c6149c0478015062e024200ac4a9094212940318527011e1a243428529003a4cdc0a5819d01321d5419f9337033a005204cc0c70d8a025c7c083e703220d1a04bc7510eb20f9ca1e401d84de007408b8119282e1be404ace631d9609cc76b408f8d12462c137916f2e3609c4d0c911c80c746dc293919700c600ac08181170232045486685291e0a09bc37c868722fa09cc80680f532fa4fcc8e991c7292647943f5932b29cd018e293919700c6023c29391971e0a09bc28e8529012a45f41398271201a44b404c805916450256294851d266e149c78286870576024cd00820d06de65dc1b2814906ba3e04c588f050ad20d1c1d587533181023e2938f050abe1584047826f01a5023e8be868731620dba031c0350a4e3c14137851d0a52018c8be868732fe0dbccbb8405018e0d742398fcc80c70084782826f04e609c4806912d32fa0f84a21403b894a12a4079803b233e12841378063013a023c80a8279226608040499105014241840868fa6812706fc798408f85761a1c04e80f5097e4f4c0e2910521a24dbcd08906080c709bca3a918304e609c480a913300b22de201dc0b504de00ec76c86891d9a202c1398eb13432399201dc6850d1212a425280f30b6e018c800809307fa027c01d808e81271a1409b408fa2d63f6480090ed01424124086937700ba57148c880370b6a07fc1019141011e071404a91ac811f431cd0181a110061d5418280ae80c71a14344826f343248cc88f8095185900ee05e85b72002018c80e8fd904de48cc2b980951f8a28cc01d900b2946539c08e87b320921f9cb4e4063817a16dc13991852466025407e8a33007711a4d32403980b6006425284a9095a02d42db8097012600ec03191ed2346246c8e2808f221202dc05c819d27aa0c1401c40b987fa561c814408f811e045408690d526de4192047c08f060a0c7c18b803986464594297809f0df208e4313868b007256148c3844f2881023e1fe809f04de67141a390d50e3614bc9b7906534223eb487f4063895212b429391bd0a4e4674031905f123600f4d22910302b24ab48b0808f26de433a031c26f3422404c13982792302290c898403b895a) (ReplayFast.packedGroup 6 0x1d648898258811b208400f87510d9a00542648001011a3b0475e898d253e024c748408d8dd61b9419d882101d6010400a844f003e1c1414e8f15059a09bc1df80bd011a00b400d822d001d02f60ab943d1cf1023641080eb053a0b341df86eb0dca0cec00f87510d9a00542648001011a4a7c4858e730127070c1c7408d8e0601d61a08ede80cb007c3a886cd002a13240008efd1db23c3ca7380eb131a1eec53b88211dea0a7c94f82cd1d3a0efc874405fadba0312026c53300010056026801502910136026802f0292118c02f404d80ca393c03a802f009a0372032c7050e0e0054032807508563bf203ac51f0001019601784610002005428f8f0e802b00bc3828707085601d2000c08d000200bc00a8065021603e2032c001009b1c14383842a802b000438287070856000404680150e0e1c143db401588ce3a6400a85271cfa054c159401580ea00ba000c001011a007c3a884c901e611bc23986cd002a3b6c77f8f1301d6539c3dd88211e4a007c76d80fb1dee0a7c94f82cd1d3e0efcd224015803e1d44366847308de1514264844f1e4a04cc07d80151daa3b5c76983ed095206ec21e8865262e1fa402680e901c63a4c049818d02fa3b0c7348e87069e4f12026c1bb00ca007cd5880bd1d860c7cccd401580ca03ac00a84a901fa3c0477c948503760a7c02640fd895203f477894852772539a07ec4a901d606ec14f80fc802b03ac0328efb1e123bcca7381bb053e4caca098015015d03ce37286e90a721b94374853d003e1d443668469098e1324000808d01f603cc76d8eff1e263bdc075829f29ce1eec41082cd253e0efccf28e9e81f70c6cb0b93f281e7023426484c7003e1d4436680fb08d2130c372878101e63bc47698e971df203aca7381bf131a1eec0f681e710420efc14c82cc81e7023400084c9098e007c3a886cd01f604cc22781bb021e01040a78ed901d60a7cbc2801501e5053e00f87510d9a131c2648001011a1d5c37587590e061c1c0a78ea11dba06fc04989ef03da2484b488ecf0e4e0efc588925b1d81053e0468041003e1d4436684c70992113c00086eb0e061c1c4c681511d2606fc0498b1113de053c0f696911d863ad4393818d01c651020a8c041037603ac14f94e701e61eec46186ad0e0a1c0c38389ef0f9616f47018682821f11a400f86eb0e061c1cd2a8ed51dfa3a644c681bf01262c440f689ef2d223b2475f83bf0e4e496a07dc469089e007c07480fb34aa3b5477e898d02be4fcc0408ef133ea1eea07dc01f0d023b64787898d29ce4fcc3dd99f51de90006046801f0ea205647688ee901f63a5408784c900023b9c0b184691dc21b347758151131a1eec9f98821253e3b7a0b1c6e50dd214e2000c4c9003e3b44032875108de1b347758ee3131a12a49f980011dbd043e0ac808d0e0a1c1c017810f08563b8422a85271dc505763818244821f03ec3ab87510e06185412240fb811a05640879a451dce03ec017845908c6017c771410f803e1d643a887570e0e248408786cc82b31b94374853d1e4a11bc017808d34761b94374853d1e4a11bc382870708563b82046c6e50dd2023429e808d1e4a11bc0a4c01f0ea21b343568e530e0a1c0c337408d9ca2007c72287510e061c1c0468e4f0a4e393403584a9029215c422784c908e61b347298e4b131a52149f9886d1c920a7c0dd80b901da38fc0df838e82931c1438384c7005e10ac06ec0dd1ca5023600f8e450eb21c0c38382891c760434c5f95c51c720a5c720827918ce023417240bd803e06ec05e80af053e3ad2098c01f0e0a1d640ff81488033007c00c8e5d1cb209c472d405f8eae1d643a8802f021604c402f82891ce1038e00f80eb01c639720a7c01f1cd2057415941498482089a098c7050e0e11a4a0a410f803e1d643a88f0680eb01d406e81628217118c22f8f0081f33bf42308f0e81bb03742048e4c81bb114c22d8e4a81674f9408740b180ee0d12042c7050dd61d643818edf1dd2444c042404d90da02e200fc13101621bac02686e501ba0ccc1ed80b30292007c3ab86e70ea21c0c383964f0ce6112c29385330c2a042c50940dd81660134098801f0dce1b941e680dd1c8e03e40a7867281bb04c41e983cd0166013400f86e70dca0374293867281bb3a54773815f056502ce02680b10262007c37286eb066e0f34d20404d816204c405983db063e01347508e8305661d5c3ac875102a6053472994a71ce1013605880b3063e04c41ed87050e0601dc159804d044e2b047478e7502a6053472094a71ccd02ce0588eeb00ee01343828703044e02ca058c797003d0216683806f1aa1010e38287070d7e01c4451401f8dce693405886e70086007c04299d5356d021606e834d11da3c9200fc0b101f20214a6680430162007c37286eb0e061ba421f8539069a296c5098cf506823bba06ccac11ccd010e06d80d901621d5c3ac870724ba4f94021414f810a149c77740b1816204c602681010dce675416e40b18e061c14026822705a6007c3ab86e50dd61d6438380b102620acc5608e411d4e57c41e68e8f067605640af81491cce3ac433089211d5a0cc42f64131809a1c147ba40b18e061c141138707068a3a9c56080c9016207ac5f38d571715007e02681db2c020ac438287070496091c00f80310262053c7208e4701620c7caf88e3d129a))) (q (ReplayFast.packedGroup 6 0xe40328c3f135230cc973936100aa5c3c0d782a101da12b403580b515561fa400881fd02ca677a032cbf5012a017c01c804300d2019446f874120a6235cac940398002019402f8bf532661494021803900ea01c466d975f16a101d60218c7300022fd4c998c7100ee035462e406580be019403a800117ea16d41ba955100e231c404a88df0e820e9462e407580ca017c0298bf500ea30fc8298ca480eb2fd4032800700be1c2c03a89a9186631d408a8c1480eb2fd40328007012a23a442b88dd240a239446088df107201dc182870b0d32414c64c8cdd15aa4b9c9b080552e1e1a7c99f81d7282206bc162806a80cb1d7c0d58bf5012a0194034c8df104a014c6d38d7519b64d04171803c80cb00042da805f17ea1d7c3a080530df60dd4c7781ad18e6369caa88e2516a207642ab8f4f1bed017e043800100be2fd403b809500a6019479c80691b4e353c5dd8da501aa0eca034c06500be2fd404a88df0e8201a403a8c991ace2e5c6b64075850a0dec5fa80770e16099c826907480d300041bd8f3917ea01dc7078e251aea0a142a4826720ea3d5c120406580be01a4032406b870265541aa86df05da0bac0b287ef25e6229c04c80b70d4a01ac32f406986960dec5fa809511be20e441280770ebe014c37d8069023a065c2ce81b480d3014c5fa80691b4e1a5c6c84069812a237c41c882500ee1c2c1c081b50ea637aa032c05f17ea025446e920511be20e445b807700a6336c6528ccd0702185c1c58cc080bf00043af835f2c165454b3987df031d014e5fa805300be07ac7c4809511be22dc03b896300d233344848cc080bf017c032806997ea014c09381eb012a237c03b863103162fdc0b480890422097cb918995164101965fa805303d601dc66e8007199a2b544fd8cc080bf2fd47c4805380a6545402599cc80a700044228bf51eea014c6ba8aa10415014e66d8bf51eea38945fa818b17ee258c70781690a9226e2026c00132650116389838925d2236c3b2872d0619010e31099ba80830e144118825240a214460f94b2807b23a442b88df107266a49b08e6132a900b60108d36803f031c0e2401981da1a9442688a7017202fc0348308802b0b841c2870f11f60c2cc3485eb0f5e60b2007d99b3479000602680010eb2003c382822700a653a41009368801f005400787030e0e691c5f5401580021d5c3ac8707077a007c3ac8015052e003c382870301b100569f28000801f000400c8015001e11e4787400f801e1c0c05840158002630c00a4019803200042e2854500021b9437492cc8033000400a93c701ee1a7400f87590b6e070c938828f00323dac30180428033007c3ac8001002a4f1c07b81c324e20a3c383802d007a4f2c00c403d82f62bfc2a88c6e805b00b40008015007a4ffc737403d8002010400a402d800200549e380f7038649c42db803d005a01062ff8479046500f634e82891ed500b600f8759051e1c1c0bd82891db23ac4766827115fe31bc0928c1c802b00043ab87590e0e02ca007c001001e11e400086e50e0e1ba4777990f021a11c429f400f82ba1c143818707098e00bc775842b1dc21ab40f74001801e0054000801f0eae1d44366834d098e1324049400f801e00b43758703007a674403a403d803e003c769802d1d7a0a7472480eb002a113c3828707077e0b3440e932b124a532c01e8eab074239b2007c0150002007c3ab87510dd21b34264800f312e17641c7400f803e005426387510d9a1bac020875906d200b4000800f2456466c1f38044801f005400f84c90e0a161cb16800e8083000402f80150082131c79e40418002017c2c786e500821ba4032853f02f2072404d801530ca0cc2032c0150aca017c000817b1e79017e02f809b002a000400f87510d9a132415d808280bf1b9c349404d803e1d44366402d80be013400a84c900821b9c37287510dd204dcd17824d005a0af4198405f809a005426384c9000212cc2db801f0eae1d643a886cd057e024c5d381c307ce025c04240458e0a1c0c68380451aa1013600f87510d9a022c3ab80010966005426384c901260afc34e85b7003e1c1437587590ea21c0c0988367051e01344c680771526020c56083d51d1e3a147528ea31d560f046aa404d9d661c143818ac102f6017a020c01f0082000425e80150eae1b9437587510e061c1c36684c7099211bc02680931c9e38f472480651c860cec183939880cb0104729898d002a007c3a886cd08de019494682bf09260cc2032c4690029010600084bd002a113c00f87570ea2013426484c708de11a43668065012601047788ed51cfa69540758157131a242c0408ebf0f760afc4108a93253e3a62020c04d002a11bc2348065003e01f473b81570eae000425e84c9098e1d4436680931da60104227807f0f664be4975808d1d6a534c008832e811b005400f8edd131a013473b87510d9a132400082bf06622a4c041821f1d263a1c9068305273d01f60208757000212f400a84c9098e007c3a886cd0126113c075808d00f9024e3bd82c1034d02363dd88210f664be4075804d002a11bc2348065011a024c14f80bd02ae39ea049c093059502f600f8751002a1b3415f84c9009a000414f829b1df239ec763898d241a020c18292ef1d15024e00f8751002a1b3415f846908de4a342648001097a09bcb3e80010dd6) (q (ReplayFast.packedGroup 6 0xe40bd805f00de00bc33f86fb204a1ccc46f88e911c220e442b80751a66335c6f994b116121a5c3248c6f042200541bd804f2f6235ca03ac8251e7e349c5a19781199501960008f3900dd018e0bd8c8b1a6660cc612405f801a01bc0318065010e49540b8805e80cb00bc00680391776104c2a6806f00c624cc032867f0e5610ac5178d9900e724cc1a39923076a4c4c8d240658e161c3c6844063805e003433f8039002a014c0bd8bbb0a9a37ec44488e72cc2574c6844053801a01bc029812f025a021c02fc0010b8e324ca308dcd0c5a64cc9864053801a288c037400d807200bc02f80531a0632a40068da90aa6021cbfa8fc0801b00e4029805f005e26b4395800d076a35442af8347165615648d4405380be014c4d6806300a6017c3c38065027633da032c02f00be014c03183c70696019433e90f71a81019602f802f00a6018c64683c71a760b8c2a980c92eb1018e01c805f00c60194039837f010e310cbcb96e080e70194029805f078e1e1c09d8c3480cb017c029800104de1e1c08c406380a626b402f40538072017c017806500e6018c673807500a615645ad4053800216d438780531f822ad446f88dd11d2012441c882f10ae0644c988d7880eb2b1c38786fb1c5e154c0298fc1156a237c46e88e911c2012441c882f10ae06446bc817f002a32040a1406380e600e41c2807500fa0b84bcb80532f0e2ad4b1388dd11d20534417806280fb2e248198b0b2f0d01d60008073070a00e4032872b00be00bcc998347076a01f403a8ad50ab2173a03ac5e5056615649018a53144a01d203ecc17186a2be41708559308216e46d8407585c20e1446f88dd11d22094902882f10ae034cbbd94b304fa64ac1e2869f0d424d0c0dc82c7020501ce017803900be01946a18c2700e601d469d8553103e239c4588d3b1a8628340bf8b190146005203ac001005e017c61380730b6264c2039cc8d19ee294c2ac8b1880cb021c02f4063956a0b84387830f10ae5e1c90383852e0e5894c9584ad054206bc0769035015d017e0bd8039005e131402f8ce7007200bc262805f15aa00e401784c500be323401c802f098a017c0bd805311be220c0318cd1182e08246624063807200bc262805f1952000401c802f098a017c0bd805311d2215c46e920511be220cc95977b2f0e52cc161869d03a607642db94250452005466885f51e72290202fc17b00a6237441788df104a017c032826f00e6018c6968d49177501ce02988e910ae23744179205163225047978b2b296661a4c95829d020d01960bd805f0e161d0402988df104a23a442b88dd240a019458c89411e5e2d2457c8b2b29665eec1e198b52dc206bc13d82c7058a12b443a810280cb05ec02988e910ae237441788df104a018c5dd8d2d2ab259540a68a6080c705ec02988df104a0074bc085a91a41017e0bd8d4316b6355c70f405b800254ca029d53734b900e67ba81eb0072062c6024039805a07ac39583452f2e021c395802f085615c48d7800f148100b60009252801f00041bc879519625b2c00a4009802a003c004802d09be00e2016c00100121c843a98621020a582c018924502364392004c62100121a340a2960b005a528ca8a862100121a3c1008d0b083e0ae4b058621020a48f43aa875329461e549a3818102ee354c8898d0f2b110026029802d0eaa1d4c31081052946545426f80090f2a4d54781942324c20602029d4a3005a107c3a98621020a5454b05814528ea08047d2402d822200b401c802106bd00e63a98621020a00e49b282b680730004a8a9763248e1dac532402daa2a53f43c38621020a528c931802d006233f43a98001005218842cd81451a9a47a41da402d806600c43a9960b1f49003e00a800f0c4204149488d9b036e1e5a007c0091bba1894007401580722ef45ec805f005e018c00a92830ac614940328053004201cc707802d19b6103c170805a80e70054941856317b2019403a808f0d2e2fdc3a0807317c62e1c4468b6e80e7017c00a808f00c61e4402982d700fa01cccb8407d802a0084924820a80eb018c00a92830ac614940328bd90a8a017c029802f1a6a2e245f282e1024a103cbee406580ca00549418563168901965ec85a90559018e060801480a70054b24803917790106133944f1e6a38741609358807300e45c3401f8e821c0400f403980a60acc02081d900ca00e43a081c70432618c5f180150f1a04ec5d5404180a62fbc1598065043201045f1803b05c9010600a878f0b66019410c8699007215b402080630e3a6822031c0150ada4fd40318d390dde18647b195430242101cc63830280830104bde406b89d204940c4406580ca014c5f78b6f010e0acc01c874117c6211c34b8bd880d302a424140659e66005202fd8ad0029014e00a802117e1005600a803982f62fda00ac05f002a09bc0218bf0802b000402f8bf500a600e40348f3900ca01ac03a8da7153634dc7128d75070a00541c88e29010e08dc7078549020e5c1a03ac06500d200a45d5406b80ca01a402f8cdb00523262032c06900d601945c3406b80a62ef2034c05f008631ca032c0391736014c02f8bf105c61d7ccd8832d049e20eccaa405f80022fd401c806f1e722dbc5c3803917ea01bca58867f05c900e65fa809511d2215c46e920511ca230446f883900ee0c14385805300be) (ReplayFast.packedGroup 6 0x2dca022c5b5000600945d7800d0e560a2c7ca80c51781009600685e5004a4e34a8a8211004a00342f28525001e011439988df104a220c9a08ba905fa1b84ab084f6808b5454108817b001e01dc18883830d5a6174b824025941e5454108800f0e56014c04a88df104a4d044b0802c801f1cac007802512b200b60b381ac804b000c5c5400f80062e2c0bd8b91001a17947be953711c22e145be8bb50a4a1bec4698b832a2a54dc46e9205001a1a6c5b0800f0442088c310806d16fe00540d9970e801b00340018025008a2e2c0168bc10006261c04a88df104a01345d7934105c600f42e88c04805b0114012802d1ee901160738025804a2dc40018bf9001a2e2404a88df104a54545ed82110d3605bc1818079024204ac9a6402580062fe4006809511be2094a8a8211005205ba006c00d004a000c02281df17f1011607380a0801b0094001800d03322fe2006c0030e5601140cc800d173e0a445f38d5705150116001819917150096022802501ce2efa012c025008a0f94073951500522ffc5c48b9d042252441c14025808a0f940124045800600342638bf8800701140438002808b000c0328003011e011202ac125056501162928077008a170c2928adf2ebe2e0a022c72b008a0d2404a88df00ee2f9477683a517ad01160b4879500060ddc04a88df104a084402280550d2e015c04b80d480af025446f8825042201dc022805506b60e945f24055997e049c9a08d64808b08440018077012a237c0228415024e0ddc02d859d00aa05ec665879506ee024c016801517123df46584055812a237c41293412ebe2c72022c8b7161a18f432086190d2e2bbc66340038c623dd4001403981660052008c47d000f164c00a4003808a000c038805500ae30e40038bad074a30ba003c00300e2015c61c80110072025446e920500aa001c03886fb183a2e4c5c48231118d011602b809a800700e404a807700aa015c0578003114230e40228b65000f209431886fb05c64d0401e8c8100de172c0038c82815f24cc39180ae80df320406c88c6808b01540228c3c807318c401c40558c62237c04a80398072131c037404582f6000c81586310142015c03b94b1187230ac5cb8bbb000e172c622401180ae01bc0388c41012a30e40948c3c80072e4c37d8003000e2b5402a8011181a328c0228caa80ab1bec6658c1d19d20116bd5982b11c20112008c0570022131c318802f007219fc2ac8411012a5e9490888df11ba326c41c92050335004602b8c1113a6325466383812f5619e499f982b25ce3c9c1db821b042a07540eb84c7095a1a84017803d016a103417680ba80072e4c5c18057000600445dd8e5f05c900463a080570df60154428885310ae231c470800b012a325c0088c8a8007327c66b8745082a16a4bd289b119d20c94001405581ba01dc02a8f290b52304a06ec6310143131c01c405580ae01dc04a8f2911be23742d488b7240a045c4ec970f26c2015497384ad058e0b140d784c7014200bc453937f0d49015e026806f00e2015c5b8852505de167c00a8265025a04bc3948f5480af015c34b804d00e2317c02b8631167e015c06e8015009a01bc04a88e7116201c42ab80e3158632c462440e38aae54ba06ec04d00de01dc3188931263e40ac31a8b3e80af0134037809511be01dc03886fb1e52231c3a1801514fa24c457f8c7d0c6a3122022c4070822192401791eb0029010e2b980091bf10096a8a960b030e0066012804280230e1438782e901ba011441999cf061a4274008805711b620dc15588411072241c42892af26c212b400c40118e1e011441999cf11c20ba4a9b80dd301a1bec008838510660c343a485750aee5b64b6a88cb01da05540fd881b25c2696a022c3851076240c0228353255e15d400a40dd870a037400a80e31076240c1a98575255d038e06e801505d21c3c3a486fb11c220cc39799cf0c9e194c465857700ad037617483850e1e15cc02288e1106654dc39799cf061a194c671805702aa0782022c3850b3a20ec481835334264abc6c68161049e16dc34e93c280230ba41c299cf061a01149b083c501da0a740aa881b0fea1fcc99787e904761ffc0d880111f424d72022c2e910a2213c41c92050089036663185a918dd03560bd8015012a238437d8649023a16845eb40b78de602da060c7950181034e7c88261032502a617780c72a9e02a400a8161283a4aac428884f112e4814bc888ce81931c0447740c782e616bc133804f276e650c34a8dbe818b0de402d40c186f6024a05fc09500a501f603e9810817b24c400a40b992660052000c0012439004e0008012816f000419040b380024ed2058c001128d02be000877c8137000438f40998002138204bc001079d024e00096ca81230004422408f80023ce2046c0012415022e0009550810b0004a55408380026572040c0011b8901fe000811280fb0004a0640758002491a039c0010eb9018e67582e31af9017ec938be680a700e4395817480730034037802f0cfe00e43958053085601d49a588df1106017c2098e5f1bf601cc00a405f800200bc006867f00a601bc02f8f3900c5017e000872b005e003433f80752696237441788df104a014c2158039068e05ec02f806f0bca0e1403e8091234a64cc1da407d870a1c2cbdd8a61043a55643d58cdf2a3d01d6029800d0856)))) (q (q (ReplayFast.packedGroup 6 0x4dc129803a80ff0acc338803300ca1d0c026800300b203ac0e3806e80e703cc1c280f8806f00dc13592d10d2612ec48c40458102031201dc375015601148d985b506ea02ac01d81a314ae03c202cc02900e1014e34c80330e86168410c80551f1900ce0558032807f29bc011403382f60204019809f0186033406780d1004604a40488ba680670dd4040807302f600fc0488033034600ec02986f701120da41b6803705724a92029c3750102014c01d81a3005200542fe86050342067c306983d015a374401b9939021a023411f82b280a71bcc37a8971024d00ce04080c7006500fe1ba808100e605ec029803f023e04a409384c12759014e1ba826906da0dac37a8b52807f020401d8375034600fc0d0819f0c1a37446a9803706da014c044810d2142073c09382b301de1a2c03f8521027e08fa01fc081007e04a40e193e2807f02041ba80ff01be0b540e08709002900ee05480d7024d00a60bd808f005100ce03480148053055c1ba815502c2016401480fb0b7600ec1c8897b104e41d40a2847d0d3a00fcbb99540805300a40018697026e001401d80590e82209c83a80330d3a03543b180c880b301640abc0ab06ea055601d826706d5016605a802900060dd43a1859f04ce02fc34b803b2a1e209c1b582df0d621acc0b582a700b104a605580810251035605a810f003e03520a7c6fd0719052e0438142826f167c2d180fa81731d043a180b9012900be21c802e8263153c017412b8a8e00ba00ac595002904a62cb8014824f166400a411f890e005206dc16d0029035e2448014818f172400a40c18baa0052058c5d9002902ae0b980148153139400a408989ce0052040c5af002901a626f80148097012c10540618042370202ed78d000900f62d089c4806705ec007c0330d3a003c01d8826801f023c5c4800f0b4e040a007c095001e339400280f901ee023c5c4805d002a000c3a0802d0226231c47789012646066c0438131007a4d7a02ec3810e8200b42cf8c0f0da601a2019c033011e2e22019c033002a167c00280f9001e339404a8741005a0bec477837d070a0e043b180f31bea03da019c08f1712040c2d3805d000a03e40078ce5000602543a0802d074a00ca02ec095005a1b4c389871101e605141929a0f06f6056c017847d0162040c07690fd171100ce02e8a1e801f00a4007857302260dec2d78df9000a3704a8a92170c420024a518061006602041a0400f8112039c0074089820600542d180f7012a1d0401696d301da134400280e701f22e241c08c0f00d30744021c711028900b6034802d00061a5c081402d82f6025407c811306be00b40738b8902061a6c03b99b10052019c90b824f01ee05141c08089002a0d240214089a51e240441c9a131a1e03ca034c00500ee1a6c081405d92020df41c0977b01ee41d4079404f80422e2a020cb89175a2c044bf403b810e0014027804106e658d4063826700820dcc14782d1052a58d4002803b00d202ac4068f35325e48cc97d4041800a0104027c3a9023d0106133808f06fa0104b05814a8083001402799a5028a0dcc00196430c32017434b80fd01f602fc0858711018e005406b85bb05be02a4020404f809e049a02ed9a5028a000c30c82110a4a017409b935e80bb66940a280030422017430c852502624d7a02ed9a5028a18641088525000a03249af920502564a3c027801480b3587404a403b85ee2cea002c963000a0acc017804b00060b5c060812900de019401d812504222a240a7400589920164130815501b6492416b879503c608ac1bb805b000a3d6c1a28194800b0164130815505ae1e54143808900ba00140f14155a4920cc2044c059050e012c265405986ee0b5c0258293051e01640608088801f012c1bd800e82a71c4494782511201000e0018c0280c7000c03140a78006029a0a8c0030305053e00183d8829b000c12a4149800635da0a2c003180d050e0018ac08277000c18e4137800641ba099c003303904c60018b0e8257000c7014129800617b2093c0031c590476001942c8237000c63f41198006341a08bc003137904560018da08227000c4f4411180062a42087c0031b59042e0018df0820f000c692410580063182081c003199103f60018d9681f7000c6ff40f9800632b207bc003193903ce0018c8e81db000c66a40eb80062ff2074c0031815038e0018c7a81bb000c62340d98006321206ac0031a7d02fe0018e0a8177000c6be40b5800638ca059c0031c4502be0018d688143000c61b409b800635c204bc003145902560018cea8127000c5d9407980062f7a03bc003183501c60018b7680df000c5c7406d80062f12032c00317d5015e33d802e80a7561c00a404589b2005201ec21106f6024c2d792f5189e009656780d2801f52fc016400d92560052001c00d0006582c00c800e801b003c01480038006009401e800f06ea00340018bdd0b4e54dc47388b1008a00542d78173311e5c1c2f8805306fa074c5e0836b03424dcc0b44053808a005401e953711ba481400780032e0e52cc1be8931173d011601e8cb1001900f600680030aae2b9a012c17b1809003e0128003008a05ec602800f175e00345f3854910f20844a9b82e302d200f45e04045801e000c0128baf05c61d1400685b5008a30145ee85a700a64a1c424812111be641405f4053878e) (q (ReplayFast.packedGroup 6 0xcf494185450022004c1bb964300960c44bee96e90f6d004e000801b000a0acc09280190b52008494185450025008e01e80808037004400d80910a49006e0008011001200845f3833d0d2e05ec5f68741000a2e641708023003602945b640238002002419e8011173205ec5f6871312ea001438099b700961a74d1f8ba880370014008805e803300043a486db0db20014bad9282801f01a4007401580420002009cb730269003e2db85bb0102009a004caaf0001001600080210012003c5c680051715003e0e58000801300040278797171a001630c800100222e1400292830ace2e2456a8791007201445c1400580025924b7480211716015c3cb8b8c800762b4000c01100ca000402a8004800305ec0048019023a1494b698001012a2e2447a88b132ca06f40228002800b5b4c0008009003214940bd811d000a23d44448b8901da000c1bc82b313e6020402d400582f6001400c80090a4a00040a640098122000a003c2e701e9000e0378003000e0024292800112fe0844a8a8142800f000c292800700020064005809a8013000400380030a4a0024005c33905650026014806d0012026a001c0652da6000c081817b001d000e073806d000e05ec00080151052208c41688bb240a4c8c00180130e82002c01180ae8007039c00187450016023c00d810504320b3a00dc17b017d005600a805524b1005607380230125004e01180ba800f001c032400982f602cc1c080011a8e023c2924007880e528c001841500f1001600c811c80030004002869b02f6046c01680d90c4200640cc87a10c8e028406e99a514ca08440c28144800b000408d862102f602fc082802d00320664323814901fa084401840018052004c0008009015d00060028013000e000400480fc800f0dec04e801b0056590496880810109000600980150102001c000401580660dec00980148013020400080050d2e000c1a48008802b02040008005002a1a5c001862102ea00248d38083068100560348211000a05ec05f81070e5201d401689c71606093c16199b10481001e0348007018202c401240078102001c00a811f01b60092019c37f06f605ec009802d0066000cb218697017e02040008069111e16dc0038015023e058406d88e3159e08440694033860a05ec00280292a2a0e0c108869d02a1004e0028029012605ec01980bf01661a5c001802d294654541bd84070422004ccd885d3049e0a1c09097792a1500ce01980290216044408a8697000600b407380672a2a2f940a28211334e4a3a019c03302f600dc34b800301ce00d201bc08f01f500ce01682e3021100c64e382751605009e0558014802363ac0188027006600446b74033810e00c411398eb00220d14019803131d600140534033806263ac011801131d60d1c018817b02320ed40a5911a8063009cc758174804f283cc75817b05b2050c113899b31d600441a08023076a046488d4011802200840088027084605d2013c027002216d47c7837900c1009e013812f004e00442148610804f00440ba84d700224c2c2b0807b2512108c0a396aa802316d40088563254d0046008812f025a056c011811b00623e3c20e8407004e486a018c0c500460044394815b09ae050c113834902f63aa401885c70abe112409d807d0a7e0c9c88d4031800601bc0388079027a03aa013c003131a025c08b87d50225004601398db09ae145420399051446056c011801100061a645c48bad043200c2008d8db0046009c26b8515080e6414511935102b605ec08e80030d32339401980950206169c96393fb10fa16dc2dd8011092d00ce0bd811d00061a6410c99090b4e02bc018c7d5256619ba013d8db02f6135c28a84071446000c0ad80e300ee03643a0811b020a169c099814e801f02542d4802d004e01340078a1f0d3a16cc01680b90116031407c8e0d2441003e00780950e221c4c0a292b301e5009e013809101f1009e1c0804d01ed004e0bd802700621a5c00186212c160064040875302ea191c32284c301ca0844065869d3346485cb96847300260542018c02701fa02fc0168031003202bc1c080810b6a042c26885b301f61d2c3a9815301c20512013c0810b6a5b4c019817b003204ec074859d0ece010c3a1859d11de48143b386d3004d00ce2d980810e8616d40bd80330b762f9437f859d01f600645d6803511de4c8c08783810eb62e240ce8441060225fc13880e2806b043c34b869b0006038ca8a99b118ae2e22019c5b3016a16d40598081012a00640318108804f167401381cd0ed100c600180310d2e01e2018c02300de024c2ce802302f625fc0a1813b1a8e01b200cc02902f600fc00c802380b20dd4001804d0076008c0bd80330e8602242da80311b7a2e22018c699025e1d0c2da8dbd0dfa1d0c04a81030b760692011c02302f600cc01f8031006a1bc41778d530c4e6694d0786ad04d20ff4bf74035804600cc0bd803f00620262011c145009a00ec03f805900061a6437e837502f6008c019874311ea2274018807300ca13440748711150600d487382df035100d6026800300b2014c5c44031806200d4317803680e7013401d800300b201fc01987430046278c316808d00e62e22046c4dd0b6a6422039c04d0076000c02c807f00661d0cac98901012a4a3cc09807281130194001805900a601ba01dc5250052) (ReplayFast.packedGroup 4 0x197410e802f2fba001c3b2402b8072456cc92401ba12613ec02797dc801f006c008802b02f6002c3a08b85000600545c590930d4e14945c4812b056607640208b610d32281c49f800f006d01060088b8500062e24095852502f6002c00a8b8b212600f42dd98a280430dd4010403f826a1b6436d963c8073008c019864d0d3a1b3401c80452c12012c05b868e8073000c01c869d0c9a0e1c01986cd0202008c01a915d0ec20504020803f011e150c37992d4809f1d3427784ed07760bfa00cc30500450016002801880970c7c00c404586320062020c31b003100de0bd800b0e820e7c2928041118e214401b83c51ea666a44238b7c806f00ac016803700d500f6040803c808705ec005400182720002002c00515e900fe00295c0807b3dc4000403b8ade000201cc283000100de00297f4806b1c7400040338f1a0002018c005178100b60028bba805700145bf4029800a2f0a013c8cd000100962a287370001008e002833f00335bec000400b80160062010d5830001002e00a8c0517c210542d48b910d2e002a00dcf33000100660088bec802700040108be6801300141be8bbb1ea641d45cc400580024a0c002854500220acc0bd802100122f745eb8be1024a00640488bdb038e2dac011805c8013000400d85a9000a002415981250042))) (q (ReplayFast.packedGroup 3 0x124091803d002e134401540098086001400787110072001c0118015006a0acc01280090eca240400e85a917b9002601a82b3004a049400a803106fa0e045d780bd0b422dcc01f40078022004c002c011000a00b400380390e221d7c007870117ae1a5c0069927007a168c50f801f001100360198011005a00e438889df20e62e645d482ef001a009c02b400d8d2e00e402388b50b460032003c005002205ec5f640058022003c15980050046049401280070e9a149401d805721265cac45e888900361b8427d4007801e0acc0bd800b0032000c09280390e22186402b909302625bd4443888111762304902863d0cb6) (q (ReplayFast.packedGroup 2 0x2dd431f400b800a2ec2003c00f024a04c400380050b424c1400e8bb1001622b402680a317f500360028c00801300445f44007800200a4002c009000a003c0038043002a00345cf8035056600940928015006200f42d09305003a2ebc456804d01462fe2006c015130200c401c826f2ef6277c480882514c2) (ReplayFast.packedGroup 1 0xc00a8001000a00240bd82b3001a424c0078005026204940038081007a008400582e324b25f74414882b0e9a22ec44484fb0dba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40131 : (runProg 6 (evenMask 217) (s40131,get4 s40131 0) p40131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h84 h90 h102 h104 h107 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40131 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R Z6997 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4339,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R (R Z5178 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2488 104),(R Z5737 u102 102),(R u104 Z2488 104),(R u104 Z2488 104)⟩⟩,⟨⟨(R Z166 u20 20),Z3707,Z7231,(R Z166 u20 20)⟩,⟨Z1103,Z4560,Z1103,Z1103⟩,⟨(R Z1894 u53 53),Z5302,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6210,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3882,(R Z7472 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1312 u28 28),(R (R Z4785 u76 76) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2164,Z5433,Z2164,Z2164⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6622 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4165 u20 20) u84 84),Z7672,(R u78 Z682 78)⟩,⟨Z1557,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1557,Z1557⟩,⟨Z2319,Z5588,Z2319,Z2319⟩,⟨(R Z3260 u125 125),Z6865,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3550,(R Z7036 u116 116),(R u65 Z23 65)⟩,⟨Z897,Z4391,Z897,Z897⟩,⟨Z1746,Z5210,Z1746,Z1746⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5782,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z247,Z3750,(R Z7270 u116 116),Z247⟩,⟨(R u7 Z1139 7),Z4628,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z5340 u90 90),Z1977,Z1977⟩,⟨Z2843,(R Z6342 u116 116),Z2843,Z2843⟩⟩,⟨⟨Z440,(R Z3996 u76 76),(R (R Z7529 u28 28) u116 116),Z440⟩,⟨Z1376,(R Z4818 u76 76),Z1376,Z1376⟩,⟨(R u107 Z2221 107),(R Z5458 u102 102),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6724,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4199,(R Z7728 u116 116),(R u78 Z702 78)⟩,⟨Z1588,(R (R Z5097 u20 20) u84 84),Z1588,Z1588⟩,⟨(R u62 Z2354 62),Z5615,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3322,Z6893,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,Z7089,(R u1 Z39 1)⟩,⟨Z958,Z4450,Z958,Z958⟩,⟨(R Z1789 u43 43),Z5240,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2586,Z5974,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z317 7),Z3789,Z7326,(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z4688,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R (R Z5365 u90 90) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2865 117),(R Z6442 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4025 u76 76),Z7584,(R Z519 u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z4857 u76 76) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2240 107),Z5494,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6755,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4254 u90 90),(R (R Z7757 u28 28) u116 116),(R u71 Z739 71)⟩,⟨Z1614,(R (R Z5121 u20 20) u84 84),Z1614,Z1614⟩,⟨(R Z2423 u43 43),(R Z5661 u102 102),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,Z7159,(R u65 Z71 65)⟩,⟨(R u117 Z1053 117),(R Z4516 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1834,(R Z5266 u102 102),Z1834,Z1834⟩,⟨Z2651,Z6070,Z2651,Z2651⟩⟩,⟨⟨Z334,Z3860,(R Z7413 u28 28),Z334⟩,⟨(R u57 Z1239 57),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5398 u90 90),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2947 57),(R Z6538 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,(R (R Z4136 u20 20) u84 84),Z7617,Z599⟩,⟨Z1485,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1485,Z1485⟩,⟨(R u107 Z2270 107),Z5530,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3231,Z6814,Z3231,Z3231⟩⟩,⟨⟨Z783,(R Z4291 u90 90),Z7819,Z783⟩,⟨Z1652,(R (R (R Z5147 u20 20) u84 84) u102 102),Z1652,Z1652⟩,⟨(R u107 Z2446 107),Z5696,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3427,(R Z6961 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z7005,(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z4346,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1713,(R (R Z5186 u20 20) u84 84),Z1713,Z1713⟩,⟨Z2493,(R Z5746 u102 102),Z2493,Z2493⟩⟩,⟨⟨(R Z190 u84 84),Z3713,Z7242,(R Z190 u84 84)⟩,⟨Z1113,Z4570,Z1113,Z1113⟩,⟨(R u117 Z1914 117),(R Z5315 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2761 117),(R Z6254 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3895 u76 76),Z7485,(R u1 Z396 1)⟩,⟨(R Z1362 u28 28),(R (R Z4792 u76 76) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2175,Z5442,Z2175,Z2175⟩,⟨Z3018,(R Z6646 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4170 u20 20) u84 84),(R Z7688 u28 28),(R u78 Z686 78)⟩,⟨Z1566,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1566,Z1566⟩,⟨Z2330,Z5593,Z2330,Z2330⟩,⟨(R u126 Z3293 126),(R Z6879 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3568,Z7049,(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z4414,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1758,Z5217,Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z5823,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u78 Z287 78),Z3757,Z7275,(R u78 Z287 78)⟩,⟨(R u7 Z1146 7),Z4647,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z5346 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u56 56),(R Z6363 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4004 u76 76),Z7536,(R Z462 u14 14)⟩,⟨Z1381,(R Z4826 u76 76),Z1381,Z1381⟩,⟨(R u107 Z2225 107),Z5465,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4221,(R Z7737 u28 28),(R u7 Z707 7)⟩,⟨Z1592,(R (R Z5105 u20 20) u84 84),Z1592,Z1592⟩,⟨(R u62 Z2365 62),Z5632,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3328,Z6898,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3611,Z7114,(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z4472 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1805 107),Z5246,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2611 u118 118),Z5994,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z321 71),Z3821,(R Z7356 u28 28),(R u71 Z321 71)⟩,⟨(R Z1203 u20 20),Z4702,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5371 u90 90) u102 102),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6462,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4042 u76 76),(R Z7591 u28 28),(R u107 Z538 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4862 u76 76),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2254,Z5509,Z2254,Z2254⟩,⟨(R u62 Z3182 62),(R Z6762 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4259 u90 90),Z7778,(R u71 Z746 71)⟩,⟨Z1633,(R (R Z5128 u20 20) u84 84),Z1633,Z1633⟩,⟨Z2429,Z5666,Z2429,Z2429⟩,⟨Z3384,Z6931,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3647,Z7181,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),(R Z4524 u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z1845 104),Z5271,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2657,Z6126,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z339 7),Z3864,Z7430,(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z5411 u90 90),Z2136,Z2136⟩,⟨(R u121 Z2952 121),(R Z6558 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z625,(R (R Z4142 u20 20) u84 84),Z7631,Z625⟩,⟨(R Z1496 u125 125),(R (R Z5061 u20 20) u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2276 107),(R Z5540 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3235 u64 64),Z6832,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4308 u90 90),Z7827,(R u78 Z799 78)⟩,⟨Z1658,(R (R Z5152 u20 20) u84 84),Z1658,Z1658⟩,⟨Z2458,(R Z5709 u102 102),Z2458,Z2458⟩,⟨Z3443,Z6970,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,(R Z7020 u116 116),(R u1 Z15 1)⟩,⟨Z864,Z4362,Z864,Z864⟩,⟨Z1724,(R (R Z5197 u90 90) u102 102),Z1724,Z1724⟩,⟨Z2499,Z5767,Z2499,Z2499⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3729,(R Z7253 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),Z4584,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1933,(R Z5327 u90 90),Z1933,Z1933⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6298,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7500,(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),(R (R Z4798 u76 76) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2185,Z5447,Z2185,Z2185⟩,⟨(R u57 Z3029 57),Z6698,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4183 u20 20) u84 84),Z7701,(R u78 Z691 78)⟩,⟨Z1579,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1579,Z1579⟩,⟨Z2339,(R Z5600 u102 102),Z2339,Z2339⟩,⟨(R u126 Z3303 126),Z6885,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7068,(R u65 Z31 65)⟩,⟨Z917,Z4419,Z917,Z917⟩,⟨Z1762,Z5225,Z1762,Z1762⟩,⟨Z2560,Z5846,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),Z3762,Z7280,(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z4654,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5353 u90 90),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6386,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4010 u76 76),Z7551,(R (R Z490 u76 76) u90 90)⟩,⟨Z1388,(R Z4841 u76 76),Z1388,Z1388⟩,⟨(R u107 Z2232 107),Z5471,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6744,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4228,(R Z7745 u28 28),(R u7 Z716 7)⟩,⟨Z1598,(R (R Z5110 u20 20) u84 84),Z1598,Z1598⟩,⟨(R u126 Z2386 126),Z5642,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,Z6910,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z7138,(R u65 Z63 65)⟩,⟨Z1024,Z4484,Z1024,Z1024⟩,⟨Z1820,Z5251,Z1820,Z1820⟩,⟨Z2619,Z6018,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z326 71),Z3830,Z7384,(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),Z4731,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),(R Z5376 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R Z6494 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z550,(R (R Z4123 u20 20) u84 84),(R Z7596 u28 28),Z550⟩,⟨(R Z1469 u30 30),(R Z4877 u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2258,Z5515,Z2258,Z2258⟩,⟨(R u126 Z3200 126),Z6780,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z754,(R Z4267 u90 90),(R Z7792 u116 116),Z754⟩,⟨Z1639,(R (R Z5133 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u107 Z2433 107),Z5680,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3390,Z6942,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3656,Z7195,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z4530 u102 102),Z1077,Z1077⟩,⟨(R u104 Z1851 104),Z5285,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2661 u116 116),(R Z6162 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3874,(R Z7446 u28 28),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z4772 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,(R Z5420 u102 102),Z2145,Z2145⟩,⟨(R u121 Z2957 121),Z6570,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4150 u20 20) u84 84),(R Z7646 u28 28),(R u78 Z632 78)⟩,⟨(R u126 Z1530 126),(R (R Z5066 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2294 u76 76),Z5549,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3245,(R Z6840 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u1 Z814 1),Z4315,Z7831,(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R (R Z5166 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2477 u64 64),(R Z5715 u102 102),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3469,Z6976,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R Z7025 u116 116),(R u65 Z19 65)⟩,⟨Z882,Z4374,Z882,Z882⟩,⟨Z1735,(R Z5203 u90 90),Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z5773,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3737,Z7258,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z4624,Z1129,Z1129⟩,⟨(R Z1946 u40 40),(R Z5332 u90 90),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u62 Z2790 62),Z6318,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3990 u76 76),(R Z7520 u116 116),(R u65 Z428 65)⟩,⟨Z1372,(R Z4807 u76 76),Z1372,Z1372⟩,⟨(R u107 Z2216 107),Z5453,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3046 121),Z6715,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4191 u90 90),Z7714,(R u78 Z696 78)⟩,⟨Z1583,(R (R Z5092 u20 20) u84 84),Z1583,Z1583⟩,⟨(R Z2346 u125 125),(R Z5607 u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z7078,Z35⟩,⟨(R Z938 u20 20),Z4431,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1768,Z5234,Z1768,Z1768⟩,⟨Z2581,Z5954,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z309 7),Z3778,(R Z7290 u116 116),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z4671,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z5358 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2859 120),(R Z6410 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z514,(R Z4020 u76 76),(R Z7562 u116 116),Z514⟩,⟨Z1392,(R Z4847 u76 76),Z1392,Z1392⟩,⟨(R u107 Z2236 107),Z5483,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3119 u116 116),Z6750,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z723 7),Z4246,(R Z7750 u28 28),(R u7 Z723 7)⟩,⟨Z1603,(R (R (R Z5116 u20 20) u84 84) u102 102),Z1603,Z1603⟩,⟨Z2403,(R Z5655 u102 102),Z2403,Z2403⟩,⟨Z3355,Z6920,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z7154,(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),Z4506,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1827,Z5257,Z1827,Z1827⟩,⟨Z2632,Z6046,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),Z3840,Z7404,(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2115 121),(R Z5390 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2943 57),Z6518,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z557,(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7610 u116 116),Z557⟩,⟨Z1475,(R Z4888 u76 76),Z1475,Z1475⟩,⟨Z2262,Z5522,Z2262,Z2262⟩,⟨(R u126 Z3206 126),Z6786,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z777,(R Z4273 u90 90),Z7802,Z777⟩,⟨Z1644,(R (R (R Z5140 u20 20) u84 84) u102 102),Z1644,Z1644⟩,⟨(R u107 Z2440 107),Z5687,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3420,Z6955,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3670,Z7208,(R Z162 u20 20)⟩,⟨Z1088,(R Z4547 u102 102),Z1088,Z1088⟩,⟨(R u104 Z1862 104),Z5293,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2668,(R Z6194 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z366 71),Z3878,Z7457,(R u71 Z366 71)⟩,⟨(R Z1282 u90 90),(R Z4778 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2159,Z5426,Z2159,Z2159⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6594 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z651,(R (R Z4160 u20 20) u84 84),Z7656,Z651⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5072 u20 20) u84 84),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2308,Z5576,Z2308,Z2308⟩,⟨Z3256,Z6852,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z825 1),(R Z4327 u102 102),(R Z7849 u116 116),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),(R (R Z5172 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2482 104),(R Z5727 u102 102),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3489,Z6988,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R (R Z6999 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4340,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R (R Z5181 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2489 104),(R Z5738 u102 102),(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨Z180,Z3708,Z7232,Z180⟩,⟨Z1104,Z4564,Z1104,Z1104⟩,⟨(R Z1897 u53 53),Z5306,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6226 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z387,Z3883,Z7473,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4787 u76 76) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2166,Z5437,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6626,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4166 u20 20) u84 84),Z7674,(R u78 Z683 78)⟩,⟨Z1559,(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),Z1559,Z1559⟩,⟨Z2320,Z5590,Z2320,Z2320⟩,⟨(R Z3261 u125 125),(R Z6867 u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3563,(R Z7043 u28 28),(R u65 Z24 65)⟩,⟨Z909,Z4396,Z909,Z909⟩,⟨Z1752,(R Z5211 u102 102),Z1752,Z1752⟩,⟨(R u121 Z2541 121),Z5788,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3752,Z7271,(R Z268 u14 14)⟩,⟨(R u7 Z1141 7),Z4642,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R (R Z5341 u90 90) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6354,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨Z450,(R Z3998 u76 76),Z7532,Z450⟩,⟨Z1377,(R Z4819 u76 76),Z1377,Z1377⟩,⟨(R u107 Z2222 107),(R Z5459 u102 102),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3057 121),Z6725,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4211 u102 102),Z7729,(R u78 Z703 78)⟩,⟨Z1589,(R (R Z5100 u20 20) u84 84),Z1589,Z1589⟩,⟨(R u62 Z2356 62),Z5616,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3323,Z6894,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3606,(R Z7097 u28 28),(R u1 Z40 1)⟩,⟨Z961,Z4462,Z961,Z961⟩,⟨(R Z1790 u43 43),Z5241,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2596,Z5978,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z318 71),Z3799,Z7337,(R u71 Z318 71)⟩,⟨Z1182,Z4690,Z1182,Z1182⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5366 u90 90) u102 102),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u117 Z2866 117),Z6450,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z531,(R Z4026 u76 76),(R Z7588 u28 28),Z531⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4858 u76 76) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2241 107),Z5498,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6757,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4255 u90 90),(R (R Z7764 u28 28) u116 116),(R u71 Z740 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5122 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),(R Z5662 u102 102),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3375,Z6926,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R Z7168 u116 116),Z88⟩,⟨Z1054,(R Z4521 u102 102),Z1054,Z1054⟩,⟨Z1838,(R Z5267 u102 102),Z1838,Z1838⟩,⟨Z2652,Z6074,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),Z3861,Z7416,(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5401 u90 90),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2948 57),(R Z6542 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4138 u20 20) u84 84),(R Z7628 u116 116),(R Z620 u14 14)⟩,⟨Z1487,(R (R Z5058 u20 20) u84 84),Z1487,Z1487⟩,⟨(R u107 Z2271 107),Z5531,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3232 u64 64),(R Z6816 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z787 78),(R Z4294 u90 90),Z7820,(R u78 Z787 78)⟩,⟨Z1654,(R (R Z5149 u20 20) u84 84),Z1654,Z1654⟩,⟨Z2451,Z5697,Z2451,Z2451⟩,⟨Z3428,Z6964,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z7012,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z4347,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1714,(R (R Z5192 u20 20) u84 84),Z1714,Z1714⟩,⟨(R u104 Z2495 104),(R Z5752 u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3715,Z7244,(R (R Z191 u76 76) u84 84)⟩,⟨Z1114,Z4572,Z1114,Z1114⟩,⟨(R Z1919 u102 102),(R Z5317 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2764 117),Z6258,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3931 u102 102),(R Z7491 u28 28),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R (R Z4793 u76 76) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2177,(R Z5443 u102 102),Z2177,Z2177⟩,⟨(R u57 Z3019 57),Z6650,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4171 u20 20) u84 84),(R Z7690 u28 28),(R u78 Z687 78)⟩,⟨Z1569,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1569,Z1569⟩,⟨Z2332,Z5596,Z2332,Z2332⟩,⟨(R u126 Z3294 126),Z6880,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3569,(R Z7051 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4415,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1759 u102 102),Z5222,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2548 121),Z5831,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u78 Z290 78),Z3758,(R Z7276 u116 116),(R u78 Z290 78)⟩,⟨(R u7 Z1148 7),Z4650,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z5347 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2851 u53 53),Z6366,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z464,(R (R Z4006 u76 76) u102 102),Z7538,Z464⟩,⟨Z1384,(R Z4832 u76 76),Z1384,Z1384⟩,⟨(R u107 Z2226 107),Z5466,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3071,Z6739,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z710 7),Z4223,(R (R Z7739 u28 28) u116 116),(R u7 Z710 7)⟩,⟨Z1594,(R (R Z5107 u20 20) u84 84),Z1594,Z1594⟩,⟨(R u126 Z2377 126),Z5633,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3333,(R Z6899 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3612,Z7124,(R u1 Z44 1)⟩,⟨(R Z968 u84 84),Z4473,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1808 107),(R Z5247 u102 102),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2612 u116 116) u118 118),Z5998,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R (R Z7360 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4706,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5372 u90 90) u102 102),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6466,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4043 u76 76),(R Z7593 u28 28),(R Z540 u76 76)⟩,⟨Z1447,(R Z4863 u76 76),Z1447,Z1447⟩,⟨Z2255,(R Z5510 u102 102),Z2255,Z2255⟩,⟨(R u62 Z3188 62),Z6763,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4262 u90 90),(R Z7780 u116 116),(R u71 Z748 71)⟩,⟨Z1635,(R (R Z5130 u20 20) u84 84),Z1635,Z1635⟩,⟨Z2430,Z5667,Z2430,Z2430⟩,⟨Z3385,Z6934,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3649,Z7182,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),(R Z4525 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1846,Z5272,Z1846,Z1846⟩,⟨Z2658,(R Z6130 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z340 7),Z3866,Z7437,(R u7 Z340 7)⟩,⟨(R u57 Z1253 57),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2140,(R Z5417 u90 90),Z2140,Z2140⟩,⟨(R u121 Z2953 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4143 u20 20) u84 84),Z7639,(R u78 Z628 78)⟩,⟨(R Z1497 u125 125),(R (R (R Z5062 u20 20) u84 84) u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2279,(R Z5541 u102 102),Z2279,Z2279⟩,⟨Z3242,Z6835,Z3242,Z3242⟩⟩,⟨⟨(R u78 Z800 78),(R Z4310 u90 90),(R Z7828 u116 116),(R u78 Z800 78)⟩,⟨Z1659,(R (R Z5155 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2461,(R Z5710 u102 102),Z2461,Z2461⟩,⟨Z3445,Z6971,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3528,Z7021,(R u1 Z16 1)⟩,⟨Z869,Z4366,Z869,Z869⟩,⟨Z1726,(R Z5198 u90 90),Z1726,Z1726⟩,⟨(R u104 Z2500 104),Z5768,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3732,(R Z7254 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),Z4586,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1934,(R Z5328 u90 90),Z1934,Z1934⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6306,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3983 u76 76),Z7508,(R u65 Z422 65)⟩,⟨Z1368,(R Z4800 u76 76),Z1368,Z1368⟩,⟨Z2186,Z5448,Z2186,Z2186⟩,⟨(R u57 Z3031 57),(R Z6702 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4184 u20 20) u84 84),Z7708,(R u78 Z692 78)⟩,⟨Z1580,(R (R Z5088 u20 20) u84 84),Z1580,Z1580⟩,⟨(R Z2342 u125 125),(R Z5601 u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6886,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z7072 u28 28),(R u65 Z32 65)⟩,⟨Z928,Z4422,Z928,Z928⟩,⟨(R Z1763 u102 102),Z5227,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2566,Z5852,Z2566,Z2566⟩⟩,⟨⟨(R u7 Z305 7),Z3763,(R Z7281 u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z4656,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5355 u90 90),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6394 u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z493,(R Z4012 u76 76),Z7553,Z493⟩,⟨Z1389,(R Z4842 u76 76),Z1389,Z1389⟩,⟨(R u107 Z2233 107),Z5472,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6745,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4230,(R (R Z7746 u28 28) u116 116),(R u7 Z719 7)⟩,⟨Z1600,(R (R Z5113 u20 20) u84 84),Z1600,Z1600⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5646,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3351,Z6911,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,Z7141,(R u65 Z64 65)⟩,⟨Z1025,Z4486,Z1025,Z1025⟩,⟨Z1821,Z5252,Z1821,Z1821⟩,⟨Z2620,(R Z6022 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z327 71),Z3833,(R Z7393 u116 116),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2091 57),(R Z5377 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2940 57),Z6498,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z551,(R (R Z4124 u20 20) u84 84),Z7598,Z551⟩,⟨(R Z1470 u30 30),(R Z4883 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2259,Z5516,Z2259,Z2259⟩,⟨(R u126 Z3202 126),(R Z6783 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z758,(R (R Z4269 u90 90) u102 102),Z7797,Z758⟩,⟨Z1640,(R (R Z5136 u20 20) u84 84),Z1640,Z1640⟩,⟨(R u107 Z2434 107),Z5681,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3412,Z6947,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,Z7198,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z4531 u102 102),Z1079,Z1079⟩,⟨(R u104 Z1855 104),Z5286,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2663 u116 116),Z6174,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3875,(R Z7449 u28 28),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z4773 u76 76) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2149,Z5421,Z2149,Z2149⟩,⟨(R u121 Z2961 121),Z6574,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4151 u20 20) u84 84),(R Z7648 u28 28),(R u78 Z635 78)⟩,⟨(R u126 Z1535 126),(R (R Z5067 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z5550,Z2295,Z2295⟩,⟨Z3246,(R Z6841 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u1 Z817 1),Z4316,(R Z7832 u116 116),(R u1 Z817 1)⟩,⟨(R u1 Z1678 1),(R (R Z5167 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z5716 u102 102),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3470,Z6978,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,Z7026,(R u65 Z20 65)⟩,⟨Z883,(R Z4379 u102 102),Z883,Z883⟩,⟨Z1736,(R Z5206 u90 90),Z1736,Z1736⟩,⟨(R u57 Z2521 57),Z5774,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3738,Z7261,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z4625,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1948 u40 40),(R Z5335 u90 90),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z2792 62),Z6322,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3992 u76 76),(R Z7522 u28 28),(R u65 Z430 65)⟩,⟨Z1373,(R Z4814 u76 76),Z1373,Z1373⟩,⟨(R u107 Z2217 107),(R Z5454 u102 102),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6719,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4192 u90 90),(R Z7716 u116 116),(R u78 Z699 78)⟩,⟨Z1584,(R (R Z5094 u20 20) u84 84),Z1584,Z1584⟩,⟨(R Z2347 u125 125),Z5609,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R Z7080 u116 116),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4439,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1771,Z5235,Z1771,Z1771⟩,⟨Z2582,Z5958,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z310 7),Z3780,(R Z7292 u116 116),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),Z4674,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z5361 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2860 120),(R Z6411 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4022 u76 76),Z7563,(R Z515 u43 43)⟩,⟨Z1393,(R Z4848 u76 76),Z1393,Z1393⟩,⟨(R u107 Z2237 107),Z5488,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3120,Z6751,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z725 7),Z4247,(R (R Z7752 u28 28) u116 116),(R u7 Z725 7)⟩,⟨Z1604,(R (R Z5117 u20 20) u84 84),Z1604,Z1604⟩,⟨Z2404,(R Z5656 u102 102),Z2404,Z2404⟩,⟨Z3357,(R Z6922 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,Z7155,(R u65 Z68 65)⟩,⟨(R Z1047 u53 53),Z4510,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1828,(R Z5258 u102 102),Z1828,Z1828⟩,⟨Z2634,Z6054,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z331 71),Z3854,Z7407,(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2117 121),(R Z5391 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2944 57),Z6522,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z559,(R (R Z4130 u20 20) u84 84),Z7614,Z559⟩,⟨Z1476,(R Z4893 u76 76),Z1476,Z1476⟩,⟨(R Z2264 u43 43),Z5524,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3209 126),Z6789,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z778,(R Z4275 u90 90),Z7812,Z778⟩,⟨Z1649,(R (R (R Z5141 u20 20) u84 84) u102 102),Z1649,Z1649⟩,⟨Z2441,Z5688,Z2441,Z2441⟩,⟨Z3422,(R Z6957 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z163,Z3672,Z7209,Z163⟩,⟨Z1089,(R Z4551 u102 102),Z1089,Z1089⟩,⟨(R Z1868 u116 116),Z5296,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2669,Z6198,Z2669,Z2669⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3879,Z7461,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1296,(R Z4779 u76 76),Z1296,Z1296⟩,⟨Z2160,Z5429,Z2160,Z2160⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6602,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4162 u20 20) u84 84),Z7663,(R u78 Z679 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2310,Z5580,Z2310,Z2310⟩,⟨Z3257,Z6856,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z827 1),Z4330,(R Z7851 u116 116),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),(R (R Z5173 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2485 104),(R Z5732 u102 102),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3491,(R Z6990 u116 116),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3503,Z7002,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4343,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R (R Z5182 u20 20) u84 84),Z1706,Z1706⟩,⟨Z2490,(R Z5741 u102 102),Z2490,Z2490⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3710,Z7234,(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,Z4567,Z1105,Z1105⟩,⟨(R u117 Z1909 117),Z5312,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2757 117),Z6238,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3885,Z7475,(R u1 Z389 1)⟩,⟨Z1341,(R (R Z4789 u76 76) u90 90),Z1341,Z1341⟩,⟨Z2171,Z5438,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6630,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4167 u20 20) u84 84),(R Z7683 u116 116),(R u78 Z684 78)⟩,⟨Z1560,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1560,Z1560⟩,⟨Z2323,Z5591,Z2323,Z2323⟩,⟨(R u126 Z3291 126),Z6870,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3564,Z7044,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4397,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1753,Z5212,Z1753,Z1753⟩,⟨(R u121 Z2542 121),Z5817,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z269 u14 14),Z3754,Z7272,(R Z269 u14 14)⟩,⟨(R u7 Z1143 7),Z4643,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z5344 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6358,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z456,(R Z4002 u76 76),Z7533,Z456⟩,⟨Z1378,(R Z4820 u76 76),Z1378,Z1378⟩,⟨(R u107 Z2223 107),(R Z5462 u102 102),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6727,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4215,(R Z7733 u28 28),(R u78 Z704 78)⟩,⟨Z1590,(R (R Z5103 u20 20) u84 84),Z1590,Z1590⟩,⟨(R u62 Z2360 62),Z5625,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3325,Z6895,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3609,Z7098,(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z4466,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1791 u43 43),Z5242,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5986,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z319 71),Z3800,Z7339,(R u71 Z319 71)⟩,⟨Z1184,Z4691,Z1184,Z1184⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5367 u90 90) u102 102),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6454 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4027 u76 76),(R Z7589 u28 28),(R u107 Z532 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z4860 u76 76),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2242,Z5502,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6760,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4256 u90 90),(R Z7765 u28 28),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5125 u20 20) u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),Z5664,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3376,Z6928,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,Z7169,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),(R Z4522 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1839 u40 40),Z5269,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2655,Z6086,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),Z3862,Z7419,(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),(R Z5406 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2949 121),(R Z6546 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4139 u20 20) u84 84),Z7629,(R Z621 u14 14)⟩,⟨Z1490,(R (R Z5059 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u107 Z2273 107),(R Z5532 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3233 u64 64),(R Z6819 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z788 78),(R Z4306 u90 90),(R Z7821 u116 116),(R u78 Z788 78)⟩,⟨Z1655,(R (R Z5150 u20 20) u84 84),Z1655,Z1655⟩,⟨Z2454,Z5701,Z2454,Z2454⟩,⟨Z3430,Z6965,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,Z7016,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4348,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1715,(R Z5195 u90 90),Z1715,Z1715⟩,⟨(R u104 Z2497 104),Z5761,(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3725,(R Z7248 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1116,Z4582,Z1116,Z1116⟩,⟨Z1930,(R Z5321 u90 90),Z1930,Z1930⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6270,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7492,(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R (R Z4794 u76 76) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,Z5444,Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z6658,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4172 u20 20) u84 84),(R Z7693 u28 28),(R u78 Z689 78)⟩,⟨Z1574,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1574,Z1574⟩,⟨Z2334,Z5597,Z2334,Z2334⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6883 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,Z7052,(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z4416,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1760 u102 102),Z5223,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5837,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z296 u102 102),Z3759,Z7277,(R Z296 u102 102)⟩,⟨(R u7 Z1149 7),Z4651,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z5350 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6370,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4007 u76 76) u102 102),Z7546,(R u78 Z473 78)⟩,⟨Z1385,(R (R Z4838 u76 76) u102 102),Z1385,Z1385⟩,⟨(R u107 Z2228 107),Z5467,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3092 u64 64),Z6740,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4224,(R Z7741 u28 28),(R u7 Z713 7)⟩,⟨Z1595,(R (R Z5108 u20 20) u84 84),Z1595,Z1595⟩,⟨(R u126 Z2380 126),Z5636,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3337,Z6900,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z7128 u28 28),(R u1 Z45 1)⟩,⟨Z969,Z4475,Z969,Z969⟩,⟨Z1814,Z5248,Z1814,Z1814⟩,⟨Z2613,Z6002,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),Z3824,Z7377,(R u71 Z324 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4708,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5374 u90 90),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6478,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z547,(R Z4046 u76 76),(R Z7594 u28 28),Z547⟩,⟨Z1459,(R Z4866 u76 76),Z1459,Z1459⟩,⟨Z2256,Z5511,Z2256,Z2256⟩,⟨(R u62 Z3191 62),Z6773,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4263 u90 90),Z7781,(R u71 Z749 71)⟩,⟨Z1637,(R (R Z5131 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2431,Z5670,Z2431,Z2431⟩,⟨Z3386,Z6939,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R Z7192 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R Z4527 u102 102),Z1070,Z1070⟩,⟨Z1848,Z5275,Z1848,Z1848⟩,⟨Z2659,Z6134,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),Z3868,Z7440,(R u7 Z342 7)⟩,⟨(R u57 Z1254 57),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2141,Z5418,Z2141,Z2141⟩,⟨(R u121 Z2955 121),(R (R Z6563 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4144 u20 20) u84 84),(R Z7641 u116 116),(R u78 Z629 78)⟩,⟨(R Z1498 u125 125),(R (R Z5063 u20 20) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2280,Z5543,Z2280,Z2280⟩,⟨Z3243,(R Z6837 u116 116),Z3243,Z3243⟩⟩,⟨⟨(R Z809 u76 76),(R Z4311 u90 90),Z7829,(R Z809 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5156 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2467,(R Z5711 u102 102),Z2467,Z2467⟩,⟨Z3446,(R Z6972 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3530,Z7023,(R u1 Z17 1)⟩,⟨Z871,Z4367,Z871,Z871⟩,⟨Z1729,(R Z5200 u90 90),Z1729,Z1729⟩,⟨Z2503,Z5769,Z2503,Z2503⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3733,(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),Z4587,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1943,(R (R Z5329 u90 90) u102 102),Z1943,Z1943⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6310 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3984 u76 76),(R Z7510 u116 116),(R u65 Z424 65)⟩,⟨Z1369,(R Z4801 u76 76),Z1369,Z1369⟩,⟨Z2187,Z5449,Z2187,Z2187⟩,⟨(R u57 Z3033 57),Z6713,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4186 u20 20) u84 84),(R Z7710 u116 116),(R u78 Z693 78)⟩,⟨Z1581,(R (R Z5090 u20 20) u84 84),Z1581,Z1581⟩,⟨(R Z2344 u125 125),(R Z5603 u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6887,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3579,Z7074,(R u65 Z33 65)⟩,⟨Z932,(R Z4427 u102 102),Z932,Z932⟩,⟨(R Z1764 u102 102),Z5229,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2573,Z5856,Z2573,Z2573⟩⟩,⟨⟨(R u7 Z306 7),Z3775,(R Z7288 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z4666,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5356 u90 90),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u120 Z2856 120),Z6406,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z496,(R Z4018 u76 76),Z7554,Z496⟩,⟨Z1390,(R Z4843 u76 76),Z1390,Z1390⟩,⟨(R u107 Z2234 107),Z5481,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3107,(R Z6746 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z720 7),Z4231,(R Z7747 u28 28),(R u7 Z720 7)⟩,⟨Z1601,(R (R Z5114 u20 20) u84 84),Z1601,Z1601⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5652,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3352,Z6913,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,Z7145,(R u65 Z65 65)⟩,⟨Z1028,Z4488,Z1028,Z1028⟩,⟨Z1822,Z5253,Z1822,Z1822⟩,⟨Z2623,Z6030,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z328 71),Z3835,Z7394,(R u71 Z328 71)⟩,⟨Z1222,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z1222,Z1222⟩,⟨(R u57 Z2093 57),(R Z5380 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2941 57),Z6502,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z553,(R (R (R Z4126 u20 20) u84 84) u90 90),Z7601,Z553⟩,⟨(R Z1471 u30 30),(R Z4884 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2260,Z5519,Z2260,Z2260⟩,⟨(R u126 Z3203 126),Z6784,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z764,(R (R Z4270 u90 90) u102 102),Z7799,Z764⟩,⟨Z1642,(R (R Z5137 u20 20) u84 84),Z1642,Z1642⟩,⟨(R u107 Z2438 107),Z5682,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3413,Z6950,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R Z7200 u116 116),Z141⟩,⟨Z1080,(R Z4534 u102 102),Z1080,Z1080⟩,⟨(R u104 Z1857 104),Z5287,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2664 u116 116),Z6178,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3876,(R Z7450 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1279 121),(R Z4774 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z5424,Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z6586,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z641,(R (R Z4152 u20 20) u84 84),(R (R Z7650 u28 28) u116 116),Z641⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5068 u20 20) u84 84),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2299,Z5560,Z2299,Z2299⟩,⟨Z3247,(R Z6844 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u1 Z821 1),Z4322,Z7837,(R u1 Z821 1)⟩,⟨(R u65 Z1689 65),(R (R Z5170 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5725 u102 102),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3471,(R Z6980 u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R Z7032 u116 116),(R u65 Z21 65)⟩,⟨Z884,Z4383,Z884,Z884⟩,⟨Z1740,(R Z5207 u90 90),Z1740,Z1740⟩,⟨(R u57 Z2522 57),Z5777,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3739,Z7265,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z4626,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1949,(R Z5338 u90 90),Z1949,Z1949⟩,⟨Z2825,Z6334,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),(R Z3994 u76 76),(R Z7524 u28 28),(R u65 Z431 65)⟩,⟨Z1374,(R (R Z4815 u76 76) u102 102),Z1374,Z1374⟩,⟨(R u107 Z2219 107),(R Z5456 u102 102),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3048 121),(R Z6721 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4195,Z7717,(R u78 Z700 78)⟩,⟨Z1585,(R (R Z5095 u20 20) u84 84),Z1585,Z1585⟩,⟨Z2348,Z5610,Z2348,Z2348⟩,⟨Z3319,(R Z6891 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,Z7082,(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z4443,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1787 u43 43),(R Z5236 u102 102),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2584,Z5962,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z315 7),Z3782,Z7314,(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z4686,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z5362 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2862 117),Z6414,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4023 u76 76),(R Z7568 u28 28),(R Z517 u43 43)⟩,⟨Z1427,(R (R Z4849 u76 76) u102 102),Z1427,Z1427⟩,⟨(R u107 Z2238 107),Z5489,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3121 u116 116),Z6753,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z733 71),Z4248,(R Z7753 u28 28),(R u71 Z733 71)⟩,⟨Z1605,(R (R Z5119 u20 20) u84 84),Z1605,Z1605⟩,⟨Z2409,(R Z5657 u102 102),Z2409,Z2409⟩,⟨Z3359,Z6923,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R Z7156 u116 116),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),Z4511,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1832,(R Z5260 u102 102),Z1832,Z1832⟩,⟨Z2635,Z6058,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z332 71),Z3858,Z7408,(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5392 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),(R Z6526 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z561,(R (R Z4131 u20 20) u84 84),Z7615,Z561⟩,⟨Z1478,(R Z4897 u76 76),Z1478,Z1478⟩,⟨(R Z2266 u43 43),Z5525,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6791 u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z779 u14 14),(R Z4283 u90 90),(R Z7815 u116 116),(R Z779 u14 14)⟩,⟨Z1650,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1650,Z1650⟩,⟨Z2443,Z5691,Z2443,Z2443⟩,⟨Z3424,Z6958,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3675,Z7211,(R Z164 u20 20)⟩,⟨(R Z1098 u30 30),Z4558,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1871,Z5297,Z1871,Z1871⟩,⟨Z2674,Z6202,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z368 71),Z3880,(R Z7466 u116 116),(R u71 Z368 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4782 u76 76),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2161,Z5431,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6614,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4163 u20 20) u84 84),Z7667,(R u78 Z680 78)⟩,⟨Z1553,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1553,Z1553⟩,⟨Z2316,Z5586,Z2316,Z2316⟩,⟨(R Z3258 u125 125),Z6859,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z828 1),Z4331,(R Z7852 u116 116),(R u1 Z828 1)⟩,⟨(R u65 Z1698 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2486,(R Z5733 u102 102),Z2486,Z2486⟩,⟨Z3495,(R Z6992 u28 28),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,Z7003,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4344,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R (R Z5185 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u104 Z2491 104),(R Z5742 u102 102),(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R Z189 u76 76),Z3712,Z7241,(R Z189 u76 76)⟩,⟨Z1108,Z4568,Z1108,Z1108⟩,⟨(R u117 Z1911 117),(R Z5314 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2758 117),Z6250,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3886,(R Z7484 u116 116),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z4791 u76 76) u90 90),Z1358,Z1358⟩,⟨Z2173,Z5441,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6638,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4168 u20 20) u84 84),Z7684,(R u78 Z685 78)⟩,⟨Z1563,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1563,Z1563⟩,⟨Z2325,Z5592,Z2325,Z2325⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6872 u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,Z7045,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4399,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1754,Z5216,Z1754,Z1754⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5818,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z270,Z3756,Z7274,Z270⟩,⟨(R u7 Z1145 7),Z4646,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z5345 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6362 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4003 u76 76),Z7535,(R Z461 u14 14)⟩,⟨Z1379,(R Z4824 u76 76),Z1379,Z1379⟩,⟨(R u107 Z2224 107),(R Z5463 u102 102),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z3059 121),(R Z6729 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z705,Z4216,(R Z7734 u28 28),Z705⟩,⟨Z1591,(R (R (R Z5104 u20 20) u84 84) u102 102),Z1591,Z1591⟩,⟨(R u62 Z2362 62),Z5626,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3326,Z6897,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3610,Z7104,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z4467,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1799 107),Z5245,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5990 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z320 71),Z3818,Z7349,(R u71 Z320 71)⟩,⟨Z1196,Z4692,Z1196,Z1196⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5368 u90 90) u102 102),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u120 Z2913 120),Z6458,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4030 u76 76),(R Z7590 u28 28),(R u107 Z535 107)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4861 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2253,Z5508,Z2253,Z2253⟩,⟨(R u62 Z3181 62),Z6761,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4258 u90 90),Z7776,(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5127 u20 20) u84 84) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),Z5665,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3382,Z6929,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R Z7170 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),(R Z4523 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1844 u40 40),Z5270,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2656,Z6114,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),Z3863,Z7427,(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),(R Z5407 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2951 121),(R Z6554 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4141 u20 20) u84 84),(R Z7630 u116 116),(R Z624 u14 14)⟩,⟨(R Z1495 u125 125),(R (R Z5060 u20 20) u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2274 107),(R Z5534 u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3234 u64 64),Z6825,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z798 78),(R Z4307 u90 90),Z7822,(R u78 Z798 78)⟩,⟨Z1656,(R (R Z5151 u20 20) u84 84),Z1656,Z1656⟩,⟨Z2455,Z5707,Z2455,Z2455⟩,⟨Z3441,(R Z6969 u116 116),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,Z7018,(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z4350,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,(R Z5196 u90 90),Z1723,Z1723⟩,⟨(R u104 Z2498 104),Z5762,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z194,Z3727,(R Z7250 u28 28),Z194⟩,⟨(R Z1124 u118 118),Z4583,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1931,(R Z5325 u90 90),Z1931,Z1931⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6294,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7498,(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R (R Z4797 u76 76) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2183,Z5446,Z2183,Z2183⟩,⟨(R u57 Z3022 57),(R Z6694 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4182 u20 20) u84 84),(R (R Z7695 u28 28) u116 116),(R u78 Z690 78)⟩,⟨Z1578,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1578,Z1578⟩,⟨Z2336,(R Z5598 u102 102),Z2336,Z2336⟩,⟨(R u126 Z3302 126),Z6884,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7062,(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4418,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1761 u102 102),(R Z5224 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5842,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3760,Z7279,(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z4652,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5352 u90 90) u102 102),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6374,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4008 u76 76) u102 102),Z7548,(R u78 Z484 78)⟩,⟨Z1386,(R Z4839 u76 76),Z1386,Z1386⟩,⟨(R u107 Z2230 107),Z5468,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6741,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4227,(R Z7744 u28 28),(R u7 Z714 7)⟩,⟨Z1597,(R (R Z5109 u20 20) u84 84),Z1597,Z1597⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5637,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3339,Z6905,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R Z7133 u28 28),(R u65 Z62 65)⟩,⟨Z1023,Z4483,Z1023,Z1023⟩,⟨Z1818,Z5250,Z1818,Z1818⟩,⟨Z2617,Z6014,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z325 71),Z3825,Z7382,(R u71 Z325 71)⟩,⟨Z1210,Z4730,Z1210,Z1210⟩,⟨Z2083,(R Z5375 u90 90),Z2083,Z2083⟩,⟨(R u57 Z2938 57),(R Z6486 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z548,(R Z4047 u76 76),(R (R Z7595 u28 28) u116 116),Z548⟩,⟨Z1461,(R Z4867 u76 76),Z1461,Z1461⟩,⟨Z2257,Z5513,Z2257,Z2257⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6777 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4266 u90 90),Z7783,(R u71 Z751 71)⟩,⟨Z1638,(R (R Z5132 u20 20) u84 84),Z1638,Z1638⟩,⟨(R u107 Z2432 107),Z5671,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3388,Z6940,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3653,Z7193,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z4528 u102 102),Z1076,Z1076⟩,⟨(R u104 Z1849 104),Z5276,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2660 u116 116),Z6154,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3873,(R Z7444 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R (R Z4768 u76 76) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2143,Z5419,Z2143,Z2143⟩,⟨(R u121 Z2956 121),(R Z6566 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4147 u20 20) u84 84) u102 102),(R Z7645 u28 28),(R u78 Z631 78)⟩,⟨(R Z1499 u125 125),(R (R Z5065 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2285,Z5544,Z2285,Z2285⟩,⟨Z3244,(R Z6839 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z811,Z4314,(R Z7830 u116 116),Z811⟩,⟨(R u1 Z1666 1),(R (R Z5165 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5712 u102 102),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3447,Z6975,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,Z7024,(R u1 Z18 1)⟩,⟨Z873,Z4371,Z873,Z873⟩,⟨Z1734,(R Z5202 u90 90),Z1734,Z1734⟩,⟨Z2507,Z5772,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3735,(R Z7256 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),Z4623,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1945 u40 40),(R Z5330 u90 90),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2789 62),Z6314,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3986 u76 76) u90 90),Z7518,(R u65 Z427 65)⟩,⟨Z1370,(R (R Z4802 u76 76) u102 102),Z1370,Z1370⟩,⟨Z2188,Z5452,Z2188,Z2188⟩,⟨(R u121 Z3045 121),Z6714,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4187 u20 20) u84 84),Z7712,(R u78 Z695 78)⟩,⟨Z1582,(R (R (R Z5091 u20 20) u84 84) u102 102),Z1582,Z1582⟩,⟨(R Z2345 u125 125),(R Z5606 u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3306 126),Z6888,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7075,(R u65 Z34 65)⟩,⟨Z935,(R Z4428 u102 102),Z935,Z935⟩,⟨Z1765,Z5233,Z1765,Z1765⟩,⟨Z2576,Z5891,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z308 7),Z3776,Z7289,(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),Z4667,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z5357 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2858 120),(R Z6409 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z499,(R Z4019 u76 76),Z7556,Z499⟩,⟨Z1391,(R Z4844 u76 76),Z1391,Z1391⟩,⟨(R u107 Z2235 107),Z5482,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3118 u116 116),Z6749,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4234,(R Z7748 u28 28),(R u7 Z722 7)⟩,⟨Z1602,(R (R Z5115 u20 20) u84 84),Z1602,Z1602⟩,⟨Z2401,(R Z5653 u102 102),Z2401,Z2401⟩,⟨Z3353,Z6919,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7150 u116 116),(R u65 Z66 65)⟩,⟨Z1044,Z4494,Z1044,Z1044⟩,⟨Z1826,Z5256,Z1826,Z1826⟩,⟨Z2629,Z6038,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z329 71),Z3837,Z7402,(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5381 u90 90),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2942 57),Z6506,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z555,(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7603 u116 116),Z555⟩,⟨(R Z1472 u30 30),(R Z4887 u76 76),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2261,(R Z5521 u102 102),Z2261,Z2261⟩,⟨(R u126 Z3205 126),Z6785,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z775,(R (R Z4271 u90 90) u102 102),(R Z7801 u116 116),Z775⟩,⟨Z1643,(R (R (R Z5138 u20 20) u84 84) u102 102),Z1643,Z1643⟩,⟨(R u107 Z2439 107),Z5685,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3415,Z6953,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z159,Z3665,Z7201,Z159⟩,⟨Z1082,(R Z4546 u102 102),Z1082,Z1082⟩,⟨Z1859,Z5292,Z1859,Z1859⟩,⟨Z2665,Z6190,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),Z3877,(R (R Z7451 u28 28) u116 116),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),(R Z4777 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2157,Z5425,Z2157,Z2157⟩,⟨(R u121 Z2963 121),Z6590,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z644,(R (R Z4159 u20 20) u84 84),Z7653,Z644⟩,⟨(R u126 Z1541 126),(R (R Z5071 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2302,Z5570,Z2302,Z2302⟩,⟨Z3255,(R (R Z6846 u28 28) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z823 1),(R Z4326 u102 102),Z7839,(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R (R Z5171 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5726 u102 102),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3472,Z6986,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3548,Z7033,(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z4384,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,Z5208,Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z5778,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3741,Z7266,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z4627,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1950 u40 40),(R Z5339 u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2842,Z6338,Z2842,Z2842⟩⟩,⟨⟨Z436,(R Z3995 u76 76),(R Z7527 u28 28),Z436⟩,⟨Z1375,(R Z4816 u76 76),Z1375,Z1375⟩,⟨(R u107 Z2220 107),(R Z5457 u102 102),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3055 121),Z6723,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4196,Z7719,(R u78 Z701 78)⟩,⟨Z1586,(R (R Z5096 u20 20) u84 84),Z1586,Z1586⟩,⟨(R u62 Z2351 62),Z5612,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,Z7086,(R u1 Z38 1)⟩,⟨Z943,Z4447,Z943,Z943⟩,⟨Z1788,Z5239,Z1788,Z1788⟩,⟨Z2585,Z5970,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z316 7),Z3783,(R Z7322 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z4687,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R (R Z5363 u90 90) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2863 117),Z6418,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4024 u76 76),(R Z7578 u28 28),(R Z518 u43 43)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z4853 u76 76) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2239 107),Z5492,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3123 u116 116),(R Z6754 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u71 Z736 71),Z4251,(R Z7755 u28 28),(R u71 Z736 71)⟩,⟨Z1606,(R (R Z5120 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2411,(R Z5658 u102 102),Z2411,Z2411⟩,⟨Z3372,Z6924,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7157,(R u65 Z70 65)⟩,⟨Z1051,(R Z4515 u102 102),Z1051,Z1051⟩,⟨Z1833,(R Z5261 u102 102),Z1833,Z1833⟩,⟨Z2637,(R Z6062 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z333 71),Z3859,Z7410,(R u71 Z333 71)⟩,⟨Z1235,(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5397 u90 90),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2946 57),(R Z6534 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z564,(R (R Z4135 u20 20) u84 84),(R Z7616 u116 116),Z564⟩,⟨Z1481,(R Z4903 u76 76),Z1481,Z1481⟩,⟨(R u107 Z2269 107),Z5526,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3211,(R Z6808 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z780 u14 14),(R Z4286 u90 90),(R Z7817 u116 116),(R Z780 u14 14)⟩,⟨Z1651,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1651,Z1651⟩,⟨(R u107 Z2444 107),Z5692,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3425,Z6959,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3677,(R Z7217 u28 28),(R Z165 u20 20)⟩,⟨(R Z1101 u30 30),Z4559,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1893,Z5301,Z1893,Z1893⟩,⟨Z2680,Z6206,Z2680,Z2680⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3881,Z7470,(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4783 u76 76),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2162,(R Z5432 u102 102),Z2162,Z2162⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6618,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4164 u20 20) u84 84),Z7669,(R u78 Z681 78)⟩,⟨Z1554,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1554,Z1554⟩,⟨Z2318,(R Z5587 u102 102),Z2318,Z2318⟩,⟨(R Z3259 u125 125),(R Z6861 u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z840 65),Z4332,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R (R Z5177 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,(R Z5736 u102 102),Z2487,Z2487⟩,⟨Z3498,(R Z6994 u28 28),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40131 ok40131)
