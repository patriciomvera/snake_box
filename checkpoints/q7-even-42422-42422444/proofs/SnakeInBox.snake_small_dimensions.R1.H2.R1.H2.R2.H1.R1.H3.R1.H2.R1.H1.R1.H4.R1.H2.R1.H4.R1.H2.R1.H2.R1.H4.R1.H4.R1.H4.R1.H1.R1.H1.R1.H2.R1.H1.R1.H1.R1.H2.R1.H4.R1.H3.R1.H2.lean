import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s33428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (node (lf 1417379) (lf 15435874328) (lf 1417379) (lf 1417379)) (node (lf 1663051) (lf 9150621008329054142554) (lf 1663051) (lf 1663051)) (node (lf 1892579) (lf 999910174259544138) (lf 1892579) (lf 1892579))) (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 1008918473160097832) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192777) (lf 7453178234893030866952) (lf 62128917192777) (lf 62128917192777)) (lf 16175177901)) (node (node (lf 1204243) (lf 1035927979182309430) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 7822338321638029361206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 828744804740546580) (lf 118211661586583) (lf 118211661586583)) (lf 206716307161204)) (node (node (lf 120407194837147) (lf 16107044875) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042021443) (lf 8265096220299510841420) (lf 55531042021443) (lf 55531042021443)) (node (lf 990912328639266970) (lf 855785095410728998) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326231))) (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 837755299309240348) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 16643981412) (lf 44535388921869) (lf 44535388921869)) (lf 16040911075)) (node (node (lf 81000833945388945089052676) (lf 9060024344) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688745) (lf 131948912345128) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 7305766411889671651336) (lf 14698602707) (lf 14698602707)) (lf 1974385)) (node (node (lf 46731190542357) (lf 13422878792) (lf 46731190542357) (lf 46731190542357)) (node (lf 104466155454618) (lf 12214632502) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287348809) (lf 891794095449096212) (lf 53332287348809) (lf 53332287348809)) (lf 14020074998952721350716)) (node (node (lf 85837127663780156267462668) (lf 1080958476085461016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 954875284611965122) (lf 1008918473428697164) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853149) (lf 1071957877793341482) (lf 14832853149) (lf 14832853149)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 8855392004271011168284) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 130854232744046) (lf 130305886822541) (lf 130305886822541)) (lf 16175128777)) (node (node (lf 647185) (lf 963856091224653852) (lf 647185) (lf 647185)) (node (lf 1466531) (lf 918828888695078956) (lf 1466531) (lf 1466531)) (node (lf 119311307530437) (lf 5534689831825006821388) (lf 119311307530437) (lf 119311307530437)) (lf 1007715)) (node (node (lf 30238650343447) (lf 14228217940) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 9150548933142830039098) (lf 12819292319) (lf 12819292319)) (node (lf 103972048137830297584074776) (lf 8191147084731138834454) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3449251)) (node (node (lf 4228112407) (lf 954875276826345496) (lf 4228112407) (lf 4228112407)) (node (lf 127008023060679) (lf 9150548947436481200212) (lf 127008023060679) (lf 127008023060679)) (node (lf 12913153249393488019486) (lf 1071961177267748926) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211569))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 9150620974244193681436) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 7231790284410349322248) (lf 7449731143) (lf 7449731143)) (lf 130857723248842)) (node (node (lf 1695903) (lf 1105960) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 1008900881242652716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 7453160222693544607756) (lf 52232775720983) (lf 52232775720983)) (lf 2023543)) (node (node (lf 7896026205551422750854) (lf 123154362826848) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 8265096218100487585864) (lf 5033730115) (lf 5033730115)) (node (lf 1117015867454554312) (lf 909809593470238742) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162383)) (node (node (lf 1286289) (lf 1080981565829988376) (lf 1286289) (lf 1286289)) (node (lf 44535120437257) (lf 136353669906516) (lf 44535120437257) (lf 44535120437257)) (node (lf 53332690018385) (lf 122058139484240) (lf 53332690018385) (lf 53332690018385)) (lf 3211591)))) (node (node (node (node (lf 548869) (lf 3375445) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 954848888546983964) (lf 30239321546787) (lf 30239321546787)) (node (lf 12175256455500754599946) (lf 1080987063388242016) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1859747)) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 13690830888) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 8191102041038283653128) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1648379043718676526)) (node (node (lf 10134659219) (lf 12214255627) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 112162400469046) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 828753600833699860) (lf 135804116066455) (lf 135804116066455)) (lf 17249018073)) (node (node (lf 120407194820755) (lf 16644137080) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042086981) (lf 9150539935839179931724) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241869909) (lf 101166210482214) (lf 6241869909) (lf 6241869909)) (lf 3162395))) (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 7822338307344378200092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162629) (lf 675614719150833672) (lf 59928820162629) (lf 59928820162629)) (lf 16040911047)) (node (node (lf 112710479126669) (lf 116557292929048) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124826914795126800) (lf 16643981352) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 7453367386077380771848) (lf 14698569875) (lf 14698569875)) (lf 1657386792527724592)) (node (node (lf 10182981044251920580612) (lf 981896878281670732) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094124061) (lf 131953610063926) (lf 4094124061) (lf 4094124061)) (node (lf 66526426882073) (lf 7969903248337021779988) (lf 66526426882073) (lf 66526426882073)) (lf 17181802716)) (node (node (lf 14832345243) (lf 12214255640) (lf 14832345243) (lf 14832345243)) (node (lf 954875284410613892) (lf 1035940071327170636) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14832804045) (lf 999900284157935664) (lf 14832804045) (lf 14832804045)) (lf 3326247))) (node (node (node (lf 1122437) (lf 3506533) (lf 1122437) (lf 1122437)) (node (lf 11745452195) (lf 9150548916650155622428) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472097464460) (lf 122054045843536) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16108011720)) (node (node (lf 1187979) (lf 10469212167) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 112161729380396) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 6493920523659648335884) (lf 117112149942421) (lf 117112149942421)) (lf 679987)) (node (node (lf 84022336846697872777953286) (lf 1035945571099918422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819308721) (lf 123157785346106) (lf 12819308721) (lf 12819308721)) (node (lf 136903762043093) (lf 101165136740374) (lf 136903762043093) (lf 136903762043093)) (lf 3178761)) (node (node (lf 1302679) (lf 1080976068271767576) (lf 1302679) (lf 1302679)) (node (lf 8486430125394151096454) (lf 119860995244116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025195679) (lf 972885284000301124) (lf 123710025195679) (lf 123710025195679)) (lf 3391803))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 11879686285) (lf 1116987273641295912) (lf 11879686285) (lf 11879686285)) (node (lf 16040714443) (lf 6124994647185017716744) (lf 16040714443) (lf 16040714443)) (lf 130857051963562)) (node (node (lf 1140957193) (lf 1116987274648551468) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 1035922479141126188) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 828747003226963980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986798679)) (node (node (lf 48929945329673) (lf 15033491552) (lf 48929945329673) (lf 48929945329673)) (node (lf 6644359235) (lf 8265105225299742343240) (lf 6644359235) (lf 6644359235)) (node (lf 104576584825608357357961242) (lf 8191327228716233981974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293455)) (node (node (lf 123155906789520) (lf 119853479051288) (lf 123155906789520) (lf 123155906789520)) (node (lf 12101460469257547055112) (lf 9150593984532266614870) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15101321437) (lf 7305793463174249873470) (lf 15101321437) (lf 15101321437)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3490133) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 7527046286976412385308) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980291) (lf 126458870415456) (lf 13758980291) (lf 13758980291)) (lf 1603345245797105732)) (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 14227767336) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 855785093397463048) (lf 5839167571) (lf 5839167571)) (lf 1648378493358686254)) (node (node (lf 10403111059) (lf 12483387450) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 963870382527004726) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076770979996205891734) (lf 891813891221798932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007675)) (node (node (lf 8043492070650799079562) (lf 10469212184) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681115943860034904068) (lf 9150548943038434689100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510321741) (lf 7305793449980110340134) (lf 6510321741) (lf 6510321741)) (lf 3293467))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 162730472685576) (lf 8486421093999130017820) (lf 162730472685576) (lf 162730472685576)) (node (lf 100344827939107644646129676) (lf 747674512212148236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15503777959)) (node (node (lf 112711552835717) (lf 126452897726488) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 100067101294636) (lf 11879686289) (lf 11879686289)) (node (lf 51133264076821) (lf 7453376393276635529224) (lf 51133264076821) (lf 51133264076821)) (lf 16175194289)) (node (node (lf 10537312389) (lf 13691314252) (lf 10537312389) (lf 10537312389)) (node (lf 11732412989545260630046) (lf 7822338323837052616762) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526426865737) (lf 8191048005539336503318) (lf 66526426865737) (lf 66526426865737)) (lf 17248952545)) (node (node (lf 10537312397) (lf 12482723864) (lf 10537312397) (lf 10537312397)) (node (lf 56630687883331) (lf 8855473095452583051340) (lf 56630687883331) (lf 56630687883331)) (node (lf 1826911) (lf 7969885249331675054128) (lf 1826911) (lf 1826911)) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 7231754255613330292744) (lf 5436465227) (lf 5436465227)) (lf 16040960227)) (node (node (lf 1695889) (lf 100064618266664) (lf 1695889) (lf 1695889)) (node (lf 1466517) (lf 116559775957036) (lf 1466517) (lf 1466517)) (node (lf 121510330671253) (lf 7305577262904345001996) (lf 121510330671253) (lf 121510330671253)) (lf 2023603)) (node (node (lf 84023517546408279781031942) (lf 14362402902) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17248542897) (lf 136351925076026) (lf 17248542897) (lf 17248542897)) (node (lf 123709622493385) (lf 7305766419586253045782) (lf 123709622493385) (lf 123709622493385)) (lf 3293449)) (node (node (lf 12819095707) (lf 116554944118808) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 9150593983432754987092) (lf 1646665) (lf 1646665)) (node (lf 122610245099679) (lf 108863999836230) (lf 122610245099679) (lf 122610245099679)) (lf 3309887))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 1008908577555300392) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 7231799291609604079624) (lf 53331750412365) (lf 53331750412365)) (lf 7584194605)) (node (node (lf 5435957257) (lf 900819990092513334) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 8855473077860397006892) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881991) (lf 882806691430170636) (lf 122610110881991) (lf 122610110881991)) (lf 16712130775)) (node (node (lf 50031738724379) (lf 819211) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 123158724870216) (lf 15235326147) (lf 15235326147)) (node (lf 121510733373595) (lf 882806692369694746) (lf 121510733373595) (lf 121510733373595)) (lf 3227925)) (node (node (lf 1400995) (lf 1080987063388209176) (lf 1400995) (lf 1400995)) (node (lf 14564270279) (lf 126458199326806) (lf 14564270279) (lf 14564270279)) (node (lf 17248821465) (lf 909835981749305414) (lf 17248821465) (lf 17248821465)) (lf 3162443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 94568469331996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504387) (lf 1080990361923141732) (lf 14698504387) (lf 14698504387)) (lf 61029808136231)) (node (node (lf 1663115) (lf 100064618266635) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 123152013983784) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 101164197216264) (lf 14430150867) (lf 14430150867)) (lf 132507192058031)) (node (node (lf 14161240211) (lf 1008916276754251848) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 8486511180285328752694) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348821) (lf 7969849205141493235732) (lf 53332287348821) (lf 53332287348821)) (lf 958557)) (node (node (lf 1286173) (lf 954857684640038936) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 8486484170782192386124) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 8191327237512327004198) (lf 6241755165) (lf 6241755165)) (lf 3440925))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 8043735265026314502172) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 972854493581082636) (lf 112713566560397) (lf 112713566560397)) (lf 131407143297191)) (node (node (lf 7527046280383705464964) (lf 1105944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 8265042159511796252716) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 8781541966586139164680) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1153054011731837104)) (node (node (lf 954848892909928580) (lf 1008922873824018516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325111) (lf 8265096210403906191418) (lf 12819325111) (lf 12819325111)) (node (lf 53332287234073) (lf 828755799991205910) (lf 53332287234073) (lf 53332287234073)) (lf 3187075)) (node (node (lf 1302559) (lf 1008916274136809496) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 131955086458956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332690001951) (lf 909831590682116158) (lf 53332690001951) (lf 53332690001951)) (lf 3440941))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786292748) (lf 123155772080156) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214727) (lf 5534689829625983565832) (lf 5302214727) (lf 5302214727)) (lf 16040878283)) (node (node (lf 1302663) (lf 123154362794024) (lf 1302663) (lf 1302663)) (node (lf 34638307680295) (lf 117659287601196) (lf 34638307680295) (lf 34638307680295)) (node (lf 990909030104334484) (lf 8191020978444014092300) (lf 990909030104334484) (lf 990909030104334484)) (lf 135255098540210)) (node (node (lf 819742003734659206) (lf 119853479051275) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2105521) (lf 8486421118188385828936) (lf 2105521) (lf 2105521)) (node (lf 1008925627905638600) (lf 7453367393773962166294) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3244301)) (node (node (lf 14966841503) (lf 14227767320) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 14227898452) (lf 48933703852103) (lf 48933703852103)) (node (lf 1008928926708908190) (lf 111063023091786) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195205))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 954873077803057192) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 7969669054559328321544) (lf 53331750395977) (lf 53331750395977)) (lf 1974509)) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 136350985551916) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 999900281742016524) (lf 119311441649815) (lf 119311441649815)) (lf 16577650871)) (node (node (lf 85232590831888008332066826) (lf 15435874315) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 126457259802696) (lf 14161633475) (lf 14161633475)) (node (lf 120410684874907) (lf 8191210137324945391642) (lf 120410684874907) (lf 120410684874907)) (lf 3211543)) (node (node (lf 12013854883) (lf 131948912345112) (lf 12013854883) (lf 12013854883)) (node (lf 119310502109321) (lf 1008926170010091610) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778806339) (lf 999907975236288582) (lf 6778806339) (lf 6778806339)) (lf 3457357))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 90117) (lf 90117)) (node (lf 1417349) (lf 16107044888) (lf 1417349) (lf 1417349)) (node (lf 99739700883462732043010058) (lf 126458467762266) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007363) (lf 999917870841004112) (lf 15504007363) (lf 15504007363))) (node (node (lf 900799099506311300) (lf 3219847) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 112156897542184) (lf 7449468967) (lf 7449468967)) (node (lf 53331750363153) (lf 828753600028393480) (lf 53331750363153) (lf 53331750363153)) (lf 15906480301)) (node (node (lf 1543675923) (lf 1080963975187660854) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 8265060179407863906358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 7010438369321756573716) (lf 135804653068487) (lf 135804653068487)) (lf 1693419988264583256)) (node (node (lf 102814874558611) (lf 16107266160) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 954875277900152908) (lf 46734412161093) (lf 46734412161093)) (node (lf 999919527894007962) (lf 882806693175001126) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408153))) (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 9150422815860589019164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688581) (lf 131956831289446) (lf 51132458688581) (lf 51132458688581)) (lf 15504007367)) (node (node (lf 81000834017446539126980612) (lf 100064618266648) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 819240) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 7969849198544423469064) (lf 14430134467) (lf 14430134467)) (lf 62129856716849)) (node (node (lf 46730922074117) (lf 13422911560) (lf 46730922074117) (lf 46730922074117)) (node (lf 104466155389082) (lf 8855473083357955145782) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769431) (lf 7969885233938512265236) (lf 66526963769431) (lf 66526963769431)) (lf 2105581)) (node (node (lf 10478164998020038557708) (lf 1116987273641295896) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 7822338331541218279556) (lf 8486511192379956658252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305045) (lf 891813893100847152) (lf 15101305045) (lf 15101305045)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 9150539909450900865052) (lf 11611234467) (lf 11611234467)) (node (lf 1062970472097464516) (lf 107760394567748) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16711999689)) (node (node (lf 385055) (lf 981870489734168604) (lf 385055) (lf 385055)) (node (lf 1466515) (lf 8486421102795223040044) (lf 1466515) (lf 1466515)) (node (lf 119311307530389) (lf 5682263784414951669772) (lf 119311307530389) (lf 119311307530389)) (lf 1007699)) (node (node (lf 47830836387863) (lf 981902375571374166) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911309487) (lf 117660227125306) (lf 105015911309487) (lf 105015911309487)) (node (lf 103972048137830297449857048) (lf 855785094336987158) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3482023)) (node (node (lf 6375596055) (lf 963882476215304216) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 117661971955796) (lf 127008023044291) (lf 127008023044291)) (node (lf 12913148743045081579550) (lf 891820490707484740) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309873))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 126454307012636) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 7305577260705321746440) (lf 7449862223) (lf 7449862223)) (lf 130857723248810)) (node (node (lf 1695919) (lf 327691) (lf 1695919) (lf 1695919)) (node (lf 11437512780695877238806) (lf 8855446056262632734764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 675616915288408076) (lf 48934106488855) (lf 48934106488855)) (lf 8121147495)) (node (node (lf 13745439023113) (lf 1035951068658057312) (lf 13745439023113) (lf 13745439023113)) (node (lf 6644342851) (lf 8486457146985404858440) (lf 6644342851) (lf 6644342851)) (node (lf 1794139) (lf 7969903249436533407766) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 15100780689) (lf 1117010363385823256) (lf 15100780689) (lf 15100780689)) (node (lf 48933166948361) (lf 119861129461846) (lf 48933166948361) (lf 48933166948361)) (node (lf 12986944728738600517712) (lf 130854232637520) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227975)))) (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 56627600613411) (lf 1008892084880736284) (lf 56627600613411) (lf 56627600613411)) (node (lf 120410416455883) (lf 1117015860944076896) (lf 120410416455883) (lf 120410416455883)) (lf 59930162520133)) (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 1008922871206674472) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 7305676339897124077576) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 13503521126143398363182)) (node (node (lf 10403094675) (lf 918836587893719098) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 8265096208204882935862) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 7305703368091958116372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16711884985)) (node (node (lf 120409073901723) (lf 918820090991050776) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042021381) (lf 116561923440716) (lf 55531042021381) (lf 55531042021381)) (node (lf 6241869901) (lf 972878685722574886) (lf 6241869901) (lf 6241869901)) (lf 3195163))) (node (node (node (lf 1204363) (lf 3211615) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 8043699236229295472668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 666609718516678668) (lf 44535388872717) (lf 44535388872717)) (lf 16040911015)) (node (node (lf 112711552868493) (lf 117656804573208) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795094032) (lf 7527091331768779194412) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8043744303020015894674) (lf 882780299124572168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16175194349)) (node (node (lf 10537312403) (lf 1008918476045942860) (lf 10537312403) (lf 10537312403)) (node (lf 4094009373) (lf 136351656640566) (lf 4094009373) (lf 4094009373)) (node (lf 53332287332425) (lf 972858889278717972) (lf 53332287332425) (lf 53332287332425)) (lf 17249018097)) (node (node (lf 86322065875085) (lf 954865381221548056) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284611965060) (lf 1080976068271964236) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14832803997) (lf 1071957878195994672) (lf 14832803997) (lf 14832803997)) (lf 3457321))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (node (lf 12550791339) (lf 117658213859356) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 5460866824533992112136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16644882632)) (node (node (lf 1187975) (lf 10470088732) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 8265096202707324796972) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 828743704692031500) (lf 121510599237829) (lf 121510599237829)) (lf 111830139851395718072385586)) (node (node (lf 84023517438318590189256710) (lf 1035945571368353878) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564857) (lf 12483067962) (lf 1564857) (lf 1564857)) (node (lf 123709622509769) (lf 972878684648833046) (lf 123709622509769) (lf 123709622509769)) (lf 3211529)) (node (node (lf 1564831) (lf 13690830872) (lf 1564831) (lf 1564831)) (node (lf 8486466154191170060422) (lf 1008922871475208276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025162959) (lf 999906881764573252) (lf 123710025162959) (lf 123710025162959)) (lf 3162431))) (node (node (node (lf 22541666164741) (lf 3506545) (lf 22541666164741) (lf 22541666164741)) (node (lf 15906250925) (lf 11543085096) (lf 15906250925) (lf 15906250925)) (node (lf 14966972615) (lf 6493929528659879837704) (lf 14966972615) (lf 14966972615)) (lf 1941613)) (node (node (lf 3288473613) (lf 11543085063) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 1080958476085919788) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110882003) (lf 828753600296828940) (lf 122610110882003) (lf 122610110882003)) (lf 7986798647)) (node (node (lf 1261056275853262868) (lf 126452897726564) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 13356277955) (lf 117661166649416) (lf 13356277955) (lf 13356277955)) (node (lf 104576584816600607743361050) (lf 828753601236353050) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326223)) (node (node (lf 1335331) (lf 14630469656) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 123159664394326) (lf 119310502125765) (lf 119310502125765)) (node (lf 15101321433) (lf 891820483728162884) (lf 15101321433) (lf 15101321433)) (lf 3408201)))) (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 7822194192156302082076) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698520779) (lf 9150666047623862812768) (lf 14698520779) (lf 14698520779)) (lf 1603345246266892356)) (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 1117010363385823272) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 882806691161735176) (lf 6107603027) (lf 6107603027)) (lf 16175194343)) (node (node (lf 12013723795) (lf 918844284475113544) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 117659958689846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061472918) (lf 101165002522644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007725)) (node (node (lf 8043618172539944263818) (lf 117653515862040) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 112713432342723) (lf 117661435084876) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510321693) (lf 891803991053746214) (lf 6510321693) (lf 6510321693)) (lf 3326235))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508168) (lf 8855355975473992138780) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 100344827939109294114897932) (lf 882782501033508876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 131407143526599)) (node (node (lf 112711552966797) (lf 126453166161944) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 837764095402262572) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 891787498379329544) (lf 48933972254741) (lf 48933972254741)) (lf 141303419363505)) (node (node (lf 117108525670533) (lf 13690830859) (lf 117108525670533) (lf 117108525670533)) (node (lf 1432179320012783646) (lf 8265060181606887161914) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 48933972287513) (lf 828753600967917590) (lf 48933972287513) (lf 48933972287513)) (lf 2105585)) (node (node (lf 14832345237) (lf 918844280247222296) (lf 14832345237) (lf 14832345237)) (node (lf 98530627489893313900199942) (lf 9150621000632472748108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690034775) (lf 8191327243009885143088) (lf 53332690034775) (lf 53332690034775)) (lf 3244331))) (node (node (node (lf 1220741) (lf 3539303) (lf 1220741) (lf 1220741)) (node (lf 26941055131661) (lf 119857237147676) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 7305541231908302716936) (lf 5436465223) (lf 5436465223)) (lf 16040960203)) (node (node (lf 1302667) (lf 109960223064104) (lf 1302667) (lf 1302667)) (node (lf 1515669) (lf 8265105209906579554348) (lf 1515669) (lf 1515669)) (node (lf 990910679573217476) (lf 7453151215494289850380) (lf 990910679573217476) (lf 990910679573217476)) (lf 1859795)) (node (node (lf 118208171532435) (lf 14362001419) (lf 118208171532435) (lf 118208171532435)) (node (lf 2105535) (lf 7822338331533634011208) (lf 2105535) (lf 2105535)) (node (lf 136904298930389) (lf 7969849206241004863510) (lf 136904298930389) (lf 136904298930389)) (lf 3326217)) (node (node (lf 14966579355) (lf 1035944469373550616) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 123159530176596) (lf 44535120453701) (lf 44535120453701)) (node (lf 1008928926708973774) (lf 972886383511928902) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719403) (lf 1116994970222805032) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 7305586267904576503816) (lf 53331750412361) (lf 53331750412361)) (lf 7315693645)) (node (node (lf 5436219409) (lf 954863185621057590) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841239) (lf 9150620983040286703660) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653084887) (lf 909828289194442764) (lf 135804653084887) (lf 135804653084887)) (lf 16712130743)) (node (node (lf 50031738740763) (lf 1138788) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 1035937872303915080) (lf 13624729795) (lf 13624729795)) (node (lf 122610245066955) (lf 909828290133966874) (lf 122610245066955) (lf 122610245066955)) (lf 3277077)) (node (node (lf 1466531) (lf 1117015860944044056) (lf 1466531) (lf 1466531)) (node (lf 119310502125705) (lf 9150666042126304673878) (lf 119310502125705) (lf 119310502125705)) (node (lf 1153045214564942040) (lf 8191264204709729747014) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 819740900799725596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 15435874404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13208400242012121219142)) (node (node (lf 1155085) (lf 109960223064075) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1080987063388209192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 972878683709308936) (lf 14698586323) (lf 14698586323)) (lf 16040911055)) (node (node (lf 7748434236364146507923) (lf 109960223293512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 9150593966940080570422) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106603593) (lf 7305793440084505690132) (lf 48934106603593) (lf 48934106603593)) (lf 893021)) (node (node (lf 15944730714125) (lf 963864884028997656) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342661) (lf 8855419052257054507084) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305051) (lf 891813892698193962) (lf 15101305051) (lf 15101305051)) (lf 3473693))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 10994520702001000833034) (lf 8265096193911231774748) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121509793849485) (lf 82471627128854) (lf 121509793849485) (lf 121509793849485)) (lf 135805189808295)) (node (node (lf 7527046286980976582794) (lf 819740903148535836) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 109962706092076) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726246480931749908) (lf 909801896888844296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007735)) (node (node (lf 1237015) (lf 1035944471588290644) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 8486457139288823463994) (lf 12819325103) (lf 12819325103)) (node (lf 66526963769369) (lf 7969759134248457289750) (lf 66526963769369) (lf 66526963769369)) (lf 3195139)) (node (node (lf 2080595991) (lf 109957874253848) (lf 2080595991) (lf 2080595991)) (node (lf 118210990497987) (lf 136353133035596) (lf 118210990497987) (lf 118210990497987)) (node (lf 52232909938767) (lf 104465953325118) (lf 52232909938767) (lf 52232909938767)) (lf 3457325))) (node (node (node (lf 73735) (lf 3260783) (lf 73735) (lf 73735)) (node (lf 11068532865973856059404) (lf 1035913683048103964) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6375989323) (lf 6124985639985762959368) (lf 6375989323) (lf 6375989323)) (lf 16040878251)) (node (node (lf 1433735) (lf 9060515880) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 981879283478380588) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573102740) (lf 8781316788803793485836) (lf 990910679573102740) (lf 990910679573102740)) (lf 991349)) (node (node (lf 963857191810515078) (lf 1117012563415990362) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140750240546992) (lf 8855355999663247949896) (lf 140750240546992) (lf 140750240546992)) (node (lf 1117015867454570708) (lf 882787995705966614) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260685)) (node (node (lf 1302685) (lf 1008923970718318616) (lf 1302685) (lf 1302685)) (node (lf 44535120453641) (lf 9150621005030519259220) (lf 44535120453641) (lf 44535120453641)) (node (lf 1008928926440472734) (lf 999910180299456586) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227973))) (node (node (node (lf 79791760605869320014209030) (lf 3473785) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 109957874253864) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 8191029983444245594120) (lf 62127843418185) (lf 62127843418185)) (lf 1941709)) (node (node (lf 1187977) (lf 100064618643510) (lf 1187977) (lf 1187977)) (node (lf 7010591510958326464662) (lf 9150422830154240180278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1071957875780075532) (lf 135804250415255) (lf 135804250415255)) (lf 1117028512710705334)) (node (node (lf 85232590957989897477251082) (lf 15436177510) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 131954818023496) (lf 15235375299) (lf 15235375299)) (node (lf 999920078253867210) (lf 7305793443383040573466) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227927)) (node (node (lf 15235080355) (lf 819224) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 9150593986731289870426) (lf 13490495625) (lf 13490495625)) (node (lf 6778806307) (lf 1071965570347958342) (lf 6778806307) (lf 6778806307)) (lf 3490125))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 11544051844) (lf 16643981336) (lf 11544051844) (lf 11544051844)) (node (lf 12175202411205714526218) (lf 131956025983066) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 15504007331)) (node (node (lf 109960357789828) (lf 3375485) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449600047) (lf 1080976068271767592) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192721) (lf 7305658325498614562824) (lf 62128917192721) (lf 62128917192721)) (lf 1957999)) (node (node (lf 1812111379) (lf 1116992772206690358) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 918834386253217846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 7453160227091591118868) (lf 122609976533143) (lf 122609976533143)) (lf 206716307144792)) (node (node (lf 120407060603027) (lf 16644104312) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505183301) (lf 8486457149184428113996) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810525) (lf 891813892429758502) (lf 1810525) (lf 1810525)) (lf 3490073))) (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 102265050841116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 136354877866086) (lf 42336231399437) (lf 42336231399437)) (lf 15504007335)) (node (node (lf 112709673787525) (lf 109960223064088) (lf 112709673787525) (lf 112709673787525)) (node (lf 62125695639569) (lf 15435874344) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430134419) (lf 8191210127429340741640) (lf 14430134419) (lf 14430134419)) (lf 1657386792662171728)) (node (node (lf 10182728842672787832836) (lf 954875280248963148) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816283967642) (lf 126456051843126) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287348761) (lf 8191246162823429537812) (lf 53332287348761) (lf 53332287348761)) (lf 2105565)) (node (node (lf 10537361557) (lf 11543085080) (lf 10537361557) (lf 10537361557)) (node (lf 918844288368394372) (lf 9150593979034708475980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101305037) (lf 101166881570864) (lf 15101305037) (lf 15101305037)) (lf 3260711))) (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (node (lf 12550774955) (lf 116558702215196) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 972885279906660420) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712081609)) (node (node (lf 647199) (lf 1035913685262712860) (lf 647199) (lf 647199)) (node (lf 12550856883) (lf 8855355984270085161004) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785989) (lf 6124985642184786214924) (lf 121510330785989) (lf 121510330785989)) (lf 811091)) (node (node (lf 47832447000599) (lf 1008923973335646294) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911309471) (lf 119859250413626) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709622509781) (lf 882806692101259286) (lf 123709622509781) (lf 123709622509781)) (lf 3514795)) (node (node (lf 6375858207) (lf 1008918473160097816) (lf 6375858207) (lf 6375858207)) (node (lf 127008023109831) (lf 8265123246295321624660) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025195735) (lf 909834889216999492) (lf 123710025195735) (lf 123710025195735)) (lf 3359031))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 11611234445) (lf 131951865233436) (lf 11611234445) (lf 11611234445)) (node (lf 13893198023) (lf 666607517010395144) (lf 13893198023) (lf 13893198023)) (lf 130857723052202)) (node (node (lf 7600842271574581133446) (lf 1138728) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 9150593961442522431532) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 7969669056758351577100) (lf 52232641372183) (lf 52232641372183)) (lf 8121147479)) (node (node (lf 48929945346069) (lf 1080987064931844192) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 8855392028460266979400) (lf 5033746499) (lf 5033746499)) (node (lf 52232909840411) (lf 972859988790345750) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 1843357) (lf 14362001432) (lf 1843357) (lf 1843357)) (node (lf 48933703852041) (lf 1008923970986836054) (lf 48933703852041) (lf 48933703852041)) (node (lf 1585320401457348696) (lf 999917876880851032) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 1116978477548240924) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893214411) (lf 15033204832) (lf 13893214411) (lf 13893214411)) (lf 13134604257418382426180)) (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 116554944118824) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 828759097586614280) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1648379043718479918)) (node (node (lf 12013707411) (lf 12483354682) (lf 12013707411) (lf 12013707411)) (node (lf 2039993) (lf 9150539923744552026166) (lf 2039993) (lf 2039993)) (node (lf 8191327264458147414166) (lf 7969786154746709934100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153058410315055288)) (node (node (lf 120409073868947) (lf 85768618082328) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926090784102505085681668) (lf 8265105227498765598796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241869853) (lf 999900283486847014) (lf 6241869853) (lf 6241869853)) (lf 3244315))) (node (node (node (lf 1335435) (lf 3244383) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 8265060165114212745244) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458639373) (lf 666609718919331852) (lf 51132458639373) (lf 51132458639373)) (lf 16577781959)) (node (node (lf 95118293049477) (lf 123154362794008) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 819749696892747820) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 7969876220142187741192) (lf 1744981) (lf 1744981)) (lf 132507192107185)) (node (node (lf 117108525670547) (lf 1035940073541779532) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 8265042167208377647162) (lf 1564735) (lf 1564735)) (node (lf 66526963769429) (lf 828747003898052630) (lf 66526963769429) (lf 66526963769429)) (lf 17249018081)) (node (node (lf 121506572230805) (lf 1008908577555300376) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 1117004865827799116) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 7305766433879904206896) (lf 14832738461) (lf 14832738461)) (lf 3522857))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 12550758563) (lf 8265123215508996046876) (lf 12550758563) (lf 12550758563)) (node (lf 1062970472097415308) (lf 5534653800828964536328) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 136355549855944)) (node (node (lf 1302673) (lf 10469212171) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 954857685714108460) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 7010429357724455305228) (lf 121510599237781) (lf 121510599237781)) (lf 2023651)) (node (node (lf 84023517546404981246148614) (lf 1080981567373705302) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17248542905) (lf 126456320278586) (lf 17248542905) (lf 17248542905)) (node (lf 136904298930391) (lf 999900282413105174) (lf 136904298930391) (lf 136904298930391)) (lf 3227913)) (node (node (lf 1826975) (lf 963886874261880856) (lf 1826975) (lf 1826975)) (node (lf 8486466157489772093574) (lf 8486511196778003169364) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025162911) (lf 1071964475802632260) (lf 123710025162911) (lf 123710025162911)) (lf 3211583))) (node (node (node (lf 40133852209157) (lf 3359091) (lf 40133852209157) (lf 40133852209157)) (node (lf 15906218125) (lf 1116992771199516712) (lf 15906218125) (lf 15906218125)) (node (lf 16040714439) (lf 828744803935240200) (lf 16040714439) (lf 16040714439)) (lf 7584194661)) (node (node (lf 5435957261) (lf 11543085067) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1116987273641754668) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 828755799320117260) (lf 119311441748167) (lf 119311441748167)) (lf 7986667575)) (node (node (lf 1261056275853246472) (lf 136348502524004) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13624713411) (lf 119860189937736) (lf 13624713411) (lf 13624713411)) (node (lf 122610379350219) (lf 828755800259641370) (lf 122610379350219) (lf 122610379350219)) (lf 3178773)) (node (node (lf 2886000675) (lf 123152013983768) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 1117010363385938006) (lf 13490512069) (lf 13490512069)) (node (lf 17248821471) (lf 7969885260326791331908) (lf 17248821471) (lf 17248821471)) (lf 3457353)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 774704904525938716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 131956428636256) (lf 13893198019) (lf 13893198019)) (lf 1892455)) (node (node (lf 1269899) (lf 9059893259) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 14362001448) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 891813890416492552) (lf 5704933443) (lf 5704933443)) (lf 16175194319)) (node (node (lf 14161207443) (lf 954873081225707592) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 981884781036519478) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798001593970114710) (lf 972878684514615316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007709)) (node (node (lf 8043618171440365453450) (lf 327704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111478853827) (lf 8265123241897275113548) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241820749) (lf 7969885243834116915238) (lf 6241820749) (lf 6241820749)) (lf 3375389))) (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 9150503880653881835548) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 891789700288266252) (lf 121509793849541) (lf 121509793849541)) (lf 127008828350631)) (node (node (lf 6346382602072256233604) (lf 131950455947288) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 9150422824656682041388) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632900) (lf 7969885227341442498568) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16175177905)) (node (node (lf 14295474325) (lf 13691347020) (lf 14295474325) (lf 14295474325)) (node (lf 1432179319744348190) (lf 9150503897146556252218) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 66526426865689) (lf 7969741119849947774998) (lf 66526426865689) (lf 66526426865689)) (lf 2105569)) (node (node (lf 14832345229) (lf 954873077803057176) (lf 14832345229) (lf 14832345229)) (node (lf 98531217785703672605851654) (lf 126457528238156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690034767) (lf 882809992917844030) (lf 53332690034767) (lf 53332690034767)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350157) (lf 1008892085149630492) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376005711) (lf 7453115184498247565320) (lf 6376005711) (lf 6376005711)) (lf 16040960171)) (node (node (lf 1433739) (lf 116557292929064) (lf 1433739) (lf 1433739)) (node (lf 12349489300) (lf 963864884968865836) (lf 12349489300) (lf 12349489300)) (node (lf 990910679573217428) (lf 666609716033650700) (lf 990910679573217428) (lf 990910679573217428)) (lf 1859763)) (node (node (lf 118209782145171) (lf 14362435670) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515697) (lf 8265060189303468556360) (lf 1515697) (lf 1515697)) (node (lf 136903762026697) (lf 8191210135125922136086) (lf 136903762026697) (lf 136903762026697)) (lf 3178765)) (node (node (lf 12819095703) (lf 1080980466318344216) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 1080980466318475348) (lf 48933166964805) (lf 48933166964805)) (node (lf 8265145767599913156766) (lf 999907981276201030) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 3408249) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 12482723880) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434569) (lf 7453160220494521352200) (lf 62127843434569) (lf 62127843434569)) (lf 7315693613)) (node (node (lf 9731940489) (lf 963870384875814966) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 126455380754476) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 101164465651724) (lf 122610110881943) (lf 122610110881943)) (lf 16577781975)) (node (node (lf 50031738707987) (lf 1080990363466727526) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 1080973869248708680) (lf 14161600707) (lf 14161600707)) (node (lf 122610245066907) (lf 101165405175834) (lf 122610245066907) (lf 122610245066907)) (lf 3326229)) (node (node (lf 1859747) (lf 15033171992) (lf 1859747) (lf 1859747)) (node (lf 13490512009) (lf 131955757547606) (lf 13490512009) (lf 13490512009)) (node (lf 1859683) (lf 8781560015069509140550) (lf 1859683) (lf 1859683)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 9150404801462079504412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1117024657037197412) (lf 1679437) (lf 1679437)) (lf 13208400242012121219110)) (node (node (lf 42334217805837) (lf 117656804573195) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 1117015860944044072) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 999900281473581064) (lf 14295916739) (lf 14295916739)) (lf 16040911023)) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 123157516910646) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882133) (lf 7453367392674450538516) (lf 66526426882133) (lf 66526426882133)) (lf 892989)) (node (node (lf 33537050976269) (lf 1008900880973791256) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111478853765) (lf 9150566957436944203852) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853205) (lf 101166478917674) (lf 14832853205) (lf 14832853205)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 954848889621086236) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886871693) (lf 101166210834470) (lf 130305886871693) (lf 130305886871693)) (lf 9076870067985174806694)) (node (node (lf 7527046286980775231620) (lf 918820094950866972) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499315) (lf 7822338316140471222316) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400518164) (lf 972852292208951304) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 974947)) (node (node (lf 30238247673875) (lf 1117009264881107028) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819325087) (lf 9150539925943575281722) (lf 12819325087) (lf 12819325087)) (node (lf 66526426767385) (lf 828759098526138390) (lf 66526426767385) (lf 66526426767385)) (lf 3227907)) (node (node (lf 4228112411) (lf 1080973869248479256) (lf 4228112411) (lf 4228112411)) (node (lf 118211393167559) (lf 8265105231896812109908) (lf 118211393167559) (lf 118211393167559)) (node (lf 12913153249393756520526) (lf 972881985465417790) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3522861))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 11068532865974057410572) (lf 10469802012) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449731147) (lf 828743704423596040) (lf 7449731147) (lf 7449731147)) (lf 16040681643)) (node (node (lf 1695879) (lf 126452897726504) (lf 1695879) (lf 1695879)) (node (lf 65425170161703) (lf 9150566939844758159404) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 828744804203675660) (lf 1761367) (lf 1761367)) (lf 958565)) (node (node (lf 963870385950048390) (lf 14630838362) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 112163608428616) (lf 1597507) (lf 1597507)) (node (lf 1117012018962530504) (lf 891795194960723990) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3293453)) (node (node (lf 15100797085) (lf 117654455762968) (lf 15100797085) (lf 15100797085)) (node (lf 48933166964745) (lf 126458065109076) (lf 48933166964745) (lf 48933166964745)) (node (lf 1004422578034032798) (lf 1071967774337515594) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342661))) (node (node (node (lf 110510650499205) (lf 3506553) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243499) (lf 13422362664) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 828747002958528520) (lf 62128917192781) (lf 62128917192781)) (lf 1941677)) (node (node (lf 11879456905) (lf 100064887078966) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 102266795671606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 6124994653782087483412) (lf 122609976631495) (lf 122609976631495)) (lf 2039929)) (node (node (lf 85232590957989897410068490) (lf 1117024658043895920) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 136352864600136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 999920078253867162) (lf 828755801064947750) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277079)) (node (node (lf 12013887651) (lf 1080990361923141656) (lf 12013887651) (lf 12013887651)) (node (lf 14564270217) (lf 123159932829786) (lf 14564270217) (lf 14564270217)) (node (lf 6913024067) (lf 8191327255104513048646) (lf 6913024067) (lf 6913024067)) (lf 3178833))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 918820090991149084) (lf 1368103) (lf 1368103)) (node (lf 12175256455500821782538) (lf 136354072559706) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1859779)) (node (node (lf 109960827576452) (lf 3391869) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702699) (lf 1117004865827602472) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 7969741112153366380552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 62129856897071)) (node (node (lf 1812127763) (lf 12214919222) (lf 1812127763) (lf 1812127763)) (node (lf 1515703) (lf 9150503894947532996662) (lf 1515703) (lf 1515703)) (node (lf 135804653068439) (lf 7969669061156398088212) (lf 135804653068439) (lf 135804653068439)) (lf 16712130777)) (node (node (lf 120409073885339) (lf 16643981323) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042054213) (lf 8855392030659290234956) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321755) (lf 909828290939273254) (lf 6510321755) (lf 6510321755)) (lf 3522841))) (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 109961632350236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140421) (lf 136355548954736) (lf 51132727140421) (lf 51132727140421)) (lf 16577847527)) (node (node (lf 95118293082253) (lf 112159246352408) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215841098488869093392) (lf 16107044904) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 7305793433487435923464) (lf 14698569923) (lf 14698569923)) (lf 1657386792662171696)) (node (node (lf 83418980732527781374738436) (lf 963882479503720524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094124077) (lf 9150666024534118629430) (lf 4094124077) (lf 4094124077)) (node (lf 48934106505241) (lf 909808493958610964) (lf 48934106505241) (lf 48934106505241)) (lf 1941725)) (node (node (lf 10537361549) (lf 1035927976698888216) (lf 10537361549) (lf 10537361549)) (node (lf 954873085387358340) (lf 123158993305676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15101304989) (lf 972878686393663536) (lf 15101304989) (lf 15101304989)) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649251) (lf 963856088875843612) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062962225558880396) (lf 108859906195526) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16644964582)) (node (node (lf 81605370723245044590002182) (lf 1116978478555529244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 9150503889449974857772) (lf 12282388643) (lf 12282388643)) (node (lf 121510330785941) (lf 6272559594774731063308) (lf 121510330785941) (lf 121510330785941)) (lf 811059)) (node (node (lf 47832447049751) (lf 117656804687958) (lf 47832447049751) (lf 47832447049751)) (node (lf 860289795624386718) (lf 9150593969139103825978) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 119311441764553) (lf 891813891356016662) (lf 119311441764553) (lf 119311441764553)) (lf 3547567)) (node (node (lf 1302683) (lf 1035940071326973976) (lf 1302683) (lf 1302683)) (node (lf 7896134315035445444742) (lf 981901273710936148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025195727) (lf 107764488208452) (lf 123710025195727) (lf 123710025195727)) (lf 3522871))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 15906218155) (lf 136349911810076) (lf 15906218155) (lf 15906218155)) (node (lf 14966972619) (lf 7969660047360073564168) (lf 14966972619) (lf 14966972619)) (lf 129757540335786)) (node (node (lf 1187857) (lf 963864887317676076) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 123156845821996) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 8191029985643268849676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147447)) (node (node (lf 48929945346057) (lf 1117015861950873696) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570617411) (lf 116561655005256) (lf 5570617411) (lf 5570617411)) (node (lf 104576584825608357357961290) (lf 999881586957221910) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260687)) (node (node (lf 1843345) (lf 1008926169741606936) (lf 1843345) (lf 1843345)) (node (lf 12101460473106039095364) (lf 8855446079352376918102) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1585320401323098192) (lf 1071978769453793374) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3473749) (lf 286731) (lf 286731)) (node (lf 56628003282983) (lf 10469310492) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410282221763) (lf 9150621011627589025888) (lf 120410282221763) (lf 120410282221763)) (lf 1603345246266892386)) (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 1117009263874179112) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 7305703361494888349704) (lf 1728595) (lf 1728595)) (lf 13503521126143398363182)) (node (node (lf 14161191059) (lf 12482723851) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 116560447045686) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 855785094202769428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007707)) (node (node (lf 6862900449933387776138) (lf 1116978477548142616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926681079912863791333380) (lf 963882477154910284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321749) (lf 1071957877524906022) (lf 6510321749) (lf 6510321749)) (lf 3277083))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 162730942472230) (lf 918820092602056732) (lf 162730942472230) (lf 162730942472230)) (node (lf 100344827939109294114947140) (lf 675616918174089228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577781927)) (node (node (lf 112710479093893) (lf 9060515864) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686383) (lf 9150404810258172526636) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 8191237149027105013768) (lf 46734814781461) (lf 46734814781461)) (lf 17248952559)) (node (node (lf 14295408787) (lf 1117004866834595916) (lf 14295408787) (lf 14295408787)) (node (lf 34638576148527) (lf 109963645616186) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287332377) (lf 7010456384819777716246) (lf 53332287332377) (lf 53332287332377)) (lf 2105593)) (node (node (lf 121506572230797) (lf 1116994970222805016) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687899719) (lf 13691027532) (lf 56630687899719) (lf 56630687899719)) (node (lf 8265136760400524181660) (lf 891809488611885104) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162411))) (node (node (node (lf 1155205) (lf 3408231) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 981870487385358364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 828739306377019400) (lf 1695823) (lf 1695823)) (lf 16644964552)) (node (node (lf 1433745) (lf 10470121500) (lf 1433745) (lf 1433745)) (node (lf 1515699) (lf 9150539918246993887276) (lf 1515699) (lf 1515699)) (node (lf 119311307415701) (lf 7231790286609372577804) (lf 119311307415701) (lf 119311307415701)) (lf 2023635)) (node (node (lf 84023517546408279848181766) (lf 1117010364392734806) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564849) (lf 131953878499386) (lf 1564849) (lf 1564849)) (node (lf 136903762043081) (lf 1071957876451164182) (lf 136903762043081) (lf 136903762043081)) (lf 3260681)) (node (node (lf 10671579287) (lf 1008922871206674456) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489704943750) (lf 8855446078252865290324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 122610245099727) (lf 909835988728627270) (lf 122610245099727) (lf 122610245099727)) (lf 3277119))) (node (node (node (lf 22541666230281) (lf 3391859) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062946280693907596) (lf 12214255656) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 7010438362724686807048) (lf 16040845519) (lf 16040845519)) (lf 7584194637)) (node (node (lf 3288473609) (lf 11543863340) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 11543543852) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 855785093665898508) (lf 119311441748119) (lf 119311441748119)) (lf 16712130791)) (node (node (lf 1269787) (lf 1106020) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1008916274405441608) (lf 14161584323) (lf 14161584323)) (node (lf 122610379350171) (lf 855785094605422618) (lf 122610379350171) (lf 122610379350171)) (lf 3195157)) (node (node (lf 1368227) (lf 1035951066443415576) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 14362116182) (lf 110514274869385) (lf 110514274869385)) (node (lf 15101305049) (lf 972885277557784644) (lf 15101305049) (lf 15101305049)) (lf 3490121)))) (node (node (node (node (lf 548899) (lf 3408215) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 9150359765465805717532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 136354475212896) (lf 14698537163) (lf 14698537163)) (lf 65428391780423)) (node (node (lf 1400971) (lf 9060024331) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 14630469672) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 909828288926007304) (lf 6107619411) (lf 6107619411)) (lf 16175194287)) (node (node (lf 12013756563) (lf 963880280480464968) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 119858981978166) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 999900282278887444) (lf 1777753) (lf 1777753)) (lf 1007677)) (node (node (lf 8043618172539877081226) (lf 918828887084204056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747289283) (lf 981896875664425036) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241820701) (lf 8191246172719034187814) (lf 6241820701) (lf 6241820701)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 112160655638556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 76974068989964) (lf 130305886871749) (lf 130305886871749)) (lf 135805726941383)) (node (node (lf 7526974222789667537028) (lf 136348502523928) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080961229026328720) (lf 102266124582956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400632852) (lf 8191246156226359771144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248952497)) (node (node (lf 14295408773) (lf 963886877550231636) (lf 14295408773) (lf 14295408773)) (node (lf 11732412989545260630046) (lf 112162668904506) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769417) (lf 8191102048734865047574) (lf 66526963769417) (lf 66526963769417)) (lf 3162371)) (node (node (lf 990878240020267148) (lf 963880277192015896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848774) (lf 9150666036628746534988) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332690001999) (lf 891817192172601406) (lf 53332690001999) (lf 53332690001999)) (lf 3391789))) (node (node (node (lf 1613957) (lf 3211631) (lf 1613957) (lf 1613957)) (node (lf 11068532865974057410602) (lf 9150593952646429409308) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449747535) (lf 630578719991365640) (lf 7449747535) (lf 7449747535)) (lf 15906463915)) (node (node (lf 1695883) (lf 117656804573224) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 9150548925446248644652) (lf 1499191) (lf 1499191)) (node (lf 972894631594852500) (lf 7969660049559096819724) (lf 972894631594852500) (lf 972894631594852500)) (lf 1728691)) (node (node (lf 118209782210711) (lf 1008926172627337306) (lf 118209782210711) (lf 118209782210711)) (node (lf 2105529) (lf 918844281857867848) (lf 2105529) (lf 2105529)) (node (lf 136904298930377) (lf 7305793441184017317910) (lf 136904298930377) (lf 136904298930377)) (lf 3195149)) (node (node (lf 14966579351) (lf 1117009263874179096) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 1117009263874310228) (lf 40136939708425) (lf 40136939708425)) (node (lf 1008928926708973726) (lf 1071965575314260038) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3178821))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 918844280247222312) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 675614716265152520) (lf 62128917192783) (lf 62128917192783)) (lf 7315497005)) (node (node (lf 1187981) (lf 981884783385329718) (lf 1187981) (lf 1187981)) (node (lf 135802505322663) (lf 131952938975276) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 972878683977744396) (lf 135804250415303) (lf 135804250415303)) (lf 16577781943)) (node (node (lf 85231410240267290920763402) (lf 15436144742) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 13422592072) (lf 15235342531) (lf 15235342531)) (node (lf 122610245001371) (lf 999900282681540634) (lf 122610245001371) (lf 122610245001371)) (lf 3162391)) (node (node (lf 11476983971) (lf 126450683117592) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 136353804124246) (lf 14564270277) (lf 14564270277)) (node (lf 6913040483) (lf 972886377069412422) (lf 6913040483) (lf 6913040483)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 100066027552796) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 16107044964) (lf 44535388921925) (lf 44535388921925)) (lf 13208400238163494748198)) (node (node (lf 80999653353768227677749252) (lf 1105931) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189365801) (lf 15033172008) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 1071957875511640072) (lf 14295916691) (lf 14295916691)) (lf 1080995317645164718)) (node (node (lf 46730922074131) (lf 1080973870792310856) (lf 46730922074131) (lf 46730922074131)) (node (lf 104466155454634) (lf 1035927976699265078) (lf 104466155454634) (lf 104466155454634)) (node (lf 48934106603545) (lf 882786896194338836) (lf 48934106603545) (lf 48934106603545)) (lf 761917)) (node (node (lf 10478164998020038606868) (lf 94564711235608) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111747289221) (lf 119860458373196) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853197) (lf 999900283755282474) (lf 14832853197) (lf 14832853197)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 8486457122796149047324) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 108864000188486) (lf 121509793800333) (lf 121509793800333)) (lf 16712081639)) (node (node (lf 253969) (lf 954848892238331932) (lf 253969) (lf 253969)) (node (lf 1532083) (lf 8043699245025388494892) (lf 1532083) (lf 1532083)) (node (lf 121510599237843) (lf 8191327221019652587528) (lf 121510599237843) (lf 121510599237843)) (lf 974931)) (node (node (lf 47830433718291) (lf 14228185172) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819292335) (lf 116560715481146) (lf 12819292335) (lf 12819292335)) (node (lf 103971162662587912732344344) (lf 7969786155846221561878) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3318163)) (node (node (lf 6375596059) (lf 13422362648) (lf 6375596059) (lf 6375596059)) (node (lf 127007486189767) (lf 963886875201421396) (lf 127007486189767) (lf 127007486189767)) (node (lf 105784551419033653416149022) (lf 999903583229689918) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178801))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 11879686315) (lf 8855473069064303984668) (lf 11879686315) (lf 11879686315)) (node (lf 6375989319) (lf 7010429355525432049672) (lf 6375989319) (lf 6375989319)) (lf 15235375275)) (node (node (lf 1433759) (lf 131950455947304) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 119858310889516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 7231799293808627335180) (lf 52232775721031) (lf 52232775721031)) (lf 958549)) (node (node (lf 963870386419851398) (lf 14630871130) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4765294659) (lf 7896161336625625464904) (lf 4765294659) (lf 4765294659)) (node (lf 1117015867454570696) (lf 7969885235038023893014) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3326221)) (node (node (lf 1843359) (lf 1035945568885194776) (lf 1843359) (lf 1843359)) (node (lf 48933703852101) (lf 131955623329876) (lf 48933703852101) (lf 48933703852101)) (node (lf 1843297) (lf 118759604551760) (lf 1843297) (lf 1843297)) (lf 3162439))) (node (node (node (lf 79174032212100) (lf 3539321) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 954875276826345512) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395921) (lf 7305604282303086018568) (lf 53331750395921) (lf 53331750395921)) (lf 16175177933)) (node (node (lf 1450129) (lf 1035927978913873974) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925142) (lf 109963377180726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 6493929535256949604372) (lf 122609976631447) (lf 122609976631447)) (lf 1693419988264583256)) (node (node (lf 102815008792731) (lf 16107233392) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 7896161338824648720460) (lf 1613893) (lf 1613893)) (node (lf 999920078253801626) (lf 828759099599880230) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293463)) (node (node (lf 15235113123) (lf 1117019159478976536) (lf 15235113123) (lf 15235113123)) (node (lf 972888033719779464) (lf 14630551642) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6913024035) (lf 8781650087062056714310) (lf 6913024035) (lf 6913024035)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p33428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e227aec03307513d6e0f782971e93019c7a44f59839203927abc1ef04091ec63d8823c9eab018c02480828ecf190404140c78ece031a7a9c04500c601fa758c0cd01b23ac207ec04901f93d461fa80829e9f3b6c0514efb80ca3bec0ad40878096021a3b9c85d0ee53d361ed8f4b8d4612227a4c62b04493d1e2f585109e8b023c77a4f438fbe1d2272fc05b1cbd3d0626e85dc9e7f0d942044edf9dbe031a75dc27b1d753cf63f087f391061fca3b0c05b018e1d84440874900f2001c7734f3b81fe07a279cc22d0d462a9a770c0c71dc2052a79bc3e1090d3cc60de808d1e613cd62ef848c9e6703fc07247a785b61e9a798c10705b63bd2797c0390145397e11682ab1cbe3aea795c45100b60d947954f2d80b63cae1ed83b48ecb1d940634f298ffa1222793c0f701c91d963b2874d00f11dae3b580c69e4b133c2b04f238e9a2002790c761018d3b9e75f82169d973c84063486f911221bc36547a780b63b9c41887a7042a004c0038eca9dcf016c3a8877f1dcd3b7e76f821a9e431d9c3e7c85d0f9d3b3600c80c71d9a1cea78fc10905a91ed641887b49e3b01940eb84f502b51e460de808d0f211f6e43887da8fd31f4c3f44791866205dc3e888310f213b6e76d80c68ec71d8c0634ecf8622031c76781769e371dbc0924f1980b603a404f80771e2f1d343ac4f15820e052211bc311046d3c4e2c384970b6615a2788c5b318193aa60338ea89e1f08bc3d5887a8f9322243e44ea780c6011c7534f0d860e0bfa785c8070fa61d7a3aec7b510621d72777c09301f209a47774e37809238da784c28904453c1e3808f058e4221d444488868f5721a43d547038db6124c29a85890e053aa61448ea8904b2224412487790f221da3b4c769018d3c0e08e82d4901722244054f0183a20d1a76cc0f71db11dbe3b788830e953bfe23785d88f3f03d43cf4eb5819a034c75a4ec180ca07547604efd85a6046a77dc01f1d4d1ec60638ecd0f611ebe44087ae9df3012404247a390e21e8a3a6c8710e9901d602f822d00e93bde351868c80ff03d403f4ef580ba031c77081509de703841a34ef1808e020203ac03b00e91d5e4418756910b1b2c390888510d93b163658ec510813bbe02780b49ddb1e84775c8830f613b7e76f87a29db71d8444087548f3f024c02280b48e7f011402381b68e731e7c3d387390e7e1d243f38eda9dd31d940634edb9db601e23f1c8710fc53b9e03a800502910a9e04f82a70eae220c3e04ee5808e01fa771c29500ce0ba47544edd9dba031a3bdc8710ef53b863bd8edf90e21d9276ec7671caa05223e1c73f0f853b6e00483b49db3024c0d88eb48eef22043bb4ed780ea3ade0638eb70e911e3e42e878e9d933b243cf4ed583760522769c8810f3d1e2e441878a8fbf22043ef4ed1818e3b3e3c58ecd91061d8a0c9c09503251e9608481588efb1df442e87a49d97052403a87771d9322043a44ec791061dba762c89310d93b0e39f87a69d830bac0ac4ebf8f4e031c39f87689d7b007c0188204832f02540cb4ebb83da08520cbc111032d3ae615380c70f7e3ade44087609d6b013405a4eb383960d1a758c04900fd3abe0668ead819e0d1a755c067052a3aa60f7822290cf019c14a81ef04491d0e3a188669d4f03ec03f4ea5812a065a751c46b0bb93a861cc87c78b52134a3a3c7470f8d3a7e2a4870c8e8b07e40fd86d88e0712dc40887030e8a21f274ec5930bc93a6e054844c9d331b8c37f4e9782e2067a74ac2bd05a93a463798e909d271bcc3978e9186161c32747ce47006d3a362f286df092220e440684b69d1707c402782049d0f12642a48e869d1312642d58e87826a13523e2c8930f893a1607185da9d07167c3944e81828a0b82411c799101b21e440647959046224c3ca47858e8a1e1273fc053040939f644988229cf7208c44988729cf3202440ac893102939de15a82af01c939d635587289ce71bb42928e71828a13a2737c291049d1d06390888b0e8221143074e6d8cf6167c20984429cd71bfc2f18e6990ee21e441c4e6783e607c41924e658a0a13f408d40fd80c603f403f4e618e4a168c730408580c60ff40424e638e4a1694730c1e903960d6a289c3730a25397e3cf88810f7d1f2e06680d10bb10cce13b82a906661efc44087ca9cbb034472dc0e103d1396603483c90dea0f1a040c06301f60202000c009000a000422983d909c60ecc0a58e578fca395642e877c9ca70f24728c6230c5a1b62727c1cd0bb1393606b80dd006d392e36e86131c931c8442288791115391e0f981f50db139160348465078d390e23780e49c83043c2554e3f8d9a1b4c2874e3d839a175271dc451091538e607d81c903d138de07d8e3580c601fa719c0fb00c60fe40404829910220a2718c109027138be2d2844c9c5b193c32486ef0db138ae03180fd010538a603183fb0105389e146869e8a270264232841a8a1b144c367850c8baf07340f487350bd21ca22e9c5d701c2174a712c6e70a761c0a711c6831c4316b43944e1f8e42208c442c893110938760fb824e9c371b6c380860f1c3321d4421c8891085385e12b87bb8e421eec434888c9c2b1a0c709c5a50e51384636b86cf039e074417f4e0f8b0e15a2706c1190321382e36d86e70e05382624e849f006d381e2c3870f0b66125c2b34e05842208ba37fc6db0dfd) (ReplayFast.packedGroup 6 0xc6c780479b8ff21e6a80cc05f0fce1f8c7618ee9001e085a793c0931e4d405e2cf85809af30dac1f583c69aab014405b4d2f9a5e06ec6aa4d2fa02e34bc0e18d78a02f07040de81c51a6135560df81bd1aa940563ab87e0a0270ed47a18078a02311ac0e384fd1c1a15d40f185d4a01f1ddc3aa500d8c021982805c045016d173e2e784a10af540260e78111031d401e341844a9c1b15d4706500581a218047c55003822e0afc0c75001839e05627ffc1c105b605227fec3a507520fdc2ce84d49ff712842cd85c50af53fe608581c7034a063a7fbc20505820b527d2c36b0a0a3e923aec27b03da1d727fac0ed008210ac0514f73831e064c08c857a9c0301241fe80829be307642ed4d638c123dca694cd2908aa117c6f84d299c02114c6f946378066043408783cf0c6718cc31b86d89a0b34140b181691ac5341668281671a513fce04981b69fe316ac3944fef86ee0dd436c4fed8fd20eca767c08f04fa3b3a3d8c08f04fa0c443d84feb9dd608f2764cec9042d3fa61348ed89fcf0d643944fe59d9208527f1c3f301053f8618783469fbf11ac1e74fdd88ae114c6ee8dcf0c523f6e1f683c89fb301940ea80e49faf00e41f0842b00ee3f5678b80a08e13075c0ac46b78d6e1c243274fd38cf6199a7e8c28d0d620ada7acc0651eb13f3e3d9877b1d953f3613f8ee89f9719fc3944fc98b521ca27e3c31104fa1e243d78177002608f20bbc311037a05da7e2c2c506493f0e19e80e49f8309ac33386d505a93efe33f8e209c8707647214fbd8d3e3eee30086669f73151c24c8ea09f6f0d7c1d94fb58d2a03927d9c4dd02b53ec602b83a29f5f056c01983c69f5b3cb41d34fab88de3e2a7d4c2f905e61b62721c2991c853e9e33c86669f4b11ac1e34fa38f1205e27d0c6a10c913e7e21580a09f3b18a41e74f9b84da1ca27ccc36b07453e5e01a83a49f2720fc3b587490fd23e4a7cace4704093e4e03c800907653e460a587770ed93e3e27281509e5320fc7944f8d8966049a7c5c2990d3d3e263b48f8790621a327c2c4f502bd3e0e1b583ce9f030afc1924f7f8f5e08e27bec4dd0c2a0f3a7bdc30f02ed3de63a680789eef0dac1e44ee781de0f947734f379e6e05627a8c0491c693d3e1af83b49e9b0dac1f683a69e7f19ec3944e499c92183279bc11305a93cc63ac877102493cbe1b583a68ebb027c3ae82389e5b0dc41b786d89e43013c136844101713c660df883e9dcf1a8c22b84889dcb011c71a4edf87ea3d52731c30302b539861f883cc86071be417e42fb85f61b4418142a781160a9a72fc08b1e9d394e02f8ee69c1f017c76f489380d2394a448c0f31e99223e13a8e5e8e73018439c4237811e08da446c0f11e6d22260488f3e910f0a04798488381163c62440c5ad1cc521e62d58e608ecf018c3b3487180d23d42434c4531e5921860458f2e80f3016c03c407780b601da03dc05b00f5159e38785668c231b743084177811a05da10ac05f0429028e04580a28473023c11c4179811a05e20bec08d02f90ed603083b4813f022c04f4405812210121d9c06107650ee603083b8876f01841db417b811a05ea10cc05f0431087602f821c842f017c10b421b80be086a0a8c05d02a1052e02e814a829b01740a6414f80ba053a0a4c05d0291100e0488402880f024420340a18116028225cc6df097112f636f84bc89771b7c25d44b78dbe12da11ec08f0479102604884088e031b6c380456b8e1e15aa2b4c70f0ad1217e3878e0e862f1c4418b43158e220c52189c71106251c1636d8704896b1b7c25a423b811e08ea309c6dd0c25183636e860c8c1f1b74307485d80ca3b9240cc8791031211643c884490ab222444347b791121eda3cbc8890f2d00664388018903f21c440f477190e21dc241fc8811e411cde44087368fe3220442a47d591021fc23dec7d50f791eb63ea87ac8f3b1f543ce47878faa1e1a41ec83f1079206e41f881a902320fc40847fb907e1fea3f7c83f0fdd214643488508ff321a43fc47ed90d21fb2423c869108d1b2e44986ca909b224c42647d38fa62182419c7d31065201e3e988068fbb1f4c3ee48319062217a417c85d105d208642e88208e77220c39d47d991061f62390c8910e41222e4478720910f221c390486d911a1c8239ec88b0e411b2e43686ca80331cf400c473b8e76006239bc73700310cc618881bd04fa0cc275dc05f1d753b56083805d1da93c260338f089e271c3c7894e878b563a1a74fc6f11d3d39be04b8e6e9c53015c714441b8132106a05ec093017902e604980b88447019c111422b80ce08aa113c067044d089603382248453019c114424f812e093a70ec0971c390f2603483c882b301940ac415f80ca057a0b0c06502c102de04980b6816b024c05a40bb812602ea0aec06502b9056e032815a8107018c0414e0d812a38320c8c0950321063e04a818e832b02540ca43cb80d20f2a1e6c06907990f1e03483c69c8b0dcc7224e2b809238aa719c04b1c653dd60e487a580ca1e927b9c607006d01d607780749ee31cd47094f6f80ca07240ac407f808a019403f4f158e6a3852765c1bd00be0b6c78a45bb8b763b2c19b4f6d8bde3dae2f887289ed307342f581e8879f01a41e74f678bb2176c7b2c4a10b013d8e33e826e8fa320c43e84f618e4a0d6a3fbc7d30fed3d7e3aa87899102)) (q (ReplayFast.packedGroup 6 0x426c8bc8de0a2f7252447a821111ad45e606e80d900d201942ed85d90de245d62508510a2e3037406c806522e245e40b391751a9945e606e80d91bca45d639790f10bb545c606e80d900c61cbc87890ad8bb6327284dc8b922ea426c8b8477d843a1df40a8509b81ba03642ec85630bb61524065806900ca00a400d81e903320c348bc8d13036206941d3917b1ba2352467a8d751b8e00e4074810703760f5c0bc89150f1e42b484d517b80c632628bcc06500c632648bbc1631a9145d606e80d90a9e176c8b84ca580ca018c63d82db194945ce033830d1b1945c63858de0a2df375430c8de6906b20d473948b1842222c28b6c7290b5616b41d1516b8b421ca28b4c2c50609459e06c80cb0052006c0f485ab026a1ca416a86d71fee136434183a4a2cb228446b814511a1458e0338065057a0c028b0c06900c632548afc22d1b4520d640a88348e731d3c3f283db0766002403b42178e72085a8aec1cf09f2056a8a6c0ed037e066c2b28f9f1ebe45328adc35f07aa0eca8acc283042d3de62438f791001455e3ed87f4a2ab11b41e451538c62436a8a8c439229f0db420d514d820a066c0bc514b8aca05f219bc1c5050a0cda8a4c05d03861da28a3c34b063d0dee251837b0db145162bb8512a28709ec10e5141835641aa89fc1c102a144f62cf840b0b9d44ee2a585f2805b019c112802d01c944e643a88430c1944de24c91338df21b62898c5551d4144be0e59094895f1b14257860c9f77104c2254f5d8ff621224a5c6f90a15244634180b304dd240600f8f5c91fb014405e48b38132025c7dd485391ca441c8998853120223f485a9107226244cc42988fd0cda44bc397884310c6442406a80d3068e0d6c14e86a690a744c43979107222a44244298ce30c91214e877910910a622cc06a891101a6025c04a894b028a34e46968311068e350a89acc831b060f5c6c24853a20e084437580990126025c33e866704de19942fa829d0d0a187442987ad045d44ce88a8982a263441c88a864690cb2114432512f8132025c342867d0cc906760ce8e4a9d933b2403c512d8b2e048487e512b8b4a1cd479f5129823a12da442c5f70dba2212671c54f21e1337e8948ce3083e337a894c421084a356a893c02d0445449636b82d4a24742642f2454d8a9a43c2890c8110969447e2d68448a23b199c33486790d3d445e21584bca213442488b88eea237024c04b8f62a233154426951178126025c33e835504dd44560498097056643d2889c72704dd444604980950b5604d40db510f8b461514821510d8d1e20c43b4510b803a0812879c0d701a6026404a90f30bb615fa783c6db1e0d44261289107803a44160168204a20714bc880c493096d43fe04c80950b3a43e2740c6ed1d0143f6248851f096d39e62cb86ed028a147c09084e91cf212da87dc02b003a04e287cc49b0b0143de31086d8a1eb1a041374fbd9f7a19923a3c6e70e8d21fe13582b68e8f0b8437f874710fd43ce04c80951ec93c5e01c80771e2e2182878c6f10e1943be01580d302b143b63a1886ca06740cc39e50eba0b612d2874c6db0dfe21d442188550d82183a873c28f03ee0892872c28921b52a3602880b894f32a3453f838514f1438e0fe81ff0db1438641290df906e179286ec08f04e61da286dc1ef0449436679e8408a1af17ac2ed4fdb86d63f6a86ac619076d434e0838ee0a1a3167c83650cf8122116c41f43758a020dd41e750cd8bc21702865c0f904c202e2864c1d10636063a863c0ff218b072c07250c381fe43060e680e49b9337241f08ddea17f11b41e650bb850e42ea85ec7551fea094410250bb84be42e60f8824e9b5b0d541a58daca16f00cc8458e09027142d6336907aa167184c70c8700a1630eec01b50a180ca428281bc4a1206d42be02b8faca15b0e241c1891aa157108420f8ccea1531a9c853c74310f5429666b81671981428e334867b08351dbe092876f00ed4286034850ca13f03dc66a509d80721084050509b8eb6028284cc83d1115425e07884511dc13e360218f8ca12b025c14880e4a127144c848c67b0cc5423e1f184b300ee1dbc0934ee180ba3b82846c057006d422e30186f70db142261588683015609ba843c4f9039e04440b0508589e2420e23583cca0bf119482f5081863639ba3cdc59906560274219879b034141fe0d98728a0fb0ce4162831e9d1b1c7c28c8e8ca0f717dc30750798922146425b5077909a210283ac72f0e5141ce2d18728a0e3168c80d506f8b46134a836c4a10af941ae085818ea0d30e6426d506789363a82832c49b09a5418e2a99054a0c319e4394505f86e60f221d5c72b0e510e861d08023075541763a186a8a0b7204444550598e5a1ca282bc5870bc941562ce849b09a9414e2098ffaa0a3202c421860d0d8a12d2827c37f1cd9413624d84d8a0971be428a50498df20bfa823c49909ad411639a85f2a087126426a5041857e40fe1228324a07b40d425b503b8b3e104c2bd5039906e178a81bc1870af940d6408887d0dfd40ce40684b6a0631f643ff502f8e661ca2816c8371072202c43b84b70d7e1bfa815c52d096a40a61bf844ca04f126c2bd4f018b123c020eec1e303ba0392812c2450cc53c1678286fea047091418f5021848a407e15f831ea03b3c4c41388770dfd406e39a87289e03124c2b547f98522) (ReplayFast.packedGroup 6 0x36466c883dd07b6377a6c8cdd307ca37426bdc1ed1ca5359e6d783e51b61355e2d283a29a4b01a40318c9519360f6464c4cbb8d021ca2657c6790c9d3226340864e98af32ec2128c5698cf16248804c6187a23d7a4bac4cf074d25ae37c916892c701a40338d9512d6364a46cc22d11b1258682a85dc92771854325492d8dfe1b2c439491f98ce0f64632491d8fca1f8c72a8ee9001a052a48dc6d30d9a144248cc2810f4d245637a8c88920701a469048ff8b52410a47dcdd111e30f5c6e348d387a204f403480631142234c64a83e52136374c4788f251a2123c6450806300d2234c64a80651a8e237e0b188b891bb09a410248d391ba234c1f283d1027a037406c855f0bb6365a46ec8d307c22284239848307a2137446e80d9019601a403380650052006c0f481a503660d5c1a587290cf60e946ab8d911bd2221c6bd48dd9172234c1f083e511420f4409e806900ca237c0b18d5f1aae158426088dc91bf228446983e507a204f40348d251a4613ac2b088dd81b2032c014801b03d216ac1ab84d90e5219ec1d248db912e20fa46bc4130cc1234e09e88d30a6e14e445b48d58aee1762469c0691142018c65a8067190a0194639847309060f4409e80d90196157c26e81e9069632840e082db0502221c63f81a7034a314c631808b02063bd2468c68301661132450c481114225fa45ac3570e51228639983d307b604f406e80d900c6228465788b50bb2167483048b580c60f4c1ed83d9195a0f442b048b186ca100a450c3d1114222d445848c58376434a45ac13d0ac122c6014801b07a222841d188a507b2037406c8d971d061762450c3d1114a0f644508d9701ba03642ec88ad8b3a1ca2450c3d111422296014801b0cfe0e9244ac8951dc1228626587289137426c64a4209841223e2273c14506170844699420f802e001c809413d861a04f439788d70616083c2aa88ad114a11e42738fc9114d205e33a86128a9f0f846ab420f841e04f446b830b01ba036403388ad102e153c322864307ee22d423e88a71136363473685d4913704f463488a0902f01a4014801b114a0f6c1f083a71b85083e46b820f0a9e037406c80632159083e09e88a5027a018c014801b11520e9c10788ae89cf22b46b384790cfe229a09ecc690279084e034821307b60f8468d421380d2018c63183d318c104f646b813d0aaa1c2c3979166827f04d40f4413d91ae1c2c0318029003637f4109813f074e04f448c8939041e258209ec8d7027e156426e802900360c2c1d3870b027a234c03188d5041e236a09ec4e70c2a18fc09e88f104131204481413d8052006c1d3806900ca018c02c820918da324c64a813d08a60d7c1e983b71136245448d87e107161cea273c02900360e9c03480631276258c2738211192632541e9891c89cf018c478820f870e324a09fc30b11ae1c2c2a786450c860fdc8bd893b11be22c4242847709ce258c40b889911fe083c105806500c601646368c93028604fc1c583811d99205e0328063028a31b2273c06500c645946364213861637f446b870b0e5e145c02c80f1123e15641e886450c8645ec49d849111be22c42c788fb08fa00f4273889711a2236c46e80791ce60e041098749102e1cdc405811f20f1139e46f849112c608b433688c511fe1ba485a88411086205443184e70c321a9a462c49101b6032c03281451cf2084469e88c5125a0adc1358e2091bf25d446f493b9276235247dc4910b1e12d44078809108e205473988ff216a23ea48fc30b1bfa235c38585170052006c26e854f074e45cc48c8915123623c444d80f101b6032c034806500b2006c01388d304220834104806b045a247431f891f08ee19b486f838122ea351c69e83b7056e1f7c13490bd19b945d60a0813d1d99437e2c7905121bd45ce034909b87b60f846e14dfd91ae1c2c1858dfd09ba153c84d917300ce00a400d83a71b0545ce07880d9019601a4033806507c200f46998d8502c6114c1af8d09076607a40d887e1033233ac3ab8f9ea2e31d243ef83b2a137019c0318c82a02b40540504f5f8052006c1d34dfd91ae1c2c03380631bfa320a701c66d224537f68b980dd01b217542b188d70ab20fdc033870b0616019469980f101b2032c033916502c6360c0358d0903d206940d881991ad633ac7cf810703763d7c0bc48d79bfa235c70188a491af3a4c46b80670c86380c45091791b31380e18691709bfb235c18591791b2f01a40318cbf07b637f26b3c8ad090222d2652c4910969235e034806718d21cbc186870d21e245c48bc86ef122e22ac45088d709c6365a634c6f30612458a4bac903042225d24b5c06900ce018c1ec83e51909258e47d821112d50c2e18589632136037406c806900ca176c8ba85d898b7019c032806318b631a40b48cfc98b7019c031816702ca316a48bcca51ace251429c89169acf14942938918994b22b445285211155322603480650932144249dc93b042223ca4b1c0dd01b21bc42ed430ba136380c032830b1acd25263ec838c91af019c0328d370c86228429288b191f2258c10888d89143228445888a2861701a418584e31bf10c2e032909b00d214348be8c8911ae0c2c47a834b1949235e84d917d19120194034850d061622ac46b88f500e6084448b86431291322603280690a1a019c0318d99191234dc0b388aaa2fb))) (q (q (ReplayFast.packedGroup 6 0x1362104c21308ea082432a88db0bde17c4394847504121c2c1e88cae91bb069c05b48db8e160f442af811d07a20364065870b0ac2126426c88d38b5607a2452c589092612d244ac66d0d4919561e884750caa03640658029003607a41ab83a50036009c2d688950e5119561e8820908ea19542f8870b0e52229432748ab8e16193a450d0990bcd1ade2bb81908413084c46f833704260474031820907b20f5465588a118c60f4406e80d900d20194014801b0a1a1adc1d190550bb1228619b820907aa0f640318cab04260594271811d07a222ac8878f5e8d6f01a4032850d11fe16c409e89170a5614c44b3420980c60cdc1048cad07a632f2104c0630426019c6438475023a0f4406c80cb0052006c65e86b703d20d5c1a58ca305b645b41e8806700ca1c9c7af88a509aa082436788998dae0c1235bc3d10426047423a80dd01b219541ab85f31ebe415482185dc88eb084c03184750d6e22640b181651935226635b833700ca018c63683dd1a951ade109847500c60cdc03286b718da0f6c8bb46b7842611d40b1890300c611d410981631932006c1e88029074a3d7c26580270d6e225634182048d6f3dac817806700c611d4109816319060194394835305f6324416d820888eb0cdc109806500c6006c013847518da040c64c84530d6e070c2728895191a226401f88dd189d2266031847507a2084c0328c6d19320cdc1e98c930d6e139444c87791d8e3d7c031806518da040c08e80d9019612b4093819903d2443c455489580c601946368067190609d407988948d6f11d4031833719321adc692489988ea018c19b8c991a4a084c0328c6d0206153c35bcc9d0bd622844b44475866e0f6c10983d100d2019c00d802708ea349447d8d8900ea36947af84cb040a09ac35b872888eb11d4109833707b601946a481030e963b1c01d83d118a5153e0e184e5029511d619b83db11e10cde03483370a9e11d484d8dd088eb084c03280690a9e351c081833702c600ec1e884750eda314a23ac54f066e084c03280691a8e058c08189631ba203c423a85eb1baa070c22a889911a623661a78da291a701a40338d8500b208b413a88da88eb0cdc2a78069042601946a381631ba203c40338d8500b2234c6ea81c308aa23646d1847504ea01d446d874891b3153c19b821300ca01a46a381630206374407888d31baa070c22a834f113301940348d4700ce361402c82fb1b6e0a0416d88991db9234e2a7806900ca351c6e880671b0a16c446988d912ca0cb416d82fb11f125960348da3069e36da46cc33700d2153c6e885b111a6019c46c8d8492c70cdc0348d910a9f0cdc034835512ca359c4b2854f0426258c19b496ba0aa0e8a4b1c96b0206058c01d83d112c601d43a58ec718a73d7c256812892d701a40328d5f07ca35724b2c3d10a9e24ee385802900363d7c26583a51153193c44ec67f205d153e19b821311be01a4032854f1ab911d6034806722c23612239c59f08910cde03480630426325419b806900c622a465a806518e6040c49d8cb300c601a40328c73069632840e08067190a0d54647827505b6227407984731dea221c0458c7f034e314a239c06300d2037406c845508e6114423a8cb7196225942ec856d12c319e4817493b80c601a40328c73020622a465a81e5113b019c0348063190a019463980d9019600947b48cb706aa0d2c0e18c8f194232cc13a80f305b611544438ef518fe226444e896b031d22d637c830491530f4445484ad00d2018c2598f5f194d22a6031806900ca31cc0b2811d12c224ec62980cb003622a405b80b518ca1a0c45a4c6580d2018c21f8cb307be329a454c06300d2019463981650a2e047445488ab0b56410a49dc06300d20194639810318ca31fc0dd8f911275319601f806300d20194639810300ce321406c802503223a940cc81270eda1dc43bb87591ffe052c65080bf0636027c645825318c9258628b806900ca415449b850d0b62171409e8917927214dc49e43378426018c034806518e60f4426e8cb3066e32d427083df196e245c653493b807e066c0934917823a037406c89611ebd1956014801b0b46355a19bc06300d232cc48b821300ca31cc0818c9507a222e40a281430bde17c42f58cb70e161ca4644845500ce01a40318c8518e20cdc13a82811b590cde68d806700d2018c64280db00b2009c0638ee90f1e1f3c3d1893b1916093c18786570caa32c465c914b066e31fc18d8ca09a3701a4031808f0122322c32b8cb098e301a403180f318cb0d54647493b83da09ec1e8893b0439247e021914c922f018c0348c9509ba018c03483d1122e32d4186855e920701a40318c648427240c48f806900c6084c632cc9519260f4c64c4c6180ca018c63883d318ed084e48f890305a6018c1098c649207346c1f08c611a560b4c4814d2b9a360f846954d1b98c2247c0348dc305a6346a6cac87b0e09364e2df88330f0134ae48f806911f531861ed83d7123e347c1ed83d7123e0b4c6e3491f87a200a400d83a5123e00a400d83d1074e132c630867b1169348e03480650da61b3428a4d118b662542630c91f00d2018c63084cf18ba34441ed8d128b831e0441985c09a431b9437f491f9a4a0b4c48f4c6387a2245a48fc069123e318c69183e51a41318e1ee83db1a55247e0348063123e318a692c0691a4a) (ReplayFast.packedGroup 6 0x151c821523180ae3e52917c67f089948b62518603236948ae251908a9f7f1ccc7df52299e16121a913c7d50ea936564238d94a44b14d428e89da96b70e241c38b5aa4470e1c5ae4e0587120e1c5aa47ad90961eb47025221818e20bc2df521f97fa16245e9521d8b1e161c5e4521b8fde212241cc845107143862a490429c0f16cc2c3852521c2381a90cc0531ead485e6028f1317e948563de884aa4272194354521184221872907c03509550b860a287c505c143e62d5818721f1483679683a49033125c2d988191e252da61c488a516bf459430945218a422d7c29289b48a7314e45b4851f1371482e06885daa03b1b9480e51f9a3f2178a41ac8350bc5482625183bb06f9481e1088d36a40b11f415186a884b308d412c520385461a9a900c4a30db147fe23e8cb1854632c28fec401088547ee0b78216a2d310048b449cd9d8e1f8229cc51b0a66276a290c5210a7227328fcc83d10d547de23e847916c947d68f691f380a206da8f8c4970b6639ca8f7c47d1cd51cde39b87d7071d217e249885ea3db06dc07b80b8a3d7008401a83a2a3d32d4c2c88b60a3cf14b42988535137147965e9853716cd478e5e9853b13b1095e1518256a3c31bd42ec84fd08de18f28efc40b0885477623385daa3b7472c18f50398b0e40e28ecc6e70dc62c928ebc15b05f540e678985b32071475614380f9056d474e1908323012e472a8e8c9a30a4a2b5a8e7c095012e0c8a8e6c0d10ba9472e16582cd006d3fce04a8ff2a12f024484b51c981c6034415b51c7863e196c36c51c58932152426951c388da0f1a413c16f0ad5206641388191ce5459e24c9166816b013405a51c1892e159a8dfc5b31625459e2a4916697f71bdc30286d894af46fc5fd858d14ad46fe2c3859314a146f633f85a9205d3c1636d8f04a3771b5418f51b986fe13628dbc59d0936134c82a836d00aa0e928dac6f50db146ce8d985910b2628ba8d9cba10b3229528d8d1b1174e166452c51b18b22164c51b51af981a16445d751ad8b3a126c02b805309b142f65e4858b17152f1634090bc947328e42c3858d147528e65e28593147146ae33a8854a243448442451a78b2e469a74dc5ad1d3546a62c48595172d469e2c4858f149946962c48595173d468e02b83a6a3430e24828519f81ee02d28cec5a50be546168c28848a33717dc3718e1aa3331bdc18051978942252a875c6df21d546560a288130f0e05aa8c9c6f50782142a8c8c6e30e01463e02780bc9b5b16846d64b738c7e19145b9518d8a3a14b45f24431813a10c28c5c2c506720c8212dc7bb04b528a68c5918d1452164451d518d8b2616645c0518b8b2a163c2cb8a2ca313013c05b5187948616645c45185902212f28c1c4690d714606254818d0af9416e82d84bc9817302c28c8beca2ff0c7c0e881909aaf355c286517d8dde18f28bcc6f50c7939a62f28e690dfd39ee73d856aa2ef12042f351758412248281cc825207145ce3369158a05714b48158704a2db128c01b516982de3c02815c5ad10ea202c81551678de2142a8b2c8111091387e70f8f00a2bb073c0888190a2b321548a6c8750e09452e10882e2936f14bc4db5143806e0b3488cc4a50db1440e8288874a20303cc7944dc99b92326a86fc1210e05435e7348704a1ab18f432183c6a1a7015c22650cd87361132863c1c701c942f61598964a15b19b439050a390ea1bfa84cc4810d5126de2958519136d41e629189cc9ef303c47bc4ffd80ae3ff2767c1bd1d9d1ec60de87b0854f03ac1534129808604a239cc0f10e7140de07d8f548f3719dc3cd503188aa433231bc46d0c6d224622b8890911f03bc4474c6186523182809c5892205402e0df914a9f77167c7dd500188c243527cfc0ed1f3d3f5e14590c69f93073486b4f9181da3f5a11bc27d046d3dae22c8888910700e44414f5f8b4644626d7c5a11b5d3c9602b8c7692c711444b148d583a6235235bc1d30d6d23462d688d09d4707240ad4e978222457273cc58f20f138962d090369c3b0444800486181d22182706c6db1c491536396854c9bfb074c7064de9851e38726d8c619041d36be0c3857e9b5b061c2be86d70649365e2378d91852603926b3c46b09e235e26b2c47d0bc5357e2a885f29abb07bc1114d5b858a0bf26abc94b1ee934ae2a384d29a4b19d483d4d1b851208a2094c4b3025132e60f78226996f428c3314cb18d52429c3824caf81de083a650c6d70601323e3a48076842f0afc190420f841e085a646c46f03b21762645c1ed22852d0e5258329168532262d184d494ef0e241c38a7697b72f6c1c48bb2990f13f47514c8581ea402a63fc0471c6131de12f8c7183e20812632c49b0af9318e07684571cbd31862c68e9698a7181401b49678b1e14b487449658e661ae24b1c361083e100a4a2c325068d24ee314915491ab119c46a493982223b0248bc67b0c0e1044330437b857a0dea481c289044923ee1ef842b008203b4229835f11f6456c3f087e30fb220041c6852f090d23ee1ef842b008203b428f8525071a40c424348f98a3e14942948bd091bf406c0f448db8ce6183232ac6551272148c49b46558a5a14744a244758ce6386a19bc61922b108260328337041211d432a83dd07b6359232ac06500c631e41ec8c7688eb082423a833707a224ec0328c6107ae0f6c6ad42138b52)) (q (ReplayFast.packedGroup 6 0x88a9c4c04d01794e1e07d81e8a58b4b1401b52cd88de4b32909d2130c254e162098daea55f074c957538389424a62639c05b00ba018463953818b36169c0c8515786c210148ab838e81eb011407a537fa21e168c2a2805509a54df63738700a6f719f41228323063e1b5408b86b70ccd49563009254a6f316ac26c4d2b893234aa9bbc693201936c62308db0a6eb03a403c53738b52136a9b8c6df0b2e21529b7c0230105429e85386a8a24f449c0724d35845a34d29b6c229044a0bbc3a2536b805e0e929b4c039013d4d9e083814aa6cb041c0bc53638d3a092433150e3a1c6093a7b9c1d106363dca9b0c467229d4d7e0fb8f48a6bb158c0c8535b86e20e929acd0e31cdd4d5e37e864ea6ab189436c535389c614fa9a8c03900ed4d2e00f934aa69f074c0c7534d83ae057a9a5c03307494d266c282db1b6d4d1e3ee875ea68b07dc1478222a5470444951534388ca0dcc1e753419eae4cfe15e830700a60b5299ec011002e394a99dc4630d210b8e02e805f05c54ce62099016a66f04240ae5335852e08a2999c1d502bd4cc62e385f2a65f16cc82b532d88a21222995c59322454ca615f86d8a64f168c3988d5ea64b165c09084bca1d319b436e90e90d7a1aec3a05323826a3a52990ce1d0a294c7e2d083aaa63b119c20d4acb8dae1b442874999959626742968998a6372b3c572852f13452b2e29d853515954c6633d9074a62f16a42265315a3061a5433053138d2a198a988c4190af54c3e2528510a61b0c1c74a530b86522152984c057253d228619488a0a60f1a048174caf84ea32ba982c1c7031d3d2e0798f4aa60706ac0c8476580b61d92980c6311fb54bfe0e184e12539456e22f915aa5fb114c271915aa5f711641b283b283ff093c0ff8660a5f3044435b508f8076423a97bc3530e513e3e0e18f8ea5eb0d7c1ea84b3071931962ce8c64a5e703bc03c52f18e9e01da977c60120494bb6761821ca5d7061c36b83209ba7374c2728d4aa5d3350c2728db6a5cf164442a52e58df22542971cdc10c3236da6b2c5911ac93c4e0b88f129cd3163c2968e68a14f429c38052e18cea365264acc830c32325296fd0770c3d4b761fb84d8a5671bdc8b150258cfa409239cc4530e714aa62d092a8a4ab19e495950078166401a8d3c5a124a928e68d38a389f7719ec7dd525f8b42497a832c59d20c942de0848ea29fbb00d485b4e038dba380a76ec05d1db93f062288fdc923b097c7e0444780ba2472222c4470e4e111296dc3e1007a01da462c08d11894b660248e8ea3571b748d552d785620ab407252d58b161cf2969c8430c254b4602a83a2a59f0b0c16a48238b1a124c09084b710463182966c28d2185345668a8c9b02c6352a6f4c6631bd218f2965c0930132112a964c5112522143a963c15506014b16163927ea5871b3c368811aa58302a422440f581ea02e22e7c5a10b9d47a636a86cd05fd173e93385810b9e074c0724b55a3d2163c2ca8b54a57f071c75252bd85923a9295dc0370306474a95cc4a306f9480637c9200a56f0af484552a78d2e4a9c35c51d1a3a22b9295ac70f0e222d12959c6930cc5446637a911897a3025404b832497134acc5e8859117114ace2c78595174934466888bd30b2a2e9a94fc099253d4ac62ec88d5255f076419052ad830604ac0db52ab858e44ca954c12b030a06da92fc18524bd44ce2509132a54f0a1c1468662a54b0a1c127408180960202951c1cf02b53e7e0208f9ea5430afc16a4db38696085a6ccc5d9129532fe65f8d99045a36ca94fc36d006d4a76081814aa5370a641a349ab8a5a26aa94cc37908354a5e18082fd03aa056a94acc9b1b4e08b46c55247819a491a949c295044947768ee8580a52311ac1e451598db64562947c2bd22654a3620784429cc7398c17d528b8ac2143268cc5ad0822110a0c0c1810af926de4db8d18a5131bdc16386d8a50f00ec03b52858cee097290fc36b23cd487690e921ea5070c04940c1150db113ce27584f31c8d49fe37c9118a4fb04ac01b51e785820b0c01b42c7858e479a93dc2e70db149e627d84ef0db149de2509266a4eb2b9c56f85b315b1479e1648036a3cb0a5c1124d538d7e12d2688c58f0b222e2a651c9691a222572295c52b23ce479245acc8d0bb2174c0eb88b48a572df45f0852b182d26de6a98163194514864db8520a4e727ac2d989e4a4e31bec36c526f836a1ca288fc0b3223d49b63799268a4d7043408786d8a4d30b2417e50078b5a401a933c5a10af549960898510a4c71c2c6e3526183da1ec2607ca9d0422303a92fc4a90af949763378f069f870cec7e151a58b4e406a053c0a7056209ba85ed1a5217914ce00d802900c601a41d483fe8a6314cc298925b8a6a26fa299cb670a7a276228dd25b0a6626fc28d89e48a6714cc28f8b6aa4b72d9c5e1852713b1496628887090a15495e3738b28a4ab061c2c0525388ce17ca928cea707fd493e1b583caa49b05146a54e71892239c28b9c6dd22e544a64059128a42b485412e524b8e62169c39452498fe61ffa923c0d10bb949162d584d497cb27b42948be493bb148c29d89dca487148c5df52418dea1b64629c60318a52fee5fd8036a47f061c190523d8a5227d291dc53513e948e61cb84d8a46f126482184d90a8e48d602b83a5006a08126cacd950c1d4076291901ca467) (q (ReplayFast.packedGroup 6 0x3b5ca258cd10f9e331407083e507c2335c6678fdb1af2359c30a862909ba13e466c8cdb1982513473082832862231466681d1198522ae66a88ab08aa5122a2bccad28ab4b6c667544f87e63d529b7c807090d22ae66a8ed711561f3c66281b91c6e071c0e58c4b1986333404682810ec208b4794cccb06aa332276bc0f1282122ae30a944b19a222ac62583f52896334407080cd26de0f22455c6152896334466a87cf198a017c0dc80e128aa513c1e4905f06d6334c667809121563b5c79486a11156332aa2ac7cf198a0a040e58ccca89f1854a258cd101c2513c76b94479fb6333a76bd44719aa1f3c662805f037200f496d8ed70e9208443bb883f011a00346618149039e3302a27d44b07e23342a25d44f2895514e03b8009076951461e98fb69c5738ac625544f99aa114c3e78cc51c6e071c0e681cb1896330c66c8ccd01e21394443544d88be3344231845b19b6334c1b9893a9daf511c3e78cc500be06e476b808d1986073c0e887a719991f3ea268e370f9d3d2631882248f9f3d2466d8cc10f9e312a7a4c1ef1e91513606f8ccb05da3572a25c1c9198151260e68cd89e93037c7a44eb19d62312a730ce61288f07248524e61a84e016c0e481c7039a072c6608cc319b233343e78ccb198a511ca248285011a06e4070876b110e1f4c26e84e50d1e334430a8e608f9f332c02e87cf289303c466a47cf8396333414281cd19b2118c0e38cc3011a06e406f80c70ed61f3c3e994470d1e185411490e705ae0cc4663544786aa33243518cd4a88b004466383b90c2a439aa21c25f056d510616b8222a87f38d4625543d88da0f3aa1dc8070f0150e607f8f58a86f11441b08404a06340c466a5435853224ec236802f01c950ce30a8cd5051e331c047828919920a5c66d805d04e203cc22b86a32219216e66d86a308ae03cc30a827101c613741e0885b198201740e09431198a0a3c66393ff21b950c60e0805d05b61df47748ef50f46004c10e477d801a003c3be542f852a504c662485b8786216a880c6a322014a0608992809e6b3cd42ed542d82b23302a15c4dd09ca0582a14c50519b1509e22b8cd4a84b076432e93bda77a1772a11c3db19a95086047827d1dd1507e229845108ae33446698cdb0c524d0a846cf2d2119075e0eb815aa83b033c068869ea6bf09c4139827504f2331c662935f19b5506e1a48cca82c30584660541981e201e27c4c3db07b20f4c6258cd71c66333a42cd413198a07bc07987f10ffa21643f1883108c201841ed848d1f12185487390db198e0a5486e8ccd03823304113940385da332a7c4c3db08c221a479583b71f12334c2dc940319b10ba61748ccaa82f0fbc0434d7b811e35eaa0accd528275034a08ce371895503e30c84610fc61e8c1da8017066d50360798283045a0f6c6d8540b88a63352a04c0f319a9501e13a805f221924e649c8cca9d93000c0078ec8a80b0fbc04147a7998242943d341e3a5ee33340de81c11986330497c81e311a9500e229940510b21fc43f187fd076a3d2c1ae835f083a500c667540584f21a8c229868aa8074d842b98ffca80343dc6654f89802209e435180f308a601847c453ff90621a3a9fec29927ad43de7b78111198606f47a3c34b1999216e1428457078e0f2426e850509f2185466c8cd7038a1a3c818882f10b537be30c835f08c20ee265ecf470a29189e31390f6995b0fb449d43d787ae32b41ed8dee87af0f4c1eb8cbca7f73a549fcc05302714fde33a867315914fd629a853b17954fce27b84ed0db1140e27e85030e894fc67058b208c3f17dc30f531b93324c6a9f7c5090db14fb637c850e830316840c053eb8b5a110a68fd0ab1a3d349e9f58d27084a33529f5c42b083e334a9f4c63d0c954f9e02b83a89e2f03a478b532d883e4cb49f2c7ff27c71fcc202532d883e4cb29f0c0f107ca12347918076a7bf3c2c24453dd9dc2111c9edc01507654f6619281d1063d4f5e36a865b12894f562ec90f301c94f4e08b818ea747163c9d153d18e222cba2b6c4350ada4d829e7c5970b322e128dac49923694f3604c80971f4d4f2e23e85e6a793124428e84b6a0e7124c09084b692af1cc4839492b812e2f4436a9255223924a64ab892b0b0e24a24abc58b0b22255a9e3c55119114f162cd8728a78719f445950f58126025c87a4d0f82c6343a170c6ed05c10a9e01c82a6a783125c2b44fc5812e02547e253bf9f02214a9dec5db0b36160288ec0d701aa026404b911c9f03025c04a8f80a77712842c150698aaa41a29dcc68107554d3e01984a7202e4d3c2bd53b794a6164c5fe4241a76e09048ed53b7806e06348e953b5a542014c9c953b38cda1a9a9d8c2990cc54ebe2068660a75b445488353ab8206070c0a553a98aee38f27aec66d216510ce33984331eba184a9d3c18723154e9634290249e873d0c97d53a38b2227029d0c7df0fad4e7e07692fb084240529cec1c125394e6e07892daa277172c89d49d3979a14ec4e949ef8a5a14d44f753998a5a14d44f852f580864bd2939d27313e945e68bc83c10c9d4e5e33e93958c02198a9c9c245049a08129c8c5a9263148463759210a38f071c79d4dfd863a37f48e35265a4ca49629c7c4f11c894e3617e830103aa4a0c89b815aa4c7498c6f7538ba0a2428a178c6d90c7a1d141784f9780423e5a178c29505e2) (ReplayFast.packedGroup 6 0xf223b0d41519a2033c76f4337880e017c0888cc3011a0ba477487e30ed23b0c3e7876119a2186419b8e0f002e0b5c1dc84dd02bd1d8620381111986023417482d901c6045408980330ec20f4444947618ec21d9430a803d288d1e86a1394092822101c02f8111198602341748ee905b2038c01987cf0f42334430c940f1c1e0f7416b8f8519ad1e8628283cf078e18541e88760880f0b6407180cf0222330c08a81130066009401581bf037a33646668e431c6e3f5c14a8cdb1896332466287a119a2503466a42d98222330c08a81130066101c3e08cd105b206fc66c87a18a0a39441e742d9805600943e7840701ca427c3d08cdb28723324351845701ce5134662811119860234a0387c119a20b6466984070222330c046811305d200cc30a9343079213e473283d11fb60fd466b8cd9199e33544628c4a8f831e8466d89ff005600943e7840701ca513466282e901ce38dc84f8f891b62312a16cc7a119b6117401580250f9e101c07280e705b23334a268cc500be0444661808d02260ba408087c119a222240aa8e65068e336418781bf1da2402a444c7c119a21e8466d845d080227fc01580250f9e101c07280e705b23334a268cc50222330c08a82e9020200cc1e786151ca64ef466c47c18f42336ca268cc50c323f7a3d0c9ff005600943e7840701ca039c16c8ccd289a331402f81111986023408a811305d200cc7f08cd320021f0461686d90cb64f5c66382d702aa07b475d87a10f463bac3f98ee9047a05cc6f747c1880e400434f86a10f9e0444089811505b233347f08cd313fe00ac01280e501ce330c174810105f222241a3830f1cee332415587c10f16402c66c8507284940063e781110226045416c8ccd1fc2334c30a86331fbe33427f0c6590cba222436c4fdf93fe00ac01287cf080e0394073944d198a0ba422c8e37213e3e241078c4a9ca7017c04681bf1c1e031c16b878f1fc137be3008409287a0d9466849ff880e0b64666944d198a0454089803313fe334444983f5189608b434549ff85b23334a268cc51bde27fc66d4defa89a331420381150226189c34f86b1199208b4a08488985f22512203c2dd05b233342038ccb05d643da203c44f05b23334a268cc500be0444661808d05d21dac3fb888919b6101c2328cd113ff5054345d41b1991101e0888cc3011a0ba4227944d198a017c3b587f71112334c66d844f011a0ba402f876b0fee3ba43f187691062101c2b28cd908d6334466a861906ca1a2c1da847b0809101e2278033003e1024203836506c210746688ccf07da0e92444c44f08da11bc2348cd119b2222466942d9a89a331402f81111986023417481bd05b20b744ff844f08da11bc234876b19a2336466987f71113159444449ff85b20454089862705b20b740888cc3289a331408a8113006630b44ff8e5319a527fe01982d913fe30ac66882dd0222330c04682e9037a5134662805f02260454616876b0fee0d9402f87cf0812158c7ef86d90cb637ba7efc5070bb927fe16c82dd0222330c04682e9037a5134662805f0066044c08a8c2d0ed61fdc4ff878f020233647ef8cd30aca402c1888cc70cb61b64204836519a21424a1e4fdf9986394e02f865d1bdf49846634c2d985a336422f845b19a2334c63bd43d0cb24fba616cc2b28163342615c505287927fe16c82dd0222330c0de944d198a017c046811502260ba4063836919b23354229845119a2334c282863326850da622a8cd485b30b6416eced719a90b6666d8111198606f4a268cc500be02341748c2b185a516ca2f8769018e3ba4761882f0fc631dc26e8fdf19a218646f790010772333c1e8801706d20d9c729821d05ba0b640408ccb0d96312c43983dd00e61bfc66b870b13fd3f7e26e8111198606f428284f919b240c466b4c778222330c04682e9037a5134662805f28be1dac3fb8769106200cc63b8cd91fbe186466893430796334c1f68cd50aca258c6674fdf85d24cea63bd45f00663f7c668934d289a331430c805f0222330c04682e9037a1da4761801f05ae322c663941518ee3322a2fc1130222118c230845d19b233446698e652685516e3e7945b0dea1bdc0af545b822a044c30086d8a89b500ca2d463b8c6a18ec36c53558f9e057c37a935485d30ba466d944d0c565134138945d80620892174d44d04e200c41118285199a0ba4a26545b8062088aa2cd00b19a55096a1284a90bb95136662827519920a04a24c34f19993f867f0900aa7cb0d2c665522187a2178422a8ed7100e20cc243841d0a26158c2df8939838606fc0e28cc1198624e46664eb78f9e056a462c05b00d2178428b84551dae1f3c774883f0e9a1ff496d888d118a429420e809906e611942898563244213741e78eb702be188c00f84a925113ade02d85e11dae1f3c91084e103f7056c66041f9a892140c66c81f903f64fcc66b85e119b607dc663827f011e115c76b8035289a0f2498083d107ea333c625805b27ca424c25087450a12330485281c31d6e4b6a9f2c45719a6349c462836127c951362328668a89300d41e7934307965124669544b83de3312a24c46b19b2113c1f883f507da335c6258ccf215617841b093e511194bce22b82851dd13ac623086190769398611692f2918b3b5c6698d2708a2121a223c447076522ae15f83468f9f3ac445583d119aa))))) (q (q (q (ReplayFast.packedGroup 6 0x139402e82e905ba3bd4a10944486930cdc66282d705b233040e18031044e50cc111433785b233041a482db066e33321a4c0c119a20d2466d861905b233040e184e505d2040416e877d1de90cde19b868a86930cdc66482d91982070c0608cd109ca0ba408082dd18560d2477a4337866e50423bfc0c1282a334219bd40905b233040e180c119a21394174822d066e186466d877f1857023c0488cc70cba334a3bfc2d919820ba40e18ccb0182334427281010efe3bd219bd019267a0ee210dc3370435222677c8c4a866f222466d802500561f3c14682dd1e66222466d82d9198206ec04680c119a20174174844f08d211bc3b58cd319b233543f483368437222466d82d9198206ec04680c119a201741748cc9281231dc3b587e9043611a42378cd319b2335419bc36509ca3e241d9421b99920b646608337198a30ac16d8ccd05ae086c0b78033003e009401587cf185a0b6466087cf02de4b0c4448cdb1992086c61582d7066e331416d8ccd1b623364a0481bb05d2023402e8c770ec61e2c08087cf068e197418794589b6300ac0128033003e00c49fe83472396450ca12832498ef0b646608337198a30ac16d8ccd05ae332410d888919b605bc0608cd10066007c012802b0f9e1164669865d185b0d1c8e5894498570304668940b199250244448cdb05b233040dd808d0182334417481011dea137427284e319b2335c481c46f1f91086ea04888919b60cdc66282d91982030466882990526333466382db2816086a444c2dd0182334419b8cc511125054664488985b2330419b8cc511120d2666582db06923332444c0c119a2118416c8cc103760ba4046805d0ed61fa43b48ec3066e331430c81011dba383c10e9415002e33241da83d100e638aa19bc03111120cdca04890319910cde0b78889185600c4616828f052a331c6668337043530b6444945c9857030466882d9004a00ac01887cf089e118422f8cdb19b20a5c11580e50592046c25484a5248d222616e82d9198218543158cdb00ba0304668846103760ba4046876910621a4210dc2d9198202340dd82e900ba1da43e883308183086c0608cc482a30d2466440c185b233040a880c08eff0b6c7a3421b8c62086a31dccd508aa3362319c4570c52336a10dccd50066086c1e483d1079e0b64660802500563b5c31d8cd909e21dfc62590a50c6603140e081bb199a330c7eb8cc907da333c96d8753100e1f04244841d228a349a3e0c6a10d463eac66d46338066086c1e7863b19b213c416c877f1896429476b84dd198204040a586331caa115c3a7945719b51dfe019821b0f8118ee76b803304360f2416c8cc10386115431983f5189518ce019821b07920f441e784dd05b2330417481010c66052c7708e5500064bc2319c03304360f2416c88888437030416b82d9198200c4071822b198a054616d814da7ca3332060c2d919820ba408080330182113c235846519b2334c66a81c301223b5c77a84dd09c2335c0a683f107950536060846b19b20b64660844f0386335476b810105d2119466980911dea138466b84dd00ba1da476180d1003e18541df80831896332c318870b198a157c2ae8c8b043617bc24f8cc7045a13647928cc88183335401980c1079218541e382d905d23b5c3198cd909e2335c71b8c4b0c76053485283e519921dfc72a81511d861d3c6628077000e087231dc03301820f1c3198cd909e2335c16c82e9029a1dfc72a90a51d860f943a7876113fe3312319ced7006603041e48615078e129426e82d919820ba408081c308aa3bd4046877d1986331408b863a81830b643198e550e9e38dc62580c1198a05446648cd511121d86a0492db2602333a0a8c03102a20a243b040c19c6e312c3198e550e9e1dfc76183d105d227fc6158cc901820542615c2d907e20fb4852945519a921c6438807893ff08b47308871800e0852319c3d105b233046158ccd13fe02fc06281c30376054466c8cc3199238dc08b8119189621c4662822d029a18cc66a414d85b2330408084dd09e242940a6463382a2332417480330f9e0f3c30a86330436336c3d486a3100e3cd2438c29510e127fe16c8cc1020227fa615c2d9198204040e089ff829238dc625888987e242920a8c2d919820174174810100662224144828b050e33146668cc70382023c0a882dd1dd12226012802b0f9e3cca438c02b004a1f3c07282d9198200c40e181bb19b2330c80881170c7608923b0d42719b618e411241518ef61e8c0a88f7d1915101e77a833785ae089a16cc2e9020200cc0888113022a330c04682d9080e0cdc66d828d05320a4c14b8cc9199a331c66294090622017ca2d876119a230ac66c8c7719a6402c22d8ed08ec30b6419b8cdb052e33141468cc905d2017ca0484070222330c046876128161d8a3b0c2d9066e336c14c81110526330c6668cc706220a5c3b047a1845a50fa19bc40705b20444661808d022a044c174833719920a243d0888910e239446684871998a017c230887091130b6419b8cc90512331402f84070222330c04682e90f42517c438c2dd0ec51e860888cc305b20cdc664828b199a0a1c663831105121d8666281ed05d23faa19bc337198a332c089811500620bb49aa8226866f0b64067801f066e08b4a0a8c4b10e2334219bd40905b21e8466c8463066e1d8462547c187ea) (ReplayFast.packedGroup 6 0x78c6608fd9012a02646618cd3037e0d9466c8f1d066e1ecc3fa823d02e610220f1c0850f9e06ec0e18cc319b23eac35786ab0e5206a42b7819082c300b466281ed011e114c71b8c4b07b63ca413a822d2812016c04287cf107e3ba47c987490f46137403d8215028a07ea0a8c02d198a07b404784531c6e312c1ed8f2904ea08b4a04805b010a1f3c0a88ee91f261e8c26e8161042905462298e3718960f6c794802d198a09d411680850f9e07046608151042a1ea476987491cc200240ad84dd1fd905460e0877c805b3ca471b8c4b005a09c414b8cdb19aa115c351822719a221640a886150d1d054671b8c4b1e5250240168271052e336c1478cc719aa089c668815108ae023c66581e30e16192a113c15119aa00b414b8cdb01c63ca4a048e3718964c043188ccf20be18cc6694151805a09c41478cc703de335404780d500ce0214665822719a205443d0862f03f1089e71b8c4b0c6217740a78cd882a3333c71b8c4b199600b414b8cdb07a2335422b80e300b60eb41af83ff02a232e41768cc1044e1f8c1d984dd09ca3f2466c41519c6e312c02d80850f9e1854312886902a21f8c1138cc08f4f1fc434647a180ce021466581ef19720bbc0fcc2cf211900b666a8f291c6e312c0168cd108a6436c30a862b19b609e435188590d1d00b631881f90c621f3c236802c8eff333416d942c8efb0b5ca008cc082c30b5c16d81608ec30a1ca214751856639dc3a2c02700360812345c3db283118ce22e83e106c23e8499645dd87da333c1f88cd707a238dc62589391189140e3a28224886b50a466044078fe21efa1d7c0851d6d0ba622983d31e9d03066688cc504ea018476b844f01a202143e7941319b611a42378cd319b202441b28f8901821da441f8ee91d861d243f183b32856137c16b8cd710e2380462540c1810a1f3c0e18cc11c6e030462592fb0fce1fa4761875305d221c20fcc1f91e91053e3e7846b029e0a2407f802c829f0ebc2358cc9080e0f3c26e85050a06330485287610e921ddc0a742279dae0a541478297199a331c66d81c1011e4bca0a7c227044a0b5c14a814f03823332203c3af19ae0f9476b803506ba0dac1b98ccf19a611448f28cdb0d464cb21d7c3f121090cde1168275281202143e7874d0f4601ec4ff90a505d30b5c0ac42dd86d6502424686a3195a336a16cc22d04ea502402d86151d9218cc41f421b8ea61d443e18517045a09d4a04905f268613749108cd90a0a082c66687c10555082e66081c10f4d078e66b83dd1dc632e466682ed1982429427181c127b905460ad815909de13ec93d411986d632b2060c0850f9e3eca042c0c119a2502c66a83af0416336c615833719b20b740428119198a030466882d9198201741748025005638dc9668f89189633247c981510fce1fa4761875313fe050403d41518182334408c8cc51f1200ac012820b19b60cdc66c92cd19920ebc71b8c4b195e185416c8cc105d20174042815105ba30ac7c981c1199a3eac35587cf08de039410d8cc300664bec1d98cd306be15dc20d8ccf086a078a1d7c20b19b60464662833719b200940158e37259a312c1168cc88417082c664808505b2330408c8cc505ba0ba40608cd10c3250c4a24420b8182334408c9415198905460428119198a030466882d919820ba416e815119b61864a188ccd05163324a178cd482a3021408c8cc505b23304174810105320a4c6668cc703820b6c7a2408585ba030466882d91982138c66b84dd0232331419b8cd9010a07046668e371206312c66d8cd5281a1a2a042c119198a03046688085199a054414582991992505466d415189ba177416c8cc1023233141058ccb028a021466680c119a2138c66b805d05d23ba43a683af080e05441168888880f0464662821b19860b64660805d05d200c46bd8cc70636420485d82511d7233221d7c211075e01ec444420b8182334416c8cc109c6335c26e833719b2101c4818cda810b030466882d91982138c66b84dd0232331402e82e902020b6c2038cdb18563ba43b18edd0e9a1e8c3be83af076202144388888810b046466282d919820174080801f04161cec035808518951df616c8cc105d2040476e805d1dd21e8c3f18119198a03046688e0f043a005c1da80731111101e2038119198a030466882d91982017417486190bba3ba43f187a3282a08746648017076a33541ed80fd1895177619b8cd90436330c012802b0f9e024466984670aee491c0724407866e336410d8cc30f9e038c203809119a615dc2ee4407880e33240678119198a0b64660805d05d2007c77487a30efe336c1498cc70f423aea203c119198a030466882d919820174174828d050e336c6638619011e3afc64541198232101c16c8cc1052a33340e09432880f0cdc66c8119051e331c04782e905123324a0482d91982017414a8ccd03821dac3fb877d01c6040401887cf1e82101a3bec21b1986030466885630aee3dac66941198436330c08c8033003e009401580310446089431292888773119c9d443498bbe121a19bc031066e33141a4829528820cdc6628349052a0b6466081c301823344272821b1986046408b82e9020200c47c787810fd20b7477a808f012200446638cd307721854115865f05ee1b621a4cccd0182334408082d919820d247c787810fd21dec19b8cc50386)) (q (ReplayFast.packedGroup 6 0x48481942ed91f20bb429a853b17790cde4f789d285df026423390c085db23e45f488f90a5e2f02173cd491a26058c64c42e5838e4e1a155c2ab13e6275c28c89e285bb0b1495e42d99a2a0b64680816918d90b660b3816518b90aae1559225139d0aae2969078851f39742ed4275a3ca198a112c0df0449096e159835a844f0f5c1f08cb48437071c0f442158cf24d6c330420f865619dc04e859904b5082e3b88126840f1b34368824502a245a419241f789220e242ca84b483c71b3c09a937906fe184a0b0c01f025647b20a8c67d048a199a0a7cfbb072e053601b8609049a05262098fd281831a0c88f408588aa071441f406d85324312023c10b260500b60238fe28027115407684210aca05e43c9878f0fee1d6c20180090141003e9868ea8801b1a7c2348666800f1034002c67b2019000e01680ff19924d7c060802d01ce38dc625800328163344002909f283e11540038cd9198a13c4105814c800b00346648e37189608b4662800500050036001940b19a200b4068942719b618a43588e26800f502c6688e371896115422b8cd919b618e40a7400583de00b40678225284e335466d84530c723342001d3e5005a00340018e3718960014116944b000d001601680e71c6e312c02d80c1198233340e0800f1dd21e8c3bd883f0e9203440028ccf010a331416d89191c1e27fc0a48cd50c2a01b4009868b227e334426e8f82810b000c01680cf1ab9003e0018ccd0182330401680cf019602140478091001e331c66981f12612333c00380050e923b4c0a48d5d1989052616d8214800f00b40678e37189608b41118cc4800b00b471b8c4b03f6427a001cccd000633140028007199e02140478cc703ee0244669802d01964c220a3c5eb0771001e0168007001b03fc6644007800a0234661809119a6023c663802d213e00343ef802d019e439c8a98006801b38dc62583e1005a03443fe90e7199618ac31286f705ca336c36c8f4b0af2107494c4005818233040e0802d01ce033c71b8c4b00b63ba43f18cd5000a333c8a990db000f334430a82e8800b00b406580c9010a332c17282ef03de4232001c2d70182330466681c1005a039c0688e371896016c0018919045a332466a8007107e3ba476e87490f46001400992db00ee087466783db0c2a3f6c6684007805a33540608cc101ce38dc625808f001a331c0a48f251caa333c3a792da80070b5c0608cc1199a070401680e701a238dc62590a5213e03fc664822d028e05446678d7919a20f6c0038003001e3f947304151807a07ec1f087650e92003c7698214828f030410386f9057a0c12060c02d01fe0ebc0a38cd109f2335c71b8c4b01820f9466a40c1875e051c668850519b213e466b8e37189633240608cc5045a00b407383371002335422a85e1090e123416e90ab0d46333c6698cdb03f618a410d4147875e13740a387490fbe054466480c1198a09d471b8c4b045a3b4c0428cd508a60ecc00b821505ae3dba0a8ce372846312a0a3c0850f9e056471b8c4b19920304662822d075e137401680e70196032404282d70df2051c66c84ff09ea335c1ee8079007a078c723908d199d051e13a8e37189608b4016845f213e3e2434589ff00123fb43d440c1810a1f3ca01815880f718541db402d818233440b0802d08d624e466c402d82c233540608cd100d200b46628f291c6e312c3e78227198207040dd81c3199a330c66c9095012a390c6638cdb0d4601ec0a8888e80f703046688e3718963ca40168cc5045a05841138cc1038233343e78069212a331c107807b0e923b4c75d81471325089e10783ae80f7083c66a80c119a238dc6258f29005a3314116940903f601ec66783d106d60f1a107c14d02c2030466881c1038a10d20b0ccd502c2030466880691e5200b466282751c6e312c1169409010a1f3c1138cc7041e333c01e83e103f61d943a48091001e3b4c669821508ca0b5c84a877e841f089c663809719aa05840608cd100d23ca40168cc504ea38dc625822d2812016c3e7836b041e3ba40488cd308ca42540728ccd05260a3c30a885b1d920f44722428f818233440488cd308ca3f6a107c227198e025c66a80c119a201a479487cf041e0a3c1e4909501ca0f1c666829310b50a3e794802d198a09d4a048e371896016c0608cd108ca334c116846b19b2433c3df8cd508da336c35182aa844f33540b080c119a23ca40168cc504ea38dc625822d2812016c0478d7b21ba3ba430a88310e9a07ec667836b041e455477b8cda841f38dc6258f29005a33141168cd50e9a07ec66780c119a20f441f5833683f700f41f0941883c702143e7815905ce332a0b0ccd506d23364794802d198a09d4a048e37189608b40b081e3041633340608cd100d2115c2288cdb19a6026472141e38c7603046688d6709e2333c66a8e37189600f406280c119a23ca40168cc5045a11441f0941919a61d2416c934282c3030466880850f9e056c282863a82a30b5c04287cf028250b2060ccd5075a3ca40168cc504ea38dc625822d28121f3ca0680c107b6114c66d820f0c2a05446638097052603940328cc102c2225c003c05b107e3ba43b28f930e921e8c003807b028a08520b0c1c103c633320a8c02d198a38dc6258f29045a09d4229940907b6083c30a940d19b60eb4060808503da0544666829902c2) (q (ReplayFast.packedGroup 6 0x3f027e7c0fd05cd3ed60bb92a1053a3ed40f890b91cde033c06f81e90e6a0d6a7e0d00305a93ed667a8d1302ee4a846ce8fb5033635d4982811705a93ed612980eb1a2600fc6a481031d97027c3ac8771024a38dc1734e5782ee013c8cf41779c6e05da6efd3d3032a03642cf840f23cd1dce1c98dea87c7395c65541779f6a0b9c16a82c30dae3a540cc8d1303ca076c0ac8d49020605dc6ba8095034e33d401f81250eda1dc43b987770eb21d3c71b8c991f8203a47e78eb7013e36ec1f18251273a377c7d084dd26f215620bbc1771c6e32620bbcd1302063a540cc803b024a1db43b987770f121d3c7e78dbb1d9605dc6c493451b393f3e1a78da500ea3aac6c44fa183e6015c10243e387c63e8402b8dc69f8333d464c80e91a2600fc0cc83d11ede32646898d4905ce040c3b74fb585aa3a541618f6e9f670b0c27c8ea29f430f741f18dd113a6371a79ec08f04e63ba2458c8b11e7a4bea7c9c595071246142ee4aed9f262eb433b8aec9f2719d43398ac69f1f104c0024f8991ae18f27c2c6850d2d208e29788229f071b7433688709efb074c0c94f6b88fa1aa27a7c52d18cd3d3616380370c1244da7a5c01d26d53d2652c852d1489340e234841a98bf317c0b38d029e8f19bc3368bae9e8b08fc3324f4182aa046a79ac0571e993cce24c906e80f30f4403c4f29948a164c5e94f258daa140a541ca830cda2a1213ec28104fa35f249cc9390b01065608b81949e0b1b9c5894ef78b523f2a376c6ed16552f8e3728be2998b19cc6624ef58b1241ca207c40f269d187e371861e9dc7166c9984edf88ae3d2a76bc679262922c622c88b09da7107ca1b47a38e661e8a768c45328a13b262ef82209d8709848ea4e8b84ca3a2a75fc5a924713aee2d490689d7318149b14eb781d24d42747c03926e939de0b292fe9ccb137c8ad4e618b3a409a3bec1b10ef91e4e0d287929ca719e49bb41cf89324dfa0cbc1cf032d38ae0178fdc86f71be41bd4e2180c64b62709c4a123c1383e23392b08b9f12842e74e0185924a0a45ac46f116937de33b91fe9bdf1bbc86a4ded889e3f025b4c67316d137ae2cf928c9b6319e49534d938b3e477a6c8cd93253935ee330866708da36426aec0f71aa9237607b88dc9967014c7474cab83764d9a653c25326d10d461a8872899431b3c65043d7838a4432113c22707ae0f741ec83d51955089e1138ca707c60f7c6594ca79bd60f946534227844e37b244dc89b1ba13566398919c9a430fec4684295852a08a2656c5f70a3a32b268ac591071214b49c54d018a76435c74e4cfba2061c1266dc591279533662fb89ff22ca177266accd50bcd335e3408ff099ab417441d47378bee17fc39b4cd3828a12d2668c3f11275333e2d58d2a995b32b46524233842208ca666c6e51cd1332e0e6828e8c6719bc3194cc98aa6056c08481151911331e8548700998b16548d043698dbe0da2661c1450a3e341a660c3c10dea12642854cb78bee484265ac32b0ce21cf2657c529249932b68b2860c9953051466e4227844e37da63bc49b235a3e5212dc73304b5095e338825698bb210c405860f0e3643f2625cc0502e22992616cda119f6094c6d54c2b8dea14423ddce6302b106062e7841701ca17440c0425d865602742cc87bb04b92fee9c186d88a732f0c29a89e48a4f199c33082930d3d1486290853916c2273c2938bbc92eb01544ba4bc18a22042492c450385fe0c0414a850296cb19ec710486f8e220aec4374b5b894240ea55ac72f061a338a53dc453091129e6020838d268e028253bc5231a4127fe28c81f693e7358c7d349ef89760e2491149e396b62d941c28b868d671244372903c8d5b1acc35687288c5718ac99a494ba7da252c0aa90b093af0cac1948ab493a701a490f49938dbe416a32ac2ed0caa22da49cc18f032a074c2bd49199956108465448c599be3562447c88f118a2a0a47cc0ed0072405479548d79fde0f1a010c021006204e2462ca79111e0e0c53d4897826204ac629488f94ee29e2444c4130d2e39b423986d500a23eb2438c711261521a628983fe90b70414847468b8d16114c8b8485980a6013c0db423783da3f3c11b47cf821e45b23e1c67d20e91f0615e92b717f51efe3958e9e8f471a0445647a1821606423c9c10b0eff071c0c8477d81ee1d9602680b68e170b0c0ae46a78e62418234bc67b11ad1a3e01a824f0526245a31dd2150c1d18e638883291e0918ce23e86a48c6319fc3988e128c5f1a5c7da45dd8712236a109c39f042515e63608e1a8adf180401180210c7a088c9a280e3196d14f6392844c886b0af4824820302aa00da110c43504422ff225ac70502d61e1443e42218dc21b945f186e7162e1b8c6018bff057a27ac91586bd0dfa2a5c110860122f218f432083ad16da14f40398579070e15bc25a45798c2221243f783e884431b8c60189eb0c4a2ffc3738b170dc6300c11082bd12be1b945f1895d0d7a44dc93f8bc9006e14d410192e115bd15be24c8bc8886b10d45fe44b586fe0e1c5e4854520dd10d63718c03086a1a4c60244358d0a2a5c3738b17057a1b945f186e31806180489b8bc9096a49fc4f585350e0a21ec3a184350d4e0a8c56f87350cfa1ca42d393fa896b1b9c1838b16886b19b45ff4409857a0c1c986921905f90da62cb8368875f0f042a5850c86d3) (ReplayFast.packedGroup 6 0x1bc65142339172016401489690036009c4c286e7127e39a42d88e2512ba1c0c08e92a1057e0d5c394834b063e099c102406f80ce018c0c390851b660d3c94a4059917224fc014898500b225a42c7853b120e01bc2f2902d02470474986406f80d2019c03285b100de420437c904b06962262037c06900ca156c4a883071ba5016601489690b1e261429d86db0dce382c734887510f621cc43e880b0f561f1441e85e708aa243438882bb0662048c119805900dd08ce0a081c50e8d048e4b4858f00d2018c2ad895107fe0dfc6524059913e0f4402c849320262294365811f02460d8c11990a512fe25bc24285fb1d9908ce1b185ff0e6e11fc766406f89ba227c22a85b100d2019402c895d0b8612844178515018e1bd403780f3046625da3a2c67d0cc514ce1a6872886630aec106832f05bd00a639a80290e8a32ec34089570b4a17bc299402980520c1c01492b30c8d00a60148906833b14d40908f92831f0a8c85340db8b0a21c2014c8b9005216c406d85170a9615444c286e71c1621cc40a89511ce224fa06dc0db0052032c034806303ca175c1ff837f20f224544a789470dce1c0470c90c481b7036c0328063028a063c06d852912fa0d54294851f127a05140ce82d302d2316c1168d0a833b1cd42d187290cd601940318c2918d60a8c47482d31f361a0c4b68fb520aa079462c8c4d125e0dfc461819d118d00a606d8735005242841988927129d230603280631a6a31e2198d0a100ca018c4a88529028a063e63c83551a6900a606d85170a96154419886e71c1621d443b880b0052253449b86db0e6a036401281e51182165c0908ef5207a250c24786c30b3615f465a8729031e239c1a58267203d00a628b8e0b10ea202c2a8854b0e6a05141fb81e5005222f6394801b004e12e633e82048053037406580650052006c2cd85a5083622f405b88c48663152c06d894f028a154449e806700ca009400d84b9066207944638139024233f225cc551127a0194031802500360794463813902423162198c551127a0194116835505a633fc0f28121118d036e06d80cb00ce019403183310a9622e42f584b9129e05146998c6d045a34f415b826907ee3f0466e8d491a8a10ac49744b98a2e382c43a880b0aa2152c1e880db0196019c0328063097205146998c6d045a0fdc69e81e51a92351415b82691f82337421588bc897321f43c288751016177c0348065126e431c7f590cf0972351c16d8d50a19f05040b54feb8242079446044b98bbe009400d84b91fd6345a6a8cd51069e4582863c06900ce01940318d331b0a320c6c6814102c612e622f84b8866322e44c2873500ca018c012801b05b20cc40f281390b461ca448a937d10ea210c0348063128e43141bf83fea18b205c33e88e6922b245432343318036019403182d9004a079439a81390b461ca40348067004e05146998c6d045a0cc413582049fd7079409c4d07908a1e62652c51f1949330e03280250036051409081391a0d249e0f288c700ca009400d8d5f127a22dc09c8121198524962cd86a6917b24944938feb117941362ce904ca1831c9435c4d3580ce019469a8d3ea163114c1d950ab8ac6106a25ccc670b7e20b43f18fb70766125425c50a99fd622ea852c9210c8225da84fc1351fd9425633e8728a11f1c3c96a48c38b32162c4614d0d88ee3b32685c06900ca343467f84e31a1534563398d1491eb23d47345085857e48fa840c06900ce0194650904aa0f319ec2995073826a44949bc4d5180d2019c0328d50a0d31bbc3864d51a692354282ec7310d71357e2d18d5ea0b7168c2f950338aae04f265fc06700c632fa818c58d10e1409e8ab8f008bfb17f439b501980aa47ca18ec6d9063a438a47ac6e50dce23d280ac3270652285a808c66b2001402e02b8ff6a0031984333829321c53ffe07183469fdb16ac26d4feb8b2e04849e44fe588422182223c095218d00469ee8011088d0b762bb82dc9fc715cc233929885bb0b7418f8ea49c2302547088d610f413f8623083b69fbf1be4288891b0dae0bb27eec6dd0dbe2f5a782c6e51e093c2e2288421090e3c2c0514fcf8dfa0aaa7dac5510b46136a3e6ce0909b10bb690092c485570bb415543319f6a369a0bdc1bd06620c443e6878b02f5358636c8ce189523382199c0f30d460cca670c4a7006d337e1bc92b6918b337c4628ce1085635827e0c6831c5d3ed66d184e31a793dfe22b86a309193c660e685f29d9713247204e5782a211a4812427b8e222d420f6c1ed04f608e26efc67d0c12090c3314d0f9a1e32426d2c2451ec5365e04b8d969b3b023478c4d1389c232aa18cc1d106324f4a2e8c5b316d50a5e0c485d120d909b68c385970b2a28d211bc607083219a20bbc457220101d65f0852f182d003e16a82c31d2a3dbc0bb92a11a263524007809301ee3b2c6d28e9505aa013c72b91890daa07cc128826504da377c6ce8d751ea632641738075046e362411182970cc501d61398dbb1d5636240f680751efe1d22765c00f02ee3bba007cd1319ea00fc6a4810302ee4a84007825105aa0b0c9828d7503363ed46d280eb1d953ed60bb92a1001e0b5416193051aea3a541288d4904be3aa47e78d9d1b120d3c11b8dba801f344c67a803f1a92040c0bb8fb51b4a003c6c48fcf069e36ec7ff87791d8e04940cd8d75038e)))) (q (q (ReplayFast.packedGroup 6 0xe7c1d58b7d0a560c2a1cfc70f16da02f406c8e6d06fe104c7298b790b3e2d9c5bb86790e2a1c4c8298b6b195a17fa0d0c01b2672063481d84130cf20c6c4f986651c860294239414f848a46ec0a840d996ce2ddc5ae87150d861b0406c8a270bba212440889ef024226fa0a6c09d1865036605e86790e1e2db498f924b0a5615843a340bd8e1e2db406c849b029a248c9e88b77017a104c81d933921f205bc0c6937b144e053c04d81a1113208240268212829f006c0a7839f1f7502f65bd8b5d08fe2dc423e851b0aea2d743878b6d01b2167424d814d27a24dec5138abb013a30dc05e88fd009a13622bac70f16da053484293d08a3711fc5ae8b7b16e211f43878b6d01b2167424d93d1230215ec6328c49236e062c396864e88ff006c5ae870f16da03642ce849b029a248c9e8851b0b9217145b5847f26f6289c55d809d0aea154c8318cc9236e134c2c08f9711fa01540c68c39185e00dc271836b186915d65ae93d10e1e2db40a680d90a3611fc513937b157602745bb91fb03432dec3878b6d01b2167424d87150e261b0438b87370a2e4154269811d06fe0684683860c88ff061c87c847f0cae0c8a28dc70f16da03642ce814d12464f448c0901f235a175206cc51b029a1c3c5b693d101b21c0c32a8575042d19569e8870f16da146c06c8b7b16ee1c0c32a814d08261e6c9bd88990d9a4ce433d901f1bfa222244cd33908263f4c34b824b063a11bc377869e8f374bac8d3465596fa14ac32a47038cf61c3c5b684130b3e248c9e8918120761b4c7e9824d097239b402884728bff41645be447f8bda45aa0a6c70f16da4f442ff889909360534147c7c706364ce20a6c70f16da22642ce849b0bfe07640a68b710e062dec49193d116ba11f414791b720aa134c87c8581023a01541bf8a2702de0634104879b08fd0a3e3878b6d27a215242ed841721f20a3a44fc46f1ecd22662ff81d9029a1c3c5b693d101b2167c209867b0f8e0c6c2c08f670d9e11bc44447c78cf6104c0a486650c023eaa2ffc14d16e21c0c5bd870f16da4f4411b8b5d08fa31242ff859d18ca39848c0818b236e1cb62a48b6b1c8a056c62384e5187517fe0a693d10e1e2db411b80d888ff054455d4237a0764e1436985fe81b32ddc5b38b7116f62d741d080d8829b1c0c3878b6d12464f442cd847f0a36126c2a9906309a601540a6836d21f2160418c831b1e5a08dc3778faa8a371c3c5b6847f0b8a1c0c28d872c8e8f2ddc5b38b5d07420e24622472d96ce1c3c5b685c516d61cb4360813d16ba04fc5bb447f8e1e2db42cd87030e5a11fc2a985f288ff1c0c5b393d10e1e2db4396847f144e166c82c813d0cfa2d745bb83a115760e2404e918f18651c0e5be87030f8e1d1c3818b7d0e1e2db42e28b6b0a5226fa3e3cb710a7626fa3a3c7030a2e1c3c5b6874716ce126c730903b236d1d1e381925b16f91cde32a8b7c8e072df45bd8b770cab1c5438b90e881b311f406c45ff8b3e104c0a48f730afd175612684b980363384988803688ff36bc8b586571b59053600d83a5267206340a6430b8e261b0489c8e9885b3082436c4267a1fe082600d8d6283ef04840cf413f8bba45940fb413d8cf63a0a06ec5231cd503661c48c4281970e5c3e340678a121bdc1e74065803604c493e40298212056a013d28102b5009648c8c50803700a41868209124200a463480250052006c0138557206600a43978ce3194600a439780d9019607a42d088bc804f00a43978ce30c86019c8bd8d8a804b45d401380251171009e0148c69120d00960a280290c8625dc470806700ca0c2a00dc01b0a2e00a409e85b121420094397870d0da20b544b480d9019622e4297852503d204d449b4025861a00a200dc029061a145c014872f004a006c013870d0da2079416a81390b4612e4394406f86be0e32034c52919a5018e35d86c3207900a601488e080b319cc8474029a2ea22e4031806f005225a40348a7710ea202c29184dd00b2037409f855b04ce23dc47985a12151099e03281451a960d54460413f81b2032c46940dd94ee21f441e8873102a148c2d984971d3a39cc66688bb0b5623ca031c06f09ba01a402c802912d2037406c806700ca018c45b8905028a04fc4ad85d50b6631ec6a68d37045a08ce1aa8d40827f25a445b852509ba16742d0893d0ab6330c463406f930a01a402c8585005225a40658025003622e44a889070a761b9c706887510fa202c412883d027e16c48508547127e08cc4ae859f0b4202dc498813900de232a119c53b1dea232c2d6893116d225ba09fc53b0b0a39ac74e88cb0b5a16ac2d08931127e257424988a5083e159a037c1210bce445c0014069860e458c9728985060e4acc9868059005225a4291811d12ee3a6443a880b1cf224fc26684d100d10166037805900520364065823300de099c02c802901b2032c032806306fe0e641fb847f027e0b6223fc8b7115e229c33988a30dce42ca1b1d2d310e9099e95989610c8d08ce83981e880d301a403183fe80df006c013820506ae425202cc02901b2032c0f4802900b201bc11980dd01b20d8c13385d886c7348c483806700ca0c1c650928e846701bc02c802901ba036432a855b0bb608cc6518267a74e241a119ccbf06aa3792037c02912d208cc03782d7130a23d449f406f805208cc2ad865500b2) (ReplayFast.packedGroup 6 0x18f27ebc2d32372184a7e1cbd90b1e30327c4d3b70b0e163452c4f738b0e164c5274b159436163458a42138582314c10988b89d5b0e741ca8c530f364f1a738c4d31442136a559c3c10dea12645e090469443127462945ff86fe17fa50aca1514420cac5594a15864e0ca450a4a3d959a0cac51e4be5928e32ba4eec9dd17c932b62d58eac9517152c7384a7f995a2a2c2c88a7e9b8f0e644a84c8982ba4cdc24f8c889983151c6604daf9b8e16646d74e71894217148c9440b8b3e1a0c2268443016202ac2058e709e6712847994e71917609026d6c5871459345673893cf1a2929066d68a409e9b2c142cc8a1a9e670f0437a932127752c4637286e7162129065c3859914813c9e2a390469e3f0e7402984da9e1b085c80f817f049603920c5c18b1e1a15fc36b92ae9e1b062c2c04ecd8d023542700d1a91706162c5e34cfd9c0233f2652d18d19493ab609a923299e331246788ba09d332f6429a89fa9ce72f7429a8a0099fb33f451e4e71a79e28fa734c53b13f527469fa89d09c930cac55b41d18632074483582d49c8716ac70c4e2b826a41cc16a8e25873a0e5445c4e198dea0f042a38499178248ca585cbaf0b2a2f62581ce19160616545854e198b22163c5804e118dae4992706cb1d0a5a2c3a705c06511720b52704ce09148a165451b4e098b2e16645c54e018b2e165451743d788c60f5a6fec2d51bd33af49fc4dd3867a407a6bdc6c50c19282650485971af5312e6258b4e98d7443c63583c31781371e527858b145d36be2c68b969b5b165c2ca8a329b2f165c2c78a589273166c49c41899242062480b4d9387062eaa0ebc10903ad2f3e08491e8979b49ac09c4ba3815611224f6c9ed174616545e649d5a7322f3c29d89d4941329fc2cc8a089af716545034d6381be033415b4275a1ce09d26b0d343088935468c4826e9a83056c084930c9a6b16cc6084d239b26176a144c28926d934562ca8a3093db163c2c88b8493bf14ec29189de93a327b429689d09a1719cc9734d0782de434267fc0350046081267ec599170533d657a8327169933c62ca8bca99c342dc17d41ff83fe1992669c341199b0c1c12d4cc9a67e0812662c2bd1e19330e9a08cbf85d60c02659d27720124eea656c58f0b2a2a02654c0cd241532969218bca868b3af4255434386860d140724ca385fa0c041a18fd89147008c4514c7ba546085a175c2bd05d63c7c0ad4c53826e314a63cc5db03a61602052c59f08e615ec052892098d7073c1d28f328a7314e428e852913b127966358beb0a762792635c523247931a60f380e498b70c1c99149ef8e2227ba5f3cc5b17ce14a44f84c5b8a76148c4f04c59a7f600840aa892e98af17148cb4c558726110a12ec67704b9314e097803698a312441b44c4d825a00da624c5910b1e2e0a623c2770109311649087c0988704241804b539c024a5a47ec4a311f905d60ba8b52987722ec46d4c39908642d261bc2bf040640fc0c1874696fb0e24309452b8a562df261ac203006d30ce0e58ead03d12cbe2d18b2e96c315147994b2f8a8a17ca4c2c59b203514ae57f86e70c9e2d8405e8b2f16ee289c4c2852b18522dc42c98f070e6619cc77b8b5c9853168c353452b944e2ddc37387330db62d9c2cb8c290a561bfc31c88750cd619cc4058b5d1d062db423fc49308fd30a65b38b7724b6289c5b386e72146165c40589bf024212f41c4863116b92d863278b6116f31ccc4b44b618c9e4eb40f28aff0dce02f45978b7716ce14ac5b8858f0dfe21d44f78abb14ef076c0f089f38c5e2f124f7c327235526165978329144d17fe2d685fe92ff1a6c34e80e48e6f1cdc806497d8dba3922449cfef11251eb63d68d2492ef0ad435c496f813a32a24b6c5931e0d25a62d5906092bb126447e495b8236084c01b495189b2253e24f849d129b080c4a5c201006d251e0e4815e928715944584425884a250c210841f19e1250e6e2842b19e500960128c57083e10ac62a442599ea37642128dc6836f4afc0db493f826a4a8249ec2cf201524de36986d71f111f3675e81908037006c3e649318036365a223c01b088d24be00d8fde924f006c708492380363582490c01b19c10bb600d82ec9233006c7a64915803632ca486c01b1af5060600d8180920f006c4f942ef80360bba21ac01b08691f3e00d87ce920b006c62948fd8036490244bc01b112d23de00d894a8f83006c3e0462f803618ba47ac01b286923ce00d908c83f3006c0fc48e980364c22036c01b00d9090600d824091cf006c94448e180364f5246dc01b23b5234e00d91269197006c96b48c780364b32461c01b2575173e00d85ce9183006c94f48bd80364aaa45dc01b1f8522e600d91e6858f006c16348b78036472a457c01b23a5229e00d912e9147006c71548998036430a444c01b1fad21be00d8f2683bb006c0ee48278036390a072c01b01c900de00d80368f37006c70447478412409239bce450c791cb617593328e0716541c48d150d7a1afc89088da8cab331485140d98a6a03622ffc0b3200e06dc20088268bab394c32545c98c0237a22bac5ad2631146e42286c50c1d11fe437860b11490e7e3738f0682eb47dc5b0417382e605d4766430b8062483a06cccc5229902f63878b6d01b216744b080bc81b302f43878b6d01b2104c7298b790b3e2ddc33c8e6d06fe)) (q (ReplayFast.packedGroup 6 0x349c68f8d1c8a4318048da44d78cfe046435c44c580660e9a113c22708f212045424227953611ec540421392ba192a0cad037032a07940ca8227042615642d5830d0f8636b225fc1b320e9084e113830d1bd2084c32443ab860e4d0465f42278c9e084e1138195075612fc26284d7061a444410993b924690eae1138733032a14842ea8135075613522eac2270e663f2c1d04521844e065426bc5ab0b5a0e82262c1e50ab112fe0ca81e50abd089e3999061032a16ac2d38559044e06542d585a70a421ccc25f8e9525420b54368870d1b9112fe0d98194844f06542d085ab061a0b3c32584bf044e188c31686290db23fbc5e28344897f0c3418381950a5606a46d943ab893a015c77b83a4832b065416785d50e660c341d584bf20c2192c2d484c50e6e48d225fc195061a192c2ea8733075612fc2af85a320c112fe0ca82d3060e0eac25f84d68c571c9c0f7862a897f1b4c3679255268a12fa315cf090c56259239bc62717891c1e0a28a948ddf26f44d9847d137117560ca830d0c9d065681b8194899739bc4f8847b138912fe33c86930e6d06561d581950e66418425f84d109960b5436882c305821c3447485d4897f06541d5867912ae1ccc83084bf0abe2c1409b812f098e1bbc3258c7124a91bbe399867912ae418488a86ef0f82192a25fc3ab032a1ccc77b867912ae22b48308cc90dde33fc25f8b05026e31c48a18e5d083512fe33c88ad1dee418438384bf099a4a8416a86d51b624004871931308351bbe159825b21ee21e4301c1cb01ee36941a34195a29a0eac0ca864f0c9237a430184cb0f850656327914d032a0eac32486038e5e440430086ef1bd2180c2a98cff1cba37bc619835b0ba303fc7e8419587564534128867d0402080c838864f0c921cbc9c890750c024f0c3778de90c0622b488084bf20d21b6426681950e6e18a41be865d0ba21d767b180f71aa117462e98eef001e226c2e88dcb1b1a32746cf8cf91aee345c01e80f103361d728a6c3ab0c9e33269868e930de613342618e470f863322355c6ab27d131ee63d8c82a25f219c872835aa19f015c1d250699172433a737c479090227226f4c72f20d12c1689284d694fb22ec737806d0cd1059e6c581671a650eae81b8b0507560c341aa91550d26192a1d5cb050e6629f498692a105aa1b541d5835b039636c41a343ab94fa4a8458287330cf20acc85d83ab225e453253ecb050e6619e40108053027200ac0198de906b6072c4b2869323ca18dc31781e70ab229f41d382269bd30acc6f451558cf225928a6d2550c95450e7d386090409330e6388cc485e31cbc8be82f11e120d6a63dcd8507b63622006c00d0cc51cb63968c7a94fb148453e4b059986193c324830d0c021bbc950805317992c065808b04a1bb0a4c1274e2d801a3316331866501320822661c64f061a1cbc661870d0d9e1b443668e2c99871cbc662830d06b619242ac85ef03ce1f0c6614cc586aa42ec1ac864f0c921bbc86e870d069e03fc2ac87070bde33143e18ea91fa21924300917d1c8a19a26e4cdc90a5544fe02a83a6a2734a841a3512f8e1a1b446fe43ab8aba15642f783aaa24f0994192511f80a63e5288bc3e11b1129f694a8a7ca21b44540368bc4a20736fc6a682db1b1944067548eab06b543e601980230271235e31688d6a1ef033c06f81e8a1d33e0415f8922a1bb40cc15e90a8997f0af437b82fd06820af437b8cbea1ab03fc868c1e901be0ada2e8cb6d0ba22dc2661c6ef198637f436a82bf05a243425b3cb6716ee2d745b48b6ca1a33aac7fb910700463bcc0368dee9fff00ec01c800291e330cc1ad489b91363ffc4788c988427133c1cb8212a14313946eb46039f020afc95086032141330e15e83411985181636a837c8c071b543018605219f314c16a50c7828a2c92636c3a11a8a31b4039888ea18b1a0c46f509b828a2c6a7ffd09b07a6324a779c0e31de507660ec8fff1be1430e8fc86a8a167024c04c8444a1530b540298e308c6b18d418050a5828a34f2851c1451a65428626186d88a3719b436f832b196a146c1b44d3d9a9e35243518d3ca11f18949494a4d8b22162c2cc8a4c9427284c2cc8abc990f168c26d906f0e624c9c9288f19190d42362c6858b1459422e845890511cd42065878597143d11fe405847e8bff319c452811d0bfd2fe61328444925343fc4944a5597f2163452a4b318b222cc23d0c32527b21e8283ccfb504023ab2109c21305a90eee1dd83fea0e71b44835c5611c21418e2d680b304064ab446880c104022302825ceab268a407a805c8d1118203026d6c135201641ca635c59322b1018e090859700c64dc22a2c6f5093215146354a2b9b5a28aa109c6d7042525de33f8976986f3e0461b47038a5a1c0a7bfc0f31efd1bb637286ec994f03a465345798d7615e2715d1111c553b2e1b78eca881f167c2074fdd8db63f7275fc49d1d7d40ae2c7902a8c7719d431d417784f205da709c6d31c25060625081808d170f6c34545798e2615e247cc42111f1216e0b4885a85030a04a184013837e004a120d1cf0481236e8e788daa0674cdc967815c926f1b3c49b502d8d02255a7ecc6f50daa3f6445c50258406483280dc6f5078212642a392589ebf3ab47af4b01870e2c0280bcb090b32287a7f5c2d300353f7e7c082bf254204bc4ae4fd98786) (q (ReplayFast.packedGroup 6 0x43c428b84f9070601cc3f587ef108621ac309822705610fa675486d5057e0b4417a893d07920eb467f90bb053a008431381950c9e24ec39790f12126145c27c85a120ea19ac1f4857516aa05d42a68b5d16e2172c5ba847d24c5172e828883719b62dea2a6c17516ba0e245b7850396ea26ec23e82e689af343c6a1417582ea0b9c4da43e98cd619ec1f3c38300e61fac3f7884310d6184c6068227a132307a039c3e707d2132c039822687070e141c18c49070e120466a43879b262f521c1cbcb07062e821c2c9e304260e141c3848105ce27021e4c0210c9e19248be83c583c23f4217ac0210c4e36b2158c445084a2e82109c385070e2e02010c0210e6a189c0ca8213261a4cfc17a86f9057a38541e293fb2152129465e82b10a050f168128b6085eb084c31281948427008439a8627032a153410982f506b6079c1e28681221a188477943c580421cd431382f503ce084c318835b03be27c43268195246a2d846fe86d70da21b5415f82c1197a3bcc4978a7c85eb008410987350c4e0654159910703be1d442e58b2f13e215346fe86d70da232f41e2864a8427008431381950a9a193a010c627032a0bd439786f11d3e084c986933f057a00845e690a923d2423c180421385ea084c31383c9113a135c159825b110243dc30144d7832a1bc43978e9f1bfa0afc36a86d70c7e4efc33f900120be103445488f087931924313819505ea1cbc74f821307921a0c26b82d50042080c3fc44d784260bd40ca86270792080c26b4635952229d454f8995152e208c50744d7832a1bc439786d507923a7c5e684d7005e0e9c85944d7857e22e43978411123a23c21e4c72f1d3e37f415f90d511e10bd626b86350402084c0ca86f9057a4cfc986862707923eb485987cf05ea42a428142f58df20ac417a47f991661f0a31ac19509ae189698686270df2158424c911e8ac30af46fe44d78426189c312864f0e6619fc31a84d706b6072c2b0905f0ff223d435c47f981ee111234cd01513ae288a2b0c2130c9e1ccc313863506b619fc0e5856125420d1c34c86b88c9b43d48834561832a189c109864f0c6a1ccc1e485611eea014c33f8e8306b61bd44558e3f179918d632786250426189c15991070c9a417c31a82d51dde2714222464d8c9e0acc88382af0c4a0f2431381950dea0f143a881c90c9a0b5436b85611132143a326c64f0c4e0acc1e4864c8c6b084c1e48625120e18d482f8eef00a61fe2483c01d012602643fccf2f088918d61e48627032a014c168864d04021f0a312c3c90426189c0ca86250e6619fc74187f906b622ac5428634915719fc3998c8d0d711fe61e48627032a1fe431a48a9855e241c3a847f98c4e0f2431282130cfe0b440ca82b50bae274a326c2d11bf918d683982d48c4b18d4312864c8c6b4eb43274625832a0f24313863505aa014c01086248c6b065437a906a8c4b1bd43e78561178117461688fee8793084c2d488a88427189c0ca8213261a4cfc15e86f907921cbc74f8bcd21520c04312912e85630af45e690a90c69084e109862707920ac432481950e5e43c43158629057e30cc1ad90bb272e4352140cd491b760b6c6c440718ba201c4265807318da324464182db0ff101c66f18de11a9232646dd8d8908c601c414047f99926313c64c842b16011746447822724c50ac61e4872f032a189c3788e9f04260ac41ad90f7039607a41a392a100a62f3409c90051d7a4bbc32442b18e5e06543788e9f21e21744158826b040641d42d784a10ff2175c28a47f98942387487784f52152160c20c88b88ba30654324872f22021bc474f8dfd0daa174431e43c98c9e084e31381950e66084c3788e9f0c7e0f2415e93fb2152129428143c98426189c0ca86f10c7e1ccc74f87f9056637f488386d71cba33fc15787510792241a3fcc6270e660d6c87b81cb2272189c10981950de243dc399835b039639744378e9f11561ccc1ad8dfd00a61a045e2826f179a1fe49fe48ab8c4e1ccc1ad81cb11550bd62b08c5884270bd415a8e5b04252a167ba928a95031bd4482863c93a71584854850c84270bd431382b3055e0ad488380e50392084c0ca856111322b2c6fe492fa7060dcc4978e5926b1084e72e82f50c4e065424c82b50566441c15780e504264a8416a90bb0da2241c497862705aa1b5495090bb1f4d271602b89d2925f495482f49078392226428a421385ea0acc15782b5220e03940e481950e6604dc097892f038e226410b8c65138a241c24c85150da2084a4e2c51320c21334286492f869e0bd2483ce53120e0f2401a92a485eb1ccc313835b039606540f480c905ea15844e2930d267e0af489b812f04110bd6399862706b6072c0f480c91cba43dc0ca89c5261a4cfc15e86f9125e38c40aa82f509324e3448a837704ce3662497c6f9060207bc8a9892e938b1ccc313835b039643dc4e2834693e33dd479b49c58c4e19e4310d2a100a606544b2864b0c421bd47ef8bcc8c4f0d54313463b813a18ea4dec1d30a1923f6195809d25091cde2e685cb0ea118ae31193f28c4f1cdc186864f0cfe1ccc32582cf060e06543188ef70e52158431589650c4e18a42528f6f0a1a07347094737859e0c3439b81948f8718043e146278e4e189c4b248ad9352084450047c3a23223f401b47378c96193c37a8e530c021ccc76b8bfa8bab) (ReplayFast.packedGroup 6 0x2e0604a80990afd2dee0768f0a96eb312c3124b718da63c9210fc1c905f5003610f800c96df0fdc2f94b67867625125aec21117b92d5e39a89651e322d560f3862e965f1c4453a44318b3210c2596c52d24752c167048b3f171629145ef871106524972123c24718752c0639893c495d72b645258cb517e9067650f8b0f1352067429a86bd0ca92b8e522853513212aae339867515552b865708e49144924be4978f068a8b38642a24ae1864e0ca450c4ad383863642479cbdd11e62f62566c4b7167d131e83084c705b123ce6928ad080cb04ac15e820100ca23cc66f9006958b145c1ff4ac1826a16ac55ecebd0ca329f40db804f0ca12ae633e87f88a5314a48e84aa19ea603f41374a9b9e5a4f9a49ec0cd239907b677681ec848309041c9893c953310340724a83a6862a0a542c67113252a0ea1e866495030afc19293d90f9929f642c91ec82c316840c2816094e3444409a8951073a0e544a549ab8a7626aa4fcc52d1bed266e4cd89f915412956375821125be3492514c5351359288e5d886731831282e505832914e127e63378a8293e327c4528858b146927c62cc858d1739278e43e883d19b5276687f90650fda41524e9cc0b17ad27161e88020938319cc5c349bb8da619824cec203040241a24cdc673150514a6294853b0a46266a294c99d0a522b4a4d0cebd1985264e1518cc6913b167c44e495d9ee6295247ac13712b923c60db88f123e91ad635a88f4927b1a0c6f582408f9f0e0c71646ef8cc61994303841a8a1f00dc3e781090a1d132e26586ee9277013409c49398c5e198a1bec92106f923169fb88c48c4f08243138036925f1af41f4492d8bee1872293c46f0a4d24766cb8f28920f159c8e0890589262efa47acc090ce22b82478c0510ca1084e2ca8b3882eb05d410948d38db614d4249892c830316b420992c1030123165d7867715dd22ae3878c06915319fc447c399262d22164e589d90e0627d2440c70110ea3c1c8d5866d15ed21ae36883c11c211fbe37a85470782384429045d597ce3d744ee40258baa00940b188c48fdb0e5462947eb97ee28140a28b2a8d6b19d43368ae28d5704dc28143838c120e0a0bac1750cda267a1c1c2090706025c66246518ca206da347cb9923362e5a328c0b9019a3a92326c3930cf63462315c5b3173d189690b8c148c3717dc30d90770c1d181636b86048a5714ac3128c1c895f21b44c990eb108e12ba313c68f05e90e0e104865b0ca203541c146218c4219cc33a8abc86fb10641be46258cda19cc5db4621959a19dc5c1439f873e2c821c3c033070d180e33d8fd321ba19822e5c5851e7e28a22a6c67b1c5d14ae337866d1759140e3cd8f5e89471b4c88e879a8903164c5ca43e98dba1d021f3c6d505ea22e21e4d31b06563d221e2c49311090f0e7888bfe870f106449c438599ca34fc1298d3a85cf174c17343838c0e3314726869e85eb10447e942f1a3ba15f2173c1951bc901d603a8a04841f2ecc1078a60856305fc11342af8e222d2a148c2910ce219bc3368ac085230a44575867717550a4633986751589089e19e8216842705d44d04195982e301c2d98bf682eb19c433a89f880e3143c1f88514805f47643804021a06e0084017930d00e205d439981b3197505d60388733005e4c340ca86f9057a4cfc313817521e23d5c88f84ef060105d60ca802f0df201c4010930d057a4cfc31382051eae447c0fa83010a021aac0d9902e80e301c40ba93c30c9105d601782bd032a00843138071017a48ac324407383664bda038c02f267e0af40ca86f90c4e4c3488f8f570da60c0493c8e930c9d00be01081e50042189c039802f0e6632ec159825b036606d488981db052244e2017c0730042189c0ca864f1d0e1cbc8788e23074205d404b80931f02214c109802f2226226c7f982d10c5500be31381950c9e0084039872f1c463a1c1d081751f0243bc10988530c2a032406980d701aa234c049802f21e20d3c03842138132024c212891280e30e8428b84dd113624ec278807082eb00840ca864f1d0e01cc3978e230742189c37880bd006a00cc01184a30c9224141e182f1257211a40ed81e100da232c1ad40bd8402080c7054073844e189c039873306b6441c01080bd03c23bcc0369154817b4a840d9906080e70084313807305aa04c40959107032a193c39786f121e2076c0f080bd122a192488084ed12fe2a0205ec4a30c0e1b62039c2f505820afc36a86d10dae089c88380210c4e065432786490e5e43c41ad851703b607844f893591d563bcc0368fd905e204c41d685750cc619ac0398b5502ea02f4109850316ad084e10985cb16b9084e1c48b5c817b02f45968b6f157238141938e4a80e70f9c10982af18920ac403987ed107645dc60f42b1911e0e1c151848105ce267a157c385055d084e1098a9915c20a8c604421384260abe309921b00e5089e883822719fe008431382af05aa01940fa813118e20ac2157c227057e1b5c15786d121c61b54158c6b10d6a198a113d1071d5200843138195044e0b540958131040a07d4327872f21e24fcc32483c51501089e17a8ea90042189c0ca86d70da21b5415f82c105a2081449e804f07920fa42229011044e14ac39790f10a2e13c49338b66844f0bd4168893d0582081402784451d521b541e483ad053a189c0ca864f0e5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7444e8bc50c820aa43428bd50c6a12f40a788710c3a32dc5a6414f943e32dc53140ef8e0221d42db83c908461c0c40587c910860084034866d17be27545948a6501de301477a8a0281df260c341814f0342104c0778b4f0cce0aec11a8243062a24840b7933888471c042db83c9004201a4399889d178a19042e5868505524ad42118f0685532f1434a9115048a0aa4810442390f6214443a8635084612f423a8e0d196e39ca25ecb0f196e2f7223ac87b10a221d440586dd08ea182c25e861d24222d3423f8c028c3b26a457e8823162d12f658e9211182111d625e88a5024227aa211cf4908e90f262db83c90d7a1aec3738ab1163a287c62486750b260fa21e4c5b7004201a41e484230c3a2b8403483990b5219ec11b8a811d16113230ec2370d1e3e244974423879246f403443c980d21bf42db870110ea202c34687130e3e108c38e83c919f60dfc5708c4910e620547368a81268a18741958a5914ca283c4c88a531c36466c4c991f10bea298c342917914951c4e211871d00421bf444e86410c3a0cac8cd8a628d1b16dc346868f0e0715e47838d97148a25b45e9468f8e261c6c440468d8e0221d440588430b6e008437e8069113a28e432088f30c3a187e33a892e8c3b4c6c50c8adf1dea26922dbd12b00d115162cf90f3029d11d636e8a25148a287c23f8a5288173e0401086830ee6102a230c2bf080d0686058839b1f75053e2098151029e1b4c0d04407848a408c72b82a9a11222ea11bc4130cf6126c7dc83991cc24ce40e98d228463091481087c7046d03be2fa8e6d06fe1842034c0ef0e3a466c2a28203040201a449a8a37176a0ca43008b37048a0afc0a8818f885a0c9420c818d006d03be0c784750cda00842a2825100d22a245848bf50dce19043808bb510f608442fb87ab10a2187411782310c3e09e407784610d1a101c154454580d2151450889c70522063c23a454580d2063c2a293f708e9151638e919b0d1d11d68d8892e85c30cac1f440698042063c2a280690e0619cc8d8892f040608048cd85b70652272415f9023207e0cb417084750bea10b40a8859d031a1adc14744758ce611d46ca86e70a7626a2170c67323362c744fa8c110dce1fbc9be847517d621cc36382e093932d2457e8b4f13624df429d89e28b6f29645328a1f1192298c50788cd132211f49be86e70fde14ec8538e6b10f6292c15082a50b6e16e43a187690c6620c6418933a8e0719cc4e485f50d7a1c0443a887b10861d0c3098389160a2f7c60e8bd280d319cc0c78545233615e401091b1125e2b8462486e708ea1c04363887510fa210c41e861306fe0e24211806915024ed41698f2713ca29541958af717422b9a034cc490dce1c0443987c510ee2b8436d859d235a41346958c71023a2bac80f8069065a0cac74089908a8b063c38185449423190401049c98ce611d46ca86e71c191c0e01089610b0a19048ec87030b3a19cc8cd892f08ea298c2fa8329085a2d32381c67323361886608870317b91516010867312c21614320919b125e2bd41958a62831f00840c785450402080c31089350a0518863108545031e15e45848a371c121b9c7838e1b065217d459b842d0cfa2612310c545031e1884335866d130a28cc92b8b9b17562e1c86f89c88a8b063c310802105223af48cd8a110aa22c245dc8bb513961b9c7ae854506fe2e4c0ae8c1905a632ba508c6210522063c2bc8b09146e382456486e706563c1a347cac3065628c2310c621031e466c34749c7946e0cac564468f804219e4320892512ae47643478a31138e437c5c246218042063c3108bc50c821a148ec870110f62144504cb09176a32dc544499783be2d52310c66b130a19d40c78aab172a2afc50886e70c42437c4cb419d8aa22e0a0c7c673033a1b9c38088751086184c1bf8c4f0042063c4978a090b462eac2a88f1f20ca31c45408ae0941319cc0ce8c4f0dce1c0443a88430c26063c497838908ea17d4211867d130a2c14216c2bf048a40fc5f393d900660642213ca3f06522cea211ca4506562b420c7c37f0dce008439a8585085a108c21387290cfa463c0c7855118323a9c83282d310d233ca0c7ca411412063c5094c4f833a1b9c339870110ea210c30983892336008433c864112ae2f720cec673202e24bc6248bab0339312e95093b5057e1e82624ca1f06562ac2619d115178a096c34a81e700d930ae1c492d2983b4e943194a5594b2298c52586410a46295260cc5a31f6a1a9c9ab4c0b871212ea604c60111cd2fee9a2939694ab336c53245458b461512509ca130b2a165c5084a2b8bee2952175ca4d1455062600f818883ab075417549778b0e423224ec73312ed0bd630382f48197127406549278dae249a0b9c08d02e5256e75f895a814b03240524b818a3e31421ebc28507ad12e61598ecc8313034c0c442eb85d64cca147cb81097106860d0828f046d0c162a5904485130a24182425d854609725fac6730cda2ee25f3c1511cae106a5ebca6510e22d3a5eaca5910e22d225e5cc0514ca40c45a74b05960a2efe3738b0e976f2f6474c90351de92eb695785da975719f4838492f8af224ba32ac5950712354c32a4b958b462e52034cab1134a01a456c4ba1a4ea35925cccae715921c0c5684b978782152c6154b9592c20a425c1d065190d2b6e527832b15b5) (ReplayFast.packedGroup 6 0x4a5a2a2c2c52115149e4bf9090894b3314333846900d912169978c0288ff4e8403742a784020a9c8344477872611d617a841117f1112e2528f408127025c049826e886b19f466f900c872f479487286b8871702c41cd8fc086fb1be415e82011d2a43e485484350663219c180431588da0ffa171d3970cce1a6c94c42a78b520bd41cb841104ca112a152c6d705d90a3e19c8d5a84b3184430985f7046f19b451141e38b5a02bc869417392fe191a08fc5ad015e433206cc183064902a62938660803715bc369818a801f00640f2800f00322de41c0800f0e6600644b4800f0e66008400c8fbf20c2168432091d90dfe21ec42888751086006436e8885062a0aa483d867327ee2e2c5cf8a0908fe1a1461b80d8801f00640f280a9023e080c10080210032003c71591110b5604d43cd801b24660dfc7828f5d0e0221d442182371fad003e1c081e30e0a21d442180a9023e080c100802100322fd48cd8d950c2617d435e837f02e6003c06c8c37057e408472b8ab91f1505ce382887510161684879820d0b6205cc32a8bb507821f0c1be88b882e734445e98b8b23de2f7a007c0a917ea365435e86c70e0a21cc3e2811f10ea210c309837f110a0c5417185fb0bf21b148cd8d1103c621f441e88251016080c100802104b219541c584b717722a245da8ba7126a2e7c08e833107821f0c16788b90c0a003c2008477090a05ca12ccbd31716336c5ef42378ce62ee20f1c6fd01521c1443a884310e62054405811f0406080400c8bf50c260dfc2ad8885062a078c1068ca91c6a0efc0ed85da841b168492f828e83c7078c32a8ba7172647c45cf41e397a62f0c8f88bc8823f00640f280190152047c28b83810b5604d491b909f1e0a0dfc2ea411f81520a448cd80190042365438285f50d7a21d44398843104a2054309837f023e16ac09a9237213e078c53e904d02de2b04825823704b21a143108c03182240745f8411f81520a4438288751086184c43987c510f61eac4058d950bf617e436386c50d7a466c5cc8d11110a0c5417182a50caa0e2c25b8bb9151224cc08f8cb113260a8c39d8457045e215c1068690854b2e2c5ef8a911bee2f4a054c02100321bf42d680a908ea079479f82a70a8a0aac15242a786b2446a152c1e5004211d4059868304a216b40cc855b054a348439483571fce4bdc67b8c9b1b4e0a9c6de4545804212f42d68f3f06ae02f225ec4110726181c90444758b5a444409a8dc687032cb48f142a58d0616b4010855b1a421ca47f3835712224d1494a40a98032079400c85ad00423cfc05483571c5509663128a85153e2a5c80e8a94846f2b644d28ae7156247c456f40a98dfa02a498d82590dfa00641558517046e21d4010860110d60f0437a91190db2128423a84230562056425e850c84b31bf498d823710ea210c6928336815308dc43a8843220e0064152867504b20ac41c080a90a8a172a054c67b0b5a18042db818b01524874226837f19f5151600c82b10cea19ec11b887510864764305881713260dfc6ca86851d3617d42a2460ba3362a921c0c67b0b5a23cc30085b7102e02a48144259846e21d412c8bdf182a182c5a74259846e21d41c086010cea19ec43d87430f6e210c00c85ad0c7a1874151881727660dfc226868501360964331463d8cea08dc43a8bbf15222cfc4c98f8508e90e0633a884323b223cc6928cf512ce3042152c67b046e21cc3e2887b0e86441c00c8af7134a2b9c5588ad10cda163c67d837f054a0ac48cd8af50c023a6c2db42a58cda163c67d838b07020dfc37388eb11da29ac33d8ab7066218f436285fb0bee40ac81e8af5015202bc08f89a10d0a25fc66386a503720a94686463d85761c4437388d31cda2b7a310c3f10c79187654f8a6b14ea182e2c789ee8b972bdc6928c22881b10349f543bf8c9e191c1df83fe846f1c1438086e7046d0a9e13b82a68b6f25fc2a2456f8826469a2a2c67b212219841258a98897b19ec2ec8eff275d062e2d684130d2e4e140c3818b113d11d690e89ee867b0cf49e6867b117618bc9d74449814e22ea211c9ab14522ce2077c0ef11850f2670e8159059a0c8206cc9b1166e036459f43159612036458742a98c422ed211bcb1d1c1a14dc2918aff1f722c4a118cbfb22f106268338551046d053e209859f21e619ec250913d1eca40ec0e98449015623843178f4481df093446d40698c0219ec2cf85450342104c20780050292090c01b8189174625fa00cc06900420f2434180190d7e1b9c7828a1f1f7242045878f711c1a1c1443a880b096e04844d440198e0221f441e8873102a21d42db801900d216a4010839907921a0c9658951026e04bc7dc89e5104a1b7411b896104123e2423092b516ea45cc3368b4317aa03bc7c1932f168903be50f899123e2294a00cc70110ea210c1e4806901de1c7400c8f8108c217d4307401980d20f242db80ef0e3a1c7c380887510f621440a782310e2e008436e8bcb0dba1c0443a8bd5003221c45a28b3f21be26c200cc63510e620543e2887b0e8621d4412880b00d2287c51288cf119223345228f491322294c15d833120a2234c8f88f4f09260e2c1c085fb0bee292c08f801914c61fd415486850d4a121423b8ed302e705cc2b542a98dea0f0448b8ddf0ade22e455c42318e0221d436e823117ae413c7ae414f8042)) (q (ReplayFast.packedGroup 6 0x320a040c08101a223ac3148ef90b6d23ae04080d111da23ac6c18fdb1af2185427c8d3311e223d607f8d7e91e323c4479c0f719d523c66c48d8f0d4609e46c6845701ce022c9ff914891d723ac6c448ed9b1202046b38d8311d70f8477c8c8281030f446c48c7b1b0a0f4c0408d82919f31c46be4897823236123d6c6b71ad51c6678b86eb84a61b2e32e8d7c8c43028c0508253033243246be45d589ea34ca2dbcc831b1231ec1f08fdb1b05058622980f1090e20043f1874d28a5006e688816100361bdc2c2921d21e624742db8251060e0af474a88972266188200dc01b001e3f0a0b0c16100360cee37e864682c33efc48e401b8baa006c19d830d0042190c4f68731123a48742db825102c2076c0ad8a7f0e2a1c6467882250bee34945818cb910820aec37582110d961eb4467859509222e32467c7ad119e428c5de47ad8b1e16449d190a316fd0cee2ba891c84270a8c3d6401ba43a247400d8575123a48740ed82130d5e061c84282bf06760c3446dd3b51289006e48e8b890036236a473c643004116de688921d123a16dc10180b32552080448e900b0b6d236e59e858f168d06160c284a92671234e20980c08427234c1098b3291a7163c59848cfa746273a466c6f71245232649088e686070b1c18148bd8b5604d44a848ab991a383c33248a9857e060c89392ac86131a0c08f900a85fb0ce483e82fd0df24c3418390e719c10bf683e82c506720c1c87382fc844b0c2437980210e62190c1124731956a00822f9cde72142353a18ac3150041169e3758b2a862b077c18a910916a90c5671b87310be6169c82d8d590d6222a416a805303ce0d6c09c90fb00da240418a48a98e621ac415f82bd03be4a6c1ad44c18aee4c721d3c4c1074d179e2c985e69073023c7e647978ac6174a391c1e101c91abe83e830727691a56338920287b70f6c32f467fa6c217ca32fcfff00ed0a2636686d5051247a203ac38100e9151666e82db19d5139e5c98bb51612139c544453d82b622f40ac41178db2391c08b88e88a5303dc8c4450980c2024422c8ee889771d7c40387590fc60ba440b86150d42191a255cf2d12291276391853c889b144428684a10f950cf62d59055248a3fb424f88f085d71abc73a42939f8a1512107c05718e107de39890610e62083c0fb81e30e4e19046388cff1d7a015c024833d10d20ffc175915d05261ae485d8c4b06eb3b0410b42938526196c34a943d21720dd4284932885d731c4029804900ae078c8c782ea867b31c4029804900ae19140f18ebd19fe19043938731041e07dc8c7854b09560cf435c82930cba42e4625872d05d50cf663880530092015c8c790bb18961cb415f933f0df61b6432f82eb975e00944fd426d992e32742b28c7c841f078c0fb918f18e23af402b80530c82439c107819d1e4e191499f85d305d6006457688ab032a09b45728af315ba14a456b932f107241ea136c01902ba09b4195833d013a2ecc2fb83e8867b1fac673426d943a263c5308a0d149208440a28d36841f07dc0f1864118e2012402b86dd046a0cf4322801915da22ac4648849102209b4226820f065628745288a35148628345158b69075a2b12226c9f1142e2b1c5678add13460e24249812109750cf699f8c7083ef078c11a867f18e20e6c029804f1c5e1114454844d0802197439285850b3e191432086b91fba0a7485d865f03ee0cf4986800f15f219d424e832b14cd12763878e16867b0cf499f800e867b22ac6008add14a20b862fb867505c107de24e833d261a085c0b78c2123b2274437f88750f2e20944668adb149e2f1c0fb89e8919b3c045ec41e383c623342d08960919b19e46388053003e07c4466824f2176194414990c0919b4ed46d981a912c1232683d8bdb0c250f0e1e18bee83c719e40f18c7090b3216463848c387821bd45e0489f89fe141c723488590ae49244b148819e964d2c7cb81f890cf4ed485d42758c5242fa075c0eb1e790036873800d04e9215e228841f1119205e1e98a7a8f8f1ddc3ef84e508be4f6c2a747b79f3629f23b9c5931c051cee9a685f282cb26dc62f816902ca31ba262c01f09891c7e06690028b971b3c2e544c389863b2c1ff44d5a5ba1352389cd8508be3632381c6f304491b0e3668b708c5718ac5c9460d8df21832225d13b01c90b26164844a8d1f08d470b468d8ce243b4901465588ca243231ec70f17fd09b61368e4b07d217dc5ed456f86fe25f21cbc1ef072d131e09788f486031bdc2b741578e66190489740738df24c3415e82fd0602055c340807282af055c37c828f267e081463881f50e6619e40ff82b5856a24e2180c2bd0df20c040aa8733261a4cfc26390a88c5f1b7468542ff8cf2168c17f46259e760d6a17fc5511fce2d5a112c2bd05fe3a541008224895f1b7425742ff857a3af494b886721b60bfc06f815a8c430af474a813102563d5c94b41818cf60602112c2252526310c94b422585fe0bf4112802883ff076c1ad81e1067e07fa0abc34102ae0bea10fc21f0bf518762778fa88c1b0b2496341ff8cf20394317918303fd182e2d5813320324de22fdd26d23ad175660b858f17c10bc695182f08b971b4c36b8b52895f12bc36086c322421832240cbbb07122f82175ca4d05d502a633d903b082602a2175c2eb12ee12022dbcae70b1e2b422b7d1990212) (q (ReplayFast.packedGroup 6 0x33ac6c4842b019222646bf80fb1906004407c8081022e218478b875504aa1f542f5893d0772158c25542559b1609cc0b3411781f21b5436886d7019e094412982548023362426e80111b060edc07d8c8327361d243ef87770faa3b446c285051a66045c6558d811ad64e7468487930ac615dc255c9631b0d0ede07d80111b063624641831d1b0a0edc27a8d8b11f623ca1dbc4dd0022360c6c48c83063a361476887e10eae00f41af868b01f21b4436b80d1019a033c288886f19d610ac279431d89e214140b340119b12004422b8453112e363a12ac31d1af9004626e80f91b1200441db8d8b09e213d46c28d33095638cc64187391caa0952255ce3301f2320c0b18d09021a015426781e102710ede00880f90a2e12ac64183b702ce05a41798f751a1112ae28b80f90da21b5c064804b095614441b588b7058e3aba255c0f90da21b5c17981130a0a49621dbc0111906045e26e80f90102034406680cf10de33ac75b87490eee045c6998255995635ac0f08318822f03e417981130e11004626e80f90daa1b4436b808101a2033c0648d8101ee33ac07d8899190635fc13b80111b1609540de81c11ad634cc2828d8504e63adc3a487df25f6045c6c3427382d2387468482c51ff10956641805b011603e404080e7107e1d2475b816905a23422008cd810192034406788991afe09dc07b8ceb01f6320c02d808b09ba03e404080e709e213d46c28d33038200443b581630fd2342497d81f3021a23a46c3423b9c66362a07cc8f301f6320c12a8d8b01f2362406682731b0608ec0b3816911f634246c28505005108ee1398d830476032406880f9019e22646bf80fb190609546c580811b123adc78b87490ea6094c3ea88071afa3b9c6c7865d1da6361a139c23b0192034407c80cf113235fc07d8c83010209cc2dc8f16874b11446c34273819203e407d8c8304aa362c066816702d2342401481090a0e13fc255423b8192034407c80cf113235fc07d8c830102362420e84210856361c6c1836d26c208ec6c7845704f21a8c1398eb70f4e1d22139c0fb190609546c580c902ce05a46848055076e0424104423b883a03e46c484211b0e10ac6c1836d098235ac9b08fe30ada032406880cf113235fc07d8c8304aa020432e86590ca635f41398253074a08ec3d9874d1d6e059c7fe83b7819a032402a81090a790e9618892f71b01095677c80f719d60edc6c280f90102034406680c9190617ac27682551b060e946c38fc90bb213742b188b084ab032406880cf113235fc6c484530072145c2d8808101ce30f41af82551d1e13cc3ac875f0fc61f6c4038ed105d20e3c76f84890dd224b483b90b489e7032406880cf113235fc6c480e710c20a8c40b88010fc63f241d3c4dd1da1095601c874b0ea61d5c3ec880710c202841c78489090e09543b943a586da0fdc2f58057234625d41d383a51f92235427a84f312b513b607b8ceb1b121074210842b0c42361a1e6c4dd25f50ede07c80d109e20fc446b908281f336240688d8d01f217846c582391b0a0fc41db8275079a24dc72843b787e213dc27688928473033406780d11b1236344378ceb0bc2362c11c8d87076e107421586219b060db41fb90ce8b730944129820f1af90ede11c8d87019a033c0688d8910de33ac07d8c8301fe35fc22a83b704a635f432e8d8f04f21a8c4488f8710090ede06680cf01a236244378ceb01f6320c01c805b01fe35fc2f08d8b08aa020407388610eb21d7c3f1874d100e3a3c24486a10542397c2dc8ed1076e360c30a83f70c9108e66c480ff1afe033406780d110de33ac07d8c8308aa02041b2842104723f943ac87550fc61f5497d85b3080508e66c484210102039c20287f50faa1d343fe8e8f0546122207ccd891b1a115404080f91b0a03dc67580fb01fe320c6bf803901d6361c21085b716f60a7c7bc40eb81f6320c07f8d7f0c42362422a808101ce03ac24387ff0eae1bac43040eb81fe35fc04580611b12115404080e701a20334064841d0856197432c8d831afa0db48a7827301d63bac3da8763229206fc69980571ad6044429e40eb84a609cc1b68061047207ac00b88e9095223ac07581bf038635ac0888d3291d71f8c1d984dd09ca3ff485b8d328c43363c47a808b00c2362422a808101ce0344066829d04f23dfc3ff87fd0eae20fc0428d9d01f6070c6c08d6b190616dc69980391b0e0444310841d085605649518d8305f24e0c72388e88d9701441328c7081f3363447580f91b0e23d413c82730d96363a07ccd8908aa03e43ff87f311ea09e46c78d8902323b4c6c140f98102362407384870842107c6758d8301f235fc13c890c91d723cc419cd891b1a115404080e701a2022c4758d3300ba070c41f876b0ffa20cc243841d085610846c18d870a26158c2df84dd09c223b66bc8d8a91d7022c6c48d8d08aa039c06880cf019203eca1c8c831afe016c2db8d8706e623b46ce80851ad623ac6c0490d8232363a475c111190600e46bf80811b12039c064890d1d6e1d2c3a98757100e23ac310490d8222387495186f909f214046c5891511e305a468448ed8102362407387fd090e23ae7bf842b1b1e04646c145b7990600e402d8d7f0116362422a808101ce033c2108b7b090e094412987fd1afa367404290b91ad60c6c6c040819b1202046c583e501f6) (ReplayFast.packedGroup 6 0x35f414388af013d09560b48c8284730a342348f5883fb18340e48039069e0af43dd41f386de0dc49474039803a360c67580111c52320c01c81f3033207f46c5816707ca05a468490b71eea08e426e837b06d6361c9cf8d84847307cc008801d1b0638a464181fd1b1605a46848167216e3dd437c84dd00aa04241f2819919d600e411c83ed1b0a4e7c6c38099060609543698499017a4f9c63884370949095604c8914847304d489f41fd802200746c18e2903fa34cc0e4823907a231ec1b58fb309f20f2c0af824f8b96394211cc23903e600746c1824f1b0e02641b68057017a3fda127c1f3033233ac008801d1b0638a464180391afe03b42108451213a02143ac86a10d461f8c6c783f7023219246c286151e5508e60fe8d3303e606646758011003a360c7148c83007242dc084805509ba13ec27c84ef1c8e361463d88c1273e361a0fec1f30332004400e8d831c52320c0b18d09099e33ac641803907ee3cd46c28c7b03fa114c35083a1083a02120fec3f7190633ac6c289750c920db430a88f91b0d07ce6758011003a360c7148c83007200841e883f707da362c0b38169039234240f490b71eea015471885df0e6a315c24c86f910f20e6433f8f951b0e09445bd408581da4f7c050401d802200741e883e11eaa320a00ecceb08560dfc0bd801d010a0d3c0f94085821a320c02d842b01da022c1a78d8103fa09447fa875f0eae201c44685df010a3cec0dc876304be09f2042c2ad06b209447fa87551b0204340ed88cb010a09f414282631b1e1ca483f88c708d206a46848d8d1b0e247c6b540859b0203b40458011107e02140e081bd1b1a34cc6b584670222387495185cf0f760b1495f41fd869e36040868c8300b610ac076808b002207f40cc8f9f0eaa1d7c3ea880709121a8415b8d6304e20a1c41f8085038206f46c68ed31a6635ac6c3811105ba38720fec34f1b020434641805b085603b4045801103fa1ffc3fe88070fe608e412782b704e220fc04281c1037a36347698d331ad64be46c3424f83be0434076808b0ea2093c6c78285107e02140e081bd1b1a34cc6b585c722b9093e46386ad0bde0c5211cc34f1b02320c02d808b00223cec0dc876b050a3f446c741fd911a12242ef86a121a107ce6c08095012e02648e78d6b1afa1114188890a803b05ec6418ceb1afe093c3ed817b190635fc675824f0fc6016c215804106fe022c0fe8097003a00ac04c8d7d1b0e11140f9825306c2244c11c8b7b071a361429783f11b15093e21587590fea20044308edf04a6363c6be865d286e361a0fecd7f1906016c215804101161f8c0f98d0900a607f411c8d85049e3dd485b86f9063a140427c8e470ba2143a127c05b1a66059c1f8824f02ee363c668827506ee0b449f9424f8386050c6c684f116d508e6684835f08a60ed40378ed1071e1ba425684dd0bee04e485b8c5d034a34cc4278d6b037605dc49641fd9a12016c01981010212042c69981671ad606ec0bb8d8f19a236141af8453076a01bc768838f0dd217f44968c5d109d07ce08e816902c6362c69981f31b0a0fc47d984f91d4600cc08a8e51079507ce0e48ed109ba3a540af417b809203e208bcea31a65043622b84551b1e231c6c640f9802238d2075c42b14f1031e7a98cea818700447aa40819afa09f4040409f8116093c32e82511b1e027c1428eda81030c4404685bb02f500460088d8d01f2034406680cf10de03fc6758d7f018e3424040878d0186094412981171afa35ac0df81fd049e066c0828f7a818702043ac80cd019e03444378ceb01f6320c01c80c31b12039c7fa8fe50146360c6c3841d229d02060638d09019a033c068886f19d603ec64180111b1a03e404087e30e9a3adc0b181691a66362c0898ea31f6613746c2823925f603aa063c2d101f1030e2b180c3018e35ac07b8ceb0336342402980f90ac6030c0638d6b01ee33ac0cd8d09002231940cc86d50da22f32063c0f90186066438f40c39b1200446c6845501f2020407380f719d6022c07d80ff190635fc02d80390186178411c8d8b1b0a04347d98d33018e4d946b5811703e6027c6c08c470ea9031e01c805b01161e343c7874d0eb6031c747829f013d07ce07f8d7f01f6320c07c80810632045c0d2888302c63422086c011047236146c68d890bc2362c07c81bf038607146b58d331b020bcc84340c381fe03ec07b8ceb0022363408680c3106616dc6c280eb81d6361a086c0e71b1202040088d8d08aa03dc67580fb190603fc6bf8255021a360c07c85bf09ba07cc69981131d45095601c882d105620bc3a6875710063a3c04f82a3091907ce0088d8d01a2137427284e111da3612086c42b24523e7a008c01101f21b5436880d1019a03ec641810d004e3f240b3410d84aa360c06480d1019e22646bf80cd10de33ac07d8c8301f21b4436b80811b1209cc20e84211b0e0db42608d6b03e6220c0cd8d09021a24520f9c0f9019e032412882531afa07cc02b88b7049d09ce04080f9019e3c5c12882531afa07cc15f824e84ab034406780cd10de33ac07d8c8301f21b4436b80811b1210ac12a8d6b04e63e4478b819b04a2447c684427384aa35ac06680cf01a221bc6758d890856022c07d8c8300b6032444c8d7f002203e436a86d10102009c6998167037605dc4818d8e84ab033406780d110de)))) (q (q (ReplayFast.packedGroup 6 0x4cc0f4421b87c63b420fec011083a10ac3b28cea82fb3624010817d03730fdc6c1417d82fa3a9c641417d8026004402d80f127361d243bb878902663da40f48d8d037207240e381cb08aa34cc6b582271b0232ac0838ed51b3a0cbc4d685b302f904ce0098199036204ca0b1cd6b034a086a099cf9119d504b67188d32822b0154797408389ba13841e3846b1b1900b601680208083004c39c8e5519561e4c6b5402d805a362c6c484ad07a204540418d8320ca04cc6c281d7008204b4675413380260fd4641939b0ea6201c09988571b0e4d0c2898629083a363c22b888c825b00b404190651b0604541e88d8b1b1212b4009812d1b0a0fd4641939b0e9e208429f81338bc236342358e3c825b020c6c183d1005a362c6c484ad00260eb476883ff0fca208429f85e11b1a07340d89386810704541e8802d1b1636242568399072a0fec1f68c831b0a056c040c1d700263adc3a788210e921ddc041853f1b0e17846c690b709820204699411587a200b46c58d89095a004c00884dd1f7204546c281fd026604b46678e29072a320c39c8e55104214fc2f08d8d0efa07340d28ceb1ad6020c6558d871a6602640b182670a7907f601681151b0a3ee426e83d11b163624256801300221d9467580411b060fec6418739104214fc2f08d8d039a07a2020ced1008210ac23f41159f720f446c484ad002600441fa83ed1906360c8328ccf007a4e6c28987650e96361c21287d90229075e26f84e31b1a075c699416388364c7407089190f4a1432016cd89095a00442678d8303fa058c20e802d00df3b94641402d805a004c01e939b0e961f6403783f11b0907f66c484cf1b0605de0168167802626fa016c01107a60f846c2802d1905058e0b184cf1b06362400980110a8e270c2158ceb026a1d920b1c4cf1b063624256801309ba058c1e883f11b0a0d7c0bb81c1190600f40b3939a838300447724177899e360c215815a82c7133c6c18d89095a004c00881631b0a00b47228c831b0e0f8401e8169a736107c1b0816682c7133c6c184cd1b120f4c0b1416792921d2a0b1c013002226cc2af84cb085633ac02693b90171007600985d30039056e3be8cea822b0d841c6408387ba01ea040ccab1ad501ee7a18eb6803b49cc6c640139b12004c00e8f531905007600e80810026004403d81e90bde16946c5876511e101ee00e80130396072469981631ec23fa4684401d80f6177c040801d1b0a114c009801103be020c6418c7b01e2045476c918f233e342420e801f00a2058c2438d831a6620041af815b0fc613741d94115802601ec39a8f9a81073214862879e80f7004c7a9801d1b0a004404081e9039234cc0e68d8d09ca071c6b5808d039636040dc8e5d21ee114c0308013190631ec07881631a121df476c8fe9083a096c6bf817704ee363c774869f0fc601ea040c01d1b0a114c0308013033206c40d381b51a1235ac0828081190631ec078816302d234cc6c581c90106059c07c8d8306be04546c681c11b0207f41d984dd02be172c10f84d90ab507f604687e10fc61e2c77492f302f209c46c7856510de11a46c341c1836a0d4c0ea84fb09de013c7cd8f94822b072408a4167839206fc6c681159e3a13d408a82f10ba503e664180f101f24bdc6c08ecf0d9635f207cc0111e41020e00981b11a12020464181691b1606d400885f10e52020c7908d828107004c0d38d6b036234240408c8302d2362c2f58d8d0be2177c0418d870aca2212041c013036a1ca40d881a7087a1eda040cf53002500760098f530042004c00e8d091db206c43be80110102072478a81e88103320c1f88166803b320c00e8d8302c605a46998d8b039213e41f892a31ad6057c2e583e11c8a3ebc6c3846b1b1a160c2b28b6c803b004c008801d1a12058c0b48d331b16072427c8fb307d6057c2e58e51249d00761b5877d036210fc22088df0392059c1f58974802700746c180811a6603e4641816702c63424267801306d60fac89f4013803a360c04080f91906059c69981631a12133c00981c71ad607346c68ceb1b0a31ec27280831b0e0db41fb913e81f300746c1809f802238a2041c4211285004e040801d1b0600440098167007338a46414013803a360c01c80811a6638cc64181631a12133c02a80130bde07947f3813904d63af2009c03906b202046998011003a360c7198c8302c634241a78d810382017467580ed03d206640d2907f1ad6041c0418d8d08aa004c7678d870cae35f2041c0ed011600446b38d8508a63b3c6be828712620bbc6c78d87050a3b6c84e4081807233ac07681c9010642dc0af815b2546342416b81011ad6066c04f8d8500c203e46418c7b02d207f45b58d8b04aa15742af85eb0be2363400981bf1b0e098c17c8d810102289c32b8ff084c70d3c93442558392057c1a785fa81f307240ad801f01f107f604190b71a1200746c1816907ee362a04fc083216e342467592a31ad6066c0e4815b020200746c1809f07d60fbc12a8d8a813f3e947228d8d0026361a041c1c9003a360c00881fd02b21e9400f8d09010613e46c58169280a320a041cceb039207f43d28d09007e38746b5819b00720564015810d003e137407680111b0a018404f8d87273e0f440418c7a813f07243d28d09007e38746b5819b02b20404019801f00620d3c6c081bd1d9e) (ReplayFast.packedGroup 6 0x177c096924f0c7e157a096c0011a12004c26e84f9275634ca094c0110872355404c836d017a2a32086c3f709ba00046848013021a032c9c784f91b1a34cc0e1929d1caa1d3c75b8e33190504366c481671b0a0f6411d8c7a81970f44008810d019606e2086c3d1002236340948087021904a61e8836d08ca391409485130ac615c46c484dd00023424009801108aa04b46998ad30906045467581a71aa904b61e8800109f20104821804b074504a61e88e4509ba119400884391b1233ac0768455022a34cc0438040822b022c0008d090026004408181c31dc209c4223410d9906032c1e88e4509ba0004684803b002635ac086841d087236240208ceb01da34cc0cd8255014104361b6851318ca3ec2065c3d1271e05846c540b5800234240cd81050e921d2c3c4875702f20004684819b002206fc0de8d8d1b02119c45388890265020e2158d8301da00046848d6b0336041401f8013002211e4714876f1905020608184e50b82153a03dce65139a3e32013cf35004d011e20e842107460144675400986d60fb41e3846b1b1a03849278d891906362c1f28b6b09c200246994027804e360c2ef8d890022011ca278c82808f004c0238d8700df0fc47224047a7363c8c42b4027800234240138d330206360c6c48d8b0026011c02acc8327361d2c7638128808f360c6c48d8b07be000468484b300260fd44da402783923bec0e48d831b12177c0098c8327361d4c40388571b0e4d0c004c62d0c46009a000c00100f600246c180471a6604246c481fd00aa31fc641810d127633aa023cd890382320c037810b1ad6011c6c280091b06004c10f939b08ae1d246c787770c6e1374655406f8012360c03d8001002201bc6c685ed1b1207f47538c83021a020c675406f810235ac08a8d8b002600446898e550e9e01bc0048d8300264e6c6c44083816a38543b240818012045403d879320ca4fe2023c0091b0604546c5807b0002177c00983d5008e12b42d184d3021e020469984e326a620743ef87770f8e4bec6558d8d0f5a361a040c001008e002402acb61216d011e03d805519d601340968011022a362c0048d8307aa0eb4271804716d63b941ff4047822a362c271813b00aa33ac1d680091b060004009850d0b8a17340238d6b0436362202acd89022a362c0048d8307aa01ec00085df0022114c0fe80ed043e121c641880110ba1f8c97e8d32801336240048d85022a362c03d801300220f6402a88010e9a020c6c3808119d63adc037408188721d9202ac0091b0a020406581151b160f6422980550002177c0e08c8301e2121c20e83a8819701ec87c4083822a362c1ec87e303e64bea040cd85022a362c1ec845300f600042ef801101020db40658d871aaa33ac0768421021a121c641880102961f8c1e64081895a361408a8d8b07b201ec00085df00260044041814b19060204400874d103e3adc2a18ceb0dfa1d941cc86310c9d020607881151b160f6422980010bbe056c2438ceb083a02020a5cd85022a362c1ec81d707f62daa041c4c9095a361408a8d8b07b2114c00085df0026137429f881d103e1f7c40092fb1b0e355c2e28467263a454420e8ceb01da121a004c0090296320a004cd89001233ac0418055021a10742108d8711820fb47cb410d802604546c583e51d6e1d4c40380e90002177c243845708a2363c6c380990e3204346bf4009822a362c03d801300221d9421c841d1b12361c228814b190603c41f2815b10021ffc3a687f300ee0024202414b80aa0044a02408386d604546c5801300220404084810b1a6635ac0dd817719d60fb4041814b0f02201c0ad81b9810e320a0adc07b1b1200443b281151b1600042ef80f107ca056a0bbc36b07da0424699810b1ad606ec08081151b16004c041814b1caa1d3c7788c831d6e05861f28d88822b05840dc81771b06133c08a41779b1205dc0dcc3f102c300440008ee51906177c0098d850372362463d845301e2087c6c184cf04c610740b084870c2a20043a68eb719d611042d290590c95098e10f8d8301e201ec00085df002600446aa92d119d60db475b8d870ea610849b741b99b0a36240088ee51906114c0dc821f80f600042ef801303fa4e6c791888c82fb505c641415b883a10e41d28486826735f46538d7e80f7079400040419b12320c1f28c7b09f2362a016ceb701d23f52000c02d0266360c02a80011b1a073402081091c623dd485b81a503661be415e889f1e5a23a47268f66808334cc6c4817d1b1600046c681331b0600841e88013043e361427183fb1906010439c85631caa32ac6b585771b0e22c403d841d02b5087e0998d8307da00820f9c4dd03ad000601680011a660424131817d1b1636242f085b10266360c02a8013034a06cc7ba81c9216e35ac83682bd03e6398c4f383a925ee159421b8d86800336240be8d8b0266360c010821f0002320a10fc17d1b16138409d8d890bc216c40998d830042004c10f42639b1205f46c585e10b6204cc6c18055004200b40098e311a6613840008c83043f0fbc28689da80030f44009800107da3612000c0f1038600043e38c8e82c73bbc6bf41338022058c10f8d8d02fa362c6c481331a66138401080131a26086c72a8d850e9e4e6c1fa8c82826700440e4885d0265087e753821e84ab403c655421f802207346c481339906)) (q (ReplayFast.packedGroup 6 0x237a020c0011a1200b4675803f0872360c6c480171ad604147fb80011a12362c009804500a900fe23380011a12005c6b58105005a33ac6c58013002200fc6c18041017602e407a81990046320c7c6885b08361db405f85631f4501060168ceb009e00fc6c180011a12005c6b58105005a33ac6c58013002202dc0cc8f8d0eda06d40cc8d6b00224254177823f1afa3f1c1a98d80807f00b40948cea802f000401f8d8d0aee074c00b81992542064a00bcd891b1600b4675803f1b1a119c2bb91511b060f7c0008d090966010c0e980110132039400980411a66040c7c6876d0eea1ebc3ef87dd25fa3614289841d071a005c02581a71ef9012e138830f049608f46be4041807e36340e9857708ce02640088111032e1c2416283431cc500fe0168ceb034e00fc0168ceb0802362400a8d8b0bc216c40008d09190a10e421d8d8326e612cc8228a3a807f00b467584011b1200540228d8b0bc2115404c80011a12004c0088199190a107421c8d83008612cc1ef803f090e20043f1877b0fb6207c7328e77071a0e442a18d851a660d7400c84652012019c1638ca2807f36240168ceb033203cc0b14015990603c400a402d8002342401680399ad6066c005402d880200e40168d8d0aee00fc6c284671b12002c0cc92f91c9e0104699403f880200e40168d8d039a004417784671906362c04c8373007e35ac2bb800b033206440c9801f049630ea01fc37301d20004684819b10b602d40658d82807300fc02584650136362c0008d091b12002c0cc819b1ad6071c01c8d33010236348a285770a9a1762040c0ed08aa138408a404b8022505a01fcd851b16000468480131b12002c0cc819b1ad600e4699804111aa36342f0803e8083000468480130bbe00fc6c685770bda1adc2f480331e7e4c7201fc4530386020201cc1c725f238e40889381208900b664180e9002b362c6c3809900023424641803b00b6004c0088d8907ca178422a807727c21d243a787df0eee1fc44108e771a6600b400a8d830966399429f8d8509ba4d0c30a86290392363c0728271267500b641487df08aa17846c380011a12004c23284691b0a363c26f8fe10c2e42c429f85410d0e1c042de83670962367473d40159b1636242f08c8307ca115400980011a1200ec03b8753100e121c20e87490eee39dc699809900b600448a7856320aa072407282711b3a35ac088801523d623a200acc831b1636241f280011a12004c01d80770e9220a42f0845507da361426f85bc8017002c6bf80871906005402b80011a12012c0828d6b020634cc009802d1106094412988ce805b0104951400b810e0004684804b020634cc00a80390106094400583d118f601041b591c9078d002e0438c83002a015c0008d09009604146b58095020634cc00581011b1203b401f8013002200b475b841d08421d346c3836d118213040f88d8d1afa115411c834f1b1e36040e288388107320c0008d090096040c69981010026220c0208ea2809700546c480011a1200fc009804b1b16020c042808719063c6c75b409f86da25ac2894087813e0052042c3d901963612041c04b1b1600546c480ed0002342401f80130022361c21080a10eb21dc40938083190602141e88086810b005400980011a1200fc6c48d8b1b0e10840418c8301da02843af880708a200442438519273e505c6c2408387ca00b2025cd8901da0004684803f0026012c64180831b0e3cc484e40838096320c00a8d8901da0004684803f0136004c086814b1b0a3c6c1ed404b9c6600566c480011a1200fc0098d831f3e1d643f18771002a0f7c02540159b12360c7cf87590ee21f8c00980011a1200fc00a804b9b1604940008d09020604146998d6b1d2e4a8c1d38d84802b3e7c3ac877101da12cc7c6801501d500e66c480ed0002342401f80130106362c01c8d8307be12cc7cf80eb0eb2005410540398106362c3508d8901da0004684803f002200e41b581331b0e108422880a1010a1d7c1e883e5100e320c245804b0ece17849488d8c826700e41b580831b161a846c480011a1200fc00980cb026636342f08455010a4f8420e8c830a26012c1f7896a826700e4065836b002205f405ac0990002342401f80131d6e00b420e85130982056a01cc0831b161a846c480ed0002342401f809b002636141ec8453010a10742108d8701320db401c84c126c235ac2b18e37190602d41ed40399b1236142298d8b0d42004c0088d8d0bc24f8401c40838d4236240008d09007e020c09981771b0a05847198d8282c3114c0b0417781da0004684803f00260fcc27884f91b1a34cc09681030ef21d5c7638f9f0142049c6c1841d095a012c7cc413381061a846c480ed0002342401f809b026636141f98e451b0e108422880a10eaa1d7c3ea8807091638cc2ef83f31c8a361c6c480131b0611144b185630ba636342d989c282671a846c480011a1200fc22981331b06058621583d3010904ce041801107f2021a041c6a11b1203b40008d09007e004c6418f911b0604cc75b802d0e921d4c20e8421100e361c04c810d02963614229848d0bbe020c6c683b926c2056e6b585630169020e0768453091a004c3e38d331d460444041414b87d63912099cd890026320c7c88d830d4203b41e88c7b01960dac6b38d871bda363484e84210eb21d7c3bd88070916) (q (ReplayFast.packedGroup 6 0x146a031c53500c5031e06a8246818b147435940c38cde481205fc66f1ed502ee300838281730af443540b78a8e2aca05acf811e1902be16b8be4815b155c01040a1981e2c6a01fc80b104a00fa04fc6711115025633c83071d2a4cfc0f181db03fe04ac10482b4810f4cfc15e8307261a131c3cd81ef0b9501861958060810b32e402240838de60af48574081968226bc0a28afa80ff426c5f4407b8d5e003a037c06f08b6118c6fa406f9be611746ff40678dd22fda030c5990cee1cf202dc8bb063d01564bf92ee80a341e410086aa809744949e340478af63a92022c211000101060c284130cf611cc0608181015e08243138249029100fe24985fe80773ac430c92ed0fcd00e6056826e805b327c1168daa804f325464f401d9972000200ac3391999004e0e5938680230fb4927400b8dc6169a004ca9116ba2c3a000c027001200041f68d828003002c6c5800907a20004684817b190600ec00a8d87002612cc0b48d88801700241f88026801305ec64180091b06445c0b3400982f6009c00584dd0012009c1b5800b09ba0f1c8e1924f008200447d9824f128d0046013846b1b1a05ec6418d8901e2363c22786150002016c00a8d870122004c69981c3003a00446bf86a304f20f5c76e8d8105ae4a84779401d82f6320c0788d8f002a361c0488d7d04fe20c48a44011804e11ac6c68d33038605ec64180f11b1e016c00a8d87012200443a692f3069e3602008c02708d6363469981c302f6320c07886150002342401d805b002a361c0488013250e0d3c6c0828507ae1a8423d91c91d8609446318cea80170004684817b1906016c01380151b0e024400981191b1e3624078801d005a002c6c4817b1906004c6c583e5002236342f089b8802336240bd8c831b160f9401c801d0016009c1b580151b0e00040098011039a13f44d981e9248a011a01cc01d02f6320c6c480f1002a361c01381191b1e11741b580011a1200ec009841d0072362c1f280770ea6201c24385e11b1a0014948403982f6320c6c480f1002a361c0008d0900b6009c0488013005b359c27c8d8d1a6604b408181c30ef6425c97982791b020d3c6bf401d80163624013836b02f6320c1e38b6b08d60f946c58559002a398400e400b804e04641b5802d0016493c00383c6801700540008d091ff6443c01c8ceb001606640cd84c50efe35aa01cc001221e009c0288f2e805b177c0bd8c831b1203c400a8d87004e04646c7845d0002342401d8013007211ac6c6802d0d424f846c58045007e38eca1d812c808b362400a8d87004e0464016842119d6014410a402d9b12009c0008013005a2dac01f847b13c100fe00989c28073009c1b58001078e00b68878f34804f009c01681c900023cda016c0012619009e6c280111a6600b401384e509c636346c58f6903323d4c0058cea804f00546c38d85004e00e497d83d1018600b201cc0151b0e0d9422c93e30fc100b6641802718f60004684803b002a361c6c2836508b2004c6c480f100ee1d243ea8404804f34cc6c4841d002a361c0088421083e33ac6c180511aba2a3446e8199036a35ac01680f3004d00b60dd80011a12040c6c280151b0e00b43bc877b0f1614240bc82710aca36340e6886f08de363c13c827f1afe09846be402d837600046848103002a361c6c2845900c2004c94e84e31b1638cc07c402784d235fa00fd2270805005e63c85d2802b00546c4803f005a004c00b8d830072320c9cd8753100e1d243ef874d01e2016c01f802719d6005417480451a663a8c95181c9003e35ac046804b037e36342338fc88097114c00b8d8301320044774827101ca11a46c788390d0e09e46be88171afe1074865404588a6005401f80410026005c6c1803919064e6c3a487770e9a03c402d80110a9e36342f583b905de35ac138808d03763ba2020c0011a1204040818116807f005c6c18013007e1d249cd8039190500fe26e80171b0600543ef87771da23614278812d1b1900e60638027802e360c0008d09004e137401c803f1b0a362400580ed08563b4422983d30332066c3f18d6b10020d24172403f80720044a2780148073009c26e809b011600540008d090026004464180e90016066c6b5803908ca0dcc27884f9088e363469982710206070c770846319a2363a01ccc8309ba005c6c18015000234240098d85226a197c3a487df0eee3edc0628713253a1752013c0011a1200e400a92a31a66051c6c680011a12040c00b8d8300263624013802d80de3612013c3d308a6153c27287810fd23eda00bc01500023424009812919d604340a58d851b12002c076819b1ad638cc6418c7b0cbe1d249518d330f8e051c6c64015800200b46758015008a010400b8d8308720fbc04f4017804e066400a80171ad600fc6c680011a1204140168ceb1b16004c7c6804b0ed9009e020802d19d60054022803f1b1a362c0008d090026004405b843926e636246c183df0bc212cc02a853f09ba13840138e391a6501560008d09103a012e3bb8e7700a901060168ceb002a011401f8d8d1b16000468480111b0a137c02080b7083a10e46c48d831da24e8497a4041807e36346c58d850002342400b8d6b020a00b46758013033201ec0948d82802b00fc6c68401002a362201fc02d19d6004401f843b087a0104059804a80ab01fc699404b839a) (ReplayFast.packedGroup 6 0x337c01b41b5808a0234045808f00f64cfc183930d18e233b46b6914103563ad20cec6dd2159066e16980bc815b02b405441639cae19f41228448808b261c397830d11ce08940a589791212011447140838106192c0b1819d2646020c61282fd169a306c00c8c1082c73a54268896081071c0c3958e910de61efc15e8e9500a6058c36986c31f2a020c85485ad2771020e379872b1d22058c2fa8e95023a1efc28b80830335058e15e81630c3a0cc2041c72b1d22191477c87bf01061b0c27c889a833719145b98b631f262d620cbd1150145006653187110bbe00642c98329032e0aa45ee83370e0a45cc43a8c23261a202c44e811d1e9e300a0cbc5df0326006457a80bb13be0ca42c9871118d645cc3398bb5237a308a0c9c197001e316c0cd800f032e064c33a82512336298c37b82bd00423af418393411f724a5a0cdc67504a2066c00c91b1125e1abc570419b832e19d40cd837f06c61c1428b8e8913c9066e0cb81350b5609448268ebd00f619420cbc00f04a24c34183933f268231c483e82bd033619d4128819723360c0467a419b803619d4128800f0df24c341839341023a0a3c0cb832708461c146ca88750d8a202c56641978036187a0c9c19900320cac33a8251125e006c2c68593057a008498683072682065c0c98e1a832f006c2c2801923361af438088751086184c1bf8d2b060230420c9c6e118ee08820a9ca2121f2390208dc19f0f2a4f0205bc1db0e45028e04b809901aa035c7de401f81da108400f80a2805702ec05b802b1f02406c42940b78a8e08044ec8cad016e0e5424c8c531ebe48cc393811b19821f2c2eb411b8a8e02a40cd85470152065c1228201016e0e546298cad13b21264712839d006e0dfc05d86850cb61b6437083ed02a6064c08d813b036a003c5a5870110e61f145908c1b15460aec8a541b5984230942fb8611108221344968b2b04222aa20a9c153137a046a0cbc201016e0e5462992330e4e12647af839d006e151c4ec8cad1f7205f40cb819b0cb206d406f80cd01c212e47de41b58d9a3bfc0c2850b283a0ef44658d5083372f143234197a4661c9c1ca8fb902fa151c1f6891b22ce054c98e8eff0cc902de6958727016e024c793854705a6267471b83ba816f02ec7938d2b0e4a065c12f80fd016e191c7dc8d2b0e4e151c83283ff077a1ac4377419785a6338a0c8c0350cfa1824121817c830b1a04159875c83031ccc66b417d8cc6340c333417b86a20a2205dd30d09324a3c3038609040619f40978c53222a02ea0bcc3f702ef055437c83ed261d058e93c904880af015c02483fe8173180405c911902c34fe416a401380263d820a2c6ed17ed04462ee86c5020502a618680a881f3044c88c40a9820a02a40b0872f1bd243c4749816300424efc65c80f90222079470a805102d2382485a8849102205140428b13143e26a48968b0e828b2a544ca90fd1521044607c82010e5e00840b180a902c243c47498111154629bc54a8a9f216a21044248815102205e44ec899523e22a5a088cde91d2632e40548111008a2c72088cde91d2632e405481690e5e1c346f48e9302c602a40b086cf21e242d44248085107a204465c8021162639e45878ea1206626a4273852519b503e6397870d0da20b54029816301521b347498c7101f205145908a6f15622c7485a88430222218c34280c321222c220a2c0f90e5e1c3436882d500a631c46f48e93015243c40bb90b71db205120bcca95153e39e45484145810a26545358a95153e0514292838482ef1cbc38686d105aa014c0108c7119fe37a436690f12392389c1e7817701fa42449f383fe82ef00846b180f91c563cea07cc72f0e1a1b4416a8053004231c46f48e931972058c05486cd0d9e07946fe8ea120de0dfc0f38169216a212442587fb0f7a05dc1ad829d1fa219a420080f9008a2ac450f88fd161105de0b180a91d2637a465c872f004205a485a884b0f7a21243fd870d0d9e07943688dfd1d42168c8378b6f06fe0b540298c710d9a3eac334840101f202145588a1f02f62c2207cca0f14d603e454441699642011455141639d2637a40548b291972011455340a99bd202a45ee872f0042191438686d105aa3a4c6f493bf02d207940b186cf20de05dc028913106fe4e240bc817d163e296c4fb8ae912de2ea20bec25910961ef45528bb514c62bd40bdc2a311f905e65918bb114be27f44b78af082ef1cbc8788e93191105a66f48c110e5e058c6f490f11d262c948198a01028a14946a541638e5e37a48788bf081531cbc6f490f117e21cbc6f481610042191438686cf0d9a02a40b1416787122d7c08141639846306c608866d03ca298c2cb81631092204487e8a0082c7184c1c4912b176902a628c8e79101e202c42388371846306c336861307122ed4054848482c31cbc38686d11e05056e24b812482970a5468d835a828f0dfc84f41339ea603ec7148e2e825b168c2d293e6813f0c9c388809e8217042c0d293f882570af474a88a3133904a624c8bc0824f2ab40078aae824b149441a4119a22222f208bc5a31d5a39c208ac6731855044669288650d29005e20980172075043687087251d3d0416322802080b72f4402d41038b2a302a080c5ab14e103e633b843081eb129c1c340678dc6019a079c1bb26c9001e34d800681d724a400d40cb8b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x206c04f423d801e4fc443e883d20ae303211dc195001e0f0a10fc21f026a0e6433d8e9b0b524b2c75f823b081a22ec077423b8cf6047a11cc24b00b5087e33d821e84431c3c42a8837182e3a74533421f8b5206241cc92cb0442254410f8a8084430afc0c487a1043f3a2c44741ff94ba0e7c0bdc32b15dd01361cc8e6d0099043e15e933f060e3d5c8cc4109857a0c1c180404da61a19ec4478f53043e08ec2d4804d03fe33143319395021e04240bd822083ff19ec447804d1ea6087c11d83990b52110c20892cb1f7207fc2618c09047108ee1cc85a90cf6110c2088fb91d7644c436984c303fe424211cc2eb0c8d087e10f930c84432594323421f873216a433d8443259610440f88c5284371b4c15241d18b3e004a0e5c66d1381055e1838021056643d40ab8072835f0acc98386af048a369480f8dd3035e0afc5b341b984020bb2081c3891af6040a09cc735037104ae33e80a3025504be108801c801b0c1c986933f0cd6065c006860104120424361400d860e1abc335800d03a20cfc1a08197044a0804986933f057a0bb409c926b021e04bc37b82f70c8e1ccc1598ed71c6e21bc5e28c331be23d8c32e855b0556160c94a8634827319ac0cb933f04020af417683070d5e00340e88225261a1c6c010803708ee086c10f929319420884399902f0566061476b85291d4e2f146198df10cba04e42c184d1099a109411c823d04762e9c31581ca847b2e740458b3484770c1c61989e48473281c4c58a35145a14ec94a4221843e0894323421f8cd6065c100933f006e4c3415e88a284370d043358197267e080415e82ed1a8100360cb8201060e4c3499f82bd04b6086c10f82ed001a338210fcbcf0411086e986933f057a180437b87f90db2248c0a941158402045436c41498c1200c412682cb1cce05248bf42159602492c540420b88b2436497d41ff88da3e720fecca513a507ce1c484ae83db27440c9899883d3231442a414fa0a6053a0ebc44508e60dfc4528012812f025c04c8fd2839f186400041cba1ae17920dccf1918d105de50d8127162a32d2017c07b005d04ce0f68c8a812301ec43a86db10aa1c3c009407b8e0a01ec29c807b0e021b8c3728bf10c02255437082bd010e1b6203dc7010dc601ec048813312f6073c88784990dc20af409782d8826701ec048910f039e02ec24c813311de04bc3e0413380f604cc7dc8020826701ec048910f16c2073c24c87050a2e04cc0098021172e0e540aa81b902ee16342c58135146d06e6193832b052604d4512417780f6024405d88c516c20dfc0e784990e021aec35e897d12e63022099cffb151646da048c07b0176074c03d80bb0e0a14ec4d2819313f501ee0e5830700f607942b0407b8e021b8c3828e7327861c0437187051ce614c41e087350a2e01ec2d28683071604cc78c83ff03ce112c0bb83931d7200da03dc7050a621c043718e73151642f43828e9903722fd449781e5012201ec1948ae283731c0437186e5037228445f841b983721c04382867903ae255c3718e7283af19e40dc87050c82394c45985310932073c1bd8c0883731c144f281cb01761c1438086e303a614dc0dc864115ea064c60d41d3981a064c57341cb87021c1203dc07b167d0116022876a839301143b141c1808a20fa0dfc0451dd106f6022876883773d6c21a41b996ee064c55d411b88be046a0dac35b10ce407a0cec5530151004e0098c07044a067458b4013836a004c56f819317fd004e00986e7162e2f8c35f81b517fa27145b6802b1792006c2968705261a44a443a4013836a2ff44af8bff0326003c56f8701057a21d44218013180a19b485a8e1b180617d436286f70db2080408a8bc9003614b4091903c822b080c3cd4013836a2ffc0c98adf138a2db44af8013040604544e28b6d173e1904339919b18050456100867d054e16a41cc8fea802706d45ff819315be19f44e28b6d001e2a5c5fe86fd12be2f242968115173e1ccc8178307056619047df8397002601cc2ad9294836b2ffc0da8c051d92257c336800f261a0af43808e1b2336047443a85f51806210c40586f722561b645cf808702222f220dacbff1d921c0443a8843036a19cc8958b9e836b27145b6907b0c82300a0d5c65d0889067654b82d7033a301c473801d0422300a0cec2d7001e2ffa00ec30d11ce007208dc11b08c611546fd411b9bf2115c6ff40b98ff20c02047d30d25423aba046cdcb19f237546f08ff5085603b425d408b8ac600ac04585b1032a168c2a89044811705c4194858d0e1e158c01589890116174c83c811d205a046c6308bed17e61e740ce408b82e235dc0158307128e1fac6984089864e1a3203dc53513610116022807b0e02011403d86e50dc625e404487050a2e011437e8021060e0af44a985210172079403a4089808a4df4484407b808a0224046808b03562604399808f004222744b8800f060e4c340ab867900f645ac03981b519c2061413281d119d1023e43a88250f92210c04781bb0123462c3c9930c811f243c02281b912c216140108089011a02440478307261a055c0398ce1065a0c4c18b871d0d8e1b24307856b12b106ae0d581bb808a06e60078970835721d442189710cda06d4044808d0122022c99f8307057a4c34100907b0c1e25e42fa86f70db206e46b98cf30356249a0dcc6f724d6) (ReplayFast.packedGroup 6 0x10047298c0d175e359460f4115a786180437b811480cb02449e180650041024630091b522660244091867b001e3dc46064123802601ec43a880b001e2f640918f4e812318048da8015001e024409580210c8201c45ec8baf15de27e460f412b8c0244cc09540918c0244cc048812ba786064410182ec812318048da9133001e380401086410522024435781e51429040e0b48c1a81eb05ec52e40c595aa44b44cf40b98f46307a041c9fb00d714b4382887d107a1e1443a880b0b26003c6808ef502424c9489685e702da12d425b845500d6070c24a838f0b8620a43eb4071801e3032014c55b013d00662d88b5b00250056551800f801e01ec43a8843002a00a437e8c5b00320c1c095864680b341340094019860e2844006907b01050056007805900f621d44058843002a048c088401580e2005402c89cb00e22fd4014867d014601ec43a880b108614d415e930d267e080408e907b0392319c00c8bb480b301c45c58059002a1bf4323802904024c3418382bd040619f40cb80b90376066a02cc01500e2072c03d8875108621dc01486db0af2183c83d85f5018a080c100810300b218bc42a801317a6166468a80f5117e2322081c0710052080c0628015039601ec43a88430c1e17d483d8427261a1bdc5e640c5802a01c40e5807b10ea210c30785f50052080c10082fd0dee43a42164019919a004a00ac0c500521a0403d88751086005498683071422096c97b81b3027600345e9907b00322cfa062c0290d0201ec43a880b10864c341838a11023a096c97b858503664f24006815720f62fc2058ca8b002501c60388103004203140148631009a1bf42ad84750c8202c4341814504ca1274222865d0d7105165418aa107fd02c634180fd04be0ffc92a8a8280e300840628103216600a4468800f0162013425e82010c820df437c863104060b4c10d803702aa0b2446a8070816300a4010800f018a040c8598e6d11a20af43418443088a02c477781338e4a190437c86310d0606e435c86d30c1208248f28155116a01c2081c021018a00a4318804d001e1bf41bf8103029e004c099807500f621d440588a5128104ce1c9839b02f2252a081c021018a18c40268fcf113a0084062800f06fe01ec43a880b00262294318804d17a621f441e932f1785031637e86470052080c0148021001e0af434180a304021f0c03240878b4a104462a4065857a1bdc30086d90402021c986806502a5021e0d08922807f161c296803e805300a4043867911de003c03d887510860084986933f060e40bc9a089a1023a16143498af500e641ec56c88c5018a013456840878052003c0c9933f19fe081463881f5007719e4895892502f900a6043866d0076003c03d887510860b5c37e930d267e0c1c9a0820518e242d4309800103d607d409986470dee043c204834102061ea43f481450d0a45e4014414580f621ec3a188951b420ba43148d9a820701ec43a8843216a21ec3a187ab05ae086410e82a1028a4eca043caf70077040c0438685032619d4007807b10ea210c16b86fd00424cfc18382bd07a24d0475e820518e242d4307800103d607d42fc8283007608743d487d3046e1a4422b845d1ba2376432390930ae6394211bc3070e6a07946af93fa8207021c007807b10ea21ec3d5884305ae4cfc5538307268208146928145000207ac10e87a90fa61a22043c00f00f621d40c986751016210c11b8983261a4cfc67f811d1a4a308c8958c091772021c0818bde846f064c39a800f00f621ec3a1869527660a74010930d267e0c1c15e822111ca3b6463881e51bfa079c61688271abd088639a8307057a0d6c9a08ebd05f6358c3dd421f8b5631dc09a8abc840f0fc46db4117804215448858116839317d430082370c1d071e3398b7c836f1e2c0e4406f9a521164037419f8aae02a20c4c2d7010a3092063c49b0e6a00847af91ad0aa23b8c06381df18d1031e01a80cf018d05de090912d0a3e46520bac135248a253c19e416b913a004a09dc5e90bde0c545e2405b8042016c2d688a904020c2202dcf150276016c0bb413b80423c54205839b02e9016e15f8c170026299c341898900420c1c0268a0500ea2cac5f081211dea20244098e7d102a1e1c8f8816b17ee04ec1229021080e081c844805b11561b4c1de851482ef004c60b8a67004201345f08a051046312c5a841758042227461381770b3e305c533804d17c21a0c502807502ea4bdc12041778cda30820bacb51065209ec09085970dbe1c845c091230f3a2fdc2d88d07033d005e341898901c2080c0bb8175130a103c2cf8201006e248414b801682eb004c341817702ea2d420bbc1c7044d05d65338021009a2f8450288231ee2305a0a2c279050608ba059cdcb1b8a15946b8409f87fe0082026c04d0aaa02a2026c04d225602cc007809f043e062400983990b523ee478291bd13ba257411d86ff10ea20940a28683088610048e08bee828b3c144ee86ff10e6205443b8875183e257436d80130e1e28540bb885517de05d48f886b4816744ac04f821f0312004c1cc85a91f72295c5028195182e2fdc2928bf7016619ac341869904421b7461040b3a3fa381a04fc1e50b520e6409a84d9093e123c26d8517009a3ee410f8189002608ec7df81b7016608f460b8587028a2fdc6138c210fd62be45a884e90dba)) (q (ReplayFast.packedGroup 6 0x1400a800f183600bc5904049801e1b6c58581e8807f00fc02080070e664cfc88280948083001437e86470082001c4b081e3057e06a41924041800e06bc01f4007807e001c03d8875001e1b6c33c80410d5e00348178a5d01b62d2a020c0410cf2001c183902f0b3a158400340418cf20104003933f19fe31c4102860902f9010601f86310042013420e83d1002a003c5ec8a5d13f601ac606403b81c608e2017c2111e1e4642003c00523b200841e88015001e001c128867d1642297460d89fb00763034017853b1a0221d443d887310fa202c3d588510f8a20f42f3804117b201340158baf0786336c05c40418a76164c108806b02424c9425b84b508521b1436481410c7208bc908833305bd00ee00789fb130a41c45db8012800f008401d804d083a003c00383d1002a074c52e808317b100ee003800523b2005400780871972463c0e98baf15de231407a8a5d183625b404e82111861001e0108007007600fe002833a80773e0433c8215124a0bfc0fb4007801e008401f912b220e3af467f82d30082001c353892505fe07dc096803b0da61b3471085ef0cf221a44cb8664808333f46d7855120a900fe00286fd007e18c4323403f8042001437e9107007e37f417f8646807f33fc010800f0daa0b0408b8cfd000e00ec49281f6800f0a440384005801e0194010803f000a01043208291000e0afc16082af022e012450a8cfd073d001e003804983ca0102003c00f00ca0084020803f000a012438a8f4d19fa36bc37385210aa24154169870110ee001c05789fa8093001403280210c8200fc1488071007e00140328021008219047c0829100c2031c00780650042190401f800500ae2c443808875052201245ec89fb00c62972024c03f000a003c03280210082190402b8b110e0237f4169829100c2261475e815d19fe4f9c43a880b231e28f40348a2f131a451c638865700920092034c32b0189001e00786db000e2b52030c00f0c7a07fa02bc03f004201041e08a8b0a962a0402b8c708083001401f800f00ca008430080410c820a4403491b300e20afc8da806080e3003c1578a15073d01a6007806500420104721806193a2005401f8005004219040384041800a00fc00a800f1422074c5f7852300e1001e5c78061148d001601f800f00ca008400a86fd009a001c89581fd27e221d443d88250e86010400286851ca60452020c01b0802104c00983c3120d001e0208021000e19ec3008097007e1bd41e085c90d3a01a42d2854b027101a601f8021009a07b4020867b007e1bd4007806500420f042e486850c8200549f8887b0e860452020c00f00ca0084026867b007e180400a86fd057e3dc40488041064a4d144e8864127e221ec3a18069025645e2034c00f00ca0084026867b1ee20afc01f809100820c949da89d127e221d4412880b042e14cc2cf801300360f0c4838e8b0802075c5ec40418c02025c003804101ca003c010804d0dfa19ec7b882bf02de03045d681fd27e221d441280690316104c0a480a48183180404b80070082039433d8f71057e1bd41e091190db212843e68e9b02b20fdc22640918082001c0668447044d01a6009801b078615a49e08904808719ec08f864d01dd01063008097019e037c1258526807f18049e1803f08c200fc122860102a24f0c81082bf040608040b1818e807f003c032802107a202440268f1501822d2c5908c0d17b24df443a882500860104009803f10be05c452e4041a78601040344043904a202c296841d001e16c45ad80130b6a00fc4528f4f14ba010c0b8902681bb180411840c1801e01940108091009a3c5437e81fd27e2043c00d8c0d10ea209406e8013120e10040608b4b17de3c4c52e40dda7860372087c00f0042024478a93c30786037646980688123003c03280210c8219f40488985021e2c4406e870110ea080433e8985001e307c2d886db169646bc7a3820310e2083452e40dd801e0194588800f183e2ebc5f78c0d235e11f406e410f8cfa02444c2800f00ca0084320802b0036043c2d88c1f16422ebc606847d0dce39a4735410f8c021bd425086d91c8e0f049e18f330a2a10640898c348123003c03280210c82180437e81910122043c8bc8685005638041578c1f16962c845d78f4726fa0e7c43d83290e86297431981e51819043e009800f00ca008432082af1622307c5a58baf17de1c047a3858b092e0e7c1948a5d03ca048c2918c0c812318049a282230d3a1d12043c00f1641019615e80650122021c508810f001e277400a807180e2003c5d78aef1bee307a087c0651422024411081d5021d021e01086410042013433d80650122180437b86d900f621ec3a18015001e04ec043812b1f1e0d1209dc00f00ca01ec43d87430c02005409d812b0d2d04ee010804d0036019404886010dee1b64247807b10ea2094007801306160f0c2b38569080205bc8c5860282571a1408acaef0d2a307a032c0651e2a19f408a900d0d36180437b86d902560b8c11f80652786077430086f70db24f0c4a7813b060e4fea09dc6f70c0249ac98641158c021bdc36c867d0256008432093c3129e2a6c10180650dfa4a640688e351eda0efa032c0910c021bdc36c848f00f6003c032811500363294091812b8c021bdc36c84a9278608041018c44824721f441e8875104a003c00983c30ace) (q (ReplayFast.packedGroup 6 0x1e5c0c482a3046500e6021803b008207945bc80c10052029c0aa86750072036c089847d00ae062415190c300da145c0a34039808600ec02085b30d5e2de40a98039008600ec02086af16f2054c49f8db302de206407a847d00d101062d580b6807314940f280c10b56009405385e310761d0c02a8041024a056c24780390132059a020c0f50082030c034405582de40e4099403b8d5e0afc158803b00aa085c4a28db3276901560f2802905561abc158815f0ab604cc3cb8189027235a2021c02903ca2d9433d8055014606243cb80810042156c1558043069a3792060c025018e03ac01c402983ca03242d68fbf0cf600a4051818301820afc010803b0086047c18d87ce8183079401286af019216b433d802902fe030401040c983ca1abc05380c9004a034415f81e3228d034635780d112c21ccc15f82b125424ed40da803b035a2512068c1e50d5e029c064c15500f600540578091012a084c23e82a3029e00840368e43028902fe2c48e1e816f009409982bf10b20c9201cc133000e182c2d581330072399c62691ec814f009400740558266029a014c0b701461ca401480e12316015473380a703320c3c1a98fe706ae0c841e486d70da21b5406886610d3611bc1158515031235346d48dbf1aee440c08382770f2100a6070918b082a11942338353064203bc1e486d70da2406439f860b0a2a00a205bc055016e028e49580a2814f03dc05380990192034c06a80d701ca469447040a781ee015405b815701ca059c23789ba80ab092c19283230daa4ec201cc1090292059a012c1e5208200940bf82450cfa029c02a4025802e055483180910ce6053c03d8115012a062c0128c3910c5009612280250cfa1a9405f8685053a00e43a3418b812a11f403d417383163762072c13301ee05a2068c0e101a2035c32a408ba20e1cdc2f4808a81b303640a083048097012c010819f01ca01c207cc72d1c3a03e41ba40e58042067c0f281530242018a025cc29033a0474010804b2212079c0ef817303be0d541a581e70b46047439a802122123ed41ce8551278e140c83c86d303de083c14d80e524a619a20c5cde10aca35d20c4c07b0b66020a063c5870b16031a0c3c3d1071d06161e8838c83030f44244407787a201da0bec3d1076505ee2b185ae82f3158c2ec40138afa004a0b4c57f0025059e2c0801282cb160c0094157882e004a0a4c419002505062e28012827b06340094133830e004a084c4a7002503ee254801281ef168400940e78b3a004a06cc59b0025033625080128157086c47b408f82124c32046c67302cd007e228801e802300446b04055a786015201dc0cf0075022e33c8b5680db19b4909406780ce01b2040c04d0041019e033804d00c61634009889d0c9d01b603185990121019e031859700e1018661f81cf1881009616680d8802f00843408641029e00940368245047e019c07090e719a6005c3d18181005641c400985d30282251c223806100ca01ac040920680c3022c0314017804a01b411f8067222a038405b8061002e0242030d11505661a04030899720b9018620e864100da009411f806701c2258415987330d0201842d78447039a3d4435c865d0b064eec36786d7094e156c1e78a9b013d018601281db00cd00fe05c8061007e19cc017406d8566080404680e101be3d8c027802512c244543998681011e0bd41f3843b0d7200dc7d386d300da096c2238f591df9023e1598f63004a1ccc340926f1aa102360128067a22a27ca012c681015600940538184804b079c4b0911505661ccc34086b902a6080c320865d0cb6090c12280ab0d0a033406780e702aa053c2fb858507a2019c18383470016078407d80f705a60b3c04685af0ac6248c37d84dd012219cc307861b011e21044248025109a1fec1bf83a912020fdc496835d260a0594050820b085e34142388c81110e31d2047c5071965023601584a324e1019e4b0911505661ccc34086b901a2190406690e70cba090c12280ab0d0a053c0aa825104b63abc04780f703c200340ab8ff90bb6019c2e5861b0b060eb42d781410fda0232055c2b30e661a0435c8685222a0554320814f0bee258420e804d027a3c5484480ab0026090c0d5847702a60dfc1cd83f7006e18441618841109221344088169060e04cc155814882d3053c005892d0142058c29788a482c702442d48070800b00140c44155800a308202dc00500b5005e002801680ff001403f408b800a022a0a9c0051409028600280a081030014040414f800a30920a4c00505cd05160028480828300140ca413b800a14aa09cc0050fd504b600286988257001413d4123800a2bb208bc00513ad04560028988822700145f9410f800a2fa207ac005160d036e0028b90818f00145d240c5800a2c3205cc005153902be0028aa8814b00145724097800a304a04ac005184d02460028bba810f00145a84083800a2fda03dc005182d01c60028be080d7001457d4069800a2c9a032c00514e5018e0028a6680c300145434057800a2a4a024c00514d101060028a6c807f0014547402f8b2214bc0f94015800a2caa007c00515f1001e24d8012800b001437e8647001e19f4003819714ed003e00a802f0082003c1578007000a306c60f8b4b0cf20c9c8c887331f7e21d47f88048802b0054017c00f15dd005600a82a3007e) (ReplayFast.packedGroup 6 0x840aa86dd02a6013400b800d1756002a001c003001e007c00280210056000c37d801500324efc01192a1000e07e402c870f000a00840aa8003029e00ac37d80150032015a003c031000e391a011ccff1cfe24540188006803f0084002802b00061bec00a8019025600ec0a74019800a01340148101043d00560018ebd001f005c3234003800a00840268601001e4f0c00a8003057e054472b8245207e080c1008023008600cc8554003802a2844001802102a6001402681550dba04ec095800a802b003c9e1800500420134012817507ee0462007c0050042013400785ab00520052007c063000a0084026918f003200ac75e815d1422055436e80af027202440078095185e097200cc063000a0084026800f013a024200ac135043e1b3c26a400b80ce001401580830122018c03d8087031614944504003800a00ac39a80210aa2168c39d81150272014400281e500c6008402680910096463c007809d00060b4c66e400580e21b7c057800b001e0064002801502a6007c041869510c6202c8968063005200da00fc01500e21b7c057800b001e006400284dd007201b401a4015803e0054057800b001e00140aa803f0426053a01fc00b001e012401480630656055434280af000a0a8c300804f212200fc04886c10c75013e005800f0052018c1958039010602bc0388005046a095c3dc8153101a44b2024c00b00e21b7c0578005001e0a8c00c80690256021c19386010d1e00fe0aa8685003201a484881451c95007e03886df0016003c034930d267e047401f868502aa31c4102907d03ea04ac04383272122007c048403f8016001499f80710dbe02bc007801918e241f401bc12b006b0224043402f81be3a1200cc01b225601c42ca80908017002c0108019261a4cfc100811d02aa01c408a8091011a1b1424984911f26020c28b80ab028201d200cc07102aa00140058091038e2124408801900d205142ca87111c960ca403181e500f627fc04186a10316210c43186a50d0a03743234019801600640484023829204f401b4019800a055435080690b2a0e240e3884310c60064043818b0d5210cc14e809b1b49006601080050d42012c32380190119007e2ca886d0e7a211c40681108033124c24880b10105002e7ee800b00d2016c043806300e204ac194801f00fa44ac03d805b010e018c194812b00e201a40a9807517024cac00c8082803f016c043800b00c60ca4095807100ce09440348f1500f621c4390873d0f0620dc3ce880d0046054c03a812106d24c942f3816d0346125401e801e804701c402d80871046054a005c6831c460d5c00580bd006a00cc011900a80170d640494005815e025403f8081000a28440454005800a0aac002930d023a006c00b802f17a60294087849102aa4d0400584b6805f01c4002930d023a005c00780831cf205549a0800b901e211c692808f029d001600b9107002e00149a08072800b055400b84dd00da00e400d802100d233fc017812d1bfa0ae43208fa11172053c002804f001610740b5922f078a058a017c0211f7e1904002c0170072054c0aa803f0e6644040008069014200140628127005e01aa01fc01700920194193803e8117001400a408180fe025400b80810042152c0f28dfd05860af40458acb03be0562040c0950042025c038407f80e2025403f808100f6008404bc64102a605540a785f70106147c09f86310121020636f83070042005c03484dd007201b400a808700f60aec320815501b2053c2fb907b0926002c762407f82a60254297807f02420202017c327005e03d2040c0630e6619e45b2805501222da40aa407f804219040a98307010201fc00a8177010501fe03f814e8103053c040807f82a6005c031800f012e404c407884700fd025e07b89608103005c01c814f02a6163c08b800f010e208c0b58091013a068c3cc884500ff34940aa407d82e202fa036c12b0072020a034c069002e055433a800e80d30254336815480ab03dc39440419a6a2fc201cc0290082191c020802b02aa0afc37a8f810c02446436c80cd0e1e008402193b5049a1f0c35780f9268a45e401c800f02a601c404a806300ea032a01cc6f5057e180436c922d0056077c89583af12fe4f9c03e803880870afc0214041942200ac0208155029e25840e8870f00ad01060a7815500ce463c67f93e700aa0104031800f012205140a6405580d2053a020c12302aa17dc7ee87408077015c0aa402b80560082018c0310596399c0f893d926b900ae015803b0fdd00ae020802b02aa151c0a78e8900aa01a638b805680ab010402a806d0a8e3a240338155029e17dc026802b024615bc034406d8e661c3c073906080d301042a38e8900ce05540a785f7009a00ac091849909a6039c38783e880ab01542a3803b0932230c020864680af019c00782e100c501562a38499208e00ac02086470dea48c2021d3d926ba0c92020c6f10932010c09b804100563e52020c0550a9200ec37880430252126402b836b00823dda02bc043238a1c941698e9e80ab152401d80430932230c01040438de21524086904711fe22042a490470de212640159230808303843d292c880771be405d8499007604dc7ca403b8df202ec24c802124623c9a01cc4fd09d6027a014c02903ca1abc053803b16f2054c4a380410072025c03f893f0172)))) (q (q (ReplayFast.packedGroup 5 0x9400c934300460072012cbf1134e381c58c4023a2de1ac4234869e803346fc58e40138006003c398872f065a0d6c07f8011000a002400b894711ce052c881800b025e0102004c00311ce1cc400893430e5e00840548017128e052c196835b01fe00240cc805501ee008c00c86d70026069c1fe83f718e609ac15b8fd104e2009488181c5005100960018017004202a42aa88e70e62003c587857516122c745928b2119b22c4a00cc0030012008c39780f711ce004400b93bf065a0d6c07f82d5003203f43b0811d034a04c40d88013091e0de470581eb16ca0092014c00311ce1cc400893430e5e005c4a3814b065a1514881811b003a0a0416d80ed1a8a07043aa8f9e804b000c3988017128e239c008934318e6000c397832d06b603fc15b828d11ce1cc40089343002e251c0a5801d0052009400f4029865a151414082db220603b46968d3902361ec2012c003002e0084054855511ce2c3c0128017011a2c82011c10500050026001872f065a0d6c07f800f21ee0024011401f802e29ba004c003001e1cbc196835b1e76471c113826b217641d40e8800900060b54007872f065a39741ad88e704b6389c36a87448013000c007832d04b61cbc1ad80210152397400b88e71e76471c11390bb1c4e052c2aa801b0a2e04743a285f5003e007401280091f26040a012cbb504222c2200fcaa7165e266c55183e90c1e282c424883d19b62a22008c0030e5e0cb41ad802101521554398800f003e332c8e3801102ca1b5c07d81608023000c397832d06b6007c01080a90aaa003c008817b0e5243dc07f864510fd0046001802101521cbc196835b00223fa41fb84448023000c01080a90e5e0cb4007801f21ee239c00b93bf06b603fc39882d505863bbc3228011056e0fdc302894c803f007c0d4802501ed007e001872f065a0d6c07f800f003e038c05a8731005e076c01080a90aaa00a408582d50dae0b0c02340298006003c00f8731005e05a4012c0030e62003c00f802f0e5e00840548017128e0cb4697802506b60a3413888e7003a017c1fe83f704da02cc0378173007a03c40de81bf008a1f443a687f700f200a40208211066900a67698dda804b000c01083f10151007e001802101520fc4001872f065a0d6c07f801f0047041415b401f8006239c00b93bf004202a405e801907ee181200cc0030e5e0cb41ad82d504d612fa00bc2250005005630c915f1929003e0568002801b0b543858e3709ad002e54a85b3153d001e0548002800b00bc1774003800a00ac010804d02aa000c18386af264604ac00383ab0246053c2fb812d00ce0fa2003c00500061abc09583072646) (ReplayFast.packedGroup 4 0x1a7c0708ef3057e236c08592a08033191400140158006191430a80050d3e113c234846d1b7636e46db836507ee05f46da87e10fe63b4a005c009045200040029333266e3704006800a8027004c1f880068027000c004861504520004322800707fa0fdc013800525c6004c6eb8dd1069e3ce46d140138c3237346f1834f007a0d7c016868a8013000c004802105320a2c39889470026265400187310c8a2a9c69e8707003d004e0018009051638dc05480211d56000414c802d07e2005400180091d56000439888e700420a2c14c8645115a251c5f88b25214a308a004c0210006190c0018005001e00440178dbf01be057c6a181c300ba002413880e3019e1cbc054801d0c4a38dc1ad8199016a32441468dc108c6002c68781b11ff233bc6b780e9036e03ca005c0051402186410340098006239c008800b0026002400780850081002e009800f0022002a009c0030012037c071800f02f200146df828b1d5636a40008731128e38dc6a68c9d045a1c1c4ca40098012004639880028013037c071800f02f200640028dbf1d5600041458da91c6e32741168a6e800b000c007832d0e5e1cc4473835b01fe005c00884012686001400480130032008c146801d22de0092011c003001e1cc4473872f065a005c008840106b603fc00280090026)) (q (ReplayFast.packedGroup 3 0xa000c02100061cc400180a90006004c00486150452000400785170aaa006c00a800b00320fc403083fd07ee009c00e85b10f2e37c40ec844f08ce4a8408e801f1bae37346f18ddd076200f40788885083e258c3fa87d50fb61ff40c2818703023a34701401f80be0a0c30c8d471ba2370c6e780f1007a258c3fa87f70e9a01140a18076803b002430a82290002017c8b785f308c60a0c30c8d471ba2370c0e180f1037e1d340fd822d11b10066000800507e24b8a00ac01300121854002801500321a7c070846f08da057c9748dbe802b006400185550012185400e40138006002430a8013000e155400a8019003b) (q (ReplayFast.packedGroup 1 0x5c00480011d66008400380032542014c15f855502164e4c19240018022002c00080051402003400793371a85003e00580010022431c5f8400b91ce) (ReplayFast.packedGroup 0 0x3061a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33428 : (runProg 6 (evenMask 217) (s33428,get4 s33428 0) p33428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h94 h96 h104 h114 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7834 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z189 u76 76),Z3866,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),(R Z5141 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2047,Z6773,Z2047,Z2047⟩,(R u126 Z2813 126)⟩,⟨⟨Z387,Z4352,Z387,Z387⟩,⟨Z1391,Z5454,Z1391,Z1391⟩,⟨Z2230,(R Z7043 u28 28),Z2230,Z2230⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z629,(R (R Z4727 u63 63) u127 127),Z629,Z629⟩,⟨Z1720,Z5710,Z1720,Z1720⟩,⟨(R Z2346 u125 125),(R Z7588 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z4973 u114 114),Z958,Z958⟩,⟨Z1928,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1928,Z1928⟩,(R u116 Z2640 116)⟩,⟨⟨Z269,(R (R Z3978 u76 76) u84 84),Z269,Z269⟩,⟨Z1189,(R (R Z5180 u84 84) u114 114),Z1189,Z1189⟩,⟨(R u121 Z2121 121),Z6849,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2878⟩,⟨⟨Z453,(R (R Z4510 u63 63) u127 127),Z453,Z453⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5498 u63 63) u114 114) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2247,(R Z7153 u104 104),Z2247,Z2247⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z677,(R Z4781 u76 76),Z677,Z677⟩,⟨(R Z1759 u114 114),(R Z5732 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u126 Z2384 126),(R Z7651 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z5018,Z1054,Z1054⟩,⟨Z1969,(R Z6567 u28 28),Z1969,Z1969⟩,(R u116 Z2698 116)⟩,⟨⟨(R u7 Z306 7),Z4086,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5262 u114 114),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2164,Z6884,Z2164,Z2164⟩,(R u57 Z2942 57)⟩,⟨⟨Z499,(R (R Z4588 u63 63) u127 127),Z499,Z499⟩,⟨(R u96 Z1585 96),Z5557,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2267,Z7245,Z2267,Z2267⟩,Z3333⟩,⟨⟨(R u7 Z722 7),(R Z4849 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1799,Z5759,Z1799,Z1799⟩,⟨(R Z2426 u63 63),(R Z7740 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5049,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6740,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),(R Z5292 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2196,Z6911,Z2196,Z2196⟩,Z3018⟩,⟨⟨Z545,(R Z4650 u114 114),Z545,Z545⟩,⟨(R u1 Z1666 1),Z5665,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2294 u76 76),(R Z7278 u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3382⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z4873 u76 76),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1831,(R (R Z5788 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2459,(R (R Z7760 u28 28) u104 104),Z2459,Z2459⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,(R Z4911 u84 84),Z919,Z919⟩,⟨(R Z1897 u53 53),(R Z5840 u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u71 Z1161 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,Z6815,Z2053,Z2053⟩,(R (R Z2847 u53 53) u63 63)⟩,⟨⟨(R u65 Z415 65),(R (R Z4367 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1424 90),(R (R Z5463 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2235,(R Z7097 u28 28),Z2235,Z2235⟩,(R u116 Z3114 116)⟩,⟨⟨Z638,(R (R Z4732 u63 63) u127 127),Z638,Z638⟩,⟨Z1729,Z5715,Z1729,Z1729⟩,⟨(R u62 Z2354 62),(R (R Z7592 u28 28) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),Z5002,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1936,Z5963,Z1936,Z1936⟩,(R u116 Z2645 116)⟩,⟨⟨Z288,(R Z4010 u76 76),Z288,Z288⟩,⟨(R Z1206 u32 32),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2128 121),Z6857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R Z464 u26 26),Z4524,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1510 62),(R (R Z5507 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2252,Z7159,Z2252,Z2252⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1763 u114 114),(R Z5738 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z2391 126),(R Z7694 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3782,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u117 Z1062 117),Z5027,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1974 u104 104),(R Z6679 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u116 (R (R Z2715 u84 84) u114 114) 116)⟩,⟨⟨(R u71 Z318 71),(R (R Z4117 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R (R Z5267 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6890,Z2171,Z2171⟩,(R u57 Z2947 57)⟩,⟨⟨Z514,Z4602,Z514,Z514⟩,⟨(R u96 Z1637 96),(R (R Z5571 u63 63) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2271,(R (R Z7252 u28 28) u104 104),Z2271,Z2271⟩,Z3351⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4856 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1814,(R (R Z5767 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2431,(R Z7744 u28 28),Z2431,Z2431⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1114 82),(R Z5071 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2019 71),Z6751,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u7 Z335 7),Z4246,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R Z5298 u114 114),Z1372,Z1372⟩,⟨Z2212,(R Z6922 u28 28),Z2212,Z2212⟩,(R u57 Z3032 57)⟩,⟨⟨Z561,(R (R Z4670 u63 63) u127 127),Z561,Z561⟩,⟨(R u1 Z1675 1),Z5673,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2318,Z7287,Z2318,Z2318⟩,Z3388⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4877 u76 76) u114 114),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1842 u52 52),Z5800,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u80 Z2484 80),Z7769,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,Z4926,Z926,Z926⟩,⟨(R u117 Z1903 117),(R (R Z5846 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R Z2584 u18 18) u52 52)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z6839 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z2851 u53 53) u63 63)⟩,⟨⟨(R u65 Z424 65),(R (R Z4420 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5475 u114 114),Z1461,Z1461⟩,⟨Z2239,(R Z7130 u28 28),Z2239,Z2239⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z647,(R (R (R Z4750 u63 63) u76 76) u127 127),Z647,Z647⟩,⟨Z1738,Z5723,Z1738,Z1738⟩,⟨(R u62 Z2362 62),Z7605,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5007,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1949,Z6051,Z1949,Z1949⟩,(R u116 Z2649 116)⟩,⟨⟨Z292,(R Z4030 u76 76),Z292,Z292⟩,⟨(R u96 Z1222 96),(R (R Z5221 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2149,Z6863,Z2149,Z2149⟩,(R u116 Z2911 116)⟩,⟨⟨(R u90 Z483 90),(R (R Z4550 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1574 u32 32),Z5532,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2256,Z7185,Z2256,Z2256⟩,(R u126 Z3304 126)⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1779,Z5744,Z1779,Z1779⟩,⟨Z2401,Z7714,Z2401,Z2401⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6723,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u117 Z2746 117)⟩,⟨⟨(R u71 Z322 71),(R Z4130 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5276 u63 63) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2180,Z6894,Z2180,Z2180⟩,(R u121 Z2957 121)⟩,⟨⟨Z519,(R (R Z4618 u63 63) u127 127),Z519,Z519⟩,⟨(R u96 Z1641 96),(R (R Z5586 u63 63) u127 127),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2279,Z7258,Z2279,Z2279⟩,Z3357⟩,⟨⟨(R u71 Z745 71),(R (R Z4862 u76 76) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z5772,Z1818,Z1818⟩,⟨Z2440,(R (R Z7749 u28 28) u104 104),Z2440,Z2440⟩,Z3611⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,⟨Z1129,(R Z5108 u84 84),Z1129,Z1129⟩,⟨Z2032,Z6756,Z2032,Z2032⟩,(R u62 Z2787 62)⟩,⟨⟨(R u7 Z341 7),Z4322,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,Z5304,Z1378,Z1378⟩,⟨Z2220,(R Z6993 u28 28),Z2220,Z2220⟩,(R u121 Z3047 121)⟩,⟨⟨Z609,(R (R (R Z4691 u63 63) u114 114) u127 127),Z609,Z609⟩,⟨(R u65 Z1695 65),(R (R Z5692 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2330,(R Z7354 u28 28),Z2330,Z2330⟩,Z3415⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4886 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u116 Z1852 116),(R (R Z5810 u63 63) u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u80 Z2499 80),(R Z7818 u104 104),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R Z4936 u63 63) u127 127),Z941,Z941⟩,⟨(R u117 Z1914 117),(R Z5854 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2632⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3915,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5172 u84 84) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2858⟩,⟨⟨(R u65 Z431 65),Z4486,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z5489,Z1485,Z1485⟩,⟨Z2243,Z7141,Z2243,Z2243⟩,(R u62 Z3189 62)⟩,⟨⟨Z652,(R Z4774 u76 76),Z652,Z652⟩,⟨Z1749,Z5727,Z1749,Z1749⟩,⟨(R u62 Z2368 62),Z7627,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u53 53),Z5013,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1957,Z6087,Z1957,Z1957⟩,Z2658⟩,⟨⟨Z296,(R (R (R Z4046 u63 63) u76 76) u127 127),Z296,Z296⟩,⟨Z1235,Z5251,Z1235,Z1235⟩,⟨Z2160,Z6868,Z2160,Z2160⟩,(R Z2928 u104 104)⟩,⟨⟨(R Z488 u76 76),Z4562,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 Z1580 96),Z5544,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2260,(R Z7228 u28 28),Z2260,Z2260⟩,Z3318⟩,⟨⟨Z705,(R Z4842 u76 76),Z705,Z705⟩,⟨Z1791,(R (R Z5751 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2408,(R Z7735 u28 28),Z2408,Z2408⟩,Z3530⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,⟨(R Z1099 u18 18),(R (R Z5041 u63 63) u127 127),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u7 Z1990 7),Z6731,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z327 71),(R Z4162 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1352,(R (R Z5284 u63 63) u127 127),Z1352,Z1352⟩,⟨(R Z2187 u122 122),Z6898,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z540 u76 76),(R Z4627 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z5658,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R Z2290 u76 76),Z7266,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3375⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1823,Z1823⟩,⟨(R Z2451 u127 127),(R (R Z7754 u28 28) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3633⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,⟨(R u7 Z1139 7),(R Z5128 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6760,Z2041,Z2041⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u71 Z363 71),Z4342,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,(R (R Z5312 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2224,(R Z6998 u28 28),Z2224,Z2224⟩,(R u121 Z3060 121)⟩,⟨⟨Z621,(R (R Z4707 u63 63) u127 127),Z621,Z621⟩,⟨(R u65 Z1703 65),(R (R Z5701 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2339,Z7367,Z2339,Z2339⟩,Z3424⟩,⟨⟨(R u65 Z851 65),(R (R Z4891 u76 76) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1859,(R Z5817 u114 114),Z1859,Z1859⟩,⟨(R u57 Z2515 57),(R Z7824 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1893,(R (R Z5831 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2547 121),(R Z7843 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3868,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5142 u84 84) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2048,(R Z6808 u28 28),Z2048,Z2048⟩,(R u126 Z2818 126)⟩,⟨⟨(R u1 Z389 1),Z4358,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z5457,Z1392,Z1392⟩,⟨Z2232,Z7044,Z2232,Z2232⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z631,(R (R Z4728 u63 63) u127 127),Z631,Z631⟩,⟨Z1723,(R Z5711 u114 114),Z1723,Z1723⟩,⟨(R Z2347 u125 125),(R Z7589 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z4977,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1929,(R (R Z5867 u63 63) u127 127),Z1929,Z1929⟩,(R u116 Z2642 116)⟩,⟨⟨Z270,(R Z3990 u76 76),Z270,Z270⟩,⟨Z1195,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z6852,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2888⟩,⟨⟨Z455,(R (R Z4512 u63 63) u127 127),Z455,Z455⟩,⟨(R (R Z1497 u94 94) u125 125),Z5500,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2248,Z7154,Z2248,Z2248⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z678 u16 16),(R Z4782 u76 76),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1760,Z5733,Z1760,Z1760⟩,⟨(R u126 Z2386 126),(R Z7690 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1056 117),Z5019,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1971 u104 104),(R Z6611 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u116 Z2700 116)⟩,⟨⟨(R u7 Z314 7),Z4090,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5263,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2166,Z6885,Z2166,Z2166⟩,(R u57 Z2943 57)⟩,⟨⟨Z500,Z4590,Z500,Z500⟩,⟨Z1590,(R (R Z5558 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2268,(R Z7248 u28 28),Z2268,Z2268⟩,Z3335⟩,⟨⟨(R u7 Z723 7),(R Z4850 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,(R (R Z5760 u63 63) u127 127),Z1805,Z1805⟩,⟨(R Z2427 u63 63),(R Z7741 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R (R Z5050 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z6741,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1365 u28 28),Z5295,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2198,(R Z6912 u104 104),Z2198,Z2198⟩,(R u57 Z3020 57)⟩,⟨⟨Z548,Z4654,Z548,Z548⟩,⟨(R u1 Z1669 1),Z5667,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2295,Z7279,Z2295,Z2295⟩,Z3384⟩,⟨⟨(R u80 Z799 80),(R Z4874 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1833,(R (R Z5795 u63 63) u127 127),Z1833,Z1833⟩,⟨(R Z2475 u64 64),(R (R Z7762 u28 28) u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,(R Z4914 u84 84),Z921,Z921⟩,⟨Z1899,(R Z5841 u114 114),Z1899,Z1899⟩,Z2566⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5150 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,Z6822,Z2054,Z2054⟩,(R Z2848 u53 53)⟩,⟨⟨(R u65 Z418 65),Z4380,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1427 96),Z5466,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2236,Z7121,Z2236,Z2236⟩,(R u116 Z3117 116)⟩,⟨⟨Z641,(R Z4740 u76 76),Z641,Z641⟩,⟨Z1732,(R (R Z5716 u63 63) u127 127),Z1732,Z1732⟩,⟨(R u62 Z2356 62),(R Z7593 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,Z5004,Z969,Z969⟩,⟨Z1937,Z6029,Z1937,Z1937⟩,(R u116 Z2646 116)⟩,⟨⟨Z289,(R Z4014 u76 76),Z289,Z289⟩,⟨(R Z1207 u32 32),Z5211,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2131,(R Z6858 u104 104),Z2131,Z2131⟩,(R u116 Z2905 116)⟩,⟨⟨(R u90 Z472 90),Z4528,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1520 62),(R (R Z5508 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2253,(R Z7163 u104 104),Z2253,Z2253⟩,(R u126 Z3301 126)⟩,⟨⟨Z683,(R Z4816 u76 76),Z683,Z683⟩,⟨(R Z1764 u114 114),(R Z5740 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u126 Z2393 126),(R Z7696 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1064 117),(R (R Z5028 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,Z6713,Z1975,Z1975⟩,(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,⟨⟨(R u71 Z319 71),(R (R Z4118 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),Z5270,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,(R Z6891 u28 28),Z2173,Z2173⟩,(R u57 Z2948 57)⟩,⟨⟨Z515,Z4604,Z515,Z515⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2273,(R Z7253 u28 28),Z2273,Z2273⟩,Z3352⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1815,(R Z5768 u114 114),Z1815,Z1815⟩,⟨Z2432,(R Z7745 u28 28),Z2432,Z2432⟩,Z3606⟩⟩,⟨⟨⟨Z155,Z3831,Z155,Z155⟩,⟨(R u82 Z1115 82),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2021 71),Z6753,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2772⟩,⟨⟨(R u7 Z337 7),(R (R Z4249 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R Z5300 u114 114),Z1373,Z1373⟩,⟨Z2216,(R Z6961 u28 28),Z2216,Z2216⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4674 u114 114),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1689 65),(R (R Z5679 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2320,(R Z7322 u28 28),Z2320,Z2320⟩,Z3390⟩,⟨⟨Z811,(R (R (R Z4882 u63 63) u76 76) u127 127),Z811,Z811⟩,⟨Z1846,(R (R Z5801 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u80 Z2487 80),(R Z7798 u104 104),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z4927,Z932,Z932⟩,⟨(R u117 Z1905 117),Z5850,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z2586 u18 18) u52 52)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5163 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z6840 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u65 Z427 65),Z4472,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1471,(R (R Z5480 u63 63) u127 127),Z1471,Z1471⟩,⟨Z2240,(R (R Z7132 u28 28) u104 104),Z2240,Z2240⟩,(R u62 Z3181 62)⟩,⟨⟨Z649,(R (R Z4759 u76 76) u84 84),Z649,Z649⟩,⟨Z1739,(R (R Z5724 u63 63) u127 127),Z1739,Z1739⟩,⟨(R u62 Z2364 62),(R Z7613 u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5009,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1950,Z6071,Z1950,Z1950⟩,Z2651⟩,⟨⟨Z293,(R Z4032 u76 76),Z293,Z293⟩,⟨(R u96 Z1223 96),(R Z5229 u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2151,(R Z6864 u104 104),Z2151,Z2151⟩,Z2913⟩,⟨⟨Z484,(R (R Z4551 u63 63) u127 127),Z484,Z484⟩,⟨(R (R Z1577 u32 32) u63 63),Z5535,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2257,(R Z7217 u28 28),Z2257,Z2257⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u80 Z691 80),(R Z4838 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1787,Z5745,Z1787,Z1787⟩,⟨Z2402,Z7727,Z2402,Z2402⟩,Z3521⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3792,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1079,(R (R Z5035 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z6724,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u71 Z324 71),(R Z4142 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5278,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2183 u122 122),Z6895,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z2961 121)⟩,⟨⟨Z532,(R (R Z4619 u63 63) u127 127),Z532,Z532⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5653,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2280,Z7261,Z2280,Z2280⟩,Z3359⟩,⟨⟨(R u71 Z746 71),(R Z4863 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R (R Z5773 u63 63) u127 127),Z1819,Z1819⟩,⟨(R Z2448 u127 127),(R Z7750 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3613⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,⟨(R u7 Z1132 7),(R Z5113 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,Z6757,Z2035,Z2035⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z344 7),Z4330,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1379,Z5305,Z1379,Z1379⟩,⟨Z2221,(R Z6995 u28 28),Z2221,Z2221⟩,(R u121 Z3048 121)⟩,⟨⟨Z615,(R (R (R Z4692 u63 63) u114 114) u127 127),Z615,Z615⟩,⟨(R u65 Z1698 65),(R Z5693 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2332,(R Z7356 u28 28),Z2332,Z2332⟩,Z3417⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4887 u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1853,Z5814,Z1853,Z1853⟩,⟨(R Z2501 u104 104),Z7820,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z942,(R Z4960 u114 114),Z942,Z942⟩,⟨Z1919,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1919,Z1919⟩,(R Z2634 u52 52)⟩,⟨⟨Z247,Z3927,Z247,Z247⟩,⟨Z1177,(R Z5175 u84 84),Z1177,Z1177⟩,⟨(R u121 Z2115 121),(R Z6844 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u117 Z2863 117)⟩,⟨⟨Z436,(R Z4490 u114 114),Z436,Z436⟩,⟨Z1487,Z5492,Z1487,Z1487⟩,⟨Z2244,Z7145,Z2244,Z2244⟩,(R u62 Z3191 62)⟩,⟨⟨Z657,(R Z4775 u76 76),Z657,Z657⟩,⟨Z1751,Z5729,Z1751,Z1751⟩,⟨(R u126 Z2377 126),(R Z7645 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1047 u53 53),Z5014,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1959,(R Z6215 u104 104),Z1959,Z1959⟩,Z2659⟩,⟨⟨Z297,Z4062,Z297,Z297⟩,⟨(R u57 Z1248 57),(R (R Z5257 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2161,(R Z6869 u104 104),Z2161,Z2161⟩,(R u57 Z2938 57)⟩,⟨⟨Z493,Z4570,Z493,Z493⟩,⟨(R u96 Z1581 96),Z5546,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2261,Z7234,Z2261,Z2261⟩,Z3319⟩,⟨⟨(R u7 Z716 7),(R (R Z4843 u76 76) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1793,(R (R Z5752 u63 63) u127 127),Z1793,Z1793⟩,⟨Z2412,(R (R Z7736 u28 28) u104 104),Z2412,Z2412⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3822,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u18 18),(R Z5042 u114 114),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1992 7),Z6735,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z328 71),(R (R Z4166 u84 84) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R Z5286 u114 114),Z1358,Z1358⟩,⟨(R Z2188 u122 122),Z6900,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z541 u76 76),Z4642,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5660,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R Z2291 u76 76),(R Z7267 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3376⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z4869 u76 76),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1825,Z5781,Z1825,Z1825⟩,⟨(R Z2452 u127 127),(R Z7756 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3635⟩⟩,⟨⟨⟨Z166,Z3862,Z166,Z166⟩,⟨(R u7 Z1141 7),(R (R Z5132 u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,Z6761,Z2042,Z2042⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4346 u114 114),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1388,Z5429,Z1388,Z1388⟩,⟨Z2225,(R Z7000 u28 28),Z2225,Z2225⟩,(R Z3069 u127 127)⟩,⟨⟨Z623,(R (R Z4708 u63 63) u127 127),Z623,Z623⟩,⟨(R u65 Z1704 65),(R (R Z5706 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2342 u125 125),Z7370,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3425⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),Z5821,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2516 57),(R Z7826 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R u82 Z913 82) u84 84) u114 114)⟩,⟨(R Z1894 u53 53),(R (R Z5836 u63 63) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2548 121)⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3873,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5145 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2050,Z6811,Z2050,Z2050⟩,Z2825⟩,⟨⟨(R u1 Z392 1),Z4362,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z5458 u114 114),Z1393,Z1393⟩,⟨Z2233,Z7047,Z2233,Z2233⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨Z632,(R (R Z4730 u63 63) u127 127),Z632,Z632⟩,⟨Z1724,Z5712,Z1724,Z1724⟩,⟨Z2348,(R Z7590 u28 28),Z2348,Z2348⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z4978 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R (R Z5868 u63 63) u127 127),Z1931,Z1931⟩,(R u116 Z2643 116)⟩,⟨⟨Z286,(R Z4002 u76 76),Z286,Z286⟩,⟨Z1201,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1201,Z1201⟩,⟨(R u121 Z2125 121),Z6853,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R Z461 u26 26),Z4514,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5502 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2249,Z7155,Z2249,Z2249⟩,(R u126 Z3202 126)⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1761 u114 114),Z5736,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u126 Z2388 126),(R (R Z7692 u28 28) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1058 117),(R (R Z5020 u63 63) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1972 u104 104),Z6615,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u116 Z2709 116)⟩,⟨⟨(R u7 Z315 7),Z4102,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),Z5265,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2167,Z6888,Z2167,Z2167⟩,(R u57 Z2945 57)⟩,⟨⟨Z503,Z4594,Z503,Z503⟩,⟨Z1591,(R (R Z5565 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2269,(R Z7249 u28 28),Z2269,Z2269⟩,Z3337⟩,⟨⟨(R u7 Z725 7),(R Z4852 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1808,Z5761,Z1808,Z1808⟩,⟨Z2428,(R Z7742 u28 28),Z2428,Z2428⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1108 82),(R (R Z5055 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2016 71),(R Z6743 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨Z2207,Z6913,Z2207,Z2207⟩,(R u57 Z3021 57)⟩,⟨⟨Z550,Z4662,Z550,Z550⟩,⟨(R u1 Z1672 1),Z5669,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2310,(R Z7283 u104 104),Z2310,Z2310⟩,Z3385⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1836,(R Z5796 u114 114),Z1836,Z1836⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7763 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R Z4919 u84 84),Z922,Z922⟩,⟨(R u117 Z1900 117),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2581 u52 52)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5151 u84 84) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,(R Z6829 u28 28),Z2055,Z2055⟩,(R (R Z2849 u53 53) u63 63)⟩,⟨⟨(R u65 Z421 65),(R (R Z4418 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5471,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2237,Z7124,Z2237,Z2237⟩,(R Z3120 u122 122)⟩,⟨⟨Z644,(R (R Z4745 u76 76) u114 114),Z644,Z644⟩,⟨Z1734,Z5718,Z1734,Z1734⟩,⟨(R u62 Z2358 62),(R Z7594 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,Z5005,Z976,Z976⟩,⟨Z1942,Z6031,Z1942,Z1942⟩,(R u116 Z2647 116)⟩,⟨⟨Z290,(R Z4022 u76 76),Z290,Z290⟩,⟨(R u96 Z1210 96),(R Z5216 u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2136,Z6859,Z2136,Z2136⟩,Z2908⟩,⟨⟨Z473,Z4534,Z473,Z473⟩,⟨Z1553,Z5525,Z1553,Z1553⟩,⟨Z2254,(R Z7178 u28 28),Z2254,Z2254⟩,(R u126 Z3302 126)⟩,⟨⟨Z685,(R Z4819 u76 76),Z685,Z685⟩,⟨Z1765,(R Z5741 u114 114),Z1765,Z1765⟩,⟨(R u126 Z2394 126),Z7698,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1067 117),Z5029,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1976 u104 104),Z6714,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u116 (R Z2717 u84 84) 116)⟩,⟨⟨(R u71 Z320 71),(R (R Z4119 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R Z5271 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2175,Z6892,Z2175,Z2175⟩,(R u121 Z2955 121)⟩,⟨⟨Z517,Z4610,Z517,Z517⟩,⟨(R u96 Z1639 96),(R (R Z5580 u63 63) u127 127),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2274,(R Z7254 u28 28),Z2274,Z2274⟩,Z3353⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4859 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1816,Z5769,Z1816,Z1816⟩,⟨Z2434,(R Z7747 u28 28),Z2434,Z2434⟩,Z3608⟩⟩,⟨⟨⟨Z156,Z3833,Z156,Z156⟩,⟨(R u82 Z1121 82),(R Z5100 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u71 Z2022 71),(R Z6754 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 Z2783 62)⟩,⟨⟨(R u7 Z338 7),(R (R Z4251 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R Z5301 u114 114),Z1375,Z1375⟩,⟨Z2217,(R Z6972 u28 28),Z2217,Z2217⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4686 u114 114),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1692 65),(R (R Z5686 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2323,(R Z7333 u28 28),Z2323,Z2323⟩,Z3412⟩,⟨⟨(R u1 Z823 1),(R (R Z4883 u76 76) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1847 116),(R Z5805 u114 114),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u80 Z2490 80),Z7799,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R Z4931 u114 114),Z938,Z938⟩,⟨(R u117 Z1909 117),(R (R Z5851 u63 63) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2613⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3895 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R Z6841 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u65 Z428 65),Z4474,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,(R Z5482 u114 114),Z1472,Z1472⟩,⟨Z2241,(R Z7133 u28 28),Z2241,Z2241⟩,(R u62 Z3182 62)⟩,⟨⟨Z650,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z650,Z650⟩,⟨Z1740,Z5725,Z1740,Z1740⟩,⟨(R u62 Z2365 62),Z7614,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5010,Z1023,Z1023⟩,⟨Z1955,Z6075,Z1955,Z1955⟩,Z2655⟩,⟨⟨Z294,(R Z4038 u76 76),Z294,Z294⟩,⟨(R u96 Z1228 96),Z5233,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2157,Z6865,Z2157,Z2157⟩,(R u116 Z2917 116)⟩,⟨⟨(R u90 Z485 90),(R (R Z4552 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5540,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2258,Z7223,Z2258,Z2258⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u80 Z693 80),(R Z4839 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1788,(R (R Z5746 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2403,(R Z7733 u28 28),Z2403,Z2403⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1090,(R Z5036 u114 114),Z1090,Z1090⟩,⟨(R u7 Z1986 7),Z6725,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u71 Z325 71),(R Z4150 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5279 u114 114),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2185 u122 122),(R Z6896 u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z2962 121)⟩,⟨⟨Z535,(R (R Z4620 u63 63) u127 127),Z535,Z535⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5656,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2282,Z7262,Z2282,Z2282⟩,Z3372⟩,⟨⟨(R u71 Z748 71),(R Z4865 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R Z5776 u114 114),Z1820,Z1820⟩,⟨Z2449,(R Z7751 u28 28),Z2449,Z2449⟩,Z3620⟩⟩,⟨⟨⟨Z162,Z3859,Z162,Z162⟩,⟨(R u7 Z1135 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2036,Z6758,Z2036,Z2036⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z361 71),Z4334,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,(R (R Z5306 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2222,(R (R Z6996 u28 28) u104 104),Z2222,Z2222⟩,(R u121 Z3058 121)⟩,⟨⟨Z618,Z4698,Z618,Z618⟩,⟨(R u65 Z1700 65),(R Z5695 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2334,(R (R Z7357 u28 28) u104 104),Z2334,Z2334⟩,Z3420⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u116 Z1854 116),(R (R Z5815 u63 63) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2507,Z7822,Z2507,Z2507⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z4964,Z943,Z943⟩,⟨Z1924,(R Z5860 u114 114),Z1924,Z1924⟩,(R Z2635 u52 52)⟩,⟨⟨Z267,Z3939,Z267,Z267⟩,⟨Z1182,(R Z5176 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z6845 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u117 Z2864 117)⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨Z1490,(R (R Z5493 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2245,Z7146,Z2245,Z2245⟩,(R u62 Z3192 62)⟩,⟨⟨Z669,(R Z4777 u76 76),Z669,Z669⟩,⟨Z1753,Z5730,Z1753,Z1753⟩,⟨(R u126 Z2380 126),(R (R Z7647 u28 28) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u53 53),(R Z5015 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1960,(R Z6411 u28 28),Z1960,Z1960⟩,Z2665⟩,⟨⟨Z298,Z4078,Z298,Z298⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5258,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2162,(R Z6874 u104 104),Z2162,Z2162⟩,(R u57 Z2939 57)⟩,⟨⟨Z496,Z4582,Z496,Z496⟩,⟨(R u96 Z1582 96),Z5549,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2262,(R Z7238 u28 28),Z2262,Z2262⟩,Z3321⟩,⟨⟨(R u7 Z719 7),(R Z4846 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1796,Z5754,Z1796,Z1796⟩,⟨(R Z2422 u63 63),(R Z7737 u28 28),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u18 18),(R (R (R Z5046 u63 63) u114 114) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u7 Z1993 7),(R Z6738 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z329 71),(R Z4170 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1359,Z5290,Z1359,Z1359⟩,⟨Z2189,(R Z6907 u28 28),Z2189,Z2189⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z543 u76 76),(R (R Z4646 u63 63) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1659,(R (R Z5662 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2292 u76 76),(R Z7273 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3378⟩,⟨⟨(R u80 Z788 80),(R (R Z4870 u76 76) u114 114),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1827,(R (R Z5782 u63 63) u127 127),Z1827,Z1827⟩,⟨(R Z2453 u127 127),(R Z7758 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3641⟩⟩,⟨⟨⟨Z180,Z3863,Z180,Z180⟩,⟨(R u7 Z1143 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R Z6769 u28 28),Z2044,Z2044⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z366 71),(R Z4348 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R (R Z5430 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2226,Z7040,Z2226,Z2226⟩,Z3071⟩,⟨⟨Z625,Z4722,Z625,Z625⟩,⟨Z1706,(R (R Z5707 u63 63) u127 127),Z1706,Z1706⟩,⟨(R Z2344 u125 125),(R Z7568 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3427⟩,⟨⟨(R u65 Z854 65),(R Z4895 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1864 116),(R (R Z5822 u63 63) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2521 57),Z7827,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z4910 u84 84),Z917,Z917⟩,⟨(R Z1895 u53 53),(R (R Z5837 u63 63) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3874,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R Z5146 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z6814,Z2052,Z2052⟩,Z2832⟩,⟨⟨(R u1 Z398 1),(R (R Z4366 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5462,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2234,Z7049,Z2234,Z2234⟩,(R u116 Z3105 116)⟩,⟨⟨Z635,(R (R Z4731 u63 63) u127 127),Z635,Z635⟩,⟨Z1726,Z5714,Z1726,Z1726⟩,⟨(R u62 Z2351 62),(R Z7591 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R Z5001 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1935,(R (R Z5872 u63 63) u127 127),Z1935,Z1935⟩,(R u116 Z2644 116)⟩,⟨⟨Z287,(R Z4006 u76 76),Z287,Z287⟩,⟨(R Z1203 u32 32),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z6856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨Z462,Z4518,Z462,Z462⟩,⟨(R u62 Z1509 62),Z5506,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2251,(R Z7158 u104 104),Z2251,Z2251⟩,(R u126 Z3207 126)⟩,⟨⟨(R u80 Z680 80),(R Z4808 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1762 u114 114),(R (R Z5737 u63 63) u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u126 Z2390 126),(R Z7693 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1060,(R Z5023 u114 114),Z1060,Z1060⟩,⟨(R Z1973 u104 104),(R Z6635 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩,⟨⟨(R u7 Z317 7),Z4114,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),Z5266,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2169,Z6889,Z2169,Z2169⟩,(R u57 Z2946 57)⟩,⟨⟨Z512,(R Z4598 u114 114),Z512,Z512⟩,⟨(R Z1605 u127 127),Z5570,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2270,(R Z7250 u28 28),Z2270,Z2270⟩,Z3339⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4854 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1813,(R Z5762 u114 114),Z1813,Z1813⟩,⟨Z2429,(R (R Z7743 u28 28) u104 104),Z2429,Z2429⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1109 82),(R (R Z5056 u63 63) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2018 71),Z6744,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨Z334,Z4218,Z334,Z334⟩,⟨Z1370,(R (R Z5297 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2210,Z6914,Z2210,Z2210⟩,(R u57 Z3022 57)⟩,⟨⟨Z555,Z4666,Z555,Z555⟩,⟨(R u1 Z1674 1),(R (R Z5671 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2316,(R Z7284 u104 104),Z2316,Z2316⟩,Z3386⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4876 u76 76),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R Z1839 u52 52),Z5799,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7767 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z924,(R (R (R Z4920 u63 63) u84 84) u127 127),Z924,Z924⟩,⟨Z1902,Z5845,Z1902,Z1902⟩,(R (R Z2582 u18 18) u52 52)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5155 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6832,Z2083,Z2083⟩,(R Z2850 u63 63)⟩,⟨⟨(R u65 Z422 65),(R (R Z4419 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R (R Z5472 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2238,(R Z7128 u28 28),Z2238,Z2238⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z646,(R Z4749 u76 76),Z646,Z646⟩,⟨Z1735,(R Z5719 u114 114),Z1735,Z1735⟩,⟨(R u62 Z2360 62),(R Z7596 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5006 u114 114),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1945,Z6035,Z1945,Z1945⟩,(R u116 Z2648 116)⟩,⟨⟨Z291,(R (R Z4026 u76 76) u114 114),Z291,Z291⟩,⟨(R u96 Z1217 96),Z5220,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2145,Z6860,Z2145,Z2145⟩,(R u116 Z2909 116)⟩,⟨⟨(R u90 Z476 90),Z4546,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1564,(R (R Z5531 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2255,Z7179,Z2255,Z2255⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z687,(R Z4824 u76 76),Z687,Z687⟩,⟨Z1773,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1773,Z1773⟩,⟨Z2396,(R Z7713 u104 104),Z2396,Z2396⟩,Z3517⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3786,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1070,(R Z5030 u114 114),Z1070,Z1070⟩,⟨Z1977,(R Z6721 u28 28),Z1977,Z1977⟩,(R u116 (R (R Z2718 u84 84) u114 114) 116)⟩,⟨⟨(R u71 Z321 71),(R (R Z4120 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5275,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2177,Z6893,Z2177,Z2177⟩,(R u121 Z2956 121)⟩,⟨⟨Z518,Z4614,Z518,Z518⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5585 u63 63) u127 127),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2276,(R Z7256 u28 28),Z2276,Z2276⟩,Z3355⟩,⟨⟨(R u71 Z742 71),(R Z4861 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1817,Z5771,Z1817,Z1817⟩,⟨Z2438,(R Z7748 u28 28),Z2438,Z2438⟩,Z3610⟩⟩,⟨⟨⟨Z158,Z3835,Z158,Z158⟩,⟨(R Z1126 u94 94),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),Z6755,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 Z2786 62)⟩,⟨⟨(R u7 Z340 7),(R (R Z4252 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,(R (R (R Z5302 u63 63) u114 114) u127 127),Z1376,Z1376⟩,⟨Z2219,(R Z6992 u28 28),Z2219,Z2219⟩,(R u121 Z3046 121)⟩,⟨⟨Z599,(R (R (R Z4690 u63 63) u114 114) u127 127),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5687 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2325,(R Z7353 u28 28),Z2325,Z2325⟩,Z3413⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4884 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1848,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1848,Z1848⟩,⟨(R u80 Z2493 80),(R Z7808 u104 104),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z4935,Z940,Z940⟩,⟨(R u117 Z1911 117),(R (R Z5852 u63 63) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2630⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z6842 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u65 Z430 65),Z4478,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,(R (R Z5487 u63 63) u127 127),Z1473,Z1473⟩,⟨Z2242,(R Z7134 u28 28),Z2242,Z2242⟩,(R u62 Z3183 62)⟩,⟨⟨Z651,(R Z4773 u76 76),Z651,Z651⟩,⟨Z1743,(R Z5726 u114 114),Z1743,Z1743⟩,⟨(R u62 Z2367 62),Z7615,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5011 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1956,(R Z6083 u104 104),Z1956,Z1956⟩,Z2656⟩,⟨⟨Z295,(R Z4042 u76 76),Z295,Z295⟩,⟨(R Z1231 u84 84),(R (R Z5234 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2159,Z6866,Z2159,Z2159⟩,(R u116 Z2922 116)⟩,⟨⟨(R u90 Z486 90),Z4554,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1579 u63 63),(R (R Z5541 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2259,Z7224,Z2259,Z2259⟩,Z3317⟩,⟨⟨(R Z703 u94 94),(R Z4840 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1790,Z5750,Z1790,Z1790⟩,⟨Z2406,(R Z7734 u28 28),Z2406,Z2406⟩,Z3528⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3820,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1098 u18 18),Z5040,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1987 7),(R Z6726 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u117 Z2755 117)⟩,⟨⟨(R u71 Z326 71),(R Z4154 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,Z5283,Z1341,Z1341⟩,⟨(R Z2186 u122 122),Z6897,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z2963 121)⟩,⟨⟨Z538,Z4624,Z538,Z538⟩,⟨(R u96 (R u80 Z1651 80) 96),(R Z5657 u114 114),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨Z2285,Z7265,Z2285,Z2285⟩,Z3373⟩,⟨⟨(R u71 Z749 71),(R Z4866 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R Z5777 u114 114),Z1822,Z1822⟩,⟨(R Z2450 u127 127),(R Z7753 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3632⟩⟩,⟨⟨⟨Z163,Z3860,Z163,Z163⟩,⟨(R u7 Z1137 7),(R Z5127 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,(R Z6759 u104 104),Z2038,Z2038⟩,(R u62 Z2792 62)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4338,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1385,(R (R Z5311 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2223,(R Z6997 u28 28),Z2223,Z2223⟩,(R u121 Z3059 121)⟩,⟨⟨Z620,(R (R Z4706 u63 63) u127 127),Z620,Z620⟩,⟨(R u65 Z1701 65),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2336,(R Z7359 u28 28),Z2336,Z2336⟩,Z3422⟩,⟨⟨(R u65 Z849 65),(R (R Z4889 u76 76) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1858 116),(R (R Z5816 u63 63) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2509 57),(R Z7823 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R (R Z4965 u63 63) u127 127),Z954,Z954⟩,⟨Z1925,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1925,Z1925⟩,(R Z2637 u52 52)⟩,⟨⟨Z268,(R (R Z3971 u63 63) u127 127),Z268,Z268⟩,⟨Z1183,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1183,Z1183⟩,⟨(R u121 Z2119 121),(R Z6847 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2876 u127 127)⟩,⟨⟨Z444,Z4502,Z444,Z444⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5494 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2246,(R Z7147 u104 104),Z2246,Z2246⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z675 u16 16),(R (R Z4778 u76 76) u114 114),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1756,(R (R Z5731 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u126 Z2382 126),(R Z7649 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1053 117),Z5016,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1968,(R Z6543 u28 28),Z1968,Z1968⟩,(R u116 Z2697 116)⟩,⟨⟨(R u7 Z304 7),Z4084,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5260,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2163,Z6878,Z2163,Z2163⟩,(R u57 Z2940 57)⟩,⟨⟨Z497,(R (R Z4586 u63 63) u127 127),Z497,Z497⟩,⟨(R u96 Z1584 96),(R (R Z5550 u63 63) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2264,Z7244,Z2264,Z2264⟩,Z3326⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1797,(R Z5755 u114 114),Z1797,Z1797⟩,⟨Z2423,(R Z7738 u28 28),Z2423,Z2423⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1103 82),Z5048,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u7 Z1995 7),Z6739,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 Z330 71),(R Z4178 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),(R (R Z5291 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2194,Z6909,Z2194,Z2194⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z544 u76 76),(R (R Z4648 u63 63) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1663 1),Z5663,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2293 u76 76),Z7274,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3380⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4871 u76 76),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1829,(R (R Z5787 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2454,(R (R Z7759 u28 28) u104 104),Z2454,Z2454⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3864,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5138 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2045,Z6772,Z2045,Z2045⟩,(R u126 Z2812 126)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4350,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1390,(R (R Z5453 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2228,Z7042,Z2228,Z2228⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z628,(R (R Z4726 u63 63) u127 127),Z628,Z628⟩,⟨Z1712,Z5708,Z1712,Z1712⟩,⟨(R Z2345 u125 125),(R Z7578 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3428⟩,⟨⟨(R u65 Z856 65),(R Z4896 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u104 104),(R (R (R Z5827 u63 63) u114 114) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2522 57),Z7831,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33428 ok33428)
