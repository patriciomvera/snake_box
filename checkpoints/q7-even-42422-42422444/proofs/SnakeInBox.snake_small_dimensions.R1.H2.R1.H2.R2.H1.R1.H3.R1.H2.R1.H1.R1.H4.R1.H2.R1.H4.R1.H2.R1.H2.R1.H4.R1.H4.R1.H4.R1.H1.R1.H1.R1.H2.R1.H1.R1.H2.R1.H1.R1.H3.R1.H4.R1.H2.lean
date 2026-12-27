import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s43026 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473693) (lf 828759099868315690) (lf 90117)) (node (lf 15235063971) (lf 100062672109579) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 123159664394326) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 828759097586614280) (lf 7181492323) (lf 7181492323))) (node (node (lf 9740205143286557491204) (lf 3375437) (lf 7674728344649111994430) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 123152416636939) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490495625) (lf 837769591886659638) (lf 13490495625) (lf 13490495625)) (node (lf 7047274569) (lf 7010501415318493364236) (lf 7047274569) (lf 7047274569))) (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (node (lf 12416606357) (lf 94568469331996) (lf 12416606357) (lf 12416606357)) (node (lf 16040714443) (lf 7527172407557188288576) (lf 16040714443) (lf 16040714443)) (node (lf 1657385143260282928) (lf 8560172037099036901396) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 102815008792731) (lf 13422878792) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362575901) (lf 1116978477548781596) (lf 4362575901) (lf 4362575901)) (node (lf 15034138824) (lf 1117010363385987158) (lf 15034138824) (lf 15034138824)) (node (lf 210014640652350) (lf 8560054946807259938842) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1335429) (lf 3375405) (lf 8781695107665167712298) (lf 1335429)) (node (lf 15369347237) (lf 963875879145439243) (lf 15369347237) (lf 15369347237)) (node (lf 1026932878448541828) (lf 7084369473998944649260) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474425509) (lf 8560145008904202862600) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1663115) (lf 3424599) (lf 7674755370644922777670) (lf 1663115)) (node (lf 3288719399) (lf 85769020735512) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 8265042165009354391606) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930565173291) (lf 8560081960708442816524) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 5570224147) (lf 100064618266635) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 7379472334386467536924) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912724066449) (lf 1116998268758081600) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 6493992586751244533782) (lf 1859763) (lf 1859763))) (node (node (lf 10478164998020038557708) (lf 15301640203) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115691372719) (lf 112162400469046) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810525) (lf 104465953628222) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 7674737332057157451802) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 7674737344151785357360) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1026930675532202056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 7379562415175108132908) (lf 127008023060679) (lf 127008023060679)) (node (lf 56631493189671) (lf 5534689831825006821388) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7527046286980775231620) (lf 3506533) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 94563637493784) (lf 12819226791) (lf 12819226791)) (node (lf 121509793849485) (lf 1035927976967716918) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 8560172032700990390284) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182728842672787832836) (lf 9329000472) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 7084387479601361141788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995625029) (lf 1008916274808094792) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 882806692101259286) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302683) (lf 837764092583575563) (lf 1302683) (lf 1302683)) (node (lf 106115691389105) (lf 12483117114) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338079) (lf 6051198663690790535176) (lf 6510338079) (lf 6510338079)) (node (lf 3260685) (lf 8781505953182282924068) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 1071964475802632260) (lf 13221666949)) (node (lf 837765199746654346) (lf 117657073008724) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535120437257) (lf 963864884029325356) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 6124994649384040972300) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 3457393) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 105560230330392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465227) (lf 918836584202731578) (lf 5436465227) (lf 5436465227)) (node (lf 7449927759) (lf 7674593213570546450452) (lf 7449927759) (lf 7449927759))) (node (node (lf 118209782145171) (lf 85771235967004) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455804051482) (lf 8412616103305648078876) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967038151) (lf 9150611993433217990732) (lf 14967038151) (lf 14967038151)) (node (lf 17249018041) (lf 8191246163922941165590) (lf 17249018041) (lf 17249018041))) (node (node (lf 15101075601) (lf 837769595309211702) (lf 15101075601) (lf 15101075601)) (node (lf 13356277955) (lf 126457259802696) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 7674521149379438624776) (lf 15101321425) (lf 15101321425)) (node (lf 3277079) (lf 999900283486847014) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 891813892698193962) (lf 155655)) (node (lf 12013887651) (lf 864793387331960843) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 136353804124246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 7674638242969750470664) (lf 15369789603) (lf 15369789603))) (node (node (lf 900799099506311300) (lf 3211601) (lf 8560181067388035842110) (lf 900799099506311300)) (node (lf 130303739125901) (lf 125353654567012) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012041) (lf 8486340043499488362550) (lf 15638012041) (lf 15638012041)) (node (lf 8121032777) (lf 7305658327697637818380) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187977) (lf 3473789) (lf 1187977) (lf 1187977)) (node (lf 12349489300) (lf 109961632350236) (lf 12349489300) (lf 12349489300)) (node (lf 1712209) (lf 900825485704495168) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 8560181044298291658772) (lf 958515) (lf 958515))) (node (node (lf 12550643867) (lf 1106004) (lf 12550643867) (lf 12550643867)) (node (lf 35738356244535) (lf 109962706092076) (lf 35738356244535) (lf 35738356244535)) (node (lf 16644833480) (lf 1117015860944126048) (lf 16644833480) (lf 16644833480)) (node (lf 17249018049) (lf 855785094605422618) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335431) (lf 3178801) (lf 909828291610361904) (lf 1335431)) (node (lf 1368103) (lf 105560230330379) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 7896026213243641315372) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307766132901) (lf 7674728314962298044424) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000833945388945089052676) (lf 3342687) (lf 8781587036667273412678) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 12482723864) (lf 4228243499) (lf 4228243499)) (node (lf 59928820162629) (lf 918834385179476022) (lf 59928820162629) (lf 59928820162629)) (node (lf 13355938164705535475786) (lf 909828289194442764) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 12013707411) (lf 1138712) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 8264916049926136627228) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008921229322190992) (lf 8486421118188385828936) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958565) (lf 7305658333195195957270) (lf 958565) (lf 958565))) (node (node (lf 10537312397) (lf 15436177510) (lf 10537312397) (lf 10537312397)) (node (lf 7084410014100092207262) (lf 125356540198966) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6241820749) (lf 5460866824533992112136) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 8781587012478017601562) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 8781695110963702595632) (lf 4630618117)) (node (lf 1400875) (lf 112159246417996) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 8265006130714777223212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 6272559594774731063308) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385035) (lf 3424615) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 864791188308672536) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 7896071256936496496698) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 8781559983183671934988) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 10470121500) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 8486340029205837201436) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726246480931749908) (lf 1035937872572366920) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 1044936278686892054) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579287) (lf 94563637493771) (lf 10671579287) (lf 10671579287)) (node (lf 17248559295) (lf 12885590080) (lf 17248559295) (lf 17248559295)) (node (lf 15101321375) (lf 7010429355525432049672) (lf 15101321375) (lf 15101321375)) (node (lf 3211535) (lf 7674737337554715590692) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3260743) (lf 1044943977549987910) (lf 188423)) (node (lf 26941055131685) (lf 126452897726548) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101532530700077006856) (lf 94565114216492) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 135805189808295) (lf 7010438364923710062604) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 3391859) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 1008916274136809496) (lf 3959873587) (lf 3959873587)) (node (lf 5302214727) (lf 918836585679126586) (lf 5302214727) (lf 5302214727)) (node (lf 16040706222) (lf 7305703368091958116372) (lf 16040706222) (lf 16040706222))) (node (node (lf 963870385950048390) (lf 11543863340) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911276699) (lf 8265060165114212745244) (lf 105015911276699) (lf 105015911276699)) (node (lf 14430036119) (lf 117654858416212) (lf 14430036119) (lf 14430036119)) (node (lf 893021) (lf 8560226081394077073430) (lf 893021) (lf 893021))) (node (node (lf 1008911880251736208) (lf 900819990092513334) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13624729795) (lf 117661435084876) (lf 13624729795) (lf 13624729795)) (node (lf 17248821471) (lf 8559982879317617229832) (lf 17248821471) (lf 17248821471)) (node (lf 3424537) (lf 8560145025396877279270) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 1044936280029069354) (lf 548875)) (node (lf 1315075282931302404) (lf 963872583899070522) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 125907840344261) (lf 136354475212896) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 891813890416492552) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3375445) (lf 7674737355146901635140) (lf 1138699)) (node (lf 130303739076749) (lf 136348770959466) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 864791189650931766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899593) (lf 7305676342096147333132) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1712273) (lf 3383707) (lf 1712273) (lf 1712273)) (node (lf 1499191) (lf 123155772080156) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 918839884214009920) (lf 6510223433) (lf 6510223433)) (node (lf 811091) (lf 8560226080294565445652) (lf 811091) (lf 811091))) (node (node (lf 1286173) (lf 14362402902) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 123156845821996) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967005387) (lf 1117019159479009382) (lf 14967005387) (lf 14967005387)) (node (lf 3187075) (lf 1071957876719599642) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3195187) (lf 7231979457584931782704) (lf 1597579)) (node (lf 10847144907794593103878) (lf 918844280247222283) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 7527109346167288709164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040484) (lf 7674737322161552801800) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 95118293049477) (lf 3473761) (lf 8560226109981379395658) (lf 95118293049477)) (node (lf 7449600047) (lf 688152) (lf 7449600047) (lf 7449600047)) (node (lf 100344827939107644646129676) (lf 1116992771199762486) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 7305766414088694906892) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 102263641554968) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 6863008536317934354460) (lf 105015642841255) (lf 105015642841255)) (node (lf 5839167571) (lf 1008916274136907848) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 6494019608349008805910) (lf 8121147495) (lf 8121147495))) (node (node (lf 990878240020267148) (lf 16643981319) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144030826654) (lf 105565599039546) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810637) (lf 6493884492663606050824) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 8560054952304818077732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 999903583229689918) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1008918473160097803) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 9150449846254446313516) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 7231790286609372577804) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647215) (lf 3441003) (lf 647215) (lf 647215)) (node (lf 3288702993) (lf 1026920777309929496) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 864793390150582330) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960551) (lf 8781695091172493295628) (lf 7449960551) (lf 7449960551))) (node (node (lf 47830836387863) (lf 837755296490422283) (lf 47830836387863) (lf 47830836387863)) (node (lf 136352328261814) (lf 7527136358968959959068) (lf 136352328261814) (lf 136352328261814)) (node (lf 65427317907527) (lf 112157300260940) (lf 65427317907527) (lf 65427317907527)) (node (lf 1693419988264583272) (lf 7674701301061115166742) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966579351) (lf 963864887586111532) (lf 14966579351) (lf 14966579351)) (node (lf 17248559281) (lf 126456722931776) (lf 17248559281) (lf 17248559281)) (node (lf 1843297) (lf 7674512142180183867400) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3457353) (lf 1071967774337515594) (lf 1237127)) (node (lf 24741897609229) (lf 136348770959444) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399367) (lf 1008900881645305900) (lf 14027399367) (lf 14027399367)) (node (lf 9076843046387410583718) (lf 7674521151578461880332) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7600842271574581133446) (lf 3408249) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 1008918473160097816) (lf 1466531) (lf 1466531)) (node (lf 7449731143) (lf 1035930175722389562) (lf 7449731143) (lf 7449731143)) (node (lf 7449944145) (lf 891813891221798932) (lf 7449944145) (lf 7449944145))) (node (node (lf 153933305790484) (lf 12482723847) (lf 153933305790484) (lf 153933305790484)) (node (lf 104466155454618) (lf 1008892084881096732) (lf 104466155454618) (lf 104466155454618)) (node (lf 122609976533143) (lf 1117015860944044116) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105581) (lf 7010510430214329516058) (lf 2105581) (lf 2105581))) (node (node (lf 2617548835) (lf 100064618512438) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 13691076684) (lf 15235375299) (lf 15235375299)) (node (lf 17248821457) (lf 7231871349203642138632) (lf 17248821457) (lf 17248821457)) (node (lf 3195163) (lf 8560172046994641551398) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 7305793452179133595690) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 102263910383674) (lf 11611185315) (lf 11611185315)) (node (lf 1026932878649893058) (lf 15435907174) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 107598678058756990325784612) (lf 1071957875511640072) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 614411) (lf 3490133) (lf 8560226106682844512324) (lf 614411)) (node (lf 1062944631225090188) (lf 918820090991050776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980291) (lf 8486367065097252634678) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129425608) (lf 8560054939110678544396) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 136349911810076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 101553310987325458780586000) (lf 105560230494272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 7305604289999667413014) (lf 2023651) (lf 2023651))) (node (node (lf 51129237020685) (lf 15033171979) (lf 51129237020685) (lf 51129237020685)) (node (lf 96111964126363120197550110) (lf 136350985551916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060556353690) (lf 936830094205911060) (lf 122060556353690) (lf 122060556353690)) (node (lf 3252619) (lf 8191210137324945391642) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 8781505959779352690736) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 109960491597896) (lf 127005338427555) (lf 127005338427555)) (node (lf 113812943986883) (lf 8412553061706957799468) (lf 113812943986883) (lf 113812943986883)) (node (lf 1892455) (lf 8560226073697495678984) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3375461) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 15435874328) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 8412724203990356328502) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742765) (lf 8781505939988143390732) (lf 7315742765) (lf 7315742765))) (node (node (lf 1220629) (lf 9328820248) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 819740899725983772) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134467) (lf 963880278534307912) (lf 14430134467) (lf 14430134467)) (node (lf 974935) (lf 7305703369191469744150) (lf 974935) (lf 974935))) (node (node (lf 6375596059) (lf 819749699241558060) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047702576) (lf 117660227125306) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 7453115184498247565320) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 891813892295540772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 909834889216999492) (lf 10000375941)) (node (lf 102815948431523) (lf 112159515033676) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729796874311) (lf 9150485875051465343020) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805324288167) (lf 8191020978444014092300) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 963872580610506776) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 8265042167208377647162) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909391) (lf 7305604288900155785236) (lf 909391) (lf 909391))) (node (node (lf 84023517546404981246148614) (lf 963856087935844363) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576115755) (lf 9150449837458353291292) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104419007622332438) (lf 8412724216084984234060) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130793) (lf 7453367393773962166294) (lf 16712130793) (lf 16712130793))) (node (node (lf 15101075615) (lf 1035922481355735084) (lf 15101075615) (lf 15101075615)) (node (lf 5033730115) (lf 13422461000) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348688) (lf 6124994647185017716744) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277077) (lf 882806693175001126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 1044957171689521246) (lf 40133852274697)) (node (lf 33538124849165) (lf 117654858416139) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512009) (lf 1035922479409578028) (lf 13490512009) (lf 13490512009)) (node (lf 7047274597) (lf 828747003226963980) (lf 7047274597) (lf 7047274597))) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 7114227736) (lf 12282388627) (lf 12282388627)) (node (lf 14966989007) (lf 8412724206189379584058) (lf 14966989007) (lf 14966989007)) (node (lf 7315726385) (lf 7305766418486741418004) (lf 7315726385) (lf 7315726385))) (node (node (lf 85231410240267290920763402) (lf 12885426183) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575931) (lf 8412679153700431380508) (lf 4362575931) (lf 4362575931)) (node (lf 16711950551) (lf 136347495776340) (lf 16711950551) (lf 16711950551)) (node (lf 7986864191) (lf 7231889373497756303386) (lf 7986864191) (lf 7986864191))) (node (node (lf 6644097059) (lf 1008906378532012043) (lf 6644097059) (lf 6644097059)) (node (lf 46734412128323) (lf 15301640276) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 8560036922513145774088) (lf 1859683) (lf 1859683)) (node (lf 3326235) (lf 8560226090190170095654) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 7010555475006696325162) (lf 155653)) (node (lf 11476983971) (lf 100064887128118) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 125358687682646) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 7010555456314998652936) (lf 6913024067) (lf 6913024067))) (node (node (lf 9740205143287027277830) (lf 3457357) (lf 8560172060188781084734) (lf 9740205143287027277830)) (node (lf 130304007577771) (lf 1117015861950873696) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 7896044233139708969014) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755017) (lf 8560027917512914272268) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187981) (lf 3391869) (lf 1187981) (lf 1187981)) (node (lf 12013838485) (lf 100066027552796) (lf 12013838485) (lf 12013838485)) (node (lf 14966972615) (lf 900825484228100160) (lf 14966972615) (lf 14966972615)) (node (lf 1657384043480219696) (lf 7453376399873705295892) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10671595675) (lf 13422911560) (lf 10671595675) (lf 10671595675)) (node (lf 4094009373) (lf 100067101294636) (lf 4094009373) (lf 4094009373)) (node (lf 16644833494) (lf 1026943867457142880) (lf 16644833494) (lf 16644833494)) (node (lf 210014640521278) (lf 8781415875692177211418) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1597573) (lf 3391789) (lf 855785096081817648) (lf 1597573)) (node (lf 125905692565637) (lf 1008911876090232843) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878649892996) (lf 7379517379178834346028) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307497681061) (lf 8781505937789120135176) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1155085) (lf 3490135) (lf 8191264204709729747014) (lf 1155085)) (node (lf 4228259887) (lf 1116978477548142616) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 8412616117599299239990) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 8781442889593360089100) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5570256915) (lf 117656804573195) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 7527046286976412385308) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322191048) (lf 918844280784126024) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1728691) (lf 7305649325995941199894) (lf 1728691) (lf 1728691))) (node (node (lf 10537361557) (lf 15301959780) (lf 10537361557) (lf 10537361557)) (node (lf 106115691372703) (lf 12214501430) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 114361558278224) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 8191246166121964421146) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 8560181059691454447664) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1035937874518523976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044291) (lf 7527136367765052981292) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 5682263784414951669772) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 3539301) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1026915279751708696) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871693) (lf 7379562422871689527354) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693613) (lf 7674737324360576057356) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537312403) (lf 136348502523928) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 7379535384781250838556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879364) (lf 9150593976835685220424) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130791) (lf 891813891356016662) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302679) (lf 864785690750451723) (lf 1302679) (lf 1302679)) (node (lf 12953575609) (lf 136351925076026) (lf 12953575609) (lf 12953575609)) (node (lf 12913153249393488019486) (lf 6124985639985762959368) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293453) (lf 7305793448880598712356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 909835988728627270) (lf 13221798021)) (node (lf 837764100167843978) (lf 123154631229524) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259970569) (lf 1008900880974118956) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941383) (lf 6272568601973985820684) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 3482023) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 918844280247222296) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436465223) (lf 7896125300132025040954) (lf 5436465223) (lf 5436465223)) (node (lf 16040902862) (lf 8191102047635353419796) (lf 16040902862) (lf 16040902862))) (node (node (lf 118209782210711) (lf 11543085063) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455803985946) (lf 900805694495195164) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16577716439) (lf 1035940071595622476) (lf 16577716439) (lf 16577716439)) (node (lf 16712016057) (lf 8560181045397803286550) (lf 16712016057) (lf 16712016057))) (node (node (lf 105563720745104) (lf 837769590141796363) (lf 105563720745104) (lf 105563720745104)) (node (lf 13624713411) (lf 13422641224) (lf 13624713411) (lf 13624713411)) (node (lf 17248821471) (lf 8559964864919107715080) (lf 17248821471) (lf 17248821471)) (node (lf 3293463) (lf 1044936279760633894) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 909828291207708714) (lf 548871)) (node (lf 15235113123) (lf 900822189115768890) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342723) (lf 125359358771296) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 8560081958509419560968) (lf 15504007363) (lf 15504007363))) (node (node (lf 109960357789828) (lf 3244369) (lf 8781541996272953114686) (lf 109960357789828)) (node (lf 97318390243469) (lf 126452897759334) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 9150422830154240180278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835916005) (lf 8191102043237306908684) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456905) (lf 3506557) (lf 11879456905) (lf 11879456905)) (node (lf 101167016476820) (lf 112160655638556) (lf 101167016476820) (lf 101167016476820)) (node (lf 5436465225) (lf 9150485886046581620800) (lf 5436465225) (lf 5436465225)) (node (lf 974947) (lf 8781541973183208931348) (lf 974947) (lf 974947))) (node (node (lf 12550660251) (lf 688139) (lf 12550660251) (lf 12550660251)) (node (lf 4362592315) (lf 112161729380396) (lf 4362592315) (lf 4362592315)) (node (lf 14967087307) (lf 1035953265735155812) (lf 14967087307) (lf 14967087307)) (node (lf 17248821441) (lf 909828290133966874) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597575) (lf 3211569) (lf 936849889374634032) (lf 1597575)) (node (lf 56628540137507) (lf 105562445267008) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687899719) (lf 8264961094718503436332) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 8191237149027105013768) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 8560289158177139441734) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 12885426200) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 1026920777310175286) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535475754) (lf 936849886958714892) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14161191059) (lf 94560952975371) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 8486276978811053899804) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322158224) (lf 918844282260521032) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958549) (lf 7674593214670058078230) (lf 958549) (lf 958549))) (node (node (lf 14832345237) (lf 1106026) (lf 14832345237) (lf 14832345237)) (node (lf 864796144299327662) (lf 126456051843126) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6241820701) (lf 5682227753418909384712) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 8781650062872800903194) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 882809992917844030) (lf 2483200005)) (node (lf 58827831877675) (lf 112159514853452) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466154191170060422) (lf 8412580083304722071596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777123) (lf 6493920523659648335884) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385031) (lf 3457383) (lf 385031) (lf 385031)) (node (lf 3288719405) (lf 918834384642424856) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301325) (lf 8265006138411358617658) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 8560226075896518934540) (lf 15906480301) (lf 15906480301))) (node (node (lf 30238247673875) (lf 774704907143184412) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711622839) (lf 837755299711893532) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262509764628) (lf 1117002666804592712) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781943) (lf 1071957876451164182) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819095707) (lf 94567328809004) (lf 12819095707) (lf 12819095707)) (node (lf 12953526449) (lf 117660629778496) (lf 12953526449) (lf 12953526449)) (node (lf 14967038159) (lf 7231790284410349322248) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 8560181053094384680996) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3293511) (lf 1071965575314260038) (lf 319495)) (node (lf 33538393350187) (lf 9060565076) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614661) (lf 1116987273641623596) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266394310) (lf 7231799293808627335180) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (node (lf 11289668611578869858322) (lf 1026930672914726936) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6375989323) (lf 963872580610719802) (lf 6375989323) (lf 6375989323)) (node (lf 131407076245678) (lf 7674638249566820237332) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 963870386419851398) (lf 12214919222) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911211163) (lf 8412634117704157593628) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577650839) (lf 1117010363385823316) (lf 16577650839) (lf 16577650839)) (node (lf 892989) (lf 8781587010278994346006) (lf 892989) (lf 892989))) (node (node (lf 123158188507280) (lf 918834388602028086) (lf 123158188507280) (lf 123158188507280)) (node (lf 14161600707) (lf 123158993305676) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 7231862342004387381256) (lf 15101305041) (lf 15101305041)) (node (lf 3490073) (lf 8781505954281794551846) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 1071957877793341482) (lf 286739)) (node (lf 10773348923200854310916) (lf 963872580610506763) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 126459138850916) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139018789) (lf 936849886690279432) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 106507) (lf 3391829) (lf 8191246189211708604484) (lf 106507)) (node (lf 792728653582860428) (lf 10469212184) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12175328513094859710474) (lf 7896071254737473241142) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1117020816129425608) (lf 7453250294686092181516) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14027202705) (lf 3408255) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 125354795368476) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750363153) (lf 1008911876090396736) (lf 53331750363153) (lf 53331750363153)) (node (lf 811059) (lf 8560289130689348747284) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 14362001419) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 125355869110316) (lf 4228341815) (lf 4228341815)) (node (lf 14966939803) (lf 666607519493423112) (lf 14966939803) (lf 14966939803)) (node (lf 3195139) (lf 7305766421785276301338) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3359031) (lf 7305766433879904206896) (lf 1335443)) (node (lf 10847144912192639614982) (lf 918844284475113544) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 837764094328520748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1044961022799544484) (lf 8191246156226359771144) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 112710479093893) (lf 3490145) (lf 8560289163674697580624) (lf 112710479093893)) (node (lf 11879702699) (lf 14362001432) (lf 11879702699) (lf 11879702699)) (node (lf 100344827939109294114897932) (lf 8412679167994082541622) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893035) (lf 7453340366678639755276) (lf 893035) (lf 893035))) (node (node (lf 12013756563) (lf 109960223064088) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 7084369465202851627036) (lf 105015642841239) (lf 105015642841239)) (node (lf 5704933395) (lf 1026930672914825288) (lf 5704933395) (lf 5704933395)) (node (lf 8121147479) (lf 828755799991205910) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 109963645616186) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810589) (lf 7010393326728413020168) (lf 1810589) (lf 1810589)) (node (lf 3227913) (lf 7010555471708161441828) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 1044939579503476798) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 1008918476045942860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453701) (lf 7527172396562072010796) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 7305577262904345001996) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723245044590002182) (lf 3457387) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 864793387331960856) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132676) (lf 9150449853951027707962) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909419) (lf 6493929535256949604372) (lf 909419) (lf 909419))) (node (node (lf 47832447000599) (lf 864776894657298443) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 864776895999770652) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 1117004865827668044) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264583272) (lf 8191210135125922136086) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966841503) (lf 1008900880973791243) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231119024) (lf 12885770304) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332690051153) (lf 8191020976244990836744) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178773) (lf 828759099599880230) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3490121) (lf 999913478834339920) (lf 1368199)) (node (lf 33538393350181) (lf 1026938371845161046) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035271) (lf 9150593961442522431532) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 8559964867118130970636) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 1035940071326973976) (lf 1466515) (lf 1466515)) (node (lf 7449862223) (lf 102261695610938) (lf 7449862223) (lf 7449862223)) (node (lf 7449944113) (lf 936849887495585812) (lf 7449944113) (lf 7449944113))) (node (node (lf 153933305790472) (lf 12483354682) (lf 153933305790472) (lf 153933305790472)) (node (lf 104466155389082) (lf 1026906483659014172) (lf 104466155389082) (lf 104466155389082)) (node (lf 135804653068439) (lf 125351439925332) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105565) (lf 7305658335394219212826) (lf 2105565) (lf 2105565))) (node (node (lf 2885984291) (lf 100064886947894) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 136353133035596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843409) (lf 7305658325498614562824) (lf 1843409) (lf 1843409)) (node (lf 3244315) (lf 7674737338654227218470) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 8560172049193664806954) (lf 1106053)) (node (lf 125905692565667) (lf 1116994971229945914) (lf 125905692565667) (lf 125905692565667)) (node (lf 918844288368394372) (lf 136354877866086) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076771388835266596) (lf 7231979435594699227144) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1155211) (lf 3539285) (lf 8781587035567761784900) (lf 1155211)) (node (lf 1062946280693858444) (lf 85767544340504) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198019) (lf 9150449851752004452406) (lf 13893198019) (lf 13893198019)) (node (lf 136355080093896) (lf 828759097855049740) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 6715389547731715719196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 114912858317001) (lf 9150548936441364922432) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023635) (lf 7674539171474529533974) (lf 2023635) (lf 2023635))) (node (node (lf 10478164998020038606868) (lf 15033524320) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115691405495) (lf 102266795671606) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060556288154) (lf 909811794976522266) (lf 122060556288154) (lf 122060556288154)) (node (lf 3260675) (lf 8781505947684724785178) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3359035) (lf 7305793455477668479024) (lf 1089541)) (node (lf 127005875298467) (lf 963880280480464968) (lf 127005875298467) (lf 127005875298467)) (node (lf 118210990497987) (lf 8486340038001930223660) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029942616135) (lf 8781587002582412951560) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7526974222789667537028) (lf 3391845) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 868376) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 1008906379203444790) (lf 121509793849541) (lf 121509793849541)) (node (lf 893029) (lf 7305793435686459179020) (lf 893029) (lf 893029))) (node (node (lf 46730922074131) (lf 117656804573208) (lf 46730922074131) (lf 46730922074131)) (node (lf 135801968320663) (lf 7896026204447548293148) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 9150548940839411433544) (lf 14430134419) (lf 14430134419)) (node (lf 974903) (lf 7674638250666331865110) (lf 974903) (lf 974903))) (node (node (lf 4228112407) (lf 819749693805658123) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028284) (lf 123157785346106) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826911) (lf 7674476113383164837896) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 1071957877390688292) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 936856486981271620) (lf 11074117765)) (node (lf 102816082649251) (lf 1117004866834595916) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120453641) (lf 918828887621337132) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608413863) (lf 8559955859918876213260) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433745) (lf 3375473) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 1026922976333217816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854107422429315212) (lf 8412616119798322495546) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909359) (lf 7674584206371291693076) (lf 909359) (lf 909359))) (node (node (lf 84023517546408279848181766) (lf 1008892084880637963) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 7527172387765978988572) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038163) (lf 1008918473831350348) (lf 14967038163) (lf 14967038163)) (node (lf 16712130745) (lf 7674728322658879438870) (lf 16712130745) (lf 16712130745))) (node (node (lf 12953297041) (lf 94567328989228) (lf 12953297041) (lf 12953297041)) (node (lf 5033746499) (lf 117661166649416) (lf 5033746499) (lf 5033746499)) (node (lf 193520556802128) (lf 828744803935240200) (lf 193520556802128) (lf 193520556802128)) (node (lf 3162391) (lf 891813892429758502) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9739988966106397196292) (lf 3260747) (lf 1071978769453793374) (lf 9739988966106397196292)) (node (lf 90673421238059478307651620) (lf 117657073172566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 1116987273641803820) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 7010456379322219577356) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 3539321) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 123152416636952) (lf 12550824099) (lf 12550824099)) (node (lf 16040730831) (lf 1008908578226700346) (lf 16040730831) (lf 16040730831)) (node (lf 7047094321) (lf 7674701299961603538964) (lf 7047094321) (lf 7047094321))) (node (node (lf 10404098780955983101962) (lf 12886007872) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4094124077) (lf 1008892085552283676) (lf 4094124077) (lf 4094124077)) (node (lf 16711868617) (lf 1008923971389489238) (lf 16711868617) (lf 16711868617)) (node (lf 7986733119) (lf 7305676349792728727578) (lf 7986733119) (lf 7986733119))) (node (node (lf 11208532131) (lf 1008906381418037302) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 15435874388) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 7231889363602151653384) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 8560289140584953397286) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 8560081977201117233194) (lf 286725)) (node (lf 12013854883) (lf 1116992772206690358) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021381) (lf 126458199326806) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 7231916385199915925512) (lf 15504023779) (lf 15504023779))) (node (node (lf 79174032212100) (lf 3490125) (lf 8781532989073698357310) (lf 79174032212100)) (node (lf 95119232770189) (lf 1117015862219309152) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 8264979114614571089974) (lf 15638077641) (lf 15638077641)) (node (lf 8121032805) (lf 828753600296828940) (lf 8121032805) (lf 8121032805))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 12416491669) (lf 102265050841116) (lf 12416491669) (lf 12416491669)) (node (lf 16040714439) (lf 7896107289032050409536) (lf 16040714439) (lf 16040714439)) (node (lf 974965) (lf 7674737328758622568468) (lf 974965) (lf 974965))) (node (node (lf 102814874558611) (lf 13691314252) (lf 102814874558611) (lf 102814874558611)) (node (lf 11658630518499585654812) (lf 102266124582956) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16644751560) (lf 9150612004428334268512) (lf 16644751560) (lf 16644751560)) (node (lf 210014103650366) (lf 828759098794573850) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1138823) (lf 3457325) (lf 882806693846089776) (lf 1138823)) (node (lf 15369281669) (lf 1026926274868150283) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 7527091331768779194412) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 7305793433487435923464) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42334217805837) (lf 3277151) (lf 8191291226307494019142) (lf 42334217805837)) (node (lf 7449485359) (lf 11543085080) (lf 7449485359) (lf 7449485359)) (node (lf 51132458688581) (lf 900819988146356278) (lf 51132458688581) (lf 51132458688581)) (node (lf 61030076604459) (lf 855785093665898508) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 123154362793995) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 774704903452196892) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265082710607389065360) (lf 8265060189303468556360) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 135255098540210) (lf 7674584207470803320854) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10537361549) (lf 15436144742) (lf 10537361549) (lf 10537361549)) (node (lf 105015911309487) (lf 117659958689846) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321741) (lf 936853183950094398) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 7674755346455666966554) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3309885) (lf 8781541988576371720240) (lf 1409392645)) (node (lf 1035927981531652230) (lf 109958276907019) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023109831) (lf 864785692092792876) (lf 127008023109831) (lf 127008023109831)) (node (lf 65427854647335) (lf 6051198665889813790732) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 647185) (lf 3359079) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 94565113888792) (lf 16040583343) (lf 16040583343)) (node (lf 121510062301381) (lf 7527136375461634375738) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 8191246158425383026700) (lf 7315497005) (lf 7315497005))) (node (node (lf 10537312389) (lf 10470088732) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 7527109337371195686940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509879316) (lf 1026930673317609544) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130775) (lf 936849887629803542) (lf 16712130775) (lf 16712130775))) (node (node (lf 1564831) (lf 918828891312324652) (lf 1564831) (lf 1564831)) (node (lf 141300197744825) (lf 109964048269376) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321431) (lf 6493920521460625080328) (lf 15101321431) (lf 15101321431)) (node (lf 3326221) (lf 7674728330355460833316) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3211591) (lf 936857586492899398) (lf 1105927)) (node (lf 837765199679471754) (lf 125353386082388) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 57729796874249) (lf 1026915279752036396) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941351) (lf 6493929530858903093260) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 3506545) (lf 1302663) (lf 1302663)) (node (lf 105564995944592) (lf 109956800512024) (lf 105564995944592) (lf 105564995944592)) (node (lf 6376005711) (lf 8265060181606887161914) (lf 6376005711) (lf 6376005711)) (node (lf 16040902830) (lf 828759098391920660) (lf 16040902830) (lf 16040902830))) (node (node (lf 819742003734659206) (lf 11543830572) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11584825526706189451290) (lf 9150485866255372320796) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14967038103) (lf 1117004865827848268) (lf 14967038103) (lf 14967038103)) (node (lf 1153058410315186360) (lf 7674755344256643710998) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 123155906789520) (lf 864791188308672523) (lf 123155906789520) (lf 123155906789520)) (node (lf 14161584323) (lf 136352864600136) (lf 14161584323) (lf 14161584323)) (node (lf 1843423) (lf 8781325793804024987656) (lf 1843423) (lf 1843423)) (node (lf 3326231) (lf 1071957877524906022) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 936849888971980842) (lf 155659)) (node (lf 8338730055520019054755) (lf 918836583665713163) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 126458870415456) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 855785093397463048) (lf 15504007331) (lf 15504007331))) (node (node (lf 109960827576454) (lf 3342673) (lf 8560226103384309628990) (lf 109960827576454)) (node (lf 130304007577765) (lf 1117019160485757030) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 7379562420672666271798) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 828755799320117260) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14026940553) (lf 3539325) (lf 14026940553) (lf 14026940553)) (node (lf 11946721428) (lf 10469670940) (lf 11946721428) (lf 11946721428)) (node (lf 5436448841) (lf 918839882737614912) (lf 5436448841) (lf 5436448841)) (node (lf 974931) (lf 7674755343157132083220) (lf 974931) (lf 974931))) (node (node (lf 12550627475) (lf 1138772) (lf 12550627475) (lf 12550627475)) (node (lf 4362592311) (lf 11543412780) (lf 4362592311) (lf 4362592311)) (node (lf 14967087259) (lf 9150621013826612281444) (lf 14967087259) (lf 14967087259)) (node (lf 141303889002688) (lf 936849887898239002) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 1204363) (lf 3244337) (lf 1044936280431722544) (lf 1204363)) (node (lf 56628540203047) (lf 1116998269764829248) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687883331) (lf 7084387488397454164012) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307497435301) (lf 8560172030501967134728) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112709673787525) (lf 3408225) (lf 8781650087062056714310) (lf 112709673787525)) (node (lf 4228243495) (lf 13422362648) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939109294114947140) (lf 1035927976699134006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164705535279146) (lf 1044936278015803404) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10403111059) (lf 94567328481304) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 774704904928591900) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229187940496) (lf 9150503904843137646664) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023543) (lf 8191102048734865047574) (lf 2023543) (lf 2023543))) (node (node (lf 14832345229) (lf 868363) (lf 14832345229) (lf 14832345229)) (node (lf 864796144299327646) (lf 12214681654) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241755165) (lf 6124949611188743929864) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 891817192172601406) (lf 4630683653)) (node (lf 58827831861283) (lf 963882479503720524) (lf 58827831861283) (lf 58827831861283)) (node (lf 8486466157489772093574) (lf 8486367059599694495788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608643271) (lf 828743704692031500) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385055) (lf 3359083) (lf 385055) (lf 385055)) (node (lf 4362477615) (lf 100061195714584) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323533) (lf 8412580091001303466042) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307430383788) (lf 8781587004781436207116) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 47830433718291) (lf 819740897712504843) (lf 47830433718291) (lf 47830433718291)) (node (lf 136902151184567) (lf 9150422815860589019164) (lf 136902151184567) (lf 136902151184567)) (node (lf 1761367) (lf 1008918473160163404) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 7231979443291280621590) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966579355) (lf 963864887317676076) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 123158187999296) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967038111) (lf 7305577260705321746440) (lf 14967038111) (lf 14967038111)) (node (lf 3260687) (lf 8560226089090658467876) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3342663) (lf 936859785516154954) (lf 581639)) (node (lf 26941055131661) (lf 9329000532) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512069) (lf 9150548925446248644652) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 7305586270103599759372) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (node (lf 1499315) (lf 109958276907032) (lf 1499315) (lf 1499315)) (node (lf 7449731147) (lf 1008908577555513402) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 8560081965106489327636) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7896026205551422750854) (lf 12214255627) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 102816351084699) (lf 918820093004709916) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609976631495) (lf 1026943867054456916) (lf 122609976631495) (lf 122609976631495)) (node (lf 761917) (lf 8560289131788860375062) (lf 761917) (lf 761917))) (node (node (lf 123158188490896) (lf 918834384642424843) (lf 123158188490896) (lf 123158188490896)) (node (lf 15235342531) (lf 125358016593996) (lf 15235342531) (lf 15235342531)) (node (lf 1843421) (lf 8560027915313891016712) (lf 1843421) (lf 1843421)) (node (lf 3522841) (lf 7305793449980110340134) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 7453340383171314171946) (lf 548883)) (node (lf 1315106069256880132) (lf 1035930177937129530) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 125907571875973) (lf 15301689444) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280644) (lf 999900281473581064) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 221195) (lf 3424597) (lf 8560181070686570725444) (lf 221195)) (node (lf 1062946280693907620) (lf 819740897712504856) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12175328513094792527882) (lf 8265006136212335362102) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136355080093924) (lf 7674611223571009454092) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 126454307012636) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436416017) (lf 1026926274868314176) (lf 5436416017) (lf 5436416017)) (node (lf 679987) (lf 6125012669280108625942) (lf 679987) (lf 679987))) (node (node (lf 51129237069845) (lf 14362435670) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309039) (lf 126455380754476) (lf 4228309039) (lf 4228309039)) (node (lf 14161633435) (lf 909801899371872264) (lf 14161633435) (lf 14161633435)) (node (lf 3219847) (lf 7453340374375221149722) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3408183) (lf 7453340386469849055280) (lf 1597587)) (node (lf 10847144912193109417990) (lf 109960223162440) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 7896044227642150830124) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062975421309026468) (lf 8560181037701221892104) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 112711552835717) (lf 3514795) (lf 8781695128555888640080) (lf 112711552835717)) (node (lf 11879702695) (lf 15033171992) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 8486466144289054965814) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742821) (lf 7674701295563557027852) (lf 7315742821) (lf 7315742821))) (node (node (lf 14161240211) (lf 112159246352408) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 7379517370382741323804) (lf 100617327796375) (lf 100617327796375)) (node (lf 12470386349580669698066) (lf 109958277005384) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 8121147447) (lf 8560054944608236683286) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 16643981323) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 112162668904506) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 7231754255613330292744) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 8560081973902582349860) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 1071961177267748926) (lf 11074084997)) (node (lf 96218878664867) (lf 1026932874287022156) (lf 96218878664867) (lf 96218878664867)) (node (lf 57729259987013) (lf 8412616112101741101100) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 7453151215494289850380) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187979) (lf 3506539) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 918836583665713176) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8117504253868195217548) (lf 7527172404258653405242) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909415) (lf 7305586274501646270484) (lf 909415) (lf 909415))) (node (node (lf 84022336846697872777953286) (lf 900805696441352220) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638710399019) (lf 8486367050803601473564) (lf 34638710399019) (lf 34638710399019)) (node (lf 12618104422856248672326) (lf 963882477557563468) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716307161204) (lf 8560145016600784257046) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12953313437) (lf 1008900883859898412) (lf 12953313437) (lf 12953313437)) (node (lf 1597507) (lf 136352327729216) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 8559955857719852957704) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195157) (lf 8781442903887011250214) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3162443) (lf 1044949475108126800) (lf 1630343)) (node (lf 26941055082509) (lf 1026938369496236043) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 1026915280154820652) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870067985174806694) (lf 8781325796003048243212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 112157300195352) (lf 12550856883) (lf 12550856883)) (node (lf 14027448523) (lf 1116994970223018042) (lf 14027448523) (lf 14027448523)) (node (lf 7449747505) (lf 1044936278552674324) (lf 7449747505) (lf 7449747505))) (node (node (lf 153933305774088) (lf 12482723851) (lf 153933305774088) (lf 153933305774088)) (node (lf 102816283967642) (lf 85769021194268) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076798001593970114710) (lf 1117018059967332436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1941725) (lf 8191102050933888303130) (lf 1941725) (lf 1941725))) (node (node (lf 2886000675) (lf 963870384875814966) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 14362001492) (lf 1613893) (lf 1613893)) (node (lf 2105569) (lf 7674593206973476683784) (lf 2105569) (lf 2105569)) (node (lf 3277083) (lf 8191246172719034187814) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 7674737340853250474026) (lf 1138821)) (node (lf 15369281699) (lf 1116994971498381370) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 16643981418) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304034852) (lf 7305766411889671651336) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1269899) (lf 3359063) (lf 8560289157077627813956) (lf 1269899)) (node (lf 1433647) (lf 963856087935844376) (lf 1433647) (lf 1433647)) (node (lf 927853687049044106) (lf 7527172402059630149686) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355080077512) (lf 7010555458514021908492) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1812127763) (lf 9059893259) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 6862963500321660567580) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085573321) (lf 1026926275271098432) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 8191048005539336503318) (lf 2023603) (lf 2023603))) (node (node (lf 10478164998020038606860) (lf 15301640199) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115691405487) (lf 105565330604086) (lf 106115691405487) (lf 106115691405487)) (node (lf 120960373571738) (lf 101166881873968) (lf 120960373571738) (lf 120960373571738)) (node (lf 3285391) (lf 7305793443383040573466) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3391803) (lf 7674728336952530599984) (lf 872488965)) (node (lf 127005875364007) (lf 1026930675263766600) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520195) (lf 837764095804915756) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616103) (lf 8560289124092278980616) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 16643981336) (lf 12819226795) (lf 12819226795)) (node (lf 130305886871749) (lf 9150593966940080570422) (lf 130305886871749) (lf 130305886871749)) (node (lf 893005) (lf 7453367388276404027404) (lf 893005) (lf 893005))) (node (node (lf 46731190542357) (lf 123154362794008) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 8412535038512355262492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 8412724213885960978504) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 8560081966206000955414) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596055) (lf 819749699509993516) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 125356808634426) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338135) (lf 8559919828922833928200) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 7674701308757696561188) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 999906881764573252) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 117656804573268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259986953) (lf 8412634126500250615852) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526599) (lf 8781316788803793485836) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 3408241) (lf 1695889) (lf 1695889)) (node (lf 105564995961004) (lf 1035930175722176536) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898083468) (lf 900822187169611834) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960551) (lf 828753600833699860) (lf 7449960551) (lf 7449960551))) (node (node (lf 84023517546408279781031942) (lf 1035913685262712860) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 900805693018800156) (lf 32439015923739) (lf 32439015923739)) (node (lf 14430134471) (lf 9150593979034708475980) (lf 14430134471) (lf 14430134471)) (node (lf 17249018089) (lf 8560172038198548529174) (lf 17249018089) (lf 17249018089))) (node (node (lf 15100780689) (lf 1116987274648551468) (lf 15100780689) (lf 15100780689)) (node (lf 5570617411) (lf 123158724870216) (lf 5570617411) (lf 5570617411)) (node (lf 15101321437) (lf 7231799291609604079624) (lf 15101321437) (lf 15101321437)) (node (lf 3211543) (lf 909828290939273254) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760533807327459983364) (lf 3293515) (lf 1071984267011932264) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651596) (lf 1117010364392734806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035269) (lf 7084387493895012302902) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498697) (lf 7231817308207136849932) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957257) (lf 3187075) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 125351439925272) (lf 12550824083) (lf 12550824083)) (node (lf 13893198023) (lf 9150593969139103825978) (lf 13893198023) (lf 13893198023)) (node (lf 1657385143260479568) (lf 7305793440084505690132) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10404224882845061103626) (lf 12885426187) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4094124061) (lf 1026906484061798428) (lf 4094124061) (lf 4094124061)) (node (lf 16711950537) (lf 1026938369899003990) (lf 16711950537) (lf 16711950537)) (node (lf 7449862207) (lf 7453250302382673575962) (lf 7449862207) (lf 7449862207))) (node (node (lf 11476967587) (lf 1035927978913873974) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 868436) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 7305676339897124077576) (lf 7181475939) (lf 7181475939)) (node (lf 3391773) (lf 8781650069469870669862) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 855785095679164458) (lf 548869)) (node (lf 15235080355) (lf 1116992771199516683) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 14362165334) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 7305703361494888349704) (lf 15369789635) (lf 15369789635))) (node (node (lf 900799099506311300) (lf 3178833) (lf 7674737351848366751806) (lf 900799099506311300)) (node (lf 130303739125925) (lf 125351439925259) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399305) (lf 8412553067204515938358) (lf 14027399305) (lf 14027399305)) (node (lf 7047258185) (lf 7010510422517748121612) (lf 7047258185) (lf 7047258185))) (node (node (lf 14026940557) (lf 3441021) (lf 14026940557) (lf 14026940557)) (node (lf 12349489316) (lf 105563585773596) (lf 12349489316) (lf 12349489316)) (node (lf 16040845519) (lf 8412616123096857378880) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 8191246162823429537812) (lf 958563) (lf 958563))) (node (node (lf 10537361555) (lf 13690830859) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 105564659515436) (lf 1564735) (lf 1564735)) (node (lf 136354475983048) (lf 1035951066711900256) (lf 136354475983048) (lf 136354475983048)) (node (lf 17249018081) (lf 7674638252865355120666) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204359) (lf 3522861) (lf 891813893100847152) (lf 1204359)) (node (lf 1026915284114751620) (lf 1035933476472012864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56629748359235) (lf 819749695819005996) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307766132933) (lf 7453367386077380771848) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 8560226107782356140102) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 12214255640) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 9150485880549023481910) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 882806691430170636) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403094675) (lf 1105944) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 7895981168451274506268) (lf 105015777091735) (lf 105015777091735)) (node (lf 941365585509941392) (lf 8412634141893413404744) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 991349) (lf 828753600967917590) (lf 991349) (lf 991349))) (node (node (lf 86322065875085) (lf 15435874315) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309471) (lf 123157516910646) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321693) (lf 936856482484977732) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 8560226083593100328986) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3309887) (lf 8560226095687728234544) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 109960491778120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 7896071249239915102252) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 6124985642184786214924) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 253963) (lf 3408231) (lf 253963) (lf 253963)) (node (lf 8781505959783715651750) (lf 837769590141796376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 864793388674187322) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 8781541968785162420236) (lf 15906676941) (lf 15906676941))) (node (node (lf 85771907383428) (lf 10469212171) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 837755298235498524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308434414017740820) (lf 9150611991234194735176) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130743) (lf 999900282413105174) (lf 16712130743) (lf 16712130743))) (node (node (lf 1826975) (lf 94567060373548) (lf 1826975) (lf 1826975)) (node (lf 12953575601) (lf 112163071557696) (lf 12953575601) (lf 12953575601)) (node (lf 15101321423) (lf 828743704423596040) (lf 15101321423) (lf 15101321423)) (node (lf 3162383) (lf 8560172045895129923620) (lf 3162383) (lf 3162383)))) (node (node (node (lf 73735) (lf 3227975) (lf 999907981276201030) (lf 73735)) (node (lf 1417261) (lf 125351037141003) (lf 1417261) (lf 1417261)) (node (lf 12101532530700077023300) (lf 1035922479140995116) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407143297191) (lf 828744804203675660) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 3359091) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 963880277192015896) (lf 1466419) (lf 1466419)) (node (lf 7449747535) (lf 8486421110491804434490) (lf 7449747535) (lf 7449747535)) (node (lf 131407076245678) (lf 7010555462912068419604) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 963857191810515078) (lf 11543085067) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911276715) (lf 918820091528314908) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577650887) (lf 1026938369496236116) (lf 16577650887) (lf 16577650887)) (node (lf 958557) (lf 8191291199919214952470) (lf 958557) (lf 958557))) (node (node (lf 123158188507292) (lf 864791193341919286) (lf 123158188507292) (lf 123158188507292)) (node (lf 15235326147) (lf 13690896460) (lf 15235326147) (lf 15235326147)) (node (lf 15101321425) (lf 7305604282303086018568) (lf 15101321425) (lf 15101321425)) (node (lf 3408153) (lf 7305766428382346068006) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 999900283755282474) (lf 286731)) (node (lf 1351717) (lf 918836587893719098) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 15033253984) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 882806691161735176) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 109960827576452) (lf 3342675) (lf 8781695118660283990078) (lf 109960827576452)) (node (lf 130304007577741) (lf 136348502524010) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175202411205714526218) (lf 7527136373262611120182) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835915977) (lf 7010528436916257636364) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1450129) (lf 3359103) (lf 1450129) (lf 1450129)) (node (lf 12349374612) (lf 117658213859356) (lf 12349374612) (lf 12349374612)) (node (lf 6510223437) (lf 8265060184905422045248) (lf 6510223437) (lf 6510223437)) (node (lf 974899) (lf 8191291198819703324692) (lf 974899) (lf 974899))) (node (node (lf 6862900449933387776138) (lf 14362001415) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592287) (lf 117659287601196) (lf 4362592287) (lf 4362592287)) (node (lf 14832787659) (lf 1117018059967381604) (lf 14832787659) (lf 14832787659)) (node (lf 3162371) (lf 1044936278955327514) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3309873) (lf 1071957878195994672) (lf 1335435)) (node (lf 10846928735012479320070) (lf 918844284206678088) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 7379535393577343860780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062977070778040516) (lf 8781532959386884407304) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 112711552868493) (lf 3440993) (lf 8191291228506517274698) (lf 112711552868493)) (node (lf 7449468967) (lf 13690830872) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114947084) (lf 100062672355382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355929156955920744490) (lf 1071957875780075532) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 12013723795) (lf 100064618266648) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 9150359765465805717532) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 963880277192114248) (lf 1728595) (lf 1728595)) (node (lf 991351) (lf 8560036930209727168534) (lf 991351) (lf 991351))) (node (node (lf 121506572181645) (lf 1138794) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144299262110) (lf 136351656640566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843421) (lf 6272523563778688778248) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 7010528450110397169700) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 936853188446388286) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 963882476215304203) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466157489704943750) (lf 864785693569187884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643239) (lf 7010429357724455305228) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647199) (lf 3391851) (lf 647199) (lf 647199)) (node (lf 4362477613) (lf 963870381587218456) (lf 4362477613) (lf 4362477613)) (node (lf 121509793800333) (lf 8486367067296275890234) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 8781650055176219508748) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 819740903416971292) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711688377) (lf 7379562406379015110684) (lf 16711688377) (lf 16711688377)) (node (lf 52232641470535) (lf 1026932871938080844) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 7305766419586253045782) (lf 2039929) (lf 2039929))) (node (node (lf 12819095703) (lf 963864884028997643) (lf 12819095703) (lf 12819095703)) (node (lf 17248559289) (lf 125357211287616) (lf 17248559289) (lf 17248559289)) (node (lf 1008928926440472734) (lf 7453151213295266594824) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293455) (lf 8781695104366632828964) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122439) (lf 3408201) (lf 1044946176573243466) (lf 1122439)) (node (lf 33538124898341) (lf 136348502523988) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147973) (lf 8412724198492798189612) (lf 128106595147973) (lf 128106595147973)) (node (lf 8781695141208057757862) (lf 7453160222693544607756) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (node (lf 1532083) (lf 112155823800344) (lf 1532083) (lf 1532083)) (node (lf 6375989319) (lf 1026922976333430842) (lf 6375989319) (lf 6375989319)) (node (lf 7449976937) (lf 855785094202769428) (lf 7449976937) (lf 7449976937))) (node (node (lf 13745439023113) (lf 12214951990) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155454634) (lf 9150503880653881835548) (lf 104466155454634) (lf 104466155454634)) (node (lf 118211661586583) (lf 123152416637012) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711431637323710524) (lf 828753601236353050) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1335331) (lf 918834388870463542) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 126457528238156) (lf 14161633475) (lf 14161633475)) (node (lf 15101305041) (lf 828753600028393480) (lf 15101305041) (lf 15101305041)) (node (lf 3162395) (lf 7674728331454972461094) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 8781505956480817807402) (lf 548899)) (node (lf 1315106069726666756) (lf 102261695397899) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 125907840311429) (lf 136354743648356) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076773038304280612) (lf 1044936277747367944) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 352267) (lf 3473749) (lf 8191291225207982391364) (lf 352267)) (node (lf 1062946280693907596) (lf 837755296490422296) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893214411) (lf 8412580088802280210486) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542600) (lf 8191120057635816423436) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 10469851164) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223377) (lf 1035933474257272896) (lf 6510223377) (lf 6510223377)) (node (lf 13651122103079349665842) (lf 7010456384819777716246) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 33537050976269) (lf 15033491552) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309023) (lf 11543593004) (lf 4228309023) (lf 4228309023)) (node (lf 122060556353738) (lf 666609718516678668) (lf 122060556353738) (lf 122060556353738)) (node (lf 3227907) (lf 7674701303260138422298) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3424567) (lf 8560145030894435418160) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 109956800512011) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 8264979109117012951084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062977070777794724) (lf 8191291192222633558024) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 112711552966797) (lf 3539297) (lf 8781695136252470034526) (lf 112711552966797)) (node (lf 12819243183) (lf 15301640216) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323595) (lf 9150548930943806783542) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742797) (lf 8560145011103226118156) (lf 7315742797) (lf 7315742797))) (node (node (lf 7748434236364146507923) (lf 9060384792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 7527091322972686172188) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761491) (lf 1117002666804412488) (lf 1761491) (lf 1761491)) (node (lf 974951) (lf 828759098526138390) (lf 974951) (lf 974951))) (node (node (lf 4228112411) (lf 16644137080) (lf 4228112411) (lf 4228112411)) (node (lf 35738356260913) (lf 12482936890) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101304989) (lf 7305541231908302716936) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 855785095276511268) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 891820490707484740) (lf 13221568645)) (node (lf 102816082665643) (lf 112157300195339) (lf 102816082665643) (lf 102816082665643)) (node (lf 40136939708425) (lf 900814490588217388) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 7674512144379207122956) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 3539307) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 102260219002904) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 900822185693216826) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 7674521155976508391444) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517438318590189256710) (lf 918820090991050763) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064422427) (lf 864776897476165660) (lf 33539064422427) (lf 33539064422427)) (node (lf 12618104422856248672278) (lf 9150548943038434689100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956299961) (lf 7305793441184017317910) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15100797085) (lf 1026915279751708683) (lf 15100797085) (lf 15100797085)) (node (lf 4765294659) (lf 112163608428616) (lf 4765294659) (lf 4765294659)) (node (lf 193520556818524) (lf 8781316786604770230280) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227925) (lf 855785095410728998) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133852209157) (lf 3195211) (lf 1071971072872398928) (lf 40133852209157)) (node (lf 33538393350157) (lf 1035945571099918422) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012103) (lf 9150611975841031946284) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 6272586616372495335436) (lf 1908841) (lf 1908841))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 125351037141016) (lf 12282388643) (lf 12282388643)) (node (lf 14027448519) (lf 8412679170193105797178) (lf 14027448519) (lf 14027448519)) (node (lf 7315726417) (lf 1071957876316946452) (lf 7315726417) (lf 7315726417))) (node (node (lf 1269787) (lf 12483387450) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1116978477548601372) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101255881) (lf 126450951569492) (lf 15101255881) (lf 15101255881)) (node (lf 17181802716) (lf 6494019610548032061466) (lf 17181802716) (lf 17181802716))) (node (node (lf 3422871587) (lf 963870385144250422) (lf 3422871587) (lf 3422871587)) (node (lf 42336097181763) (lf 15033172052) (lf 42336097181763) (lf 42336097181763)) (node (lf 17248821457) (lf 8191102041038283653128) (lf 17248821457) (lf 17248821457)) (node (lf 3293467) (lf 8560181054193896308774) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 8560226092389193351210) (lf 1204357)) (node (lf 11611185285) (lf 918839882200645643) (lf 11611185285) (lf 11611185285)) (node (lf 1026930679425286276) (lf 6863008545114027376684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474425541) (lf 7674701293364533772296) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1400971) (lf 3408215) (lf 8781695121958818873412) (lf 1400971)) (node (lf 3288719403) (lf 1026906483658555416) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 900819986669961270) (lf 1679437) (lf 1679437)) (node (lf 59930565173323) (lf 7674638245168773726220) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 3422740499) (lf 1105931) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091763) (lf 7084324429206577840156) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085556937) (lf 9150611986836148224064) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 6272631657866327261206) (lf 1859795) (lf 1859795))) (node (node (lf 85837127663780156267462668) (lf 15301927012) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115691405471) (lf 109963377180726) (lf 106115691405471) (lf 106115691405471)) (node (lf 122059885199514) (lf 855780694075883568) (lf 122059885199514) (lf 122059885199514)) (node (lf 3318163) (lf 7674728324857902694426) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 8560172052492199690288) (lf 1409359877)) (node (lf 819750800901554310) (lf 1026930672914726923) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127007486189767) (lf 9150422824656682041388) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273252903) (lf 8781695088973470040072) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046286980976582794) (lf 3457381) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 819749693805658136) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 1026920777712959542) (lf 112713566560397) (lf 112713566560397)) (node (lf 892973) (lf 7674728317161321299980) (lf 892973) (lf 892973))) (node (node (lf 46730922074117) (lf 126452897726488) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 9150404801462079504412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 8486511190180933402696) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 855785094336987158) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 837764092583575559) (lf 6375858207) (lf 6375858207)) (node (lf 175926223011888) (lf 126456320278586) (lf 175926223011888) (lf 175926223011888)) (node (lf 6510338127) (lf 5534689829625983565832) (lf 6510338127) (lf 6510338127)) (node (lf 3244301) (lf 8560145024297365651492) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 1044942878038360132) (lf 11074183301)) (node (lf 783720904639398026) (lf 117653516222475) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 57729796874309) (lf 918828889097732140) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526567) (lf 6051207673089068548108) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 3441009) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 900825483422728216) (lf 97318457409680) (lf 97318457409680)) (node (lf 1695823) (lf 9150485882748046737466) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 7305658332095684329492) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 100615985488019) (lf 85769020735499) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834534455804051498) (lf 7896107269240841109532) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14430134423) (lf 1026932872340865100) (lf 14430134423) (lf 14430134423)) (node (lf 141303956185273) (lf 7674737329858134196246) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15101075613) (lf 1116987274916986924) (lf 15101075613) (lf 15101075613)) (node (lf 6644359235) (lf 125357748158536) (lf 6644359235) (lf 6644359235)) (node (lf 15101321437) (lf 7305586267904576503816) (lf 15101321437) (lf 15101321437)) (node (lf 3227927) (lf 936849888703545382) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740205138888510980100) (lf 3342667) (lf 7305793463174249873470) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 1035951068658057312) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012101) (lf 7379535399074901999670) (lf 15638012101) (lf 15638012101)) (node (lf 8121032807) (lf 7453178237092054122508) (lf 8121032807) (lf 8121032807))) (node (node (lf 5436219409) (lf 3219847) (lf 5436219409) (lf 5436219409)) (node (lf 12416606373) (lf 136347495776280) (lf 12416606373) (lf 12416606373)) (node (lf 14966972619) (lf 1026922976736215098) (lf 14966972619) (lf 14966972619)) (node (lf 1657385143260479536) (lf 7674728321559367811092) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 87421711769747) (lf 12886040640) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362575917) (lf 1035913683316555804) (lf 4362575917) (lf 4362575917)) (node (lf 136354475983048) (lf 9150611998930776129622) (lf 136354475983048) (lf 136354475983048)) (node (lf 210014640652382) (lf 7674611231267590848538) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013838499) (lf 1035927979182309430) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 16643981396) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806307) (lf 8560054936911655288840) (lf 6778806307) (lf 6778806307)) (node (lf 3440925) (lf 8781695105466144456742) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p43026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e607680eb0dd120b63d9882c8107019c0415237808201ea91ac6390dd946e6033804308c601f28b9c0eb01ca45ca8cbc0672372229c409822f002600148cb51b980ce1edc3f191b8a35346a411a523381b203ac171523187262822917c26705b548b68d787f28f2b006406987950f2548ae0928308a453229c40f522780e207442b2816690bb23b442e486d909221b2912c3c105c5488e45387f6a34b469406952218f92034a3cec35b01a61e740bc521f8faa050290ed1ff077d486e08282daa34307ec8d0521980ce03d4053807d242f1ecc3df5215823a0552127c35b049d47de03991f6a427072c908c2b7075d483e04b824ea41b072c1a351658e4e4592905c37907160ee2904c913107b241441e516b80de014c8b5520786920d02902c10f05c51f1644688490f89480e45387c2a4030ad417151cd8136041414591cca3ff23cc42751fd841e0c328fdc2b5047d1d4e3a991f98ede23c448289028f531ea444c51f7856a45ca296c52d0bad45963978752907747b441d891122c923ce47a88f28f9f1f3c06951f5914622d448c4893920a224a8f9c7390b7a1e0a8f8c1cb076547be33d90e0a3db0ba41c98360a2f7040c8bd51eb8066007c113830ca3d313ec37447d58faa23fc3d851e789f603c28f1d1e30765202e080880aa3cb0b14374518580e2073c8c251e381da1ba28f0c10903c5205e47e88168117015404551df83ea190c11b480f91da203a3d9c8ed0f65474e03591d2810b040404251dd80d2034c8d5815ca3b7244441d51d9822217cc0f551d781da0eca8eac053010d474e01f807a8f7b23fc3de50e78e2e1dbc87388e6a3a31e0c487c76f21ce243a8e7d0cb1171463638b918d1171473602d80b8a37f025c03581f5237e09448e5c80d239323fc40c51a9a352203a8e3c06b237d46963e388fd0f75202e04d805101711e8e028805303611e7e43680d30f461f423c8c80b10261e443cf87af10d646928e2c7cb01a51e6606987c70f961e443cc87af10ce46968d2807ea38723b443351c19026229c43551bf83ea08c28dec1a903c546ee1ed8553086d46e603d800302a946de05382d50f7a23fc41551b580a602128d9c0a1236313d407851a7a34e034a8d7c8ed0fbd46b63698abaa3571f7c8d4c8ed0f95469e3e6911d02a920be3cf882ea34b001c218517b813606a48bd47db91fa1f6a8d1c07b22fb034c8be87aea3430b040398325047d1fd646c87f4a327464c405519f836a05528cec8fd10151fc647f87f090c723f4431487b81a61e763f8879591fe1f22005c17b0fe21fd43ca879d0f9221ec069800b091d466e1e383aea33304940b247e18fc22364408519782aa01ec8cac7db232723f43d75191838a0eba8c7c8ff0fa9463648888e6a303027c8c0518b8f3e204a8c4c913230f24144675185864e05928c1c81301a61e7c3e75181857a09828bfc1f5045d20a616a80d3105245f647e87c6a2f7016405c51798cfe2e528bbc0db076545d603982c122e707ec11f517180e60b040fd824091c31bfc3d3c7a711c145be22d8646a2db1cbc3c090cd0ea145ae0848084a1a3142426943ad8e5e43421d5c3ad01d60eaa41cc0ed075d1eae3d58838a2d3081410387248f531ea447c51678b4e175a8b2c84b07751eb647787ad121e458e3978782a28b451441d47a591e61e9442783b8a2c30bb4184515f91661ea48aec8530775456e3b683baa2b3444401c51578bae1cac29888af112a15128aac1fd00b6089a8a9c73b0f0545464258833922220ca8a7c0ef0b9d4536449890511591d563938754a29716c43bb514982a60c6a3ffc7ff112b23d444a47eb8f521faa8a3c05f044d451648888eea2871e9441b831aa283224444ec911113944fe1b8837305f6097a307c033006a183a89ec20b057e097a89dc74102a6155a89cc2bd04b944de16983bea26b0aec12f51338baa14b647988f5115d148e29180dd0a5944c639d838d063144be39585310a8544b600f8035083544ae1b88375013e07f415e825e8adb15c42b68136a25301bc0858084811701bc244808aa24f1dcc2da81e703ca07141e951258f0e1a72891c0dd01da0792890c07508921d24223408780de0424043511f90d2447646c87e0a237112488cc64d0cae1c9288bc2ef060d445607180e90071444e3b788bd11ea241a888c1ff04021c92887c07509fa111a886c7630b11442e0378111090e021a884c50701e1441e2da84d8a20b0424881c06f0109440608490ff80de120404350fd824a051a0f6c5b509b9079e0f680d903cd43ee3658776a1f3179c87bc4f90a55120e0378483011143d608790f387960b8a2fbc2b90dd517be2fb85ef0eed177e0e381e303ca1e2c2ef8776a1e313dc03a846b07c21122877c5390a761c8c8758306a1db1dbc1dc8903120a2132875c225043a00e2874c5b90eed439e4888900a1cb0afc13050e384060972870c7270ea6185c86fc8f11177241445d50dd84f61dbc41288e31211436e36590d98b6a1dda86bc723028a0c2286ac6672179434e393872f0ce219d433b86cf21a31d4c867c781219b23bc865c911121d432639387330ea9431e38f871b0ce219ac161823ea18b1c9c861c7350ea9430635f82cf0e0542fe174838906f20d7a85ec2030576091a256c6bd0b4a12b285dc2cf0d7e09ea3a8c7270ea142e628685111ab9) (q (ReplayFast.packedGroup 6 0x1aec45a52d987c211bc20f52d7910e146296ad1130c354b4e0978308a5a31b1c87452cf8c56107a94dc353076a0ea294ac7bf0fae0502944c7b3010549ce1f0841ea4cf1dbc930c8550775497e1f383e50e49496e02d829109a202f2923c1b910e9490616283b0a47f2024108521980a6440a8efc8eb11661752893c2a101ee011c13a9126a37f0d140b351bb84a6206c407822ea36f1d8c34d51b580b206a494443458e9a0cfa19ec33d0e3a0d128d4c2352307470421847cb80e61f2a005c0990015449e04991b6a237024c94a50bb80d6460a488c06b2351243603a911a9217026492049098542496a3cfc4e90f3d1e460368790849f025c127490781fa49ca482c099248d240e1569266920301b48ef48ff89d646ea47ec093243123d62dc912691db01d494d48e789c6497a471c09324c1236615391be80ff019c03f407b80ce01ea040c067010101f6033807c8c331ca430c461b8e52186a0bcc09502f108be035822e8157024c0554251812e09420bdc09502f505f604a817c886701b4219443180da10c2053c093014d124604c8490885f01b4217443780da10da21ac06d086908ce0358232846f01ac11b423180d608c211ac06b04690576034815c82af01a40ab415980d205620adc06902b505560348154891f026424744938132124a054c093015112b628784ac8a8f1cac2a3454b8e56152a2a4c72b0a911516395854484a7025c1294495813212522a1c72b0a85234e1bf90ba8c3b1ca430e46158e52185230bc7290c2d233603891b4919323d446448a191ea228241bc8f5106d1fa647a87e8917b23d445e48b5920a239a411c90510451ff648287fc8f2f23b43cb480991da20223ebc8ed0fad21d647e923e8f1f23f43c7485791fa21d242ac85710a9210e42b8842904f215c413480590ae20123f6c8570fd922ce45a88b2914722d44514899916a2262442c8b5110921ce45a8872900722d440148cb91c6234a462c8e31195220e471888290e3238c43848bf91c622fa3d0c9110f4122a648888cc909324444624535909214d2453c84911512236424888c90c321244304385914e0e12452c8d911490bae47f82ea8f2723fc3c9485b91fe216a403c8ff100d1dbe486876e91d7242c3b748e792061dba447c9010edd2116484876e9063241c3b7471791d61c5a3d0c8e70e2d14d64478534870b21141c242eb90620baa00cc7a100311e6e3cd80188f2f1e5c00c47938f2600623c7c78f00314b361ad81b705520e628bfc06b22fd467e08e8069233d4a1e27b9286a3f701cc8fd513d813e44f289ac09f226944e604f9138a597044487c40c18136030205ec09b0179435603990d4847f01cc11f449d81421272123c073048d090e0398242848301cc120424580e60912132c09f04c9097604f825c84bf027c12f4261813e0982871c09f21c5098e04f8262889301d4224416580e205920b5c07102d505b6038816c811b01bc04640bb813602ea05cc09b017102fe04d80be82d301c40b4416780e2059a044c06f0111063e04e818e889701d4225444d80ea1132223c075088d443e1f4910ea203015c88050bd80e642f2964c2c523cd4b1e3638776a58b070c8ccc07123314b0e3c68776904b238c41251d381f6474a960c3cf0eee1b1c11352898206026c05d80b903ca4afc0f150d98f16436240fc0710386059240cc6cb05291f0e1288819103e23fc453882b0f860b5405383b525110216028807101094afe3c590daa57b036c37552bb8d96134a90ac1b700d60c5490a52b9804e00d422452b78bda4ad62fa8776a567071c2f281e4a5630ed42f281e6889f01d422752af8b9e4ab629b859ca44704442934847914e211a409d22310254aae3b983d290ff212443f47ef91fa1fba954c09301ee09d402380a6a54f043c15a82dea54b070c07852a383f6089a872c09f21c91bb615f86eca54301bc02a8088a53f014488547cd8be60792069c7cd01a54a76028806f0109441602a9104a2530154894529b822613dc078529982264a5e27c80f0a52b4694055524596620e345a0408f80ae023a3efc2b905c51f6646c87d88f97019c06980670f9623b43ef924502a94a4e5c3838b17094a4608780f0a51f043c93a528d90c61eba3cfc06701321e7c92e528b8fe22192944c19103c54a1e03984730cb61132942c49f0a4d1f2606988770f91491e1ed9246a5070f2c0f551a9a352034a8bfc2a722fd439e2d690e6a503044c93e527f90ca21de47f8876a4fb027c15980f08f8f019c06987c711fa1ebc03f8005230549ee08781e4a4f317440f251ab81a646ac0ab486781a61f1c3e588fd11da1ebc433842f000e01fa93bc337076549d603982b501e149ce2308518a4cf06dc04a9266a4e3037407782dea4df141c93548cf919e2414936c9130efd49ae16186e8a4d30c548cb5267823a499618a91dca4c703741715261807a02aa920c0fb09d2490292ec4e100ce0f6c92e525f80ce497622d8430a4b703ec277863f2481494e92980d2a4b314043745257820603c292ac2bf0dd1494e3e587b300fd494607680d9249f11c4926c5f30a551f463e880d2a4970364924c0eb05bd491e3528494a48b0c4411f52438f66222a920c45d0f33019c3cc523f8f8e034a8c1d183046123a648288e90e2d480e9018812a47b0e2c5cd523b871a320a91bc067246d) (ReplayFast.packedGroup 6 0x63aa5dc7370f0152e608794b7838a03c2a5ac5b5097a1ddaa59c10f2963071c07854af8a0a1132a56c2b305bd52ae27b8526a9530acc13f94a783fa0972a3ec1c528f940ce1e583c32065529601a8146a9471aeca1e54a18d0a1874a4fd0df0ea152761bf83baa93714dc9f5461b8bfa186a52ac063264928bea4c8a2f08022952a4cc40307fa28f2a46d48d06a1525e39390c506fe47e2a4ac37f059e43b2a49c6ff29231e9c47b548f912a2342a46c1c50af207aa3eac1410faa01f2a45c1110206395a9d8c4e308b64ec421a5489807a128c05454878c8639b2a42c7bb014d520e3338246a9031f04054547f836a04740bc547d856e0ea2a3dd217014d51e645988eaa8ef03f427091aaa8eb027c15e80f0a8e7045c08e8e42a8d70c441e1946aa8e30f8402e84d1017a1b24210546f8f261ec28d5c069235551b60318038a8d70bbc1d554698c16519e3a58724a8cb0b6436580af052d518e14f81f304d20942a30c4f10c7610c2a2fc56928bb0724096816ca8b7140c226542189fa5082a2cc1cb06d60af41d4545786d644e2a2ac6ab28a70e1c124836ea8a30ebc1b49334a89f15dc20d42e5851e041405e42dd85ca036c16e544d84961b4c80b544b83561ddaa24c29103520c32a23c39b05ea0dbaa22c393218a43343c154438a0e17daa20d0cb0efd50fe2de9156968f2d1c1c08cc6a2af1db48ab543d8bf6185aa1dc5310a8950e636a8780a86f192442488b8a85f14c4a1754358b7a47cca19c5d7286322cc48c542fa3e6151444a8914a85b1e243bb542b8a6e1662a14c127031d509e3698780a84b0af41d8540786f2501aa11c1070a5150861f48448a83f1854a0ec8bd11a1108ea07854a883310640118422a8372114a0cc7a70e05505e08380bca82b017425f941387c6106aa08c7210c69503e44c88eaa81b1e1c3bb53cb8d6a4f2aa05c18925e5502644988bb0c2a1c442a153f18d664fc2a03c38b06c55016110830ca8070bbc1865401831206c29ffc74d0ae94ff63a68340a7f7211446586aea7f31c7c318862f00c60f9420d53f785da0c2a9fac8a910414fce2dd9162a7e31b4c35653ef8b664faa9f6c8a911014fae0c48598a7d3182401c53e7913223e43aa53e5912a15129f1c72f0ea94f8615e83aea7bf23cc2a2870d0ea94f7628784af8d7a12ba9edc6090c0e00e29e2c5a727894f66454888ea7af150c1fa84dd0a12176a9ead1ff07754f4e0ee81d701e109f6167827ca7a31ac43bb53cf85de0dba9e6c1fd04bd4f1e04c8093278d4f2e04c809727814f2647988d0a78f143c25753c5812a024c1c0819ca78723cc3aa53c18bfa1aba9dfc78b0eed47c615e836b23e14ef64418800a77701ac43591c3231647140078230a4af026c92b53b98b6216727ccc3e108da111a7a9c649118a1c5a78ec05d01753c5e78b81b51ea53c5e78e8f17037a3e6278ec1bb036e06fc78e4f53837206dc7a953b78f7a219274fc0fd01ea03ec74f53b587b611749d9c43127634a3403f5297838e044494b53af80d2154c47f911f02b94eb63ed87baa757010c07d846300fd014602880baa75313ec37353a7825a207a9d2c5cb274714dc2cb53a1839204b40c7539f8d96136a9cec0dd01b61ba29cdc13305de063a9ccc10b0907015c241539783760c540aa53958a6e16bc2e28596a727049c0e081a3031d4e4611382f106114c6e1f0857126354e3e07c8049095602aa9c6c18f026a165a9c5c055091202229c4c2df01de149a9c3c1c3078e07aa9c2c5f10eed4e0e0e281eaa703121c046537f83a6173a9bec485236d4dee08982dea15f010403f50a3a146139427790a0a14742bc27190a2a6f31974331872485170f2c8bd81a900b20a2c9965377813606c29bac3ed07d61c929b8d17b035201641479370a6e721b4217479d812e0aa43ce5193a32608c29b8c1af0bde4dac0f3536f8be6148a9b6d25f08354dae1e88776a6d313dc224536788e211328dec1c523790f361e68776a6cb0adc08783c705b54d8e8c9822ea63b4c74119536185da0c1a9afc47901114d7608982e2a6b7043c9acc3c705c54d5e2378448a6ab1ebc2728874a6a701c40e780f0a6a30414171534f8726094a9a6c03d08c212ac03e934ba42e02a29a4d15107714d1e00f9102a68b0ae416f52a580e24a929a1c81b235e48529a0c0eb03c54cfe1e3933d856e481299dc2ab23894ce60878526a66f0d6c0db8178a66b0ebc1d8933385ea0dd2998c2b705c54cbe1cf80f0a5330adc0e99298a213074c884532d828e04a4183532b87ae10ba994c54d02cd4b260e7807125914c9e0b38035088d4c9692f841ea64716a43b753218a0e4be298fc33906661c92884c2c522114c768e08434a637140c22353198c421c9297ed2fd02814c5e08c8140a62b12ac05453138ec60d4291fd23f0f7d4c4627b8446a61f0bfc392479b82ae44743cd530d89ee1492985c62b0ec61a72984c0db01b20eba983c2910eed06be08381af099602ea982d1db111d4c0e31c869aa603444411352ff800e10ba97ec7db0fa54bee2a9815ca5f30b1437552f78aca05aa97ac3e1089d4bce1778374a5e30d4c1d447c381f60a7c04b826d007a1f0a977c54d0c72113a976c7b300fd4bae28292e987c21122973d2d302c94b961eb8430a5c7073c8cc52e190aa1dba96fc50501e14b760e281e2a5b7))) (q (ReplayFast.packedGroup 6 0x558e07380d7004e006c36395630eee0b7c2dc8221028e0c3aab1c8f50eed5586039807105da0d0aaafc6c90c6d557603a80732ab7181433848ab913a22aaaacc0e901ae14aaaabc48901195556010823eaaa71ed4434845b085e001c03e5551854242ea3c8c791046145468a883baaa9f0994aa6c2f506e1552e0e495498ad2059aaa3c1f12a8b0abc11852ed8a324bb4445554390ba21e2aa0c505089154fe07680dd03d549de1609276a57b037495e553d8232064c0bd553ba2d208faa9cc1b5023a0572a9bc069037a1f3aa9ac3c306dd54ce29c953187e21c92a97c2a7046d54b60308420aa5706ec0ae53a58b62125c9d25529a7aa4592a93c895109d549642288cb0d51548e0388167005a03c2a90c073048200bc078551f91e222ec30a551d8e621d42a8dc74d0e49546620095178bfa1852a8ac5370b2e50842ba5513838a51d2a88c7110a89542e35d85a30d0e53de2009408a85f168ca17541f8706507a501c6051405504e318862f00c6504aa0fc6c5014a211444184b2a3bf1aec36985fd283e1aa28c9c6d30c3617f445c88a90d51402e36886010d51401e36580b7052d3ece2068415007139ae1c6949c950b04e41874a7b87a629c616486fe93b7418470c845720d5274634b894a939737bc7ec84571fb525de7e88fdd0d4a3f9246fc8bd11bd25be4bb896901c2037c1d980e301c225bc1c989af0dd21b4c82a49618e86252e3c487648aab15544bb4941a32601fa496c7270b4e4f7a2aac96f13b6077c2aa8579128227444a580a1013a272c49685312a1616ec2f6859a928325a40ef80e101be027c4a0896104960ecc1c99006928325a41c98a71049615e4050809d14f616bc2cd859d14da16ec297950b128129c607080df013e0ecc80349ff8b5604f4a1d455592de155407180e101be027c4ef83b30dd2430c54849db8aaa276c4ef8a8512de27fc5384a038d1a18ba4ffca9113f7168c395900a93ef18c4390830693e704e42a249db8f1225a407080df01aa0ecc16f83d2929f253c73884a11cd5253e25184a71eb524e60a98f469147038c06a852a8d43143c8ef469fa8f2175a2aac0a1013a1c9c34f837b1272276c7d98a03129e27ec4f985ab0b5e4e542cd859d13ee16ec297871b0e3e1ccc350888f116a228c86588f10aaa1dfc3a884250c761b3c33b866b13fd3ece34f80e101be3ecc1d9839301c6038404f86e92899402e174900a9f6729b434f89db1f660dec2d587350e4e53dc9ef4a538e4e294aa86d0cb0f01430e1c9944ca0170e4ca6c49db8b66276a530c8990a85276e0ef8e80931b16a49ef49398d3e26344ed872701420274805950d0b42168c49c90c329da166c2ce88ef14c216ec297889d227554361bd87270142026c35088b30bb6142486288f1116a1ac4362950d2a1f16e426c500b93b63ece07180e101be027c1d986e9072651344b049db86f61c9c501894f13e6168c47588b30b46175c2dd89d58b66028404e859a931b263434f49c5916a26f64789164931b169c1bd8727131a22d447890c512dd263635c89ae8d430dec39388f911d64314501469f92d226f44e5898d129616ac1be82e90e6a1c9c050809f0eaa23c445a950f138a275447489db0d3e1a8480549d58142027429793b8931b1cd40ef89d5131a16cca88498d8b46028404d809d0eaa23c447c8893116615142a181390bb606c42dc89c5095612847544969869e26dc4c68fb312d15446050809d0a5e1672a87c6b713b53ece1e58fb2a9fb026c04f86c929f93ece04d809f052e0a4c35886c9041e26bc4d1896f0bfa1a1439a90e093371dd414b498d931a25da1d6c72707260eb24c6c98d069e26dc4cd8fb2a7bf4f0c4184fb381be03544cac5af03c926361a789b713363ecc050809d129225bc49493950b3a166c4ca852f0b76542c4c64e9d84e209a474e4fb381be03540f24e8181c6037c050809d29da173c2cd4a4b9d0209b47d949ef8bfa185a4cdc1df06f6026c04e8a4b13de16e40d883cf02721ddc358898d1336298e2d18a6294970dec39386c5149647e641888f327c5298e39388eb106222649ef4a53a3f2430a525c5a90b4a298a4f7c37b0e4e27bc52990c311e6543441885a31495543635c8a58a2931d048a4550b8b561d040a9813d0aae45042a25509805a00740a3464b8c961c92a83c8450f4e1bf21b2c6b904960d94355950591962102470c8e11089540e42288bf0c29540646586aaa9ff0a5c07080d505c54ed627493b4a9fb088414c53d9a7b21aaaa7dc90f0f0153661bd94d8a9f31c8418654f78d661afc4ed4a898d761acc54447ab8e6a1eaa8a1d143122953d635e88ea8f570c6c3aa87ab11f553ce0fa878ea9e3226447c90c494071ae450154ef8a561362a76c0a1013a4ab2a75c03d00fa485c47154e98f521512a73c02d01be0592a72c0e101aa0b7a9f2d3e51061503ea0785428ea71c9c3a954e38576080c1205195a37246540aa54e1856a5342a6fc05d017953765fc8be707fe2f62a6dc6b90dba22d448994baa9b31ae4125888f23b60d7aa6bc20904161c92a6ac72504160dd2a69c097053e1f3aa68c1fb0481533e27483db086e49fc24a54cd8bca173a9abc3e126ad532e08794c987960b6aa63c4ed07b6190c21b54c5893a16c4a1554c3813213ac43a54c1855a06fc8e254bf83e20842a5ec1cb06d6) (q (ReplayFast.packedGroup 6 0x15d2acfc6d5071a52eaac4c7770ec21622a20c5890ec23f226e3cdc7270b1144a2080e901ae14ac6c9cd9327093bc62f995589b8f01bc2288ef11b8e3bcc709845d2ad241d26e3cef108a201bc22d958b2ad2371a778c06f08a201d47788e1120ca119483495698056006c20d8fc90bea1d742c4544188a200ac00d85b108354a0e391871d0ae949a607d82a110ea46ac3d7800300f548962a98990a38f07d485d50b7854e471a6c9c0e901ae364a849c1bb24d13c1e3d691649b8b16d420d482b900e20aa214c2a103e209d488d80ab08521efc40782309b27131c29343dfab3a17cc6c9959d07be1144037802b00363c1c8498e3708a6371471550938bca56727e4cdc92b61389e271806f00ca3f246fd8097054e21d43dd869d01d2035c037802b00361b1c3648629017a12746f58db51c4e09c425180aa9f93039c014825f0d921a72524c1892a9928be5178a4907fe2992783cd9300de01d4ace85e51c65364eace8f071b253c3e1828fc89e0f115c23085f300ea17948524d9387be56742f28d929b9300ac00d841f0d8e106a6c9c4510056006c6e4845b0bea374c20f8d930835374e2f990969b9301d4015801b2126371620f841b0bea364e36395b09507149c53fc6c70d392496015801b083e4b1c20d45dd8ea2510447745638e9a55a22adc4510d390f7eace83df00ea179478343dfab72265c1ef845b0bca17cc78743df87be156c2bc813a8ab70f7c0378dd32b72153403784510ab6158c49285dd0bc2178c85b492580de371c2288a832b763744ac484e308b237246e29303124a364c53f4dc581ca035c03780ff250637126e4c07100de36fc07280d7037656446e44d9380de371c0fc80731b8601c46df8d9300ca56fc18b8dd705ce192a1efc06f1ba611442f2959e83f301bc0398dc301ce035c15682a11b9248946e241f783f207dc3d04317a38a470c21b801507be0f748ee83172b7956fe32182af238a470c21b801507be0f748ee8317062656f63a887a111dd42de6e8889f2b1242dc3bb55bb88a25562adcc5d12b3956de22a8e28ab6b17f435a8616ab67181431855b1804e006cad7d0e9028d56b632186eb1c75052e34e869b0c0a18d2090c0e701ae1a7436482de823f0a8403292210f9e55443c9918b0c8a190408f8121045e1e840a588ef0ea2250aad5c0e501ae01cc7f7958103ca0f2c0d4903d076a06448938ebeab5321dc40655a7855a49a2339c52b1e2119be33987190cdd5696aac95a3a0ca568622b905aa59f00ac00d92ceab3f04ec2c34f9da0fe240c7ce559d88a204ec2c4559b8c4e1ddaaccc91f10e9565e397877eab2b15342e755938d9602dc26e5591878607aaac7c3db091d5636aba8e10ab1701d40378e1108b2385aac4c07500de5622ac0c0e52b0156266ea84591b99561e44988ad2b0b168c2eb5583802e00149d9413b81ca04ecac0c0d703d555ee03a807100de378c22c8ddeaac7010c03e8ffb8812216c3d84e1588c23d5a09dc927290204ea49cc06f1c1d227e03a889f08b6118477e489f80ea01bc6e684531b9504ee70a813b113e00ac00d89392ac6107c3b1898100de26244cf84011c1d227e3b1857b00e201bcab38dda827724e470a8ffb2ac6019407e957b0b0211443478991131214c44cb85a32b02010c48f896b133e269403f913b07f608ac3d7889f0f1e224c09d943aab0314c42d185431122227489d896aaaf724e470a95630ec600ac00d857b083e55ec4c0414b829e052c3ca557b80ea55d622d846120ad558eabd89969ff738543b189391ff615342bd95752b0201cc3c4802b00363f6420f95630835560607e80e501ae01d4039807108c2010c7938fdb02de138c1eb8edd085e07940d4886503223a143de9314aafb1ebc431842eaaeb01cc0378deea2834edc05450b78056006c313841ea0f31aec34f4ffb9c2a01cc3b180712ace3c9a70ac7891272142403a806f1eda38542bd848b07ea0d3c3b2872d0e863fecaba90b7228218fc83c514193fa29a453f8a770b4614c40a991409edb1d1c1a6894a9c2b3db43c4893900ea0d3c3b28ffb1c2a116c8334f6d8f1201d4039807113d255f41a787650e863fec5218f2d1ec218fc7b6557f8d921ddaabec15314761d141a7894aaaf71a442888980845b48dc3d7822d10e952063a3834b2ac13fee07480e50e8a173a49cc927127252047fd5499846e1f840ae495da1d22572a40c0e901ca035c03a80710056006c0f581e5032216ccaac834f2af63bcc0d481a3255e55f420f957f20ca3d147558f8d20b600f407a811d036a115c0bd8a350fea5264a40557f80de384aabec78901d200acab1849caaf701c40378e132ae705bc7a24ffb927255fcabd4e1580de385249cc92701ca03a42bd85cf2afa01c47fd957f2ae655dc4fe893914ed55fe07280d71ff942de07280d700e63f847fec34f03d53fee07480e700ea01cc31c86eb216e3fec7fa863b1ff942de85b90ab0c7a42b285bc63f0c8642daabec763090a41caabdd55920e555e6833864320f555de07480e700ea01cc3a186e90ce555d603a9066aae7039c072807300e20cf43a3834312960bd41d75571877255be42a891a915722ac89d556d81ce035c171556b8b661ddaab4c2f5068d45062ab91410a8524fe49f8933085624eaab3c9271322054c4b555658d920884a08d411060d) (ReplayFast.packedGroup 6 0x43d43dd8e07054221d22b1c07300ea01bc6f980711bbe039406b80272566078c0f28e3307960f0c2f981bd1c0e387471882a101fe0c54272890323ba379c49089230ac6063a0fcc02b00363712090c06f00ea24d4718812100e2377c70884510056006c0fc815302a217b42fa85e51c6624943bb889f0d961b2420e869d14e5227e272807300ea01bc6f980e701ae293444f82a1055a381c81982e0913f2a0c039807500de37cc073806500524714407917f113d2a0e073807500de00a404b889e949b039c06b807500de03fca648e06924b17d42f684510ec624920fcc06f00ea24d4090854d1c2211442c281f90ec61e1c2da8925924a29ca49ac5f3024107e649b845100ea01bc015801b126a106c1fe8e24824301bc03a8e110a9a114407280d71ffa161a08fc45101d2035c090852b023e07e403a806f149a384470784531c2529360fc811f149a29ce03a806f14d63894718845f1c6929ae4fe8e2d08a638e2526c12113b928b62298df48a2b36ec2298db487bf38142298e088243047c0fc83df01ce039403a807100de01940148121149a14547128ddf1b9a17cc0de8e31236a13946db804901f212ac87a8e070542446c133826d113f097c6fe4515945a1144072807100de227c6e58ddd037a154c2f992b513fa38a48da85151c5a36d407c8e27008e37ac314869c913f17cc1eb845309de03a407380e500de019444f8a27037a154c8da8dbb21ea382452e886d086e18e4ad64a5d81260a8407b87d0949b047c0fc807500de384470784530be6384a517c07500e61d243384a2d804e006c2f585b7028e227a513c07100de37742298de093fb1164adb49d988a228ba44fc06f113e3742453d16529221bf228ac06f004e006c3b185790f0e37547168a5d028e10041fe85b714e64b1c5264121823e07e4228807500e601bc6f98def1be2114c22a8df51bf217ac2f88763114d047e228807500e6047c28a846108c604847ed8edf1fe63fdc3b1955913fa17c4453c8a70eed048609089d90bde56ec4ecc1210a2a118c230811f03f2114403a90651e0a429c18289d893fb009c00d81470b6e16224ecc763029519ce3a48574824314542318461023e114403a867313fa04840f88a2713b23c3a513c075060a3f2a4fec0751e0a3c244ecc763114d19ce28a846103f2114403a8ef12b45048628a846308c2047c228807502423bc485341218a2a118408f83df0b761144074807500e200ac3b18121114e3d7c82081bd01f619cc48f869d0c72554436384eb093a428a453c0e901ae2a0a3e1c275015519ce07480e701ca035c03a802b003600a434986c70d92149c24e86e704be02f485090a9203a19cc7614515823e07e41ef845100ea01c482b8efd1eae06f4214909101fa139423290950ec614542f685f50eee229c03a80731fda048481d82a10f864c0c11848a780ea01cc7f681f1060a3f0a3e1c07500e63fb41508065101e462c8e294d30126406475d828922f519ce35287c28a2b01d48488465212a1d8c27280fd08a2161c2a6807500e63fb40388f5701ca035c0f581e50786068c7ce442988a23bc2115c6050c5d047e22e845b08ae0f7c0fc807104563d6c77f90990aa6047c4c8422b8be6116c22b81f908a2145421495590455145622880752b4910a6aac8efe884f170c45387e4845756ac1828fc4823f116c22b81f900e63fbc82d854d004e006c0a383051f8a07c41ef845b08ae07e40388f5b037a416c3b180731fde369c27780e7034606a487a8f9f1d3e40f404a811f084e55420fcc4510056006c20d84511b8e07e400d83050056107c6e483df0b7608acab48630845756c47e487610b0907e64ec845103f208ac2da84290a2a11746c98f108a2b01bc28a442983f208ac03784290a2b17cc6e844299b8e1d8c1ef89d903f208ac28a8553037a16d4277845100e6156c2148673099212fc7708d991dd63c3404c83db023d19ce2f98e5688531144277849f0b6a14540de87630ab617cc2148eea8ab7048433945158b6a11440388d931dad08ae0fc89d91b8e114428a845d13ba156a08fc2a101f611740329269238a01dc8e1811f086e004c11591dc93bb11448864673879a55b2214c0f5007a01cc7708065003600a4150842922363b6c133862b044d156e07480d70ce5145603780e901ae14ac6e841f987be27642778dc700de116c22c8dd50ab601bc4ee862b1b8214540fc49dd812602646d484bf1b9d07e603780731b8607c40fc80711b7e06f485d80e901ce01bc31c86d50dd6375a2adc9d908b6371c22c806f1baa1d8c2ad49d99b8e11441ef807500de4e144ec8f051b9a119478489dd0ba244324eec07500de37342328f0913ba1d8c0388ed5037a139407e845100ca27f43e888a70b8615342c24a1583e208ba4fec0d700ea006c0498099012a394c7818ed9034a12fc05d49dd80e601d476f82a1055a3ba477c83c12ad9276603a8dc707ea0f7c2dd845101d2039c07280710056009c00d8dc90836107c7e4814728821dcc3b0878b060a1614ad886310cee55b49ca942b2936165425f83af0dd215d414d872d0e921d3401480e704ca27648b28a2d14362a3c4ee838b2899276647888f7107a224c46289d92b7a1c44300854714d527664ec8a27142a2a2c4fe95bf849642faadec6d50c8d56e63d49164ab6301d4038871f0e32)))) (q (q (ReplayFast.packedGroup 6 0xc4e0388a2708ae116c7ad4291824211a4148845708b60c5c2f28dd3037a0c4a18bc92102420a4422b845b08ba11a421489dd21310c4e2e8811f052205bc090811709de154c21382e0852311a44908121097617cc037812108d2248425d85e5062603a4015893d093a0a42189ce2b08a638da148c11f02422484234893d097617b42fa8a73027229ac43884510eee0a4438e8749061a18a434c4291824213bc0de8469145a248443880e700de019487a83df05420a4428a809301ee297443689d9024211a451681bd023e045c2778921097629ac2a691dd06261794ad8806f13fa21c403a807300ca2a1433a8643298e2a346ca831693b303a407386e8852329cc22880d700de006c05e86c905120a444ec86931c5237ec6f5863901fe025c44f493d897617b45398871127929ae43884510b0924fe0d280ba927b114453f92b490e3114403787631de229aa25dc4510b12114403787632ab229aa234c11f1516248449e87630cee12ec1fa846910e223dc8b289b2927b12ec4908121023e24f40b78451127d25762fa8dbe927f00ac00d841f083637244ae893f0c0a5574517875b0b0925763b085f50b1124fe039806f127e257431f8ef11be92576534813d12b924fe0378ef11c7124f64908db30eb612ec22883f5024201d4038802b0036107c49b955d127e15e449e813b0b4616ec2ba852f0a86224c6dac8ad0bb536ce22885891b9207e495a4db18d761bf26d6c77f219a1d5244fc1f12aa112ee090845909c6116c22889210976227c07280d70056006cac081e51b7e106c1e183cb00e601bc2dc877709a212f43638dad1b7a36c46d98db90ec61a4c07f82a103760c5404c86391221227e25d812108b2116c228892100de07e42fa8dc51b9636f46da84d103be227a6e5c7630eee371e313869c9b8b17d422881f90242116422d806f0056006c20e8dc71b8a36f26e3c0d7003636d405e81df0d92227a6e2c4510056006cacd841c897712ec4904dc38eee36fe1e79580897711446e4802b014636fc00d841b0976370c2fa94b49b871144ac44dbf88a23724015801b0836142407280d71b7e441c6e0c5b903c936fe015801b0836372426c47a58f4a45926ddd4790bb536de2f085ce9b4f483c91494d29b330c44a2c4d9387820ec2542ce3b08a638ba516c07300de28b46f84a4d877e176c49cc8b310a5248608f892700de048422880711242376c22d8ef12ae5248608f892702de2484037812108a224e42298ef11c2524860378927023e05bc2288ef11c262a14493811f02de1144967958a923b0e1c783450b896a149a170c1bd0aa6055a090c45101d2035c03a81210a160b84aba891c85c3048403a850b08a203a406b82e120d2119448ed24d20c90b8608f807100ea142c7a1812102de1144778906501fa0b843d79237259e3ee2170c50b0242047c03880751e8605bc08b84511de2419407e891d0bca419c0de84e5124217d42f68a4d204e0f1c1708776949b01d40398fdb00ca0a84acc491d8242142c03a8451023e01c47a1816f1de2419407e80731fb6019448e9067037a139452690270542474cacc87ae949b142c090811f00e201d47a1816f022e1144778906501fa247483381bd09ca248407380d726b1248603880751e8601cc7ed8065067a413415683151242469a48ec5bb2b39142e2288a4d023e0484492803f00ea04e40388ef1123a4c2c493816f00f23d7c79c8f231b263d3c6cc8e6d1b6a142c0d281191e313666038807500e605bc794803f01ae019404982751b32064495994bf1ec2202427294c09b3309d46cc87bf101252fa285c07100ea01cc79482a108a23bc47af80651b6a06946d38f190fea02540db850b01a536d607280d70036078c0f280bb0bda13449df4da780e201d40c881a51e3206dc0bd4d9380e201d40398f2926163c8c0f882a101ca035c015801b0786364c0f18311032208bc40687bd1b3239b444f862709a210726ccc275014d364e07380e5151f0f0ca0183a8923b249407380e501ae01d40398a8f02de045c48e8d93078656040f185e5032236642328ff32082429415080fb23a606f43d791970fde0c441d4817b03123e826ccc16f00ea01cc0328ff7214e410c85582a101fa474c0de93549b272a3c03a80731b263fdc853904321120a8407e90929b2701d403984651fe6410484382a101f6424a547c07500e23d7c2328f62949b048408f8429149a2a2e0b7892695070b3c1bf83be949b01d40388e151ebd24d649a846108c6429a49ad09108ca4252170c0e701ae00ac00d82e10d961b2420e492581ce43d2491c5ef0a55227e95b95808ac71ebc03d412180ea01bc08f8e11024201d403780711bbe045c228889f0ac655647184563ab0201bc03a80711bbe0f0c70e81bb00e637cc1e58e0705420c542b180ff0a16477448180931bce06946db489f80de01d40388ddf022e158c07381df0be617947188e33113e248c492806f00ea01c46ef81bd09ca01cc6f980e701ca0a8407f91dd06220c541d88e1c913f01d403785f300e2377c2f28e33037a38c427285f5022e158c0ef85b700e637cc07380d7113e379c04a893521ea381c07f890323ba3874188948c926b01bc03a80731be6039c1508925a1ea381a44fc06f00ea38c40c880731be611440738065034a36dc3bb8093008a03e46e48e25262a) (q (ReplayFast.packedGroup 6 0x572446055e58b7a1dfa424c84911dd47be2fd873123dd520e1b88755070e520c47753e98c6e18c420b93e8abc755c4aa955e18b7a4742aefc74b068550de2de9436a81f1caca074df19be24f02aeec9d91c5d576e15f836eabb3514c3c055d780b6030276bc5b31dad54c61f7953098bb1ad462e55d585ea0e6c1b855d3aba61b0c3608c5eaba731d43628d5e98bb1ae435b8c5c96e314bc2a24b69814a23ac44284b096cf2da4ae98b670b4a2dc2ae9c5a70b5a35325b4c5a90b4616ac5b455d180b602ea5bbcb770b5a354aae7c38d077557361648294ab970b2414b55c99132152aae3c53f2b8b06342cc55c389ea1272ac3c0a305353be62de95871df157061fe854aab7b1d2433555bb85ea51a234fc5bd0d3d56de1f484fd09394986930891aaa4b17f435a8ed1a226185a766c5fd0d6a5492751cecd1d461bec76855ad89ea14aaad5c7430ce956963a48674ab4750c42ea559d81da0ec2acdc389261556661c6930aab27052c31b558b85660992ac4c2bd2b0b072c1d755038d76540aabdc6b327f555ce29080f0aad314e401c521da43a1d529e0c6b52781557645488daaab314247ab55538e760e343c053d78b7223c447c889311664f5aaa5c899118155161f883e30c5d54be3988df11e1d4c0e33f94b926062452a8ec67f2a39280e2088a02aa3f1b5433f916caa3304442954e338e5e38cc46855038d0a2712a47d48f0a89534e3458605296953362fd86790d76540a115c68b045553262888dbaa983461ca5fc8dd0df952e639b86d50efd52d63a1866a9def3bdc37a8ef2a9471b546bb549b80720bf4a46c53b0e49520e86591f2a7ff14ec0b093fea7cf4f9c2a5547b81d607aa3d6c7ad0ea951e62158646a89b1b4c34285dca88b16f42eb544183fa18d2a1bd1f3283f50c4ac253eb8cea19b434784469e1710ac78553c981ce00e29e3d0cb25d94ec6347866ca75f104431a53878da645b29c2c06309b94d56290841309b94d369f886d3262b232c48b8780a6174f548624223882e088c31a530391e64592976c6d529754b3e0e080f0a56b1aec3b752778bfa46f2920d41d0c2d480e20094a0a37b1cbc870519385660b8a8c2c8f10ea142ae39490aaa26b1a1c7f651278a221c0a88dc4852235449610182bb04c9446e238866ea21b11cc33a8694a20f07040f450e38da60eb2855c6b50bfa4fea851c6bb1b1d428607e92eca12b16b4a0f50938e7651123cec1b70f39424628094c490e319e443843138cf60c4a833c7372b79410e07e9552a06704240464e9d8d6a464a525ce9d14950d961bd8364a03b01aca60501981fa4ec27fec1bd275d1e7e07e879e9b971ad46e54dc58e6637126e0c5091b813fde08793868f87011c3e149fd88ba27f27f9c1b902f93fb635a95189f970104a5f4fc981f24c527e2c11329553f0e15b94b89f73071ca664f9f8d7a4f1a7cec10323793d8e07c934c849f0aa4127490589d22412480c2ab120123fe03688fe91fb00f447e4ed98b663b62713c2051c4d289e2708a269eaf16e4ac94f4f857243d279cc1c302cd186e35a861a9e4b073c93b4f23825a552a787c6b320153c1633c94a29e070b0ca414eff871a454a77ec1d324813be62d1943a9de316cca4d48e381ea238a0d7c059035d3bae15d90e29dd3127401b83ef27d6098a770c0210046097c077849c9db7190c3c84ed98312166a76bc1890b321c8c1ba4ed581b6037412f803709393b0e28382bf01e13aee28185611f3138de28785d48f531ea48644e3391e61d4251fc1fb047d28de2be8a3f080628da717c2f5067d38ae15a82449c4f0c841214e1583f6090a6fdc6bb0c2937c69e487549bd7560c1194de78e4219c26eec0fb0f21375e39183429ba70f0ca464dd185de0dc2376c5010dd91e46ac187909b9f07d4a974b47968e0de41be8b529b9b41bc83e86a52021372e201861a9b931acc35e86bb1abd371e35f8c689b8b14c42ac4a858d0e2a126e1c74d0e96112a6e0c45b1269352636a86d31a9136fe3a586050cd536e65f28db38cfe2f826cac37504fe44aa545cbdf150b1a2460b4a7f880610045eb493d807a24f2080c1f1055a08ba028c10100a129ce0fe822694d70734a144a5d8c1a00e22eec72f0bb928b61f09310944f0f64250848e93bb194caa049d9840644d249ec0f528f601ea490c1092aad1b9609691848dc71b8c07786e490e317eca5186d5286d202615a82408d2707c411782150ab7201c4064515812a04740da8794897707949df81e288d3042caab43178d821852189c7310bf6547c3a842918d824382090c6432a89047e038806f052224840908451023e0c4c7788de1221a55ea189c45101d2035c015801b062e149420d8312862f114407480d70a5611a418b831309a2370a234c0e501ae370218bc45101d2035c295845108ba116c03880e501ae01cc1898f2b1ed239c4985958103ca1d8c2ad8f25076a06448938f3a823f17cc038806f05222484090845106260c5c6f0957b0ec6371c08f41f98f7e2024109411f823e0484490829106260c5c038806f1bc255ec3b1845103f204e43bb878b224a0d44214c62b07bf0bb4186431788a20484148831300e2248408f803f08b611747b4876300e201cc79581f90056006c98585f51e4a07c42ad8f3b01f60a843bb8627083a1a4c24f84d10c7239c411892030f85) (ReplayFast.packedGroup 6 0x461c86593c122c612342dd859aa91f0624a478ef0ac7b592c0c4912b2c120dd44ec963ca91f1734a12467b98da19ec2d18d7ea1bf06248954df18d6a437a6c6c063260135fe397818906e244ac1c3830d02721d5447888ef1126432c2a296d122c519ee6368d1b17fa0624895911706ea09241b883872d9a1cbc6bf85bb2caa3c1c3c294250cee19ec3678329291e2fea6bfc5b30312166c2468df09a3f0ec416282c10cdd31b61778c6d2d323b546c28d7f1a36347a6bfcd750e56363c63b86b90b460dfc45a888f122622a4a2a8d8d03120dc41c391f31afe14dc3a494d4ac7b06241ba820b06e20e7c77885cb03b65932636d69918da3042b13c2ef2c7a5922636cd1b18d944fe29c860b2c0d372e20195c91b95346e17781891ba244ac1e1911698db5b4cb138d1b05de592cb4c81890b6637441ba912b2c1244fc1c39117041604e419487250a6e31b268dd6992dae1ca468d56d98a7251a268dc5a305de592cb4c81890b663744895913f070e445c09c832929aa14dca4a8d1aadaf1b0c35a8c7aac4f5b4cb4c85a305de592c0c485b31ba20dd48959425070e0924186962702723bc42cd848d1a3631b460e837f21555926a23839b06922764b06874d2c915b56369967323121aaab69d69917fd5b462dd852f27dd5b3e3e28518aa4b1a14137548f85de53541ba871f13b219b24f7c2ef22560dd418682490272523a139d4e922c909be361872904de22d4447952511ba22a437f82692d6d09be13988dd1176461c4f7826f2d6d369e14f8da6ad9b1b0c35a8c68a1bf1d4486f89eea5c322ec44989ef25c21512b65c351222d552eaa58dcaaa1b543446d56c9871a0ee2af1c38d0da6578a452ced51815170e06988a50b85583617a960d1c5d57e635a86872bf15b1e3668776ac7b00ccb1e56b590e62302b4cd6992d6950cea198782ad8b0bf4b0456c382a62e0a538c67714e11e16b5b91890f094b8609c91fc9cd70dfc9708e6aad771ce4b5d56c18a1e36ea920c20f060d09ce2fe86ff04d609cc92096b6a91f523cb5b4c758d6631d2b5fc2cf2d7b0dfcb0f56bba8661dfab5cc7390e7632ca89fd63701d6071489f5315a62a5ade2fe86aaa9ab5354b0455e19ace1ce4af05113a226545ab5ac1892d660bd4895834b222d5ace0c482ef2cff59fc6e856a9ad520ee2b58c1531e79540642285fd2a0155ce28d9572a5bf01d496f55d38272152a62ecc5d2ba55abe9ba844eac7f1ca4a925631858654ea76ac18905de44ac88b8ed525a25824014963f0ebe37441e2878c9dab0bbc0c4912b222e0dd4b048dd107863b54b2a942503d658c406e85ce9dab16cc2cd8ee91daa03b40f556ad838a0ec2636d42f18d9346ea178d1aa19f433c3aa56ab913223e49f156a98f4e2142b53c0ed0a495a9629c90eaad4704c40b4560b8e56582a455c8ab0ba95a8608881eb2d3f03b4294569d859e2f22b4dc38704924f3a868c48d21a15a66177834f2d2f0c1c18481a322555a5629c8724acaf1b4cb17563f85de1b1cb2b81852d1e592cb1f862f0c62103c8755693891a0fd426948e1859e2382b48c34b22c15a3e0a2822506195a363b287450b015a2e45988e4ad130ff4a0756879f6618bab42c6d32aa55a0e4ec9681864a0dbab3fc1c5284b0dd4a128370acfb0b3c37f567b882a18cab3ccb91059e2f32b3bc1fb0ce159d6371902eace71b4c39d877ea4db22d493656318a6e1d34b18567189fe1272b37c3fd225d59b629b962aacd716ec77856698da60b3cb17551dac5a5244a8e55bd8c0a56f2b33c2c3047d59963028632ab7b1104ade5133a2661d52b31c1b1020602f2b30c6d30df9597e01080370835595eb2b912b0c61519e3029466acbb348c2d28d30ac7f1824303963e9b8f1acc6e3565b8d7e1d4ab2cc73b0f0156e6adc8546acaf1c843049608acab037cb135653892e134ab28c4ff0b9d53be04d80a101aa038ca774025813a0094b21564f85f60dbab26c029041a096c078564b813a00bcb045649abaa0e6c0c0964782ce0cf2b22c6010da21aaa9efc72727bd590e1b88373013e0beab20c09d013e0dcab1fc2fb007258f60c2960885f70bec17e8038a6ef02749bb5477813251dab1dc609041958e639a8733192558de0d8810303d558d6159825ea27b0dbc89e87248d431694350563387c61272acbc6d32b2d58c617d86090e49585e3599616a8ab180436e945529755876359961caae355c43c0562fa9264592b16c6d50cfe1bf2b15c6710cda58a62828446ac4f03ac0e9913e94071b1c5015625aaa60e34ab856238da61aa4b10c70b0f01587e45a884d077d587635f8c7aabbb511c1cd95dcac3716f48b356198b4e16945b656178d7a1afc62f4c758d7e1aec63a561580b202e2b09c1650ae958462d3819aac1f1d2c3068724ac1b27641b7500b8e3e1c6c805560b86fe36eab04c37506e20af412f500b847619d2719c52d0ea91a0e3418e33201547e639391f8ac0f1d24392515d90064572b02c2f5074a0dbab01c38d21d9580636e900b2bff4624a5d55fd85ea1d1c3925441a882097aa4fc6b5293e545aaf7d00b231257baafdc6c3116957e6200951714c3298446055f78e3a08fc33a55f58806100469554418c125102af9c403281d57c6031841eabdf1b7439b877eabdb100ca0455eb8e9a54caaf4c1030171579e12493c0ab93))) (q (q (ReplayFast.packedGroup 6 0x5adc107824905295e864788893225d5e7e3a59560add7181403a80732dd55d9e16483d2aa9f0afca6b954eae13199cb84561187025842438c73710e1410e2719042aea716ccba956e5816e5b926c0c6b51b0151e62d99478ad6f1ad4b5b42238d96088aa8bc6b52a2d1f0e07b87c29f8b11cc7e24f9f8b4a3e7a7cec3c31f395b6e2d79766a98f16ccb6d421b8d92086a8d3c1251e7108b6035822ca0f31ca483c44d780d2469a26ac4d70eea13528e0c643298e470411a51838c86460c090579d88c2010c03e55fb8e5257eabcdc5d528621e0abccc2d905ae03c2bcbc061225a051abcac053011159be2d4966eaf27018420d579185e60c22bc7c11123cd4f569ea8750adaf19fcb6b578d857252cabc5c6b30d7a3592bc4c29b05320b5c1325787871655c2bc2c09b0142136abc1c09d01421672bc0c16106855c76b88971caeff0ca4392577d87120ee299ac71b0e3a04da012c09d013e037c070933500494f2607093c8aef71c8438c8340aef319943924ac787162b1ab2ec1d3075d3496b2e85a30b523492bbbc74b0ce15dd60e293e08437182410d8630aee7036ca3d57718c7e2f82bb7c039030a590abb6c53907e55dae0c28136ad2b1d34b4a51ffa3fe0ef2b93c2252e4d5da6176946884f7092c13d57678b8a50aaa46c7492919400e0e2930903d535c604e809f06e935766ae8d710b4a354a6aec5a30b5235727d7d04b20ba1df48304a4b9496400c74782751f5d5d9606a80df03d55d160509744aec7074c1b85761830a050c0d8575f871a0e2c60f436187160d82baed7112a355d6e5da85a9176d312662285a318914ab6956859b2eb313e42e757578b7650aa686c5a30b4a3432baac10f03d55d4e0a18187036159b638d966cadb7061cb6d551b8a6e546aba8c057010d5a9e06c96a6ae9f07240b3574d86520dc2ba5c37f2ae13f260248fc8ae9307f4131574785de0c22ba2c3e300715d0e08b8156ae830af4132573f8d4a0942b9ec343067e073c0b3573bae5a5a96b8e96a4ae730b041205737aca216720bfc17f038604dab9ac72713895cce1bc838b07755cc62d194d8ae5f0de48f6572d85da546a8dfc37b23d9410624c84d2a07b46fc19e4e099c1240f422b9040ae5716cc29f81872e5659c42ce572b8b665b8c2cc849d030e4452b94c1830b315c9e87597172e4d326e3a597110e49322e6458c9aae4f050c1845725871631fab91c03f00f95c361f09716a47b5c3491e8b9cae430d0cb80c1310e4941ceb809072ae3f11642328e10ae3b1d34a46571b8c621c843038609061a5c660a18038ae2f0bc41798038ae230bdcb88456b8ad6157c392571580821a4ab89c5372dc55c4617c8038ae1f13e4292570d871a0e4c5d8570b823e2602b84c2c30481433e39790ce9b5b1cbc6d6526980d649a2b83c1c72c6d326e669839319355c160c3859cae070e2c1bc878324120d8ab80d0770efa413a985c38906f24c2ab7fc74d0a760be439256fd861e0c341768350adf7088414d550f816e543ab7cc723067d48ee1c5923aade30184b78841aadef06b43bb56f5998e0e4c6484c8b871a0e2c64556f38b66060c2ce56f185da497ab74c7472dd15bbe2db940caddb04a40958724ac7b1cbcb1e56eb8d161d0c33856e985f20cfab73c1c70b9d5b962dc939eadc716cc2cb56e18ec6416ab6fc38b25d9506e286941aadbb143425756db8a7e1662a0dc6bd28355b5e35e8752931b1c9c4c6532f873a4cbab63c5b7277d5a669f78ed92a0714f424e54bf8e9219b28b1c24922c551e60c4859c927b09d449e5163891a1aba774c0db01b20ec276ac3e1089536062fe86a88b93346c17785c89aff1d2c3364d578e52540a2e4c5c91aae36048b18d7f0b522fc26c0d16317f9355e0c4912b060e0dc41ba82bd0e9e3b541d383508b930bbc2e44d2188063482632c6d128f117262e48d1b18c931ee45d94be94c71cec1c6969893df15e433d45c98cf65b5c62e96db0b921e2c2db96c68b935b742e48c7b1b02359429885a914c517260c483750b925094b6e837504920dc41c3912b060e0ca4a6a852f0da627bc98a85a90e72355a2e4c67b0b6e03b42e48ee91db15b766bc8d6b0e7206241b88375070e09243699314adb719ec2db86cd281927ce44989f2adaf19ec0c4960906ea096c0eb8ed4ad331b4c1679570ac970d44183563d8e721cec65b55f3a3fa04e42a355e190ee2222a47c38d121e4bb2a41c3a5074e3b56b25867b031258240ee802901e2125c2e38ed89a4310046964c6d9e821d8c7ae4a639af234846b2837f2be5229633c86d104dd19ee33d88a50cf63b545318c6d1b1f168c6b94c6d9daa5a6433d8a631b1e35cc1778d7e94c70bbc531963d18d93456220858898db5a642c14a6385de298c632c1890a6e523a531cc6d14c6168c33d8ed51ace0624397948294c73b5433d8c6d14c61ae46324a6398da19ec76a818922560dc418683870272298c68a8c659afe3192531c72714c6578268ac67b1daa0dfc6bf8d148cf70bbc33d56d38e921c9452ec60b14b95956b0780388cf719ecb2a8c0eada306241b85655acaa458e39781890b660dc41ba83870492458aa47d12b06e25354a478329060d5b3601b8226acab5a6433d8c10ac9b1ce40a98eff23eb47d42ab55258da654923d6c72f0f59592615180ff1051458e3aa88f111de) (ReplayFast.packedGroup 6 0x32641c6838b191139962b3855d0e49332ebaf8c21072630b264acc950726332a72fce5f04e209a47324e5f9cbe09b479057298b665ca2786d8d31e1a129c72b58d38956128472a58d18546494ac67c4a12a85633608b84d6b197018c21054eb81ea53aac64c2af0f8d631ea7194e1053129361c085a7149963160c58dd0a08b0e0482258c3802a10ba564c37503960dba563cac7159132161c5838d190963062d185a7161962fe74080f0831f04cc0c758bd84820d1a086c10d2f295c961c69724b1770e041bc8b42b173482c5d94b2186fe0e045904e2d88b6114c71658b7804200dc20f58b58a6e15d24c6c73313195b062d296c0b167143c2ed58b191d6200c0cd5145a18a451485f58af8ede62b642a9732b157037c06a80a1005a007404e98ab03ca078c0a385af0b3a1c8c6b897e112d20c22c55d8ab0bca2752c55c5b31d0162a62d787769d9b1ca476658a78d9643a2c52c71d0e4219aaa4ac6bf29293bbe0b78eee926b19dc22e8934b12f1d1c07080d50136027c1a582e3312e1d92c51c0df01aa078ac50c0df01aa07ac2db9376b133038406f9898b13f1b1ca7784112f094cce04f809d26656276374866e92df4bcc4b750458b4e36ea7eacfd50c7e41126f3c71d1bcd626e72286131ca1626697983aeb12f1dc414b52f3813e0274979528b91fe4a2c7f953e98d8e4fa2c4ac71d060d624ea10936909b16246363862eb11f00d429e93b9303b60742cb588d89ba13641fa848d23bd593ec4582592c9d622e01c818d2c85622614c9887820a02eac42c6b327bd542e1c185a71169156639c8153071a0ee42ac884e9b6b542c2d18db4b1071b4cc345881822e06f40ab4159822e0562c3fc25706dd528635d94a0b0fb0624aea528da51a5f0229ac4b9020e13d429340198a6a00628c6d18d0c2961ee1508230b0f34a34040587790c62162c3ac4c91e3961ce07c97c109464502c38c1bb2e8561be07e979cb0db07f4bec51138d6a444a9eac73527a961ae0b28033048d56963a58346a97f52fcad284410d3961a639d839306fa53ea8e7d427239e56d2aa2d5450939619e7f18f49062a414ac32c1c124f557361bc8389217e0ee412495ccb0c70e24c30c37921d95e8e16497a2b0bf0b048ba985d847e0814183585b8ac2443a535d3b914d6165a13dc37b04f56166a049184b0ab1c9433a916930a9615e12c8374b0ab0b04198823eb0a70164060585185e20c1ac27c6c9044256cac26c6c90c615e3608481e4ae3b5c7401c57638a0e5e3291bc1cd2ec531963408c649bbf5bdc26886c929bd20ae033806900da377a108c0fb053e07cc020826905aa20ac10851f5905a48da3c1c73923ea1e0aaa1c3d90922550c204541780b6505ac25c39305d20d7ac24c6d30d55611e4068807042161163638636b087049c0958598b083413431f8fd6adf31c6cb7c51a98c7e0ab48d44f81812e02547c04c99999e0e4c64c4edb89e23b6ac1fc3cb0fbd3fee02183d9094e3fecc1ec0f500fd60ee15f8264921f1accc1d88cb0d52588c383890eb077245c42287050f01228627b844c8ab320dc450831b0e2a1562c1cc72b0b5622d2c1bc02301115246c1a8c170cf2306a381d4910e0560d6342867f182507e6023827503f21f0ac19c03d014d60c608e8156b05f04740bd582da9ae0972784cf1108b63c22c10c4b5304160aea6b9138905b20b416a582988d628b2c13c3db09d210c2c12c03d00f9608e35f86bb18a9608627a9632b03f12342cb441d803e1072c0ec1cd031d07460e8816ab037025c04a8e76883b00d420e5819812e0a7c1348828a1ff015c87f5381821a4e02c0bc6c90c5d6056302868b0c61604e10182bb047d5d3e096974eb02304240f5580f89fa0fa4227580da546602e176834900be0c22c04d3bb086200460088017217546de23f91b6b00f5fc42ce85990c6660161f19670863b01a4035831cb0071bf45138d80b00304940b457ff839e05aabfec5ab27bd5fee38e87210eca1dc431857f985de1c92bfbc5ab027a152abfac60b088619c2139c53104e53b4639487530e163b42bf9d3a70ae95fc638f85990b3a0fc4b3855cf8702573a1d6c6d50cfe0eb2bf7c6d318f656d2bf6c6d5287a5f8c45d8a7b870e237453d57eb99f20e4c65c5767a2da5d9cb1757e9a84e5d9e1c39766ac9313940df9648afcf0e1c114833eafcb06fc1ca97daafc74bb48e78f04afc30d248b057df86fa22d24e2c72706fa16b44e257dd86924d82bedc0ff09ca20a2bd1c5fd117e232cbd18616a983530435457d980c65d12a11c4b928455f5e45689130baa1bc43bf55018e525402bd0d7a127c55f560389643025a00e2be9c6430c7a41a26eec2a11bb95f4635e8bf0af9f45342a157cd84ae19ea8d8c1c1013a04448d857cb8382063abe4c1a50382063c0139256af8f1b2c16e519b838a466a929c06724a55f1632d9356af87027c15d80f0af8313a41ed842e87930f243bb52fb837a4beabdfc89310dd5ef607d807eaf77217420451438e72450c8f957b983121c8c1b8556faade5ccabdbc5a511695ed682a864320995ece27881f123055ec608f8a3a9c6f169471b57af88ae4262bd6c11f0b7a28ea719c5a31c655246a488750af5701cc03897a98e421c641a157a79bde190c70857a585ce1e82a37d46f00fd53a6a74875086330ba41c48318af47)) (q (ReplayFast.packedGroup 6 0x42be15c91e6846f08dc0df8e4f320a4cf211bc45b263a13c403682ab012e21d43d782372886190c72394e1215d510e04b82ab09e24c7422d8798846f01b498e87cf23161f44436845b0dce18e4473995d086a005c720854d02d60c4411b9914a15f42bc722537b85565cfa1a6c63926f6391c15a8e2b05c60b7cc6386c90d2a0d34726537b8c72190ca218e5ca353190ca718e469207158422346e7a6f61b9c8d48e571206394c076846108ca394472d93570ca65c22373d1a91cae1b9c27298e8a6f736a44818e5308f24deaa39c88d0a311b9e8d48e57263a1b9ca398e47036643cc0e081c51b52390c7278095055a1f1a98ec0fd32011b9e31c89031ca61b9c6d484791206394c07680d9306e1122373c6391206394c0d980ed263a1b9c224942107c2395472880990086494a98ed47332de391a373c6391206394ca398e47036603b407584771cb663243738e5c9207240c98e597388a64caab53d2551c91240e8d48e5709c651cc72390f30382071c0e28da91c86396472780fd0aa6240a8d4d1a91b52121c8d48da926f70364046531d838639028d4d1a91cb603b406c995aa4a309fc9bd51a9a8e6391cb5381c31c82071c72c81c51c9e46a49288e52a3530c5431f845d0aa646a400b931cb2df0ab4cb958c9855e6322cb5d4d704c95a9e07680d9038e39642758e552d4e1144231850b1ca15a9e06281c71cb213bc729996b0f5e13ac72a83e900fe00ec02184711ca2443c25a944f2d4d65ae8ce87ef01a251cc723996b0c7242dc11882351c9207bc009996f1c820c54cb9c1c51c9d65c6238910eb2df06cc07581c91c860994cb6c35302f965aec7484eb1caa65a62389420b2c703ecc80d0f31b5151cea3998f73201657ec798e4eb07f196c1205473a8e65c26caf8e5ca8e73904075983f047e5c241888e5321e636a472681c1038e071472194731cb2393ccb192fab07f07ec1018e49040a03640e081c51c860ddc7278e4d06b660fccb2596788ca03f42729252b2cb39247228e4b052609a45c259638fba1f948e4886d32c607bc0fd82031c8a3924127826704d2532c725596384825c2431c86551ca6396c277845d32b9658627884f309ce13b47298e591cae3954238985ab2bf071472781c731ad65762a98434b2b71214926590181d6640411f59598c26300acabd813012e3922caac27f05bd654e188823eb2a301d4c5580f1056e653e3798e4ab29b03f4929594b8a0a113aca4c10f1c9563d6c5599491c9e652cc7a8e48b2930a8c1589948b2970a7c15599499c96397408984fb24e937ae22e863f1bd5651e22d98fab28b043c952594389c20f6424859418efa393a879c9211cb64e048798e56b27f1144231844907c23942c9ec5611f7164eec9d8e570586397407780eb0efa36dc72c593b856a392c1619908b2730d6c0be59379cba1df4c9ac5611cb164ce0dd8069062a52648e291dd101e004c11b5499801a003ca4c5931812e07d4aa8592f846e1f84a9c592d852609a45c4592b9c82626e19b8e4e8427084c0848da8842707cc10786671ca6195472d863901e60374020845d00fe4ed43d88e55021e201c72582690426626c37d83e31cae12d424e5929825e5c02c93c1f3054e08c2c92d3211cb94a6e0b28e40a3eb0a7c13491f52536483ac91c54d0aa6640ac68c1bd0372634285ec86331e6435485e8e530c72195421a845d1cb564862388e56b23f39348d08e44b23b116c2f08e56b237025c15491c4b233031406784e309c213942738e531caa396472e80a1301e5d8cc708e4aa5030a841538e4b25023922c8bc0c5019e522c08784e309c213942738e4b1ca6395472c8e5d31c2603ac8ace4d0656391aa36d25f28d9644e0dd99119c9a643e1958e40b217114c728805708a2021ac35c1f1054203fc28385011cb2395404c84e300da63e4c35886b2386462c8e2822f037a06e418898d19c824e9c721586b87b62484a61c4310c7e396aa2ed8f900da392c07f804100fe1ebc431919d30d6391c15081f131da08bc72e83110a0e140472c8e5529865f040de81b90a9a3904a2e8e42b0d763e472580ff008201fc3d7886309be642c31c990d1cba141c2808e591caa0264be0854d0aa63904c35974f066e390c72781b731a1643637a8e4ab217497472a850132131bd472e59078212522c6d498f9008263eac82c3c11c99640e0b68e40b20307ec102830cb1ff0f2c72650f3a1e663f637d8e4ab1f703f403f50f39c9a63ec15c810921e563ee3788e5cb1f3116c2298da922023942c7bc32b1c9963d6c0998f3864a39328e3c097238d63c60458da8b1df005c09058ed81fe0abcc75c45b1db563a60e38e58b1cf12d472858c98c7a2504c6458e58dea395a372c6e51c99638e72b8639054225043e384e309ce13947298e5d31c239624a0c001001e2502c70c639038e140c03a86670ca6391c72d82a13156638494b80f11cae04246d4846531ca3954c71985ab1cb026427087c6b1c711042818fb8b1c3194c72d86671c8e0a8431c82bf1c92025c0fa90bb31c24b2c72b84e130b63952c70c1c70a0611042e785e70df6395ac6fc49f2b6d637672698db8366207c096816b1c8606dc72783c31dd2374ac6cc57131af1df472c46518bca15d2325c6510c95635623789dcb1a707ec9b0575f860e4584790c05f028d32661c58bb69913) (ReplayFast.packedGroup 6 0x11c422384490a9a18e4a9586a38fc2373a2b9c027005a1b9c9484495ae7e3974333824086ef0ad40199952842746bc407815d25de373a097c311048504b69d58e5a81a71fcc40781f501970c5411740898192045401a812d1c86025404482130196397415c82c5057e0b0c7258e4f1c92391ccb1835b00d612540698e53298639648488e551fe613ac43d40d38112032c72e82c31c8e1a8c15f8e4922fe0c44373816b0112032c72e82c31c8e1a8c15f8e4903ea032400f82b91c9608c431f8e5b00d604b472182c51c9e0d6ccb1812f06ee084c04a8131022a00cccb2817d0fee1fd491480d3049e13bc1338e59044e15cc98c46a38112032c72e812d1c860b1472782bf1c920d6c10981150adb0d5c40644958112032c72e82c31c8e0afc72481f5058a393c0968e43019218e4b8488130461032e04480cb1c960acc15a8e491c8e1254406856d0c7242da2b6c495101a02240658e4b056a391c1598e4903ea15b40908e528adb02240658e4b025a0adc727812f01de00d4227856d31ad12560968e430112032c72582b71c9e0acc724835b042604541abc7f102f9032e04480ef026204bc01a803306ae391c0658e530cd2113c0b0824281970d5c7239963092a36a4726812d1c8604bc09880c900660cac0658242892b022406d934686af658c1ab8e5909e61254c804645b2c6190c44f91051c891256109806b025a390c04a80c9238a470c3e7918b0dce125472986430242244400b8311086e15340b54495842604b472180950192022407786e7092a11442b49326892b1f1c92998c90c72010c72d93571ca10d5e01a835709ce13c472b8e530ae260dc1aec6f31cb50d5ecb19901042604b472180950192022407780350dce0d5c729864312220c4497b43578ae2113c223863904a711443e34213811203bc06d812d1c8604c409780c9006a009c01680c3037206dc72c8e4f221243cc7e182c11cba36a47258e470426394c76d98ed08a2115cc8e8e571ca25c3c25a93b884271b9cca885711cb644642274089805a009c373808901e2522c1098e5d328a6432109c6e9011304b409880891ca6140c27e859e8113094c72b82131c8e239c40e8e4903ea137c035812d1c86025406481151b2e022472e85070a02396472a81b931f20f6c06991c50fa242ec3fa91c310fe19043228ff302f65f0424a848f06ae0d742a786a321cd02260fa84df025a390c064801f0242190c40a91c710da06e40448e5907b613fc72a425391ce207472484df01ba094c72782131c8e04b472180c9005a13dc96484f91ca6397472c86430372471a473c2531c9e1b9c98e8e5721e636a407d8e4b078e476240ec2531c9e2074726832731b5207626f82131c8e01ac0968e43012a032400f80d30f9e47143fa918b2386207472e977909fa13d47298e570c8663bc044c4df01ba10c44738088aef304b472180950192137c1098e4700d6034c3fa881d1cba47148e180dd022a007c0198e5504ca0d4c7f98e590a0613e47298e570c860f6c92e8431011336a42288088903b045401985071cb2447c7f9425384a61fd40968e43070e04bc019881d2e1306dc08a9938aa9f12742d88598a1234244ca554c38ae2652a129c12f04a604b472181b7012a03241098e4700d64e6406984df10220e1c01986eb0c7242dc40e5399804e00b437380f3263a03c427d8e5684a7009c01686e71cba094c079931d01e2395c27c98d6903b4a0472442539cba04b472181b7070e084c723806b012a04bc064811500664a0472481f506b6207412986a51caa530c9cc80d2a98704bc0968035004e00b437384df09e6139c278849d1cb2395c72995730ada4c4240ec115103a4e663fa817ca5030dc41324213b1ee084a334c6610cd21c9288fc35304c9032e0658e5d09e218e404a86e702d61d24392864f1cb61174c6e87989e4b00cc1204213806608fa064c0c9053a00cc11f80c904263974158995e8427032414e81150066084c27d85050a0e140472b8e531cb239547928247062263e49408e410aa64bec88f97c0a50300cc064829d1e4a091c096813106760cdc727954f2e113c9610985051ca6140472a83db0a0e396427d8e570192034408a8035003e009c01686390caa396c22c843110ca1fc4792835305f63fcc06581351c853c9610986390a0239542838e590a0a394c064829d022a00cc37382651c920aa472783b31e4a0c446cacffd1c81084e064829d004e00b401986e701e236541328e490552393c1208213323d3656016829d004e032401a801f00660bec29f82410197197cbbc40c9853a391c1578e5d0dd2391c1538e49053a00cc13282af1cba140472a85051ca60f6c2838e59004e4a0472b82a71c920a8472582ad1c9e034406580c9022a00d400f802d06a60bec1b58e431fe61fcc3fc91c310fe289c7288d951c8a07c43cb80411b524e64c8594c2a5030abc72e86e709f64a02cbac1bf31b60c9c72746e5837a06e40df8e411c861b94727596f8dce059ac8ac1671c8163a6c748205040e3992c74c0373296112c72e98c788ee583ac1bc4732621583e3788e5aa0170bdc805960eae7f139c27884ed1cae394c72a80a111d95c261548e48a887139c15891c4a67b393c0df8e59021e393c0dd8e41036e390c09686e70796059c2e281eaa4a30acc92851a98c7246a28f3c6e71b25))))) (q (q (q (ReplayFast.packedGroup 6 0x43c1d4818503c504be0698e430066025c0978e488adb190c0084121b2c6022472081bd025a394c2a980d31c86032401980110c8618fc72e8e5b0242025c72482bf025f063413241218112390406481bd1c9a04b47298553022a477418883151c9e0f0c9894011a776004421b40d3805a048472580d3004e1b9ccb1864501e204b4729812f02f3138ca45412f82f2393c0908e4b01a61b9ccb180891c8206d404a80690192045491087f1025e0c44cb683b2825f02540978e47011239040da81211c96658c2b68639019224420bcc1211c9604bc72380891c820c540bc412182423974013802d0dce0ae49cc92910c8b048472e80891c8206d404a812d1ca601a406484df0a02141c27d87d11caa396472b886d0cbd15b60908e5d011239040da8095025a394c03480c91c96658c32287d110da15b4280850709f6395472c8e570cbf0f6c2a998f9085d15b637381211cba034c01680270ad9191606981211cba009c01686e709be15b695e80f086ef4c8472c417981a6658c0198377113e05e488f8e4886ef04b47298027005a1b9c32f40d3824239740978e47011239040da80c9022a0b1415f8e4f1c920d6c069817c824304bc72380891c8206d40968e530192190c278812106ee392ccb18663062a3c0c7274377824204b4729812f1c8e022472081b5022a0acc15b8e491c9e0d6c18a856d120104860968e53025e391c32180891c820454013802d0dce0ddc09080f3263a658c12380f11cae392c18a84f909ea393c7268e591caa0f04978928a824304b472984f1025e391c32180891c8206d404a806901921f3c3e8918b10da198c4048e4b0c8a04846d48017000a10dc0a991a290130224720812f1c8e198c72683151c9e0ddc8f34663825a394c27880891c8206d40648095025e391c321891086ef04b472984f1025e391c32180891c8206d404a80c906222444123c12d1ca602247208115004e00b437380f3263a03c472b84f909ea39647fe8e54825f00cc1bb812f32c62024725412f82ee0ddc12380330cc60aec1608e491c9e04bc44f466386ee3c92123c12d1ca6022401984f11cba0b0c12382f90a7e04da1bbc03306ee0b0432ed8f3047d0dde0448177266a00cc1bb931d32c6395c72591fb056a4d7417c83cb06810dde727865d1cb6195472e8377025a394c278889f1c9205e41a9912482f304b472980891c8202540da8115019247742a98e5900d21f3c42392210fe20e643318178913f04b472980891c8202540da8115019247742a98e5900d21f3c42392210fe24cdc966866383224ac21bbc12d1ca6397427880891c8206d404a80690192045418883771c96658cc0992211c921fc4c9c465f89be138ca4580f08cbb022409681770cee1974161865f006a007c013802d006614fc64d823e8cbb4cd4c52866b0e3e04da227c4f71cad094e09981350cd104b64738da9089e18e409683110112390406480351ba6391c18a8e4f1c9a094c06181bd036a053c72c8e430a060f0ca2c8e4903ea08c48ce87af010611444814253811239040968dd31c8e393418a8e4f113e113c31c831101921b9c78182531b26392a129c0891c8204b472683151c9e0f0c22790910cba198c28280c932c6227c31c88e71b52471c72480891c8204b418a8e4f1e060c4401a801f004e00b401986e707525164a4d8e43088e025412950918192227c22786390112390409683151c9e3c0c72e86f31cb6113c32b864d1cba04b41888035003e009c01680330dce1bd472b983729360eca781c2b7057a392c7249963238d374e227812d062200cc333865b23f63974ca78e5a91cf11e400f8086913f137c227812d062202247208035003e009c01680330dce65847268e5d1e06198c32e8e47062a393c16283c301e20ea4a4d99168fc7393ca3a8e488f8f02247208027005a1b9c3e3444f806a1f8c224844f32411f1e94c81131c9e49d418a8e46889f00d43f1844f0f8e64d243dc6f53249204e2c98e548f8f4c7401a87e30892022472081bd09ca1f1c23c8da88f8f00d43f1844908a2113c29d812d0622022472080c90dce11b47268e510086204c72383150f8e393c72e9253078651ac1628097075204dc40ec36b1c91204e01982428fc704b418880891c8200d401980ef01ba137c28184f70a0a091c72c8e571cba391c0de931d062a393c72687c71ba6112a3e3c45108f236a4c64821388ee396a096c0891c82032408a8035025a137c28184fd09ee141472c8e551cae39740de8099263a47742a68213318e112a109c12d0a0639640448e4109be06f427b8e57263a032427e8e55013201a43e7918b0a0a397431c86f11cb6196c11a8e46825b084c72b812d29164932109c035025a111cc9a931d006a04b42248639088e14ec2a680891c82032408a81bd09ca477404a94991c86391c0998668825b1f1c88e87b508f236a43f18e470426392c2368477025a394224ad7c51cb5084e01986e704260ad424a47e388f236a43e3911d0f6a1f8c8c5845101921fdc4098e4b018a084a409c45101921f863f0807e8fef5ef43f0c005045d1f1e3e38e4f004e00b423884771cae396c7e198fc8f8f02247208115004e54ac2a6847108ee395c72d9919042663f22b9c9411221084e0448e4100d2032408a80350ae60ad415b82b31c8e393c72481bb012e084c8e2931d1cae) (q (ReplayFast.packedGroup 6 0x395472c90af23ee39140968ffca15f43cc6d4809908ba3c0c09687989bd743cc6d4845d3156022498e8ffd1c8a47dc0fd874b28da3944353804310da1ee4c7d4665856a62ac373866491db62ac3738deb1c8e364c15a94e11c8a04b47fe8e5311da374c72b5091a2d209027fed0f31b52117402084df01121b9c9da807f1caa1ebc27f88631cb210d4cae8f53b222648a6f5c0031cba43cc6d486e7055e365493e8e49025a42dc8ce87af1bd6394c27883349bd743cc6d4993f21e636a403f80431ca20f8423684489b2b0abcc5590f31b521b9c07784df025a0cd4729866591da1bc472b433588ba1e42001d8ab21e636a437380c90572395c078931d09be141428085071ca6395472c925d013221ac8e1918b00064ed40208e4529c237ac72340038dce62ac0648e5721e636a42808e550a0a394c92e886d0f7221ac8c591c30132141c72c84df08ca4c7415c8deb1c8e1994c7d90f31b52022400180430082394472291f703f651b418883351b2937ae8798da90dce40746f58e4f06220f1c1d84da7856665526cbc5651cb1240e044996e8fc3489c72c46a789c6114c972415d9ca6391c0ae8e450d4e64220aec2a100da4c7426f80dd01121b9c37a8e5d0a02141c72a8e5901320f6cc7c815d30121f3c43a91c50c7e462c3d791c31cb610bcc9183110fc24e2c6d4415d81121b9c0de8e4121e605746d497c110d621b48c587b912061f82353c2c901de1b9cc35945d1b51154672e85011caa141c72c98f907b602640f7806d263a137c04486e71b2e08a40fd82031c8a392414f82691e4a1f3c8e28da70df648a48e19463085e10c435399230aa2153c2a98f531c820d64c4d4f25b1a23c0e0de81bf3255374e6e985051cba583c6eed8e9307d374e08786e72a41364e373928e92070c440b248e78a12658cc71489f9cb6194c72e47cb80820a94cb18edb00fe391c3d78073102e1b9c15294631db63924be18e468f8f19cc72d46a385861954a904673822213eccad466387c2635232ece4d02264d741e686458d960b7a123c5270b6a14aa0aec0890dce4ca2097c0890dce63640b3412db2c6392c98e8e570dce3934090c3cb23b1040642b8101120a3922080c3db09da218c8d4843081a71174a3040c9822642ba044c12d1ca6034c721808909de13a44098e588113009c01686e7024239640ae865d1cba141c078948b025a394c3228e4731f200b4013865d1cba048472c97631c9643cc6d48ddd0c72022472080c900d204040ae8247025e219c0dd93211c9d19760ae81211cb219747258101011239043228e47048e03240968e530c8664cc9ad8e4e8cbb04b472986451c8e048472c815d004e00b487992971b5263b472b415d8202191472381211cb2034c72180891c82032408a85931caa02640ae865d1cba0b1472781bb24c919760ae80d31c86048472c85931caa04043228e47025a394c0448e410192190cc9994cf1c9e1a9415e8e4882bb03bc08081211cb20224720811501864c74cb18e571c961f1c15c82b302ba397472487dd10ee1972080c6451c8e048472c812d1ca6040498e9963048e395c72580ef0f8e0ae41598e5d1c92190c6e795a90cb904060968e53011239042a686451c8e048472c8027005a04040dd8e4f21e617944048da91cba198c94b8e5731da392ca5983c72a7d198e0778fb882031a8c3228e470cc60c440808e4f025a394c0908e590ce6191472380d31c8602247208069019200cc8e390bb1c9207c41b5945728b23914a548267076a20a472546738c72190cc9246638242396433186731cba04bc28392350f9504060968e53011239043228e4700d2032418a8663025e47143d9880f0f9618fc2158e5b02021f84c788e448f97032432289111c8d19ce3228e47025a394c06486430d462442331c1211cb2034c72186730c8a391c0448e4100d203248e2880f0cc6397415f917f1c91198e0968e530192190c11a4645824239640448e4100d2032432282bb05820ad41618e491c9e392c72e80970376658c3e8887f0cbb034c721812d1ca6164c4828e548c8b1974322812d1ca602247208115006643cc6d4845b1e4a18e421a8869223a08fc188952b32bd197632281211cb2034c721812d1ca6022472080c9006619740a890f31b52164c72a86630f3d1976c8080891c82048472c82470192045401986a30f9606ec72780330cb920262838fb88d47048472c80d31c8619ce04c88128cbf174428c464582423964013802d252e395a123c027005a1b9c079931d01e213e472b41218066048472386450582654c0908e470c8a0b040448e41037a04b4729855301a6390c0648115048e477404b8e4906d64492123c033048d19160908e470066393c322865f32c6392c15a8247848e198e31c82408cbf393c0968e53022a0224720864525f646bc0908e47037a154c03480c923ba646c72482bb025d19160908e470622022409685bb01a6390c09a8033048608fc339993a824302247208121062a198c72741218242392c0968e530c8a3974321865f011239040de855301920454123949923b9198e0908e4b025a394c3228e5d0c86197c37383111b26393232fc12d1ca60224720811505660adc7248e4f062a1a8c97d46458242392c0448e41037a04b4729855301a6390c06481150dce0ae49cc812f23ba0c4418a8e4f078e) (ReplayFast.packedGroup 6 0x5a547138e4c847339241648506842708e410998211ca9084e09682bb1c920b0c72e86a50472084c077800321e636a42a88e45069a1f2a2a8c62b1c2a5a4434c4239a1e636a47288457042604b415d8e4900060b2411c8e15325a391211cd0f31b52394422b8043025a0b0c72e84f10576392404b82c11c9e0a74001996321e636a4c899252842704b41618e5d09e20aec07780e100e6000ccb190f31b5218e432c8239042639543518e5100860f5c22b93b28427397472482c921e636a43528be308ae394410985079c8a0a4c1348b9684270224726812f85fe51b2096c0730dce04b472b91b31caa084c0978e52842704b472b80730dce13dc109412f825a395c03986e7025e396427c8213b15603c2097c12d1cae000c8798da901121b9c097845108ba1f1c72e8213054a0f6c274809932c643cc6d4806701121b9c8e291c30a0e23fc7a984368a0f0a94cb1809921e636a403387d110fe113e2f986d10a46127c248412f89d202640968e5700e6000ccb190f31b5204bc3e38e5d054a3c943cc92530c720104a688e4484273c0c0de929a825f000c8798da90dce62ac07884fb1cba18ec15286e5121504b600182c9025a63f472d412d800604b432a9908825b04b4729800305921b9cc8682410aa25482096c65b1bb9000e72580031cb604bc1098e57025a391c15a865b1ba50aae7278247862a4a6a096c2131cae4c74725812f00ea04b43738e4d055649f412384df0a0613f42828e451cb2395472e81f10132551c157918b0a0e42ea155ce4d0426395c98e8e4b025e01d409680031cb643cc6d480670dce392404b82a7216e203c8c5844f055603c426f85030f9e3964283d9752a6e3902155ce49014226a41558e54889f392404b931d21e636a403382b9056e3974727933d28850aae3298e5d0d4a26ba123cda71c95084e72586e70006396c09784f70556391c109807524fa39240fa84730a56091c3e38e5d1f8a04b417182dd2f8e0adc1338e4f089e20348e4937b049e39547218e5d0b26635a227c2dd324e3914a0682210d390aae15a865b2a41084e0018e5b025e13dc23985730f8e3974373807524fa392415582471f8a127c09681f505be0adc1098e4f096e131c72a8e5109da1a941ec849110f221f44079229269e373a097c12d0006396c729844f025e1f1c72e8507090a149c123879f0cba127c27890f31b520acc7248213096e131c72a8e510d4a115c248927f08611e7e1ed83d71caa1a8c72845738a4e091c29586cb277d141e47680031cb604bc2278e5321e636a42b98e550d46394422b8e530006396c227812f0ae639543518e5107ae1f1c2838e5c8d4711f428545739ca6000c09787c71cba13c4227812d07b60d34218886523920b8c16e82b304ce39240fa937a8a0f13c48c197b303ea39149288e48869b1144926412f889e394c09686e71cae0d3472a85071c92027c93e92751c8e15cc0388e4121e636a4351879f055a04ba351c1bb025d141e729812d21e636a472b834d1caa4974435918b0fbe1a8c72382a71b9e141c3cf89018622637472046a39ca604b48798da91cae0d3472a925d10ca21dc22780031cb61b9c35189051cb91f7e1a68e551ca6395c3ef88eda402391a3efc12d21e636a492e8865239207d4153879f0fbe393472e933d26f60adc917434d9ca6395c27190f31b52116c98e844f025a019c04486e7014249d4723834d0ae6392417187df1c9a0adc72e8e4f267a646c8e1880f086a24042a6866586220c54c8145738dce55b493e434d889e1b9c05092751c8e394c096834d1cba0ae407880711c825a9c283c4e321e636a498e80671c9a0f04727933d062a646c4078dce889f03bcc7f82e2869b0abc8798da9263a63aa11bd81323ee0a62109c3cd1c9904be1e38e4e825b04b472386390006396c09787df1cba190c7298213284208dc72b8fc521e213dc16e8247273d08de09791930006396c09787df1cba04b472386431ca618e410994211caa43cc6d48e49046e39449ab80ef05c508de352850909da010c2308f0d2a86184434b412f825a391c31c80031cb604bc9a282df1cba03bc3218e5326ae39441098697284208dc72b8fc5048e1b1c26d4237a1e636a42308d488427000c109412f8006396c097823708ee394a11bc12d1c8e18e411b412f825a391c16b8639025e394c11bc6430dc63972097c6390dce04bc28182370a0a397211bce59320a6502097c07501e200c4224412d8c72000c72d82b529c2538c0968e5705be0a6436484850d2d04b631c80031cb6538c72486e70dc6397415a9521089e394c8798da9046e0d3472c4003a1e636a404486e73156000c31c812f1c8e364ca70812d1c8a01042278e530c76117472e807f0a02141c3d78e551cb2218cbe08e4d0aa6643cc91444f856a374c227412f800662ac373863d0c7e3974729812185724b7a001c003134a000c03a807300e219dc6f381210e9624941a141219c9a000c09080e723cd04868798da900e6391c03a8e53025a1b9c72782ad066a138c72681211cad000e0018e5d315619dc8798da90dce23b43328e470cde0abc6ca927d01e2392409682b7012e42dc727880f1bd604bc72081bb062a65842b94deba1e636a42318e511d76658480e8e588ccb23b40018e5d315619dc373927509be199472998a51bd6395c27a84f931ea))) (q (ReplayFast.packedGroup 6 0x118492987af001e4674117410180f608a43a682ed068d01ee001810f1206057472581011c8e0a84481854d025a1ebc431919d00f6091c11c8231002e10ca123c9030a9a04b43d7886300f6392c0808e47054246740448e5709c610bc00b822f0622207a03dc12d0f5e040472389030a9a43cc6d4845b1cae08e42b2807b1cb104b604486e702ca392c0808e47120615341888d97054243cc6d4800309de522cc7c99470fee001c9b988148203022437398f702c901ee2778863000643cc6d4843508b6522a008c6390869000e080807b1cae00447298075000604b472081bb036a06f47278e431cb202748849908846b0f84223415d8ad2394a080c07b1cae05740088e5300ea000c0808e47054243cc6d4996301121b9c1238e49046a394402184610426494c3d78099001e467472a822f09fa0c44a3a82aa846b091c724809f02ba004472980750006040472382a121e636a4cb180670dce0f8411a91c50132395427e947501e2393c15f8e5d066a18e4c9b894108a2443a19ac0111ca6026472a84fd0202391c9ab89a70c7a396a11ac2471c92027c0088e5300ea1b9c11a833528ea03c42238e4f057e64da19ac0030022394c03d8e570a0a6422123c07b1cae05740088e530006040472382a121e636a4cb18067012e471c8e286390f66084c72883e1046a5504c844235a1e636a403d8e570f66084c728801108da394a109c04308c263ea03dc15d0022394c03a80030202391c15090f31b52658c03386e709ee01ec3e398ab01e20afc7248097042647148e387b30c724eac8788e50842701ec0088e5300ea13dc37398ab01e20b1419a407b8022394c27b807521e636a400181011c8e658c3738247066a51d472483770c7243c47288043042621e43d9880f00f6053c8bf4213846a004472984f706ee18e422483d50426395472e86e700ea091c19a94751c921a940ae928509210dde1098e551cba004472984f70dce01d411a8247066a51d472486a50202391c0ae90b7101a21dc293849f0925091e1098e550132004472984f702ba01d400181011c8e0a84cb186e706ee471c12387e286ef000c0808e470542658c1098e55013243cc6d4806702ba1f4443f8e5d0022394c27b82350c7211241ea844e848f057400181011c8e0a84cb180890dce24441888246866b393c27b86e7037606fc7208e590ae236da11ac01108e2394a109c0111ca665a40808639223604040088e53000639741098e4f02ba391c1509963221e1534c9985691c81084e0088e5307d213dc0ae80750006040472399630dce51d4ca88e491cb611ccc1b94210c7264c42b4985b1c8206f472c415d89be0044729815d1cb213949278e5682bb658472e80cf0022394c00199631d761584728815d1cae11c4c7094ae82bb43cc6d480cf0022394c00181011c8e13842308e5511ce603a096c0111ca60224373954880230224373812d019e0042096c0890dce08d4188929b042608d40968e4f21e636a400181011c8e0a840ae8e570472658c3c886e7037a3964726991d2b21053e18880890dce053c94d42358426057472b90f31b52000ccb181011c8e0a8411c83350f8e39743c884571ca2396c11a835d2382395427a86a286bb0224373854d02a2645211ac1011c8e057472b823921e636a400182a1046a46743d7881510da084ccb180890dce01ec00384370a9a059c72081bd1cb20d3627c8fb884270224373801184264ca400842398c860d32008c21300e2004427484ef1caa08e472c401182ba395c00181011c8e0a84cb180110ada0d3631f87c71cb908e60ae8e5709f243cc6d486e7236608e42288457323a639c292423982ba395c00181011c8e0a848798da932c63b6c72e87c7057e18fc72490b7102a467443687af0866001cbde421382ba395c00181011c8e0a848798da932c6084c31c82391cba1f1c19a890b09de395472c85930b1606c49594239800604047238e4102ba395c15099630dce13c42b6854d0aa639642f097588427390400181011c8e0a848798da932c6019c1098e5d0c8613c42b689a72176244443a800502a6158a109c15d1cae000c0808e47054243cc6d487c709f618fc4d3890b1212395472c85e70dda392485b919d0f5e4eac728847b096a14920aec4250006040472382a121e636a4cb186e731da057422d84e31cba1e4431c82131c92027c15f80f100e2390411c891f0577019c43a91c524a6219c3d7880f000a020c0a9822e847306ec15d8e4e8427040472390f31b52000c15084e332c6116c3c8863931da3974212815d0112084c72782c504720aec7209353013a390c0dc87e0857706f41bb42398202391c0fa809709c643cc6d4845b00060a84cb1806701121b9c43a91c510ce1ebc407854d010608bc0a999148427040472381f5012e138c8798da908b6000c150996300ce02243738213238a219c407854d0cca08ba109c4e321e636a422d80030202391c15080890dce06ec720812d045e20548ce87af2f7a001c0b3854d26e504b60dd89008203000c09682c31cba639409680030426114415d8e49012e0b0472782c31cba0a74cb190f31b521bcc72d847308fa394c72884f1008601fc92987af037e06dc0808e591026390a109c12d05863974001835d025a0aec72482c31cba000c1098e530cb64a1c9b4942107da395435282391c2a) (q (ReplayFast.packedGroup 6 0xdfc1bd8b409ba70e0c1be8c3e9b6f01d4b8644238e56108a5b4c94f1eb129fe53f8b6917d936a60518e5f1e3e09d47984d9981f200f48a0925c9b2f4dd42234d95804200cc0a34d9381b64d02649c033006e597c9f4841e96d3537453f83fd17bd2b4e0a2814314b92b1e030932494ff29fca6e40bf820602fa547c5b109b926be36996b6818b21943d8842f018a01f24d4c4eb091d2506ca384e32af9249602f805b0361093e0fa9343049d242e1258238921304acab449058d5654141af490385da5da4b2a4901a7b6088411648ff820602ee02c80ba91db0bcc0b448e7a6ea112a46fd30f0ec9227e29f853d21d521f6b8b872490f748ec649486790ce19e43408bde90cf2f843438c12903b1aec9014813806e098a404ce012056118481247f98066007c11347e380aa021a3f0c37d27bd1f7e28786fc8f970894a0147c78d6a54022a8c1450aa11eae0a294028f3f0e249ea4799ae2e0c323c8d4f90c651bb620183168dcf1814346967a8dcb602cbee46a3843e19960a2830c8cbb0bb418393fd043e058401c4659a2ca05c43f588f88ae31104aad456dad521bfa2b1c2ed06920f4c953833e8aa3087ca0145258d7a5a22283c5ab027a4f9224ac0a109fe52c2002c0051d423a0c1348e9888fb1dc41e941ed8a3e07b2239cf451de605bc709444f83825e32219d1230b9d0ebe38d872306810dde075824086bb07040f243358d96149a15dc6bb0cf217ec37e88df0c290576039815c85570bcc0a19404848f0e0c3628b6884731accb2240c785ea031a116c6c90c6908a61fa848d2dc905e61c982e902a61eaa0a7c24b05d20e4c1bd835e825b1d243a185828203083c30d40d18a62100c2d48542818f4fbca3c92372ca1022600f81432cc5020e365950e80f713940df887480ef0b14a5b4013958e0e341c98ad2801f014c9af400d89ca03e4251817b0ff21fd443f87c1091e001c0544005800a40141388fb4800b09d41368fb080070ad48fb97e105b500060008003021e392c1518e4f053e39241528e5d0542391c068807b1c8243cc6d480051ca600343d790bd0a9a154c4048e58801b000c0878e4b000a394c00082a31c9e0a847239907323d001600082a31c9e0a7c72482a51cba0a8472398f321a9000600180d700020014729948b32321394c9a400582f2000a000c0051c8e000400180db0dce393419291a1151d00160008e4d078643cc6d486e7000a39140f8800301e6036c00080130f5e46741178311001e205c0968e4b23ea3924118807b1c820034a2c822d036a390a007c0051c8a07c400987af233a08bc7268001000603cc8798da900ce053c43a83c3001d004e0028e4503e243cc6d48041000201ec720800301e6037403f84511c9a522c0878213328e11947258e511ca6396c0418f9907c24d5c2a6855d0c722434aa8946b2931001600180d721e636a40448013291601dc3d782131ca2001440a880f231621b4063809701323924c368e54818f43cc6d4800300f63904a4582131ca203cc03391c52a6e0d7472c8ebb1ca6116c97f9946800b000c8798da9291601dc3d782131ca2018c002810f1c96000472683c3045e0c449898334800b43cc6d482131ca2000c06b80d5011207bc0028039328e0f847294077800243cc6d4807b1c82004c72683c3000603cc033919d001e21d40a781b522fe390c724836b2611003e04b8095001e39247218d99045d004e000801307863932009c12d1c96000403d8e410006036c8798da90dce003400981b5037a390c72c948b00ee1ebc8ce80c71ca663b472e8efd06220ebc8bf881c818f000c03d8e41291606f472c80010df61bd444f887a8107000c03d8e41291606f472c90f31b52118475d8e5080ef000c03d8e41291606f472c80f321e636a4bce80831ca263e475d8e52802704b4725807b1c82000c07980dd21e636a40338875238a468c93487af101e00142a68083046211442158639089a394a006c07b1c82000c07990f31b52025c04a80c71c92390c6cc91968003000cca4800301e643cc6d4806700f6390472781bb001a471440791af10ea1ebc06e81011ca2000472383152b4e24443fb80cb048e18e403b8013328e54ac729854d25e9000600090f31b5208a40208e4503f6000c06d823e8453000403d8e411c9e06ec8798da900ce000c079800d10ea1ebc0808e5101b6522c51f82291c89040600190f31b52084ca45400d800201ec7208e4f001a391c18a896c801b655c000ce4f00060404723823905563944a458089012e392410180991caa000c06b97d91c8a0254721800d00020c4403d8e4101ba08a43d787db2a5615347cc8e5325f6164c72c4229a1e636a400180f301ba01fcc8382288557000cca48239012a390c04c8e55012e3924001948b0576218c15583358df6396a155c2030006036ca71983f05550aee8798da90f5e4eac72d94e31c9a193c3a583210b2a1c9211cc07b1c8206ec00180f321e636a403388750f5e091c11c82131ca10aae72986390d4d091ea458002847301ec72081bb21e636a4033800301e621d43d780dd01ae03540448e4d06420cb40ae8e450082641c92982299ca6119424a415d83f651b2096c10f00050406188807b1c82393c0dd800301e603748798da92916043c7258101025a39447cc8e5308b60aec000800f26c65ef2096c0430426) (ReplayFast.packedGroup 6 0xe18482f322c2207c1fb97471de63d1403481170006026c081813320564584187830900b64854ae881ff04ce0a143ec900d1f1a025c14f81b5253a384c239803f01f60654127835b1fbe08fc161907706ae1ec43ee922100fa055c27884ed08a21534832910f20d9065607d803f053e368c82791751fbe07d48e987af0f621edc40b918f105e483c128814105aa0df4359819524cd04ce00183f7239a0c3a001c30f1de63aac0228f45022e0fdcba3800304ce0c2417997cb1f1a064c099902b01ee4cda099c3f72e8e000c18482f32f963e348b082671e8a0a3413f823723c240347ef919b049e413a001cef31d5601147a2811707ee5d1c099902b021e000c7ef91e12336413c9cb87dd231e05040c98f8d0382508a8f0d12908e504ce7798eab008a3d141fb9747059204cc0fe8eeb294e44e47ef80db01d6413c18a946b1f1a064c97e91e103ca1e2c1e952fd822e4bf48cf546b87ee508e9cd830882673aac77983f72e8e4034a1181931f1a5f2c0998308a3c34784239542384da03dc77980451e8a045c99bc0a70f7e1f5c0a0910508e548561fb805b2bd136deba3916107550fdea4c83f68fb3063c07285b1262a5c5a3eac40b20811f4e22b942287ef51ac7798e13007e0c3c8b081912e8e3d14239811707ee1f540a08f8d0fa61f643ed87ef0f6a36dc7ef921523a6413ca3e902a9b6f45d4c09904f266e40321fbcef3007e064408b81410fb21ed43eb87bf0fa6019c184871d0e460c3c8b09747013a0694755809301ea4bbc05380a904ce51d46db902b20b652a48fb83f7201a53cc7ef47d586120bcc187916103223bcc0ef81d502ca3d1408b94931f1a0694755804502821f4c3ec87db0f6a526470987d52916413cc38854d0b015266882830ea9270c3ca4991051c25524e7798117061e45840c8803f02821f4c3ec87db0fde1ed4a45904f242a4cdc7ef98132019522e1e3902b23a645d47ef4db783fe018c6db822720ca18ac22e90748fab3aac70980f51de601140c88451103e384c7798f4508e6045c3ea5475822e03dc02281410fa61f5c3ed87bf014e09b48068eeb30563f7c9cb904ea8d70c248b0946385e6207aa2ec2f30ad23ce2a2cc097053e4712a2bc1130a55508e995804330f1506604b80931d2149fe986927f2f814fae2d484032b921bb29f2c3813161498693092eca7bb1c74390866ca7ab1b0c9e3c6c117154eee89797bf08cd4ed66cb8674a7671ca435d97dea2271ca4889483b871220ea9d5c68d2b654e661c59528a7171444822537b8482538c15a8292a5b3018c31592d8a48b49141c58393166501fe228807ea6e7169c93351d18712499a1b0c38b111e47448ed870f06c14d8e1718292a6bf432ca5d535b8e4239629aad04f20461bd482a53538d6635429a7c72105f25a1a154c2ad05523f4218fc31f07554d1ebe596daa6871c74391996aa6831a143448cdb06fa2d8299ec7210e3a1c8ca6b9125307619b299ad81d0b3947ce1c991f2a6530e4c8a953218d7e59f2857c6c1215d032e15680caa63b1ce4af25319869e6282716c4591c594c5624c988ea61f1accc24427b8d7209ea937c03324dd49a638f92688b9318442e4530d89d2563a92ec47124b94bfe2509942a5f7138ccb952f78d96452a8aac28522a94bd6281993ca5e3070c8ec52ef81ea6092972c03d3079466e15b919aa5bf1d24bfa52cd89ea508a92ac50124a90096018802491ff06a447f4487890e0432958c0933035041e0839874a54f0bb4b52510da21a1a7294dc7312dad4a6617c9720a5231ad498a47858d6a1e12945c6b32da94a1e393876ea50b1accb1152758e864faa28ac0690a2949be00f972aa4d314f4b364dcb8b52372a012c01d00490d861bc8360a08316c482052658b4a4f72056c0ad26a9497627b9222884f109cba14a2da21e28b426c525182063c72927c46b261924fe081893ea2b3017c8ac5235836a60c2917c26d3065142e27a850aa4530afc9e64dd78e36375a901d58d20c948062da86c70a3e104426951fd858209128fad1fd0c39479e2d2840330b1472616686d70dfd471e2d298b2916322c42ed51c18b7a5e6a8d9c38921cd46a6c53867a9163506445851a188ee2772879c15321e5465e0fe983aa30704f40ba517f8daa3a0a7e2c5a71f8945063998e32a23f1bd41df511b8d1e2582219c1c7086543ce1c982e922851f7e35e87dea1e31814aad926f0cd5083611d820ca1cf0ba48a450d58e564f9285ed4930ea142de1fa95d2a15f16a4af645078e56141a802c13d29d13ff61c186bf10613f161c088308f53549cb99467d8b5604f43d4943a8c8f17ec33e86469f6b16a4bd04fb18d66595a7acd0131d5e09b48174d918da61b546c84f5383e209d402398469e6340f40b24f258b9a5ca278fc5b30312598a786c7290e5634ca781c60d04c93a8611096fc9d331b14a854c7b8d761b4c63d95169d07543437e42bb8daa0aea72fc061083d36a66d48e5f1cc5397630296069cb70624b044e5986820d0c16090909caf604c9e783750582072c1d84e5586964d82729c6270d2d39460a98f3e9c9f4f1c45c4e4d8eba1dda725c2ed2e75392637f968b0bad391e17488e89c8b01a403381729c874f8cc5688fa919f1b4c4674e41871647ca700c4850a4537ae2b281d09bbb1044c224b1f9bba2c7c1bc8b1c9bbb)))) (q (q (ReplayFast.packedGroup 6 0x534399872700ca0eec1de8379054207dc117880d05d6180e4748603123e1e4a3c7c60311d1186e399861b02e91906b8595810aee264230dc727139a50ec29882ad0eda07dc2a3822f077e010c8ce87af2f79153e3aa90c90e6229da166c4e3085d05ce2d1960a8237039406b81eb0056186c08f8173059a153c0b7819100e6179477181a303523dd474581b50235153e039806f0bca37da166c02b2e1615dc9124173832201d4039806f1be605bc2f28edf1fea068c0d481bd1ee63a2408dc11d25ca1ebc3f7817a805726044bd811b0e621d5447d885511f21fac47b87a700e601c4037802b1bb201d4794861b0322047c07280d700ca006c0b881eb23b2179401f85d11e563cb4c7d80fd09c61ebc3d890a10f7a127c33f8a830d7a029c8e48e61105e24fc78a411b81a22692015c0d1134a26044bd87310eaa23ec42a88f90fd623dc3d3861b0322047c07280d700ea01c4032801b02e205cc01f802b03d647642f285d11ebe3d8407e84e531f642843d787b1093e1ef433f8a830d7a029c8e48e6d105e24fc78c402b859a26044bd87310eaa23e43f5817102e600fc47d88550c360644b85811f01ca035c03a807100de00ac00d863f03d647644ae85d102363da424580fd09c663ec85087b1093e1ef42108ddf1506029c739411b81ca035c16689810e621d5447c87eb02e605c401f86430c8207ac2f291d911de23c4393861b2e16047c038806508fe253c7b38f5b1ed613bc1eb8f4f1e760a84bde80fb0f5e218c417932b1e36153c0d281f711d239c408d80930f1d253e07280d713021cc43aa88f90fd605cc0b8803f03d617442f285ed23b2186c08f84e32142127c4a780e9005612724a7c0e901ce01c42cd8ed92f92253a4c0c9b32e1615f4ac0461b81ca035c0f140d1823e26044d580d10c365bac4cf40d180e601d4166811f13d2278433786cf12f60344489861b0696554c4b5461b93d226ca068c6b50e5227ac0398075023e27a44f0866f0d9e379c03788bb1126461cb5b824913e2265c2be8a7d14de14c40688a5b0a3e122c1fa95f30c3527c64f888b50b4626224f8c07300ea047c4f489e11bce25ec1c08379128a25cc0c4837493d727a42bd89b293d30b343a7947500e601d44f4866f0d9e433a4f4c74f059a19dca35838722da1b4c4d549e193661a3c4c049c7a11e3fac31f908a928702dc365829a92771b24b774939871a50da49bc939077924c6061807c925f1b048f347e78b5644ba166c7e7126e1f9c16689430fce5c2c4bd807300e2271c4988387067a0e344974931932e15dc49d90c911f621544e683bb02720de4ba38930939b432447888fb112621548ad943a938f1744ac049b985de5b423f3d70b059a039406b81eb13721f9c2bb8a7c8fcf0b344dc8a6f01ca035c0f189e1035204e44bd807300e21f9c0a98a05067a5e7c1c38a8d138e2264a1d876d24c1271e48c92ec8fcf039406b81eb0ba25c2c228807500e201bc7a18ddb02e2399c8ec87e7007a3d1444984e3287616a485049b9938e26e418880e501ae078c4f081a312f6039c1d88dd11436054c7218a10938f039406b81eb0aee5c2a4dcc0e501ae07acb85857701ca035c0f189e1034606a409c81eb0b6e5c2c4bd807300e226e419e8dd72ac25e7c9b083870e5a00ac3aa88f111f6224c42a83bb293a1dac3b689c70a9650ec1fa89cd0b3a166485e9670938f083c53489c723de088453249b9a76e27d44f887550a6223c447d889310aa50ec2a385a907ea27ac85e8a831371278607280d703d65c2c166897b01ce5d1c8b08577075227a451e8e4313c128f64bd80e501ce0ea40378a1b071a368a50dc071071a3cfa4f4c07114fa286c502838b1ca10b4e4c88945131216aca1d42cda9025c2c4b5897b13d21a3c07380e5076203a437580d705c611441c6807500e601bc8119055209a38347eb82cd05a63b6a4f4c0e501ae27a42be81ea93d3039c07283b112f6047ca49807500e627a451e838d2dd6522cc208a42a92755dc08f89e9148619e4a4547038a121c0aa45c07300e2619a970c6b525c151f635986d10df951d61c3946b80e601c41a882ed2b49508e2fd86790c29507639494cc86db1c941b6982ca76f1ccc39a89f4a14f0dec1be8b2e9b83370471c97af214d4e5e390871d0e4619c4b1898a49c6b018c9c84e2d81de0eca6e0cdc11c5a38d299bc41131214bfe36884a989521bf297ec60903f618c2967c4a311c52a2ea0e8d80904f0274967427b904e09ea542ca850d0a2a2a542ca8517c9491e20f841b0d8e56ca90ac4ab0092114c1eb86a730ee102273fc093013239fa8f0c09d1ec9243e369890ea3a71a9497f47c58e521cac6ba40ab89c2128c28c87c50155466e04b809301323a4a866d6952e393d963928e6f8a7e14f401c4b6987de5da2129c43d04a600e24a7c94f16d239bc2558f64a17b1b2c0f6500d871a0e049334f2f97320b3c5ea4ef38ea223c48c390bd04d21aaa777c4cf1e3909460fa82a704a13b0e2f085229b473bbc7064b77a5f64edc9c74b6f813e3b0a417c095248d205e02090a0831f072c1b4818e895312a425086a88fb3431486695528f6f01a40358f2e89e329fc82f43f78b5a16a45ae4357a0fa5f4c7f142d596ee16ac2d48b6e849f14fc0a3423787560beca1241ffae225dfa0cac5af0b8e166a099d24b02c9) (q (ReplayFast.packedGroup 6 0x5aa693c0dd01da078a4c8c6bd1322349a753ceab1dbe128c2508ea69dbf41642558ea89d573aac83684a720b53b6e12586d1047255749904389871245448734ed7852a4d4414c47938f26330c1bf8c2e9c6b0bfc71a4945928a337a744c71f0e464ed2738c27517112dbe6ca830c8037006c5b748278036209a737c01b23c139b600d8f6484a7006c1294e61803639ba728c01b2199392e00d915883ff006c0ff4237803608da6fec01b269d1e6600d8798913f006c44f49018036240224ac01b0929324e00d8c928cbb006c32e49098036242252ec01b14b937ee00d96d295a7006c569487d803621f2481c01b120537de00d946c825f006c0974df380365f62064c01b019101de00d80769bcf006cb274c9b8036326a6efc01b3115375e00d93da9b53006cc5f4d7f80365e62698c01b2f1d319600d91b09883006cbb14b5b80365dba590c01b2e352a3600d974494fb006c9534a7780365d72537c01b2e4d29a600d8e4a94cb006c9974a6180365c5a52dc01b2e21290e00d957285f7006c17d4a3d8036590a51dc01b27d128d600d8fb2945f006ca894a1b803649f2508c01b2965282e00d8fc2940b006c92b49f580364f4a4f8c01b252d27ae00d910893d3006c87549e1803643ba078c01b01e100e600d8038939b006c86348c7a30e231a48ed5172b6a0fd4107891c937b0e041df49b3ae9e0d024d5c3512e8d26965908b4f070631024cfd0fb0b91265e1bc837d169d264636086b51a5526262d585a916b52616125890493030c9cbff497ba71a166a4b9c0b70b6223c49eb88bb281214bc38883f50b2e185c7ab8497041e515c14d496b8d0a1db420189550e161c345308dfa92cb503c38693de92bb1b2ca1643178b52100c497870b0e1a298418b4955a15e46124a7c3f52ab2176a13dc27b2b6925163428cda9267308cc538b34924f1b2c05b8298923f1e9c35d97a30dfd24767ab96e51286044cad648c38e6a1d4a13dc27b118520362878d308fcf42bc4de419f814a067a3c9c37b06f231023c7c37928391cb6bdc94788c831c8ca3c40c18182186e02c805b2805180e10781392805175e69b8d211a8d153e1678b8887bb154409d41f7a2be176a09dc01b1dae4fbc12c8e6e823f07040d181e280eb006c0a2971880e3043c8c9402b847635fa014c12502cd009ec948166803700ac014834f0052006c01380710af25ec2038c11f005204ec2dd8027003601d40388a3b0e8a62d2013c01b004d039633c97ec804f00a42bd89908037006c0138997005216f409d40278afa00a200dc0e5023e28d42988a35126600ac0148789004e006c0ef85ed028e25543bb97470d62282c08dc37d0a0d03962a6802902765eb44cb40d78c023192039d4871cc100a60fb8997124e26cc014896b218a23e43f58735023604e407280d703ca06ac0d181712ace2624bab8e32805300a4015807300e20f2c1e3833c85a716ec84941f78056009c08d801b0a9d046e08d898903ee251408d89b32e16249c015813d2fc215dc4b594f105a507de0ef802a823700a401583cb132e26cc2c18029131200ac0398071078e0cf44b5873507b903a629890d481cf088436489f680df1aecc1c4029805201bc4cb89b30a1226242c185a303ee25ac86288f91166176a037c5f3005300ac03a806f2e1626cc0748029091615dc1fa89891322432447888930fce077c4a2402981d25c2c08d899f0b5e175c015878b01ce035c038801b00521ddcabf862912ca02f412f97dd1b5215dcab345d7805608be36390d8823726cc074867700561e2c00d80290c221aec08d85b50eee26ac36585fd12ca089cbee861b21c21b4c779411b8cee00ac4c2822f02360d2430d949f135514b62dd891c823708bc01581df02362514a5087550b5a083c47893b3222e25ca117c4031311046e39695610c3503a64d9970b01d211fc015811b124e0d244b590c511e2224c39a83f5132e160c4c485a30a86152c297813d128a08bc2dd8e32845f56c49f78a2f12e60eb44d2411b81d20fd44cb89b30b0607dc4c4896b0b46431447888f9112622cc2a581390612175c2dd822e81d3160c4c489b32e1601bc03a848b0cee07dc30d875111f222cc4cb852d0a5e1c4407481f722ce2514301891d137103a60378075091619dc0fb861b0ea223dc46288f11126153422880e901ce01c42dd85750e92247c4b589a50dd61b54a8f811b0c920c547b5411b89ca168c36a951f20ce145c324901d2386046a30dc73512d514b64cb85a303ee19dc03a80710a6e459429688f10b76224c2ba85450e9225ac49389a5027a25149f783ad12e507de015834903ed14b62d1852d22c9180e4b5909312e507debd581f68a9f077c0a343dd9c6616ec117830885d714c472342cda23a410a117c07500e24a0a0fbc02b00e601c41a48dd72e5905361c389b8827f0f143bb411ba5f60b341ee854281a304f49f540cb828e0c32032c37d307100ae4938989005619040a6815313021ccc068897b2e1656042bb854f11f6215447c87eb11e2224c477811b0e4e047c03285310c3605bc09f89a5045e07dc065880d05d6247c3c9842d0f1e0d4c073807500de00a41ac82651bf90bae065880d05d601940658603101908be068802b2e1656042bb89a512f6047c4c0811b0a9e23bc478889311f21fac47d88550c82054c30d813f0a62) (ReplayFast.packedGroup 6 0x5b8c92bd61724ad02e654790e9017148ae8f0916903f65ce46d986f70e9e48ac8f0916903f65ce46668db30e9e19dc24582ed0b0615a49fe5169a3c2538c9418db30dee62ac33b8ddd26c20cb47138325250e0fd420a840d06924f3c8b486c904364dec5908241254f036c78e51698cee36cc6ee98ab2c2e47e458f830d00ea45a429791c92d56150a94bc241056a0a52943d361064a478471386f70cee36cc66694e325061d3cc55848b0c6618dc2c1843b0c121ac4364836f06920c3403a9257963e47e2915d8ab082a103452d8a350b0605849fe4ccda3c21bdc3a78ccd24ae534491586c706921e348a55257a3c236cc37b867708f6495a666d1e11b661bdc66684112456634c1204ccda3c236cc37b874f0cee495c0fd824101b603bc29486c73122333494381610b054a1e37b8607315627a2941c67f24fb30342d18bfaa4af37743198609048248ae06d80ef0a5136ce3448db2804f1d2c91c91e5004e5692903c37b170d478637b91e1240e43c4912c74f0b0543c6302874b315619dc220955b047643ac51a90f127fd43ae8758632a40f1d3c9038586a43b3a9c5eb52078dee1814176951aa3ff18143a586312cca5f7436396f12df9479e11e86e8a3c319dc37b91e10e9e16245018529273a11c46df51e189ee13ec6df51c9976e0dec5c651b18cee613a8ced8ab0cee28d46eb862ea21344242d185a517cd44268848bf6999b1c8438c8ccca32727a43038a68999b0d0c1a092fd2e7107a606e80ed03d1183e30796ec9897312c1bd8ccc999f31341bd8ccea30b183cb7f5177870e4fca7f5c6c12f6d2c7e58f8feb06fa0e0c616515f806e008c1134d4f8b5a353a8adc5a91ad945668d3833c9e4b14dc792515185da0d24bee980d067d450e1769206a2834cd489dc1270b3944262d185a917d5057e3a5833f068208f40af9522a1df016414c50eba20a122a781c2bd1e054336030830c874f0e941d380f0a18f0184a01506dae9e37427fac2ed064e48ac0b341cd8b9e07342ce49b385ea26cc1b84feb87022c7a7e1d53f09393ece27b8d968def1a1437b4f4f8b7a450237cc3810df11bde3a786f715091be62d586f88def1bdc2bb8f4e8a0f14c42834f4f9e9e300a37cd21d0df24f7a7a7cf4f16262adc33ec67d17f13dce7fe8b929e9f1bdc0ef8c03179e43247a78bbd11de432c39989b9070e3daea138c149ecf0bd47b383709e9f0de41c58f4e8def1bdc6054f67ae9e0d1a6a3c23b2eed1bde37b98ab05da60d46a38bcf2fc204e4569872f17f23d94a8d8c029ecb168c2de943b11265f5a6a3ce431a8e05345de4f618b4a168c6a74f5f8d7a5b027a7d3e311f6215486786f30771351e86793e30de647fa37bc6f7181534ee151807a8def2c4c69d83490ded34ee6a398353156445cba38f4f0def2f3c37b8d3a9e9f017c3a582f52baa511c09381fd14ba39b279dce611205351e6058b130b4e1c9c6a38bbd2fbe23c49f14f2d824a0d0a795d777087e1ba2771d2992e79352e1d180f09a8f1acc60a4d3b9dc62f3a69bc381307134265428d089a472424b034d218a7237ea685c8ef219623c48c389af2d36509a4c4c127028d0fde4c483f71a4520364068d229a1301bc5ef916511de432c47891870e5e34249e78387284e2f8a684c249135e2f8a66fc6d30fbd33662879094994f062417789b907ba32360e9942498b3087c01c4c2f838a45dc0f24c238b5e4efa5b2c3832bf525ce1bd95fa92d7054c8a14945849626ba499c78d21d124763698d8080df3c3448e806f1a8e329c66f8d370e760e4c4a288431265251648d8f3a92670e4c39d91ed02ee24cc2d18d432db634ec6a58531284e17f4723891292671aec44790cb1e7501be5428933123a2514397916511e223bc865896b00de327c1c98f2c80df4594478806f0726459447790cb11e21cbc35d942730722d8a4b5cd3316c23b7cc1c406f80de2cd24a2ccdb19ae2d0c35d85ab2e6924ce5428933123a25147b385b322ca23c4477883d219625ac64f839323da454c0bb85bb285634bc0bc8ae492d7459447790cb11e220f435d97350b66168c4b5839323da454c0bb85bb285616124b5c1df19412516499891d198645949c3951f11e223bc47d883d106621543978d09194a612cb648319059e2362499c91d19b6335c4a28c7f0e761aec3a985a319b23d840ef8cc2923b24744998cdf06fa2d92499c91d268224747a78f5f19b6335c5a1896b0706459466a8c2f11ee1b2c66e891f8da6247a48ec91d19be2a141bd8c5906f2342c65383930e76351c69b85890eda1dac3c592f71a42352ca048913284d24765428f651ece247464f8393270e34d248ed16511e222ec1bd8379123a0e4c78385bb0ed64594478876d28120dec1bc93871a1257d462b98a70d961e2c4b98d40923b06446468f2b184624cc3c5891d19493d9e6518393270e35127b2ccdb19ae31fc39a876d22ca25544788cd511763d940ef8cdd2a4a24746174f6599863d869c38cdc9ebf0e4c1be916d0da62d8a7a7cc7f06fa2cd279dd4271a953cb6a138d349e57327c4b58c9c99875c9464697250726330a794d4d704c53c6e9ba890c9e33169c3a94f15a2761c548a44a4d917222a4b5b46f78df21bdc5264ee38b4e1c9c1c09287208a215437d83be932f62ec4cb8cc29dbf1aec3598d44883b10746fb4eab8386))) (q (q (ReplayFast.packedGroup 6 0x1a1455b8c0b218a23bc8658c1500a61db44b282d3177a521c589966b2ce52dce1a8964b061208645b95487a18a23e445987eb11de432c47888930d0a26844ce873522ce176c28b8bf9284e0e5409e807b0a9605d43d7821285a71d242208685004e0df458982d327a52dc65b887249a4714c472388f096e72b4c691421b8cf62dca029c02700a619fc5d5802712ca014ca53867f043652c45018ba3174216a42bb9486a963529c4b2867f0436014c0138727174e2eac50196c11741529e029949b8d0a009c5d450c98da64c72529d0c91805014ea4d80530d0a294c5fc86850b46302aa4dc0532936294aa50caf70b562a7a3ecc6d30fb1526e3428bf9182a16ac58986d30fb24f760ef8bce94a7014c39a8685310a305237cc21d16dd014e4b286f91406014c88489650cfe086c52952838ae2599cade46f98cfe259410d80530e6a4a0a10dc6b31832280c9ee405380a6526c39a896514a6086c501857729422fd455886f917f952862d48aaf17e22fa437cc6d302f2433c0a6975a843719fc4b28677043616a45f78ddd0d8e1be2a4dc96514a602e450191e10b56086aa4cc189284917162e293d2a5074a0c9ef5497826a27a4963c03707d627326d6c5b5258d014e4b28677292e014c6d682211bb9525e501984f2c2d524eb4e8b8ca91762ac33b9474a90f1c9c41888f321924f7c39a8ba4a90308943735475a72e10f4530546d971a51ae5418bc8953316a454c541d8b621b2c26e84d3016a02bc24b8a651bcd4fce9f98b750b522db29f9c5ab0b5a35429eec6b32fa1456ec3f80f09a9f1c8c38e953b27b90ec69e78ac90761333e6e893cf03025f340784c4b893a167a61dcccf06fe0de461d4c3985d20d925b9cc3918952dae5b58b72996b1cc465a4c4d9ec2456c6ac4b739a9e2dca5aad37b160e0dfc5804b2b989a2cac1bf8b54989b0e041c18c4ca7df0634b6253e996060e0c5c140cb806e00d401182270195072e0c781cb27b750a418453d78b52323a9e9cf250a6e531cb09538d860e0c3c0a28a60a68301d4186529780ea29841844c2198420dfc1bc8c1e984331f41bd8c20959b2b342d58a949e432ccc2d58c9096d716ac2d48b6a99530c1c18487f91e412dbe1788b6e967359dc4e64b37ac322dea085c10b195216b459c410b8b5616a459b40b9821616ac05c45718e9215c2718d38d31822fda4b2c9651b6532d639987351969389660c8bab172a2efc9978bd093fb0ff42114935926a27f4712845f1c613406b8f8e1308ba4192629c12728491e06397878092cb19dc9a0984f12ca1a245ec4965a682181434493d3252e25945e293b5004e314c5c48b9f17ae16a4a4b4c538e9e009cc55867723fe0d445374965a52e1a243a793d3276a4d043028027315619dcb3295b307ea1b1c9eb879312ca16a46808c531a5632749978cd4a7af597ca0182ef0f56348c2c253d3a52e077c3a78588a52f009c34493b517122e7c5848735252d4f0e17787ab26d94ede363914aa76b1acc35f8c56a71b16ac2d18b10a6f70e0c1c08b86a6a70dec125940f0e224f629a7c37d06f62c029a0c74f150930e61bc837f18714cbe1259144a52f0e0cbfe529394ba19b2943c6c9044218da8ffc40f312145a614c8295020a02ea8a0d4e3252d3ed6b7681469b5b19fc1964ccd8d7a4d4a63cc6052ab60f84b1546f786fe0de45c240538cfe014a28ec24b20250cb635986bf18f1014e35986bd1ac5009e013872f0dee014c36486c70d620bb4393821b065a087433f8b9517de16a49e188311ffa0dec58a8e5b177d0cb601386f700a60cb4666821b0a3a1cbc36387750d620bb4c558677061a45a47da8755070e0fd44788633230e1c7c2fc86070c121aa43558075091a09249e7914080a7009c39780530dee086c6d691fe9f6b19fc6028fb517dd36b639786f9999a08946d9821d233a16bc9df932f0cfe1be458a8dad0b76531a935c5bb303d47fe6d986f7315619dc31b97dd065a1acc20a932f16421d544788d3723c319fc58a451d804e36cc2bb8052804f0bb437b80530e9e478428e946731561d2c33b80270476227c30298ab0dce39b28f0c6770c0a62ac8ff90f194d2161228ec74b0cee11048788dbf2ab61474935421b8cfe2fea013c6050e96556c336843f004d042e5f385ad161902e62d48b0a80a7014c88280b880a7478405c8db30dee014c20a97dd253a440c08586771b66377494191690436495e36496fa84370e1c949928680a71bdc33b91e11b66377494180b9315618cc31b871f0e421c6430386090d921e44bee807500a6051c09394d524ad02e610d80b923c21d3c2c186f724560bb4c55874d068e05848c9532f8cfe2f4210dd1e1043648ae1c3916884371bdc8f08db32456105405c97dd0cee3774941821b25264a1c8b45293a806374433d898884370bb433b86c904366134a02919d0e3204941a35287ac2e4a4c8fc837f06f62ec2915c6f723c236cc05c97dd05da19dc6ee9283315618cc31b87910e3e1c6430386090eea1b2403a925729aa45a409383871bae4f3c1a38ee1244e165a8b4d0cf199b1b4c196c67f183102e68f08db30dee1d3cc55916903f602e43128a352dfe160a05cd22b23c20cb437b94e322d207ec12080db2e7233349418db30e9e62ac33b848b044208941a493cf0b061e3421d855d0ac221f431180b92b6e) (ReplayFast.packedGroup 6 0x23ec42a88f101720f546f88d3728d937c6582932f1601230e02987350ea223c445d95b5041e1ad410d874f06a2445c03243d58e9e0f54b7e4703a22e1d3c58f94b72dfa16d41eac703265901965838bb100ca2f22175c955155d086e3ec8bcf00a61cd43a888f1117656d4107874f06a25b2c18382e70ea223c445d951707ea56d410785fd0d6a461c477914517922ec464187a127b9006600c81e6809f0a64ac5829a803353c43a780530e6a1d444789187117623bc1a88df118ea19ec10d86f70bfa56d4a8b93cb1186083c027964b2eca0b9c9c682eb0f420f542a68019176d37c63a787350ea223e44598df118162fe42d191c72616176c5f68bbd0a1216e405b96cb0aa25d847ab808304322a326f8c75111e2461c45d874f0d6a56d46f8820f22125b2c9ef8379176e25545da54f180a61cd43a888f1230e22ec3a78bcf179a56d410796cb179245145d885a31be24f764b98b86a18b1be417791172e8e58241128988846f06140e282368f3f45d4c0993ce8437014c33d821b0f3e2ef24b2d34305290bae86288ef106623c441e87350d6a0bac46187a112ca56fc5db5145979225545e34d178d661b4c7d893872b2e592437e4c8f9906323a67fc059131133166a885a51add31169ee8b7c8c1f183c0a34c4399fe2554674494f929e33fa618cca719e50c766228d171216331a126c37906fe30c2091cc4306f6331200cd0c511de20cc478883d0e6a1c9c174972f228a0934723831d024600623efc6d10fbd043608684571c2d37c635a8df0a9db362c2158d4495e759bc0a980d715e52c86a7e86c90c621c8459054e99b2628126f8cdf10bfa527c10783f519052a662d58a98964b0e041bf8b2496435a3c59054dd8d72542a684c74f1a110e261bc83888277275409d43dd93aa0f724cfc5b9133d48be07a922e992700bc6494a3ba3fe28eaa67c68d2b7915c634685708057183401554238d76508aa00c5b328014c562d89314a4df00d493751ff8c0e47fa73fc0951cfd1f1639387c4a99b1aecc0151a380ce468aa37c06728dd091e2d68246a987168c3a954c185da5d7aa59cf6d312d4b8635994c094fb1c7c53e494188b625026ccc4a31b31324e0108c928fef0a843fb5163855a64ca006c1b90019377eb208dde94d716c45354de78d765fba668d6412fa92406a7e89008e7b59046f340d78e7a035a537ca6f271932fe35d86b3197d320e49391632dc931f682f906908a641d2623c38318d130f6030932c985b6004bc88168969730b41c1837b169530b661e837d165930866108c4506f6331a610c37f06f230ca4a7c3790eda1dac0298cfb29660c5ca04894f19d12cce63e837d16650bae641875111de20cc4788c210eda1c9c2fe92e105d60dec6638cd119910bae3938965188e0bac61652e1990617f43a888ef106623c4610876d0e4e0dfc1bc8965186a334629897a525c1313e5a98c4f06f633425a9c37f06f230f25a8cc4507062d4a591cb2316a20e0c6214b2386fe0e0459154bba976313c1c18b56a9770dfc1c08b2c99071ccc39a963906f2320aa5bd3e712aa2d1aa59ccf306f234629f3d3e7198a0df45a8549ba93633441be8b56a9630de43ec8c80a94f1c6c744549b87020de45a553e787020de45a253dd80a62db44aa8b748e071b2c05a8061053613741648702991b051c01a8127308632346f3534fa112388422b9082a3671d2439091b314c117169ca95b70b8948ae0b78012a4171c8438e872307e6496433a5207a2ca247c47b51e1a4be5e4a3d0c7270bfa527c2a087a0a367110c33a51b1a9da14dc6fd50e79ade169c5ba50df9a16459285bc6d325213c5665585a319713186167920a966f0e2c9c34965988a30cc63091b3158121ae1c990e688631b4c46e89132fd21bfa169cd6902a62be2096d619166e16b46ad405380a60b4c096886b0d9219dc11086310c6e1c841fa94050272009c33f8bab17f61cd4218486b85a646c4096c12d00a645e41c191e106f619fc5df818924563742096c86b1e2a077c78a802712ca0b4ca40948b00a61db433b867b23922e6c86288f1112604b410e9665216e0c32096c96505a6009ca40948b0c0a62ac0968e6c97372e6c1bd8b829e2b009c4b282d32902522c302805331564fa439a89f31e2a15dc37c8a532c1206347308a35007210f41f98755091a23c44778893230e432c86f838316e62a9286fcb17250a5a6c9f84f15804e259416986770e9e1be4941858296e727fc5c74a53961a0e0c5c649f3a69e2c141c18b8490d70b4c01386770e9e0d44073874f004e014c5aa886b05de437cb65486b8dee481c5d844318eda4f9a1c2ca1b06dd0b4e78a81910cfe1a1416980530eda2594228802717521cd4a4d8bbd27ba099c4f983b50f160e14c538ab710d62fb45fc875511e223bc449889d0aee300c0a98531225e155c6e283f909de10c24f9c74f2922009cc558b7318061d3c013835114a62fe4ba388f10a6227ca5b9c55105de2dca9eec68505a63c540298b9306fe4f72a4dc0270d0a2ea43a794911e2a0b4c4b28ab7293605e4601549b8882521e3a485c49e2b1a1416980530eda2594a4d873516262adc5fc813d0eaa23c4449943b0aee300a169d49b0e9e5244c55868518162adc86288ef11f220cc44e88b305a6300c0bc8bbd2c362c4c33d89b907ba0e1c2dd8f1485a7)) (q (ReplayFast.packedGroup 6 0x26145c740d793fe225c46280d717552b7644989fe907f20fc549442b95aa10ac56e483f86fa0ba4552824b06be3ccc41f889511922bca7f6c5ab027a3fb254bc72b0d6617f420095f9231a16ac1748a96a0bb106453f8f40918f32b46408c2701ae231c48549858c021b444c247ed91361fb40b84fed880257247f6408ba3aa022c1874b618dc62d7e3698f4a96bb1b2c25d48e98a6223a42184b43966a2d7c5ae8b431e1a2d8439d85310bfa391c218505baaea114c707505981de475a716c1d31c5a4dfa7d0c3070612017c87e4f378cc20d0a6afc50d07fa425269cc531287e4352695ce2d0a5533ee22b8fa0997f3a9c6954b6380c2529472f4b4ba0ea384c231905a8bff3c845fe872b0bfe1e241a7968d16f634e43458cbb218a2d2c66e8ca516c635249da9868997755941108c3d987a0c3a5a5c72b16f643145a58cbb0d62452cb0b4cbb911e432ca648cbb1b0e32fc67d4d3997c617fc3c4834f2d1a19dc69c8c1508024bdc291841920b614442868d5a9a731cac5bd8ca918ea0bbc5a586152992360a30ac72b108a22fc20086150e22503a636cf4b1e8a1bd479b45ff8bfe2ff2215c50d085517fe1a785790bfe31b49f98d391abe1e2482c87650e3a1c64c4a8309044a051c896862f0eea1794c2150598bfe0d3c2bc8c6d27e634e46af87890bda17940ec957f0eee43143148c311eaf0c1c39185989abf362c6af8d7d1a8a53b4340850d07fa4eea69cc6112bea1a5c20c886720bd31b62da8c6d0d8e4efa636c789069e1a5c3b2871d257e32a22ffcbfd069e25843458f571b9230541a789610d163d5c20c93f30cee15e47908c2d2bea31b4afa868b083215e42f985e512425b8482e8e0f09ca03f42ff8d550a1a34e22ffc1bd0cee18e48978553112e415c45f910f0cb6194c30a90591fb241842ff8099055e42ea7abc5b5069e258434587890bca076487d8ca90e464e6c2cc4f21869e5f84176874729823db46ca812b024a450c1a187251dff193cb9c4e258806323a215c3fd08564eea6f8c2cf1715212642487509bb722ec8c395172d2636026b3cd670b562de26e2d46914ba326a6abc943124e0acccb54d1d984e168c6154b7ba1ce168c2d58b7a998b33142d485a31ab532fe1c992ec992f027c04d94fe992350ec6aa4c8f9176224c30a87110a91323604f809b053130c69cd93da96b71a34941423796b608dc01c4b5381b64a02599c5a519c1279e11094fd2aca0c1c206841514c123a62fe88bb11d256d4173924092ff08646fb494f84321e6244ec40f14c11f668ff89e914751c0e363814b30890f5651a822c840b19ec67640658e9e5b2a00cc019175a006455d8019040a0f54a5d959900c90f5600c820507aa014c39a875111f62154ae78b1687ab081402987350ea223c444980190e9e0d445ab83d5293634642d5813d0a960fd4ab28d571a390f5600c80530e6a1d44478820514561d3c1a882ef222e5d1c110821f1a3a34648578d110b623232102c01900ca08143818b5300a61cd43a888fb10aa0f52381c74f06a20814177969687ab2e5c5e082cf2ef9081603280530e6a1d4447d885511e2224c41e80190e9e0d4410286c929fa0884750956514de445cae6813907ea103c6798ce90b52152a102c01900ca08141ea45578d7630521eac0530e6a1d4447790cb1dfe16ecacd83dd1781081600c806500a61cd43a883d5182a1d3c1a8801917fa02dc36585b906f21db43b588f9116623c445d8053281253dc1fa8d0903da5e144a791172e8e083c09c82050c2d0f5600c8c1500a6006439a875111e22ff48578bf0840b23c444980190e221514618406597a60066032801900a6081400c8b9c840b2e0c1678fb080cb1d3c1a8806507aa014c102916511e2019400c8cbf174634dc581420580ca00643a7835100a6459435988f11176081488b8b331e425cd2102c20f044256d464b406580321d3c1a8805300ca45944788893040a53f4750956514de04e41fa840f0aae1da42a58ccc8aaf55941fa8221222e45944788ba10aae16a49c3838b1901155e44987270a9652c445a420580a600648b288f1230e22ec3a78ba90d6a17f48de9517041e0fd4b7e8c8302722e8c9f58ba080cb00643a7835100a6279c8b2806511e2325c4498ea12aca29bc648813907ea103c9eb854a80cb17f435a874f22ca46f4478820f1176461cb7e9517027232441fa93eb191d00663ec86b3040a006402987350ea223c43a783510aae43140324557840a00643a7843b86a20f561108ea1187a5592102c7d915561f640298019040a1cd43a886b30ba223dc3d388c50e9e0d444bf8a6f006a008c1ea8577010e10ec221948688772f1434d8bd11c2e1804368916f28f90f565e487350ea223bc44e88f70f4e23c48c3874f06a205a45e581530a6216146e28f490aae114423f868d090a12242778f4117a23d146ed860100864bfc85042058e0600641ea867b0e6a1d3c1a886f7310a4424bb28a6f081e48942c486070e9e081421d8e252eda1234a9747038032014c39a83d50cf61acc38148c38fc64754b7e42058d1a15c49418205043a592a381cbcd17922e1c5d8837b29850f563a7835129fa5594537840d0b11086e4a18071124d006600c87d9179d006602987350ea223c445d95b5041e1ad410d80190e9e0d444618703310a168488b87350ea2) (ReplayFast.packedGroup 6 0x3992065cd23069e36cc1e78d2301960d24045819703f61e7c6af90db0ff24d1a0cbc34f150a0f3c1e18b391a46032c18282ff041e1d041a4808b0a9a16242e885b521b207840ec90db0bca17cc3e28c310d621fe440f87b70d06281c031805b11d233dc41f84d51d3e39942ae84fd01261234a1085f901e24de414e82c70492338c0b7881d158a06640cb93fa99c73c4c78881bd09ca170a503cadd258223a41008e648d0738847058dd51bf238e46f18ce31c7a0a8c07f81bb022e13948b191dd013228043418a069b7b018c56e4db3845e1622691c0cb1b66088410e82251672370404582ff0e820d3c6de85f30bda4efc31686231a4639944744db38116370420c8b39069e0d2470985f31b812ce60658db3043a089404582ff0e822ce267bccf71bc52ce66de8b389c1f39943384ded843a36f63028d209b670d3c34e4d21a91a348401c4d2397ca36cc6914b39869e1a6a4b2c46108b640ea065cdc1019608bc6e0808b1672032c4b28dc10692022cbcb86372cca18cc3ba87190bca4b14a8a4965819637043a0834f0692022c5b7869b0e9218146de830d28061c8c179896504c60f0c0f081d9103e1944329865b088a383a6dec0cb069e1a6c302808b0e920c0429b87248197370404580cb16730c34a0182f3268d032e6e0834f0f16394c86d8349019617cc8bd8a850d3a30c459c8dbd107e37b42308fc704ea40fa6f6cfcd04ea411a6decded1c1609d46de4e539b8210642f98e529d7f4e4cb6d4e53869e1a741a4808b1c274e54adb88e9186133ee2308cfa9c1f0b1c0784e07806a107a702c5110a1a2faa6e0c34f0b11022e04581df0b0136e631987910c12181c03a4d4389ee14aa696cd2d0a1e350a6b3c5b90831357e55f823e9a5f014c5f24d23a76a34265eb8b8917ca2c242d68d0187065cd2574cae30a1e2ba267bcf6908c23d72671cde3062a37e2643c5f311d131feba7833c95e314442868af0952b2a546f74c319a122f922aad2f30aa92de637188e91a9236e483e4b71a2e253841e94aa392ba1a721f9c71b07e518fe551863d0c7e41aa551cfdb0c763f9254fd07520be12ac7564a9b8f1256acc2a91fb07a52a567ed845b1fbd26064c0906c903b2a7c5518a9515361cd440e4b6191d201ba5afcb09027a2f625a5c6bf0fc12d0e1a7989512952ce659c8aa4967b01847da4b3b96762e5c3008b9481970c0403080cb083d2cee5cc8b8f170a2e0c5c68727196a348c3a84b3997262e5c5808fed17192a3e8918827151e312a59ac28506e92cc602f91110e4a392c303822695ff18ac56e42719f5a3a141388fd095db41447a383151fc12b9e65a8752958b2bfc5768af915fa1cbc40e45ff8d7e2b12045c08b0bfe161256ed6cd083d2b668fb917507a52b3e01a8023028d259611686c912ca4efa566c2ef280658240308988959704e41808b7092cb5e2402e84cf1dde621c9b680db12c9195e32b8d96957f036c07581e49147148c45187d8953b4bcc1778e6c953327cc3a94a97821e2a2e92481e493b74dd488a8d96930b0b148f14969951656d24b0c03f007a000249ace0508a6381a474c9351b81231e0308063061d20fe41f846108ca3b0241fcecb08c63afa40bcc2f07a51d061a492f312d11be638f871b1671192e08993888a3b2d2c28e846508be383a28ece1708c2417a08dcd01023514563698e828863480c82d95a11c2510ae2a9906a87f3193cc2a411b9c2e41d422d906882171c841f9408b8b02022c2c240d78d02306a045c34f1e42035c045896112961b8c6a4871d20fa0c1c184805f028e00d4225906b1c2a5dc47f2408b81ae2f6c3c5834f01ae19dc045868b17b21acc08582ef2e8e32a409c90db07ee50ec39c88930861042e3c5834f1e42035c045868b17b214c433b8f0d02161acc1fc8b35023631fa1fcc78b069e3c8406b808b0d162f6433b8f0d02161acc3a0843115ba2d0a085c6b315ce2bac39c88e88117035c1a78f21185a17443718d491e96042c34b808b0df232ec1178e19048643147f2826303b217b42f985e5017e404c618942d20ee41ec75781f5054e3e44729862909ca03f401e851520c23eec1fc881682172b9464f81531a5d035e1a780d712c2252c371871d060e0c243f1805f028e00d4225851d083608bc72f40d7869e035c345810b05de445cba38ca900be051c0938375050e308a085c34f1e421e2c46380d70e861a2c045842b0e5619dc3598c2d02161b4c3258431117644d467b8d67196661a45bc464b8e765ae47f68b3a82171acc3c5853116c2436c82e8153021657e4643811b167910ae33b878b08560bbc88b9747158e017c0a3812b2dda192c326851d8da6276a215c6b308562a745678ad90e760df4c1c8430885714c42158ad1159a57e2215c5310e561acc3a08a9729422a7cc418ada81af1e2c4638677069e3c8461686e30d2e1be465d90c504c60784117842b01ae2e944c2838707a60b7c07793390da60e4c83b850d19c5035e5af815301ae2cc458d86d30a3910ae39586b315322afc2158a9d31062b62215ca99107e10aa55fc72b152a2b2c6af8abe907f0e4c41f48c7869e3c84616878b118e1a2c5588f3321b632a41778b609e6741745d1815317e92d86654872305e62bce2f685e52f961662463c69716c232ec8628ab117ea054c4634985977227cc17486b3180a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a8c38f856b068501be09981df0266032c03781cb04421b241878589040b06aca1641cb8196022c2c4813300de1e24c5385230832072c16c82c704090b66050809b1d4e28ca163c41905b109ee0cb8430839704cc045858900de1e24c538419019608143a28199006e00d401185390d2e29742218a9b2eda14040ea81db00ee35fc1e94199a71a086410f929680df01bc2aa8133019629bc303808b13c2066417787250e8a16220ccc06f0266032c0458589040a09ec2aa8133019601bc53780230b121e24968819903b602f401b83d32272022c29182050d1606ac0d1942d0c4e416497c82c7039610c2163cd491eb22e220ccc13300de162404580cb040a066413dc30f0c5216cca16419980de16242aa8133019629bc3c492d10116081433b868b13c21d1430381d5058e06ac0d1944b0c4e06640e5c56128550666b0b82c90a465db42ba848d0b7610c46928d491c923504af78d3e80df04cc33d80cb0116072c09980cb03320c240a28143060e01bc2aa808b0d3a1e243a283d3264a07540ed81ab035234aca16827b1c961a5c56c855d130a0f0a13dd53309aa1b320ccc0cb011606640e5c2050b11066617882ef0e421c74173872300de155409980cb011619dc34e86970f120f4c0ea81db058e0e1cc2f8d2b20b201dc8d98a9b004605144638425271a083c02d8c7503323c3418181cb1a7a35146998cdb2e6231520e5c20f04f6072a181c49d243909ee02d820f0b721354492848d02ee281c62b8d350b462b020e5cd4119421cec8e741998332274428884731b6a379c57c4199981631d40cc84d5091a072c20084668397281c6b7419983961874b5a88b080df15540cc91f70266032c045806f0612050c0a28227040216241028e650d2e1d041e142058e8a252a037c19923ee032c045871d0e420bbc1788303044e457c40e8e3500b6194410284d518ba192c037894b0ac215a44ee83c704f5192e40e83031c6a0bc4113805b09aa47dc38e872105de1944212820f0592032c0458589129615a433b8817116221bc43988bb11ca1874893864a840b1c74065820512961622102c19923ee1c7439082ef0606207471a8651091a10948af94a9041e0b2409980cb011619dc34e89dd0ac215a42d9942d28560f1c3588177040a2a3a13dc27b1f5d2a3e5478ca31a7a35146998cdb13f63152547ca8f152e281c62b4a979e1a2a5c2d18a0715833374652837b260a46fa54bcc9f1a6a430c66b4a8f9a82281e369896884f709ec50384031a7a2bac2878472940f335464e8ae3072620366d18f3e84f720342398ae4840b1ac4102846704f6144400144678c3a230443984670a22477c6074205840a09ec4e8c51108e62bf45618af715a227ec56d427b997233e46c190c318dd081620082050a2211cc57c8ac104f62b5a102c20518c609ec6b748b19c0a119a40bc81713a23d8428888b093a335b41fe8d58902f072c1ff84010a2211cc57746518266032c328869d0d2e56ac3a0c1db268919464a58b608333032c09983070e3a1c8c18781450aaa022c2c4894b03321d0434b464b89aa3a9c6ac41cb87fe10046a641338266032c04581cb2fc21b943a682ed29823e8429d865107663962278c2f302c9072e099878b0196022c2bc88170396436c110869d150a13c20e5c1330f16032c045864b07a62744ba381ca93a304cc40b808b00be051c09396da8c97192c065830905e65d1c09993470115192e938881700be0c0c2aa81330196022c654822f1bda192cbcb85790d362de495c814689e3106427841cb83965b6a40bc0cb0266022c88b8ebf061d04ce065808b0b121d144a581332fc21b941768d951f6a3e84bbd8eff068504ce065808b0b121d144a589d1197604cc4638aff187904ce06585890f1227440458cbb12de278409986c70e8a252ca088621102e1c924e8c0cb0b12022c503874513a1281e065808b0b121e2409992f70e8a252c34587891952205e1778a97102d20fe8538dd31699207693894568267032c04581332fba5f8437282ed0e9a16243c48f6d1f6a3e841a1864f16e10ece1768fb51f423cda099c0cb011616243a2894b026615742b083b3103a1a5ca1082250c423ed4392974705e65f2c2cf481d81161e242b0855d0e8a252c291868b032e110c20c82ef157e30bc1e991cd152e043c1468a8e8767022c065874512960c3c99680232246112434583b28d073f942c5cfd70efa3f82211cf45209e0c547ef43b38116032c88b8745061e04e461e894b16ce0b6453f8bdf17b22ecc58486bb06fa108a16cc52314fe3814b7041338b121e2404580cb0e8a252c291881d02660f4c8918abf070e07140f282c7140a03541d982ef2e8e017cbcb8d951f6a051c48485f90c4200d4093857506ea16ec24e8249086232fc9458ca30da61e12099c78915b2022c3a2894b026632ec16b82d9051a087c20c86970a6e162c2ef85748b17539c7d0920b14c104ce0458745129653943418697044a278431086290c561c94a1682f314c25db42c581330ae91a0e3c48ad90e8a252c3458ca90e421a0c33a481d8196148c187932d187a008c02c9123093a10c490e4741a3661a0e15c92710dd10f2e221939687871d2452e8674854f0abc1539020858f4b1497340cb81960d3c0ef858881970f2c06541e1a80a0884390984c83330ad4a9d41978c9a) (q (ReplayFast.packedGroup 6 0xbcc38e9617003201bc8b288f70f4e07540b28ad70b8a04cc88487df2e6a16ec8498b9a8f4b014c0cf8019061a04e403787a50aee2b5a3d2c72f0ea223c441e8b2311ee1e9c8c388932c2e44243d287df2e6a15141bd871117162e5497f8b9695af1d3cb0b801903be2b9a18ed16511de432c47b87a711e2461c56c831c947728ec20883f515ae0bb4186813900a65f748b288f1112623bc86587a50aee2caa51dcad7033e0bb418681430e9e1a6c51d874f15ae0bb4186979307ce5a542c24b2b8e5e2cac2a585470b5214c45f44b2b97922fec64c943896472e8c5c68bb7029e2ff256bc19f0aaa00640378415081a2984186805300de1cbc3a888f1112604e420883f503be1e96884854b17f62d245db432dab722f245c68c992d3a1e920cfc32d0c0a067c3a582ed193a067c196874f0c0a0bb4566d51b0b0911cea719680865b067cbee82ed0e9e014c3938473065a500c6ca8acd2c12262402c916511e223bc8c390cb15ae2c8c59588b4964702e471886c703d92b5e35896170b6207b4961470395762a9455c890b155111ce0cf97dd0e9e014c56b832d280604e43818b610e9e459447888930e5e02e4684875308e657045914b618d62564a56bc74f0d36324c566832d833e5f74029832c947762ac51d432d963e1c9c8b288f111de432c19688b515ae2f24c1c8b06865b31bc19696df0d662f02595cb2b28aa52ea0cfcb6105de445ca01806500de2dbc64f960913121b9c02c819f0d8e37742d8937d09b9067e5b082ef00ca2dbc029916511de432c47b87a711e201bca01960913121b9c0bb81392c2e02e40cf973496ff1b4c36a8d8722ce2dfa139d63507820dba0cfd617230e1ff43938a5304e632842bb819f16e2337ca2a8bee9943301ca2a8c04993f2dbc5664b6180a62a6400c806f14061cbc117875111e21c9c4f98e3116c25cd419686bf075a2e0a2aac55500310346068870b12a931fe39791650ea623c463f95fb278d3276a408fb5061932562d78598990b0e4ca7d4c7f97261b145f64427837a109a54cd6170e5e014c05c8a9896d3050c176821900ea37dc5b496e48bff1acc2ff4c7d81b25a7a63bcb910b462e32637cb870d722f4a633c55d0cd1318e52184dc8aaf1acc2ab460f8d923654307916916a75d0415992808c1f365492b860f01765d045a94c5b8d8e181459e86348c1f0a5414986c900b2183a628c09f0136035407093628c631b1c628863098af4a7489482969863497c6184251a39609425f5c50f155d067e5b38b9116222fac1c1819e96831cf42058b4098ab0e049b94c51a75e1a6a526ca4d2b69310e20590f69677253c01c4ae7996a014c3a888f70f4e44243ef805315ce0dec59d4c3f8d7e1af462d4b49971a2d245f34c3d987a2f3a41dc379107530f65e38bcd062e2f22497cbb7177624bc5da4c31aa5a632c1864c2f8d1a613a5bcd4810d1a51d23e3c24b0f8d2dc65cb8c0f2a162c5a5b0cb8517762f04a6e8b0495fb35f44ff8afc96a317f43008c12969b014c6218cf28fbf2eec5e08bbf0fbe2ed2121c2431c2a61425a4c37b253525963a48d1527a51856343861491c31afc47049359c12259449a4b418d964bcc9e7873d318a095c521904096731acc851410da0d2417c0868c7c8baf0b24ac343ff87fe175a598c72925a92cbe1bc81f6964b53f46eb4af186024782574caf115d12c76020994695ff01640a34af78b761e12577cc7f06e12b6eac2965d0b3121c6bf197e710e12b5e47790cb11ee1e9c56c85ab15b62b5a575d47d21a254ba572c5fb0c912b6e59b96df16fd2b5e56b8adb16922b8e36a9320863b0c7468c4ad990e64c8456c8c3295b7331c2d58b4095b35b7c6334ad7963a16ac6194ad18a12376a564c5a319f12b162d48cec9587321464a47419e123752233c46718a2119c3a04ac181d6097c5644a9b86f222d43b7884d1086573254bd3a7284a073c1b848e186fe2382547c0b7081642f2523d3cd07612906710908308c2423251cc6d31ac928ce2f785e1096e165a4e8c6bf0d7631da458c9d1116128769a78a1d1c36117483f4a1d88c6115470e489d882e22724f0c1e92a3127564ea8e610b31277e23184652101277607791e52bb527461bd837f19a52616077959c916330fc1bc8c5090f7423c845845d1c450b9e43985a30da60b9a439c6d3294521be62786d1187518ee31e863b1fcd0fce30583f30cd5042e391810a903b3adc84684ab210509368f4848a82470934091481790f60e4c91d8cc88e830e0459746519c42423422d90888ae7622414a43ff87fe15cc6ba464badea0e2c1c68c808ae70ff42008d6087ff0ffc2008d528ac7277c1258a1c8ab342e46964473964a2d42233c38306fe2d621e1c6bd0d7635821cfc2cf0ab10c0e9d392e306e10b9e36a8d8685b3029475142c78e6e45fa13dd7370b31072e1cf8dd082671c7439180cb88ee15d2045d96b052501be819813303be01bcbf081392fba083c045874d0266032c17686e50396088499282c70142035407196e50ae616247b6869704f628cc5208a391b96291a13dc2ed04f50b1e03782ed011604cc06597dd039608840cc96d90d2e3db42c441cb826601bcbf0808b0e9a5f740e585890f123db42b1862903560f220e5c06f0dca5f740e5802f044d072e03786e505da022c3a6813301965f840a197dd1662) (ReplayFast.packedGroup 6 0x182632c821103be0c5a296c52d0c1108460658659076a1aa43d58dc922ca23e43f588ef219623dc3d388f1230e22ec3978b672e6a1f842fe95172b6a509cb2b89af095208441aa8ce1168a460c56a47e196ce1cbc5a687e118891eae3d586588fbf48dc2e747aba2ca1cbc3548d0b062f303c5f8831717f91aa63d580cb1b92459447891870e5e16bc3ef85fd289a1b4c35481d90b7612344bd47dfa7e631149d98b4c8f575f74a01813922ca23e43f588f1112601bc3978d0b0aee4fcc3d5895519211eae57c8caf05a605c23d2c29319fe0dd2355c03502861e62254c6d30951196602997dd01962fb4355916511f222cc47b87a70c12032c3a786590a5a37245de87a50a1e38dc66f962d0b7616f46c589651af91e9665c90e31b0519663d280cb1b9219640658bbc8f4b032c62682ef280637248b288f911661e943ef8371131201643d582c92cad1f7e1c393868f5704e48b288f70f4e23c48c388930526092466f930f2a2235b23d2d1c71b051aae0ef86aa8a5b0bbc1ee852d2da11aae30480cb22ca23c4449806f0d5623bc86588f70f4e099c1da899d1342345a355cd7316fa15dc57e4659938a2c4a318c0cb1b91182602986090d564424065872f18fe18c41bd86590cf624ba355c6092212032c5c98c7f06f60e0c5de867b162519668b288f10e5e02e463f8b6514a62554585463197161f9c5c6460f88061872304c1df22ca23cc47880cb18ba1c9c54c80b928065cd409c8a530c1238945858ffd171518267b98b1282c3058472c40ab81f202aa2c6c12d16da5f7c674455581de20e221dc23b068d0f3638f935a86070bd41cd944713b22bba106c1c30679082617b820c833f1d2c8c089d904c609848728f29041203bc80595a50ade3a220a4c68d2cc904ce364829a819704cca7e80651642171411680cb08fe01ba065c13300320bb4032968f29fa17141168b210436032c346874b26d9032e099806500324d84a7e85c5045a46dc590406582661b240329565045a1c84186819f02920f342d8855502661b240329565045a1c841868607033e05241e685a100a6459447c88b311e2461c44997dd02721d3c31b814b0c0a1c642fc871f087650ec065838707823c1c14d82950b7602ec1b580dd1895032e18183710e7a163402c80cb24ae0b247d88d7b238e355221dc8730876514c8b643cd879a04fc14d8cff06e1155609981490a8f1b24611443b90e633343558bfc865b1d3c18ec78d25ed052609980652aca014c8b288f10ffa1d3c11686050c121c84186843b033e04e436486370296450438c871f063a0cb40bb8989024e016492b8299059252f41a381491f62196457d8ae12c222a82196c74f06e20e1c1938f070b76032c2c1431d82660194ab280530e9e08b4302819f0c121c8418686c9228218dc0a587190e3e0c741c38f070b7632544c48127297a43ba18ec3470aee26020cfc0530e9e04cc03286c90c6e08b438f87190c0a052c390830d0c12067cbc4805912022624307822f0e5e1d5447c88b3024a0cb42dd80cb06390cb65bf85dc863b1d3c0998065045a1c8438c86050c120c340cf86c92f1201644c4860f045e160a0cfc6c922820c3421d819f0c1e0c741a38125028e016492b8b530531067e9d0920d2851019609994fd00a60fd4032806f185e1054208840d14c21e6409c8989033e0dc405c83870a8d067e099806500de2dbc3648415082215ccbc492a704c901963a783f500a65bf409c8061033e0bbc88b8065028e262419683710c0a0e1c8b288f111263c1c8b685bb10e6152c2d095c68a8f459447888930a9621cc8b6432d80c22624ba68b3c833f1d3c09996fd00c21b240cf87210e3218145928609024a049c00c91410c1e0d1c18ed3092e824cc440c419f8e9e04ccc26819f0d1a5bf421d97970e96316a0cfc133309a1d3c23f869a8267067c3a7805302664bcc17791172806171418e86330c6a1ac436385470d1a01bcb25806f22ca23c44498555065a16a45e38bf11be23ec22aac06f0aa9151e0cf813325e6171418e86350d8e014c33d81df222e500c177874f2c96459447888f711261e9c318832d0b522e2c5f78ae3178d0cb6565832914910c76099819f063a19ec97985c52806050c177832d0d1a28d42a381df00c9151e015823b13ba3caa196c74f02660c741fa940302720bbc029806f2c96519c29795b91b8e155218ec3f5033e04cca018139222e4bcc2e287ab00a60c748b288f111260cb420687a50a8e14bc0ff8a488f4b067c02994030c6321cc8b6838703463742196c74f033e04cc97985c50c620bbcb2f8e5a863b067c0998d1b00c904ce02981330c0a0c7417697dd26c21d2c186832d0c6a1ac4363916511e2224c2aa87a5159515565fe8bc92cd22e32196c3f5063a0bb4186813902665f74029832d0a5e519a196d5b918420cb218ec133063a599400c868d00dd0c762aa8133033e014c00c806f27562de43ba830d0272050c2aa8b79140652041fa916511e220f44498b230a8e152c29885a923622fa2099c74f1476067c029813305da5f741868139063a16e436386312f0a171218ec31d0f4a585c8b288f70f4e23c48c388930a961514b9a8711189e048c97f8c3a8f4b5d6c2d48bf1166e2f1a099c19f0e9e15542e286310265171639086070c124d02099ca3b033e15546dc80530f4a))) (q (ReplayFast.packedGroup 6 0x3b0cae1859685b31b8cc2988e91a922e2458482d917ad327e5ce815317953276033806d1c21325677b8ee49923007c17c932498ff070c56b427b8b6609ea56ac71b15a931ee7ed84ef1fc12a46013916c8ac7158c5484c6f8e1a5f3a0b0d16100be08740b08a6898bb4f84908829698b715ec34b8764989b1a2c3b24c4b859e2e4a623d1e921d5311655282cf15552fbe110936097d31d1c1bb43cd8e320f325bfc259041114962d4852496fb1b545f74b7ba9c65ce41b74b79816a013a0b0c71f0c0e05825b8c6911ed905863a68a5b02c200e24aec5b112b92b8e3a68ae296db16ac0744b6b8e8e1e1c3b243eba8b6603c22583eb0b2d174eb1685d329712d9e3a888f70f4e2baa5b2c60127b12d862ea943129712d4e35f86b3172d103e207841714b5136654684d8969b524434a8f2f05ba2d1a5a4cbd507022c625a3c6e3168d2a863a58aa0968f36448244b4596320df45e14b418e523faa59bcd790b463622595cc110b462ffa590d27b07a50dde1768b2122c20ddc10c9360845331ec11492e0849b1d1c2bd936122c20bb456981990e4a3b8c1f783e5087a08f4882824d07e52c9639b873918092c8e5e485a317992c861768afd15f60c2c3fc8b05ae7a45c4a68834101d6059a57ec2ed26c245840a2814325465cf257dcd9506ef0ddcb9c8af99e5a5cf21bbc341067e0ddc014420d841a2b6257acaaf08062ac2573c55f263d2936b7f858083431b743b581a128a62932181d5dd0e9a0c0a571c2f92f012b8619e847d224a069414b4ad9add2591a56bd74f04f52b5638f87231dc52b46aa585489597393ca1146158d761852516c6d52a0d136e8878a2d09b52a86aef81252e7928ee04f809b052d19569ce929287f31d2c17694c11f4204acaef83410caa196c1fc49dd816a104c85e49d5a2e20d0a4e2c23b2e7926feba09125067d26f62d48d1293430e6c71749738b7202cc9c24833862e0062318d21725c90c5e029812d03be18c4108820f22ca23c445d95b5062d18c6096863100de629c1e783d11286401c10c821f013e4a5c3fec40b0fcf1264b724631825a077c31847358cea11dc33646318c2231d4096867b22ca23c441e849f00de11441da8b2311e21cd431889732a4a2f02318c5a30c62303a39ac8ef219623dc3d38b9712ce258c68b45158da6509c28a8ad112251c4e24b84d48dfb48e4064925901051aa60788a432ca5175eada943d198104b609680188b1b42243218fe8825b014c09643c5891a579a148c05b061904b60968291078a459447b86cb123d0f16148812d0b1a4bcc03786cb0b624bdc2eb87d5283a104c5a08387078a3c1cba385bb3086051a2ebd2f305de01bc28d852114ca63148ad458d825a0a4458b92bf16f6459447893b317810a468b2872f025a127c3088c75052201bc228858d0bae342ca26916511ee1e9c36986fd09ca1cbc47790cb284e06fcb2b82a301fe23c48c393cb293e1ca431894cd0b4e21fcbef89bf0fa118c6397949f22ca23dc3d388f1230e1b4ca2696570dfa533407f84e510ae4b5a2ebcb970b1b459447888bb0b1a17f416995b48b1b0a443088c7522ca23c41c1983917f90b4e39782d285230a448b28b1709531cbc68542d38da61f82148d16511e220f45828291162e053c5814291965a438c58d412d8d0a0344107812d0ed647bc3b686110952087c10c829105a61ca4397916521c223c447c85f90bfa16344598a591ab6358c1778d21288a3552096c61101a2083c16985d7025a3b422ebc6111b9112a6342861105220b4c254412d81a2083c93b812c89532c2c5b38b8b27aa3402148c05301a2083c360916511e222ec30e840311f222cc169872f052217f42fc84a9043e08648f78a6d1aee2dd46b789c519e60bbc6908d690b7a38da254c0d105a6083c36087270e5e459414888f10bfa2dc2169c68505a603441078dc90e5e438438885fd1aa22db43548af485a7006402984a90e6a1b04068820f23de0a443a885f90e2617f447888bb0c3a100c9f98ed10bae087c10c88ef10661cd46bb8b7514da0df467982ef1a42308c143836f070e0b4c18d45d7988e2dd2254c0d1041e1b043979165052223c42fe88bb0c3a100c65741a1a87a4d7c45c40d1819603445f680d101962dac0d0805309525cd41c08b128343084400c82ed00a612a406880cb0ed61ac43b486b718ba2df48b2830d11e223ec09c87fd10aa26f42eb81a0895308440658bcf01a3034431882111342009c9f384a90702459439789d489531cbc4ee916481a318c43f3863113421dac013821122ca034447888f70bfa22ec8c387a70952545a3f3c3811342009c1088a3b0fce2a6639790de8fcf1f9c5ba40d19a322d5c0688ae094771f9c5a34549880615224eecd0b1a2127566858b6c8c632684318802701725cd24d0c211003125ee09c8c8e8c8f115c32349558b6627524a7c021129d24be176948a8cb3073c32c42098c1a0822480c221164120e639593528fd71c8c73747e18d723bca0afc2f902bd1a8635e86a084a7027412947ab8e5246321b0c37906c1039635d80e48f4b4bcc65346a98b56401232ccff52ffd182639c91c08a5b0bdc6fe43c1a806445c17793cf07821e92108c0530cb2032c108852d03be18248b288f11176545c2fe8dc911de432c47b87a7230e1cbc8849735135e509c25483551769) (q (ReplayFast.packedGroup 6 0x4324a0f8bf8885741ec2158f4a9977280caa24cb9871a2e7a1d8c2ef076132d62de95a3263932be38f8721026d329667b8ca51bb218f46f24ca588ca118c7ad4ca38b4e176a650c09726750d7e1af8843123658844824c4d8e86313263cd56f1c81312e11080ca96fb0d2c0094afb95f645825a7c39312092bce02991bc95bf1acc02996569583004c3b24a4788b62582520cc4b179d10ee391871b087528762a783be942b36bc748845b1d2925864b0807c93bf399c18a8e84932f01bc1a8499197aa0e2c5e149258542285246fc1f11ea661ea433c67b04c120ee65885a319791e7e35a8729222658fc42283f5041e232c6414793985e01ba292c5310a491be610796fc8c0f16f42d196ba883b09a4af08a2687ef016c983822687d7194ca57431f8c62238a180c06f178909a627084a1120d08de3ed88630aa613bcc6182e0832b54fc95e947b0dd505fe12b93ce802701bc1a880130e860654134931902fe1814345823705fe0fdc30387250ee61e1c8b994972c6d08de345899082ff0654037835104d24c64009831f05fe0c040bf87430f3e181c306860b0e3e01bc11b85511582291c0778d971a3e44f4337417f8b0201bc1d5835100261d0c18f82ff14aa0c043f1819504d21e1c1fb871f0be605fc1f5923d083905fe0b4817f02d50fae037871f0b6e1d0c1f58b5f260224940bb8b9f178a20ec5d943eb80de330c1d583ea873f0a3416e431f832a01bc1a880130e860c34391872106024e5c56f839f00de0654a019033061a0c042c0831f247a17cc20eca4113be387c22f8e1a873f09a4037835100260654a01830d06021d849cb8425063e1074c538793155a2e7c5e28bdb073e2e2220ec06f2806330c18682f302d20faa180c06f262509a603783510ec6004c3b0830107ee181413443f785fe1d0c46f86070df228fc0778d9684d30c0417f806f06a2004c3a18a5506020bfc037835100261d0c1348d271b2d09a6009806f06a21d0c3b1876106020bfc37c85810fc60fdc3cf866f2472347c9e7913d050e2d7c3bb85ef1b9216844748f0d04d10fde2c0806f083a265c6618a1d07ee2d7c3fc8af287ef3c34037899707ee219a20ec7e300de107256fc3e11f3258ac077953a946701bc0f349cd8b4e41e2180c301002601bc1a8876300de349c6c986e91a9d26463a1879118f2324c11f82c301de3e64a6948678bda4f4493345eb971e0b3c5e54105809e0a54082933086030c340cac06f06a2004c18083050bd61d8c0a2874310ce273439292c7248e1604b32874310ce27340ca8fb3296a0b0c8f4419580de1d0c4338e5713222b1c4e68195296a2b7c16192590dd228cc26a4195a21e365c9c9819495bf1d0c4e698132dde52d416186cd052649643748a33834e06524e6c71f15a60384a9d4991856a077417148678c0e62ac56946078e4a4b1cb1545eb860a0c04037835100261d8c3b0899116c62dbc56785810c0e2b7c98885e10bd62734519874316de2b3c98889cd10ce165a56fcacf23aa01bc4748d27088d26461828caf2cc9181e2c0813900de26445af860693230fdc786806f132209a256ec0ef24c5287656f8d071a062d3c68286bb0a0d004ec55801290cf54c4ae1441d875648f450e43eb955a2e7c5ed8a7f02a63d32134cb09173e40345e24013802601bc1a8826907d6219c0318add05fe08643b0875b314e1072433c26900260fac037835110ce0c343918d670ec21ddc2c08419097a1794b71486786021d6c56343eb84d2004c34b806f06a20fac3f182ff10ce1d6c47388e916db17cc644486784d2004c1f5806f041e219a578d2332ea9219e5ef8b9f178a2f841c697e287d71a5c81988670b0216dc1f58c8690cf01bc1a8886716da500c66183ab0b022d7c3718d4915e12db6433806f0602068c2c0821b03ae1b8c6a4942519860eac578ca7f2109219e556806f05ba2bc418682f302d2219a578caad00de0b74c00886797121a5c5cf8bc517b6219c16796b08ca32f149308be084d3004c037835104d2194403182ff0eb64c92328c01315e2219c1348ed52ea21a5c0378b630ca12d7e3c390da8ca3500c32881e68e83007c7034651875617cc3a08ca50ca12bc60378b09173e2f145f08381071a49821d8c36f056e0ec2134d033002601bc1a8876104d21a5c2c0806f190e349c226426980de3c342c08af121b60fdc1344af1955a2d7c30349a5952616ac558486f8e521cac5fc4607934a608c5848bd916da2f6a16ccba702a63002134cdc916122e7c5e28be10702523a009c2d91daa5d44037835100261d8c3b0875b12024b44b2f912d025e1b8c57894030756098c1348ca310e621bc30385310a4a2df2644d53f2a31004e16c806f06a21d8c3b08caf03c20b6403783510ec232bc3ad87630b02004c11282ff1b5a4db2009c06f0dc63b54ba883f52806324c1d5826304d2328443d9245002632243258817027a3c2a650c873194214c4303426987560b743718d4919862e247e0901704d240e2657d7971b5a1602653c0d9273532969228013027a192a651d23d10f532864398b1f16a6503c2d586d3162d181e3698c0685b30b6403783510ec61d843ad879105fe16043c8821d044a39b431198a885b301bc1a8830505b21d8c6dc42d9860a4754180806f06a21d8c3ad86370c66611447387750d921c7c30382dd05b2) (ReplayFast.packedGroup 6 0x3b740948061028e076c17782ed07511cb67eb80d501ba036c5088fd30546040c74281091bde00f404982d701e6159479381bb24a5195e8808dee8ba704240818e8502223f7c32b8fdb0f020b5c06e80db01aa37bc5088fd30e5a174c485885b1fb220ec7ee8fb90a9a49fa42dc0d501ba036c5088fd302223f7c27185bb05ae03cc1eb885b25c925ce2a692fa90b700f43d887b90f7a216c44688e30152102428c82771399242e7e98fad0e7e485c3e1483b87c611fc31595f08e5b127c3c081031d0a04447ef84a31fba12acc028fd88caf1cb43c081111fbe0374207856108ee195ca2d478181ba043c7e9831f1fb6174c23b876707d61134a5391188ecf11dc2b3855d1e35174e0888fdf081f1bec7f1431f81b2036c06e81111fbe3f845028e85081e3f742e980d901b603740888fdf140a3a140878fd3063e099c13a826d1f5a3f4491485a0863f036406d80dd140a3a140848def05ae0c7a207c1111fbe043c7e980d901b603745028e85021237bc27283db0946103c96787bb10ae123a207c0db081d174e24f84ab0ba51cfe6f78b1d1f59174eb198fd88a831ecc972440f84ce09d41368fad279a3f4216bc1111fbe0b5c7f184650a810b5e207811101ba174c329810905ad174e2e9872d821e3f4a38bc77d1fad174e0888fdf0b431bd47f24541821237ba207c45102223f7c54a8fdb08a65d447ec43ad94e63f421b2d2291fa10d7e2b28f2685af37bc7ef8a9508c24d5c7ec4255a2ea5da48b842298bfa02dcc4685090451053e3d28a4907ba0e1c2dd8540820338c408082670cf6053c3b4876d04aa2c8c16b82cf0716092c369835f0e1e55c2173c68b081d09ee39f838d0daa55c20a7d109075a0d940a7874b0b423a04718810104ce0d24176916115a6546c57e414f84f60c5c17383ad029e3c521d6c3ad06c90b9e13d831706ca0b9c1d6ca0300dd0b9e36982e686cb38c408082670cf609ec1b28255075a49f21b2cb331c620404133867b04f6009c080876904aa49f4398875111e223dc47791870f4e432c48585d3181d053e718810104ce19ec564839304f61e0448982e7107a053a13dcb2b22121684a1686c7069e330c39682d70202092c037911b197e1684718942d0d8e1d9c599927d16a20ba436882390e7e0d94465871702ee14bc0ea827a8e5b38c408082670cf6095228ac6d30ed21db41af42e79b1e360a16bcc0f0b462ff212acbbb0b462eda080ce3104aa0404c3e910918ee1b2cab5834905ae1c7c39087191aae44444df83d1200d0b5e2d08e3118ee4424740851505ae03bc07693a5092e334c2bf42d78b4238c40808c7722121b2c12a83491d0261f437e86350a2a0b5c24c872d10761d347928a771aae35fc4b99007224a52fc88682e7199920ee365987d03aa0f249b58c7f15c209ea396c6cb2ad602dc29b859503620f241e791a7075d0b5e2d08e8104aa31dc88481011c620b5c38d87230a7e5f748848c771c6225fcb7242d7adca020c740987d0b2e5bcc2e78d7f0e9a546c803894329ae4d0c03180db188630ca12ac51502021db4396831710761cec59b82d7186e0e4c12a817723da210c48d942685af38c40c482558b423a04718910918ee02dc08081db0362075462489f101de0b5c957900704aa2b1624c807493e312544f880828e5b0404718910918ee18d428a85a10eda316c78a80530e5e1d4447888ef107a432c5628ac91c6231dc0c4810103b631242dd9153070e0dcc396825709292b265648cee989314542d0942b0b052b16365984b04924dac80349bd8dc641f228ac51518ed25761a7911b00dd1456884895d020338c40808515189231ac6ae8c71137a29241c38f070b760f724dec1010a2a31246358c7311de432c4de8d5d158a3314397838b284d31ce8b28d5c98e331ac08080191ab931ae08085150d9624cc7184c5b9aea168c6c24c499c62014c6ae86cb126530de67a85a319f930ce73097050071145608085151c6219ec6198c4907161f9c68e8a910da630da3f3c311003115060138f068a2b31ac2d18c72820331dc718910919b6040428a85a317f1145666d8c0a8203316c71891090b423a043f387a50ed21d9c3b6923d0a2a168c5dd82e90e76303c2fe86d3284e0d7c48982491176391c49385410201145671891090b423a043f387a5247a316c05b97530d961da43b68bb70e760ba437e8bfd0da614541af86770cf2092493e8927200e1d0c10f91f72525316e71891090b423a043f38b339746168c5d347e7816e5d4c3a38e5505da0d2c10c8df70fce06624decd0d137a343a562cb33158a3392599c5a3166524162fe87690eda4a4438789048dfb316c15c86fc98b7250c8cb9006986f31c42d18c68986730cc2d18c3680cb27a4032440f8d8e1d1c1158a030c0a105c20787251cda4bf493443778e8e0d2c62d837699c3349c6c98827254a04da66ec6b327b10d1652d834499b718d4110821a8c6b18d405080d501c6077c04196e5082214aa31ac6c90442171431a841100de086a66bc6bf292a5a6c86e4b358aa20bbc0c29761166a1aaa66acd9f30c1334e5218082999b524483e4cc9a24a0bb4bf083492fba07f44df97410e9a4562663c39b288e331c3a697e10692538c8ac4cc7a88e0bd41cd834929c60cfa661c34b0e8e01bc65f911b06ed32fe2bd806e997b302c60185bd182a)))) (q (q (ReplayFast.packedGroup 6 0x6c7ec945d003a11dc7f18ad526f20bda00ec461221e4c9c5ed8fdd0a063f842de841c8037003406c83e100363b740b78f27038615a4a2e846d02d62b54b148ed51fca44643788fe280370f8447f81a922f6133c26884bb01da11b47cc81091cbe157448680e6801b00747ec80571e4e003406f80ed023e37bc0b78edd00c2006c1f0846d1f32397c89084490aba181443e401b9d0a00340e08f6f038e3f847ed811f0a122a5402b8f270aa6006c7ee801d1fb237bc0b78edd00c204740e28fd703f2037c1b480ed00d203e40b2819103aa1e740388fd082cb051c567812b2a9d047e00e8fd9013f036487f401b894649fa006c01d1fb207e402b8f2700d23a1407c80d9220237bc0b78edd00c24cfc7eb801b03c65d5408f8191035617942fa8f6f0eee3f8408e84e5001a1e747ee8fd107c60acc1418a3d04c1006e00e8fd903f2015c79391011bde05bc76e8061003617b40ef936b028e4cb4316828d0ff1006e0fc83d100ae3c9c06c801d1fb244046f7816f1dba4cfc7eb81bb00d23a1407c81e50322068ca258f6f023a006c7f084e50f3a3f44159828310cd006e07c809301b23aec7ed84e30f3a3f44159801b092a3f947ee82b1234a522202bc01d1fb2015c13a8def04ba027c2c281c302ce00d400f816b0eb24a6430f841e813f07e402b82751bde05942848a951d0a070c0b3802d06d203647f1809f1fba0f9417bc6f11fc909d60e18167003e0cca12ec45102ca015c74281f90386059c016836902d600747ec80d908fe3f8c013809f1fba0f9431f866f183615f47fb8ad8813f128c04f416580ae469c76e8e852e9e3dbc0c981c302ce045400e8fd908da4c6c8878fe1001a3f7202bc5691d0a070c02b81f902ca00b41b480f91fb601b40e191991dba01149d38f6f0326059408a8035003e00cc13a8fd7036e1e747e882b3147a097213ac1c302ca00b41e389851415015e0fc933f068a3a1400e8fd903f209d41b281911dba0114571854d03863cc417b945d1fc662ac06c8fdb08b261cc7ee8a8d00ae37bc80c863f07cb0ae428092a4868b3a1400e8fd903f209d41b281911dba01142a680f90126142406c84831bde019c2b4855f0aca3f6c54a8fe118f661cc7ee80a107c60f9499f8fd7068a06fc154806310ea09c4a4243e583223a1476e80450e9a0acca6b83e507ce0f1c1b5919087cf3f5c71781bf04b90f9615981911d0a3b740228f6f036206e42db8ff71fae38bc12e436583860364bf081e284eb00747ec81f9315609d41adc3e507ce5cb213ac061267e0d120fcc0d9003a3f6487f8def0a1209d479381c303f211442328a951fc60f84a2e8569089605ac56a911883f307e40c88e8501b200747ec90ff1bde00f47e9835b1f5a4aa490b98fa86b707e40c88e8501b200747ec90ff1bde3f4c03183651fba02841f192e50f621ef4917835b1fa10d9613a8f2703863a1406c801d1fb243fc6f784a309c2027a13ac1f903223a1406c801d1fb243fc6f7803d1fa603e40b78edd00c209d47f198ab08ca63ec3d887bd255252249178fad1fba3f441f1835b83fa4a5a13ac2751fa6198c2d0427588fe37bc74285091fb62a5413a8e5f0d2e0f8c31c8d991fb909d67e98e850c56189c7d6829b1ce107e606c801d1fb243fc6f78fd31d0a1bd437d8fe51fc6198c7ed847f03f23c9c0b78edd2f2e2d8c24f862b121507e623f80d9038601bc0f1409f807a63ec3d887bd01f202a4850819124f1007606c801d08a211840468dee803b3a1425583f50a1200740fc8275267e027a13acdef04ea099c318938e84eb4cfc7eb83691bde019c07c809301b209d40c88fc90f76215c1ad4275a67e3f5c1b48def00ce12ac07c809301b209d4444888710ee0d6e16f829d05660ae443a807b1fa23f940db8fe123a63dbc2c98fdc84eb241c2e88a8a813f3f5c04e809f014259047b78fd109aa0d6c50741f9803a37bc7e98e850a82015625587bf11c61f0c37a826704da3eb41b28fe4803b3a1425580490666007400f80551f5a174c7f1861304ea10947e987c303f21efc00b97ba884b1e042558049084a0f5c90a84090c7e216462088631fc24bec2a9854d0fe73ce479345d381b2555a1b4c4e709ca3f946208fe086670364881431fa7023f7a16bd29d1d0909d606c808c84bb024c12e983b04ce3f9405382b12349063e1eb842f10da1ee497241098e421c7459e40d981b2174c39181111fbe04240c78f6f0b321dd42d881031d0a064c76e810f1fa60b5c02f80611f5a0a6c7ec827509562e2a16bc5d30212063c7b781031d0a064c76e81910e421c747da418f8ba604240c88ca6821304447ef80d91fc2174c16b80f302063a140498109021e37bc7e98067007a0c7c7ed833328ba3c9c3f9982f1ede0da40c780a71fae34ec3dd47f38a821fca0c7c10f1fa604246f785d305ae063c1b481a311fa05bc76e433381b20c7c7ed8fe10ba606e40de81bf1ede3c9c7eb833328bd20ee25596cf1f911e0623c8fda8e5b12048ea40d981b203747dc43698ba61c8438e872301b6099c136836881b304242a680d91fb204447ef8def0ac23f6c1b6c04307ae250206cc1111fbe03642718ebb1fb50da61b68fd081b315342e981111fbe1cb42b085651fb63c9c06c91011bde410c88e85e5246a3dbc0c7836903b6400a06cd1010ba6036406d8def02de) (q (ReplayFast.packedGroup 6 0x37bc00592888187036424f84ab01763a12008cfdf000e114400580d900223f64030848108da37bc7ed80c32566051c87e8fe1022a3c9c2a982cd05c1030ec558fdf1bde03f4005819103523a1401e92ef0f621ef40549489093e3f741f18a6f2a59004600880bfa2d637ba008c00b01b2019c07e986f0f5e1f6c3f78011256607947f081b3038607040e284e51e4e3dbc7eb811d233e01c6417839102f900460058191035202fa003c00b01b2001c7ec97951bde16042a680111fbe61bc3d788630fb64bec7ed85691e4e48d47b781a306b9004603885810a9a001c7ec80d92f2a37bc0218d431fb600443d7886326564b2c63d401180160042038c0d92f2a01c205fcf631d0901c60038fd901b201c44e58d431fbd001e2c0872d000e002c2918ae91fbd001e2a680d301863f6c0058def000e3f7c26484b5098e3a147ee801d08ba3f8c2c480610eba56ba003c00b01863f6c2a69043223a03f422d84e301a60184003814710da06a43dc92ef1d09001e24f80c31fb6018400580d92f8210bc7ee8007282a01f474287b1017e1ef47b780a9246a064487e8f2681a716043a080c31fb6162400580d90e8a5e54b768def0c3e3f8c22e8aac8187018493983e10836127c0618f6f01a6033401981150252049479381090c0a5234b7687430afd04260da83e100165084225844925d63f742a680ef09be48d43ee87f110ee05f4249835304ca25da083c12b02520f8430f91192dda159c22540cdaa120184066927281a701841f0841b24e616e4c4f806124e60f8453740cd87c229844f4830681870184939809d024e0f845378061028d02fe0d1806f220d02ce90c8dee80e3036422984611fb6003c6f7405181b213d4294401da51a4bba008d2ef00fa3a1407d93711fa5003627b95188017002c74280111bde00347ef80d90be600740f292b303863f84793805108a211c423d8fdb18f63f642a9818e80a300347ef85f3146600760068fdf0be6002c74280111bde00f407a80d903220074644852b0a4603bc26f84f709ea13ec24f85b91fb63f747f280a907b61efc3dd91c310ae034c2488fe312ee219c31a8aa2803b00347ef847b1fb211c47ed83d7090a3f8c22881910be6002c74280111bde4b940058e85002237bc01e80f5001a3f7c06c87af0f62218c3de946101523f9424f84fb0a510046006831e801700347ef801100a202cc005910b1bdd002e0068fdf00a212e47ee84cd093e007400881a51ede06a476e8119035a06440b78f2725e207e40b283c926d63f847eb8fd309d60a8c07d800a80a300740068fdf0a4600440d681a91dba01446f7816f1e4e00740068fdf25e205947f081c3013601c406483c70e2e3f92038c00d1fbe00440d48edd00a237bc92e8fdb08f63f641eb84851fc611440d6816f1e4e00740b28c7b034a3dbc0fc81c3007e025408c809b1fa603eca3792532b060a74698863e80a3003494f8fde803b003400dc5f31fbd00460068fdf01b21f3494e8def00ce00347ef81071fb206cc0e081c7038a070c7b78fe11fae3c9c04a816f1dba4dc447f8fd3093e12e407d82a31fba0f6427587c9135100360068011253a37ba008c011003a03644ca8011003a00340e281c302123c9c0f3816f25560a2c76e4011803a006c7ed84e3001a142406c80110ba204240f1805100e237bc54a80c3017e036400e80110212078c03880c3019a1e2c1da800d00a2006c7ed826709764c1c1478fd3105a1cfa084c00d253a070c793800d1bde05bc2fa8edd11fe436c8bd40718022174400e801b1fb6138c006850901b207640288def152a03f403880bfa2f602fcaf48edd093e007c02e816f0a323f64793888b07ae059c8e1854d085d01c606c800d003a00440ec80511bde03f43c583b500363f6c271806d260e12ec7d68289051e0422028c05116ba202a008c00d253a006c7ed80d9003a07940e18f27038e3f842a981c11ede02540e28fd70366448c0f38abf09c601b400685091bde2a5407e816f1dba0a2c7e986f505463f948e286eb2386004200ec01b1fb6138c036800d0a1203640c881a9034a06b476e8f6f023200746f78a9502de00fc79381c300e207ac0fc811f1fb20f5c12e8261085e15340b5820d0b050986432817b8fe205ea12ec03f0cb215344a04165838605920fcc1c303723f840b2d2270aca04c456b411f876a37bc07e8095023e0f249b58fd71fa60a8cca6411f80ba036492d84d11f5a537c172828902133f4cc0c8fd080e3003400e8def01fa06947b781ad00363f6c271806d01b217942fa8fe10eee06e40388fd900ba496c26882e5017a1cfc7e982890f6651647e84071801a06947b781a91dba00746f785e51fc206e42e8816f1e4e070c01f801b0a122a5408c80951fb60f5c07e84e324a64284a37829d0942560c5028fdd00af140436b8fe4803b4a74006401b801a4a74006850901b237bc00d801d1dba23fc0d4917b0d9601c402b84c10eee17d45194071801a007476e8059035243f4006801d1dba23fc8bd86cb035237bc00d8fd90086142406c8f27256611dc7f08fe3037a015c26084bb038207147b78fd7012a01c4073c6fb1fa501c614082a932cd015e8bd8059035223fc95d88f5239a4cb200ecdef00363f640b78f27038615a479c8035003a11dc7f1805732960bda02bcdef02de3c9c0e1856902d6) (ReplayFast.packedGroup 6 0x487c5234121a202034e7ef8fd91f921efc3eb91c30016001c76e80450282001c76e811702323c9c7b78f232e9e25cc7ed40cd88da443a047c0071dba002c2a6856931023c9a03dcdef1f5a002c49e8fd280ef036425f8f1d01420f8c0cc94de802b1534050800b01b2024c03d845108da120423d847f1fb637bc64e8fdf1fc603f497784e30f5e218c2178435002a18fc09085011e4e15947f08077254901ee2a680071dba002c03d80cd30b615a47f08f27037a5d0c88e87b525de195a03dc07b1fbe13d425a922280f701ec0478dee80f703e40698fdb09c6001c76e80450a9a002c821807d0fea1ebc431842f002a048479385651fc201ec7b781b92a7901ee2a68fdb01a603e400580071dba011403e84e30f5e218c217801502423c9c0e485651fc201b404980a101b204a428080f100ef01dc14e807b1fad04a67ed800b000e3b7402280f900fa1ebc03680931fca04a47eb82b100f504a699f86f51fa504860059043223a48d41708f6f0213164c7f0408f81b2023a069c50922022a52066c0cd08a203647f08109011e034a084c45109fa443c06c81090242142c7ef41218a9a001c76e800b01b213942b48f27084e144c0838e85034a3c72084c451221e153427e80d9096a12fc7ef8e8501f213940838f27011e0142083c093000e3b7400580d9022e06f48d5829d104d034e6f780cd08a2443c2a680071dba00fc0058f6f01a6127c25a84bf1fbe014474280f91e4e064c0c780a881a750841f1910f01b25b6ca15924f083610643ba8fdf00c660540658558819b1144c2d40c3800e3b747b781931bde002c06c8fd91ec63f7c27a80bf8be614a2055c0230939004600883e11fbe11b422380ed017e02ac7f140bf80224b647ef83e108da443c7ee80bf2c523f9476a844701de036437a8fd30186033420c80cb0d1628e2066c5b50c8a136a061c3e100ba51c420d85b526d60b8a05fc49f0946106c02e8e84815762ac06c86fb0de23f4c0908fe480233f642e88fdf01b217947f084e5002237bc01ec47901190046005986f00221ee47ee888d31be241a00dc02715790046c37924304d1003e0a3805f222d001e0078007017e030c01e80111fb201841f080cd24e65e4c09485b50d8e136cc498605291900460038011003501560058aac802300f405f80d9243237bc00884e509c23f84c2d8fdc807b02ac06c92191bde030c742803d01ea02fc005845108e211dc236807d1fbe3f8c7ec87b300aa1bc47e993451fc902ae0618e85017e036490c8def0016099c0698fdf0156114423694eb09563f62055c0ab1fba034c7ef80bf01b2003c90c8def30b63f8427280111fb201849398221265902ae0698fdf04ce0364003800f243237bc0618e85007a02fc2e884e10156004422884651fb23f8c03080cd020e49ca069c0d9000e02fc27b8471066a17ba061c0d9000e003cb0a80bb0d96030c2f78fde8187001c06c800f017616d4b0a92191bde030c7ec801109ca3f842f190fa8187030c06c800f0176127c02c80bf07c211b4066841f0066045409281271e4e3dbc0848107248d030e00380d9001e02ec2da96150bea4c1a05fc0d9000e48646f785d11fb602fc0618fdf152a138c07e8157093e1464069888a82af00447ec80fd001e001c2e8800b01b23c74bc98e8507c64bbc7ee87b9094651ca061c5f3000d02fe7ed80070036001c0078acf08a2036490c8def0ba2138c07e80111fb2018423f8fe301a6222c28c86fb093e1bc47e984211fca0ae400bc9e705bd004600780070ba2002c061986f2486241a007c00f03523a12007c0111bde00f40078fd900c20644003800b0346075c0ef8f6f002e3c9c96291a70be60d6c02880b3093e513a028c5691529005e2f9811d036a37bc07a80670126002c7ef80171fc601443ed804902ae138c270854d1fb63f74237910e80a33f7c6f7803d01ea002c3dd87af291202a49778fdd093e114454a83e3289e443a024c1b500161f6c3f78875233e51fc14e839106220d4c1d48fd6802f06d4005846525de1ebc3f7982e8023003c3968fd8801f003c07a80be801f064400385d101b20044243800f2f2a3f7c7ed845109c620ea008c191001637bc7b1801a800f002c0038451002207ac7ec81af002e0644028849f09723a1402480b3090e37ba059d2ef01ea4d2a028c01100a206ba00bc1af0022036400b84b90175005e06c80b3002e001c2428010802f001c7428011035e13d400b81f9003e00cc0038451001607ac00881af09ea0364294820d093e12dc7e994eb04da099c7e88227157e5102106c00708a2002c00881af09ea0364294849f29d6099c54540179fc6005c74241f988a23a1400592ef0f621ef406c8fad0a52127ca7587c304ce09c47e9924b1435005e003845100164bbc3d8880701ea07ac7ec8049028e017c7d68a930c26085c10a80a5002e558a0d7c1eb1fb20044003845101b23f740fc8125119a37bc2428fe3035e051c02c805f041a3a120d7c1eb1fb203640fc88cd1bde010c7ee800708a2002c0c881af1d0a4bbc07a84a7269506be0fc8125244e00440d781a70b3507e679381f91fb908367d686131ff507e60f58fd90022001c005848708e237bc7ed84e90fa6004400384711fb615342a98fe109f25b9a040cdef001602020f5c01108f6001a0ecc4f92b29063e9d6923481a7))) (q (q (ReplayFast.packedGroup 6 0x4b24517897717c500f67f1801d1bde00242328bdb007a15a4793403d801600746f78fe308ca001c76e803f01fa01f43d787db0f661424c55800901b25d0c91a81bd1ede3f8428180b3104d007601e800980124e04004804903863f6c6f7801d08ba272c7f185f323b219cc7f28045098a131c0b283c90b1501160048def003a3f6c22e8fe30be6380200ec0071dba00fc0268191009600547ee8fdb07b6002c00e80c51d0a463c0d2804480130174026819100123a140d681a508a22a543d1808680bb01340c880091d0a3f7c024807701fa017203bc0151fba012c7ed97c110da1ee4026819100123a1402480071dba002cb91805d810a37ba026c049009a070c00392e6809b036402481c303c6001cbf0404b8a9a012400392d31e7101267ed80d91e4e013402485531fc24acc0c8929d1d0a4e0400440499fb600547ee83db09d23c9c024805d086e012c02bc6390dc5012e7ed80151fba0f6c2748f270092017421b804b0fba21dc24886dd1fc9012e00a8fdd1fb63c9c024805d2f8211441ed84e9009a001c76e811700da026400580d902b20b8491a987106223f847b78fd725423eb40258057092221e43cb81f323e23f4202bc0d9013a27ac00a805680bb001c76e8117002a3f741ed84e900160364432886910ee4474248815905c248d4c3883111fc23dbc7eb809d13d6015e8f88976809b3c9c7ed80151fba001c76e800b1bde00fc026805700f65f0202bc04d000e3b746f7803f00923c9c08b80151fba3f6c1ed84e900da02640058451152a11747f186731fca015c7f081bd05c21e6c3ee87e503de21dc4368491086e25dc36f91ab01f603d47e98e85050258d2026cdef00923c9c7ed854d0aa63f840e385e5009a5d6454a404d800e3b7401f80151fba3f6c005834d1fbe03f403e87af10ae4c32024c0071dba3c9c08b80151fba3f6c274800b00923f7c02e8fd9094e3a1494f8def139601dc7f081c70bce0764026932b00f721a4436911d0f7224c4ba1405d9e4e01247ef849f08f64dba024c49f002a3f7425184a11d0a3f6402e9251127e06440d68f6f009203f432b4049836a001c76e8117009205ec3ee4049836a14240038edd022e00547ee8fdb09d201b404c800b05c23f840e391011bde2a5401f807d023e01243d7407188ba3f6c2b4982880af036487c401b8a061784238852a802b036403d8e85002a13d425c80be802b00547ec80a1001603647ef809f010237bc03380fd30de1ebc3f780a900ae3f6c27e980f221e11dc7f1801b1e4e030c0788495104e06cc0e28fe11ede46547eb84e500e1030e06c800b01423f7c04f808100ae3f6c27e980f221e11dc7f1801b1e4e00547ec8def30de1ecc059c0eb1fbe37bc07e806701b202cc7eb81bb01860da450d991b1fa1030e7f180e71fbd02ce7f18fdf058a0bda00dcf39038605ac00d815f074e15f488d900280af002c00a8fd9010237bcc3787af10c61ecc07e8067013e1a9c0598f272e9e070c7b7809500ae06e47f084ff1f71015e27180a101b2471414e805701e102ce271809f0152002c00a8fd9010237bcc3787af0fb61ecc07e806701b20b847f08593092a3dbc14e8095036a4712054c0071dba045408b87f2813f00547ec800b013e1ebcc3780811bdd027e2a680151fb2218c3ed92fb1fb615840478fe081030b5c03dc0151fb2001c76e807b0a9a020404f8fdb27023f7c00480f909564bec27184530322064c8e18f6f1116197c227409f810200f606c803c810301ec2a680a3012600547ec80071dba002c06c8def01ea02040c98f6f013e13f41f485610ad2209c7f08f27053a023c08b81bd223a46ac3da84f323723f948d08fe2813f37bc2a680151fb2001c76e800b1fb6272c4b087af10c61f6c99580cf18f65d0c1af40819bde03d40038edd002a3f64026800b01b2002427a85f30102272c059849f0a510206004807b000e3b7400a8fd9009a49742b0849f1fc202a49d6808e80f700540038edd00f63dbc0c9800927020204228910f1395020600380151dba01ec7b7819300124e046f78fd9009a002c059849f018501ee04980151fb2001c76e800b2e9e3c9c08b85931fc206f403d8c65053a65c47ed8c7b05c2154c3f291ab10da03d407b932b1bde3f4c22a84691fc501eeba78f270b263f840de80071dba045c0348093002a3f64026800b01b23f7c07c807b09ca3f6c27e910f104e114423c829d22fa020203dc45309c601de17085530fca21b49954015800e3b7400580771d0a00540668fdb30423f7c00480f903263dbc8808def152a25843d7974f1e4e08dc0844051898a1062022d3171edd00267ef80091fa6103c0048fd3024237bc069807b00c6001c76e812902323dbc08b8f27001618ac02288fd04ce09b41d6404580a25d3a004c121000e3b7409481171e4e034c0a082670012114454a805107c249c42234009824205041338def01a601ec03180071dba04a408c8f6f013a045c7938009022a3f7c07c80450016036405992ef09461ecc7ee8a8d0b2607f47f08fd109ca0f949b28fe51fae06fc650407b81a6027c03d81419bde001c76e8129022e3c9c08a800b11fa014479c407b84ce028c06c807b295a09c2094cfdf01f2001c76e8045001604846f781291fba4a54a444129824237bc0698fdf01f2001c76e80450146002c00a80cd1fb6) (ReplayFast.packedGroup 6 0x1adc5f2805300de00640b2820f029223c445d95b517be312c0bd965682cb023c5f18be500a6032c5ef872f14fe527a047c06f17ca023c6978b8902f60592047cbc502e62c241c08be51896023c5ef417397ca05cc3658cdb17be20cc013814911ee247c5f1417397122f940bd805302cb1afcb2b8be2811f01bc5f28611150a459447891870d765cd45ec85ab161205945d9808f17c505969cc8bc482af18143458157302a61349da86c717122f5c0b2857917ba2f64287817306010596345874302ae60543b88ac082af2e7c39d815700de08845e2817b17120e34ba541578da62f8a0a4c02722c904863c3834b16d65d1c1fc8376823f33dc0b78f1108c23c02086cf3d1c1605bc77640a3800a500c34e821d0f964bcc1778309132e18840a4400585de00140a181450b66028c0b291b10b09028e002818905de5b44a05814502864bcc0378305225608643d281991cc2043412a8156800b0484037811f003e017c02c8005031e495c06882d507fe2a145a480a3182d001600285370b090016177811f003e003c4cb96830042582402f81650e96016409094670d3a2a14002825f297a0afcad28f670ad219ba002d3cf000a0e1c5cb8b990da6433a08fc11f0186051a08fc24f023e445c4cb81652b7605f20b2d117132e0c440b2417d823e445c4cb824f02424bcc39e898903fe3e7414d87750d965fc204fc09f015e125c1d3411f84ce093c8ea812105de4bcc1a983050442086434e8a851c2e064c8aa82871d5a2b3c01c8e5f13123e8408a8f8f1e9206d40be87f50f82238c08f8a9e83270c1481682ef25e60d4c9e783752022049c14f803904aa001c0fa920f1036203c1188639001226f20c7c6cb12862bfc14d417b8a9e2f120b2d1d505de11cc0908165150a1a6c037817b031e306454c8c12831f01bc090869b02ca2a140bd85570dc60bbc398875111e223bc8c390cb00123f3c0c7945517c5063e398875111ee23148248e3f1ffe0a8402086930c8e0c4a0bdc6e3169a36445a382671f9e38fc7ff89250ab63f2a0b2c69b0c22032c60d8be51b221b8c34090491f9e38fc7ff82a12e29055e17792f302ad043688b81fd05de4bcc0ac81652db2464c3a6869b150a37dc9ba810d0dc602fc5f0416585de1964577415985de2dec19b833b2db226ca0abd7a9029339442c2412185de01bc16e8121222e09fc1ba8141ae8e049c099c189001d04860378add24660bbc9798997021e0482094d37507e504861d3838482272b74919811326ba286cb02411f80de17bc3c695190a4643a40f440c58706031208cc34b0e8e0bb446393248213508c45d88dd1172432c35d86d525da0aeca5c959f2fca1bfa083c6d50cfe58ba07dc5a921a903de0d294e881cf1b4c65a40d98bfa2cc2069c9132191033e0138832819b032c11085fe819301bcb7e40c58b5a1b1441840c380664fba05fc63f06ad02ce3ec841e815329941b740a3a226307204fd3b90e46615c730408f83121b4c4d78d81049212343208374810f1b4c2dc86cb04510216395869e8103092c28a94d880f7095c1ce837280ef1b1c66d867b2d8e0064038c2f529062922033c177070e553202ec6b30da6229a02ac24b1209013639888490c91012e7408f3a80935e9c70c40458486001a00ec6010dba007201fc2cf06fe0ed4133911705ba083c6ce8cd6807b4e9c0e896a30b31007635c824b05d22d3a00ac0150ae2002cc558160802b62ac00a401b836e646a00ac0150c0a002c0fd8a6916b500560058e1529a203840b0400b9bba032c2bd80150c6e1dd45ff86330e3e002cc55980702ee36e40658bf30b521cac5cc8b19070653d43c888030272066a00ac57b1bba032c60e801118361b44300800b17322fccc5583f5082a10345ff872b002a2c64123848d272a336460840158a6e032c60e926f0b66375cc038a7702ee06245d78c3917850046c558749299e052437386050ae20b0c2068537193654ea005c57b1bba032caaf984d0d920fd420a840d0c0a306c0058011120215ca008c0a32f16092460e8bf317fe08e42d488d5110a12c4259848d0a1e4e54608400b8d92613430280cb1836557cbc5813305320b241248c1d17e608e4368918711ba1c04287944f1821002636a86d31831001e003801d1bde002400a8fdd001611c42368fdf1fb261bc3d78857144d001e00e8def001203640038fd900aa11847ef84f72499001e00483e10022153422385032c52005405480072e9e3aac56a859e800f00242818fe1003a37bc2a698291fbe03f47f284df000e00547ee809900163c9c0de801b1fa60a943be84d71fae0c44ba3905880373f9400485031fc2036438b80ef26b100460038edd003a37bc0338009002a3f7404c800b01b2006c3318fe509da00f47ef80fd00223aec2b48fe11e4e023c08b81bd0fba46bca3b944319421ef414e82a51fae3f447e983c705b6099c14092cf1d0900462c0803d0012004400a9394807b002406c84f70a4e036400484f7098e248a00dc01d1bde002400a8fdd000e3b7406c803d1fbe13dcc14803f1e4e011474280f500363f8427581bd011e041c3ee8f6f0fe254f2022c4c9295500fe00484f71fc662ac0038edd003a37bc01f80151fba026400580d903864c6c03892a51fc20a7427580451fae06fc34180c91fa603ec8d14045801213dcc55801501b2)) (q (ReplayFast.packedGroup 6 0x2ae20f1c1a103d22af433b81e312522574555838106fe2a4c55281f3069609320f9c1a103d22af44ae8aab06f22aa41bf8aa507021e9454941e9819a033c55b41a1819a2adc0d08abd0e5e0bac0d08abd019a2adc41981e9154a0dfc1bd8aab15520d2418141e983422af436580cd156e481c55d41a183c608340d08aab06f22aa40f1876d0ed6033455b81f315ea07a445681f90afa2ad20fcc76d288907ce2a6837f154a0e0454980cd12522d7c55a8939154e1d1c72a81d906962da48b041a18ed6033455b8cbf0f12330c4ae834f15662a9c55c8b250a6217ec0d08aa906f60df41748aa515261eacc538af48343033455b82ef222e083c0d08aba83c7078c01f80cd0d0e2ada0f1c0cd156e00fc0378aab06f22aa40f18ab108021db43b581e9122607cc107861d118222640fc9691154e46b4aa941f9819a2adc20095d283e701bc555837915520e0454981e306fe2a9472a87a483d322ec64786030c39078e0378aab06f22aa41bf8aa507022a4c0a78abc819b078c06681e900de2aac1c0837f06f22a4c5528aa90b6e1b24480940d0145078e06681e903c62af46258aa507060dfc54981df1555078e2be81e8819b033455981f3157a078c55786bd131a2ac20f1c0cd156607cc55e873303d207e436385b51406104455c805303c507e60f98abd189601bc6228adf157507ce0f98aaf03d21e1c6d681e883e707a40668ab3156214940f5c57d007d03360fc8ab1019a2abc2d481eb157a1cac62581f3188a00fc029941a83f301bc0f9c57703d1033655d81eb157a014c0f480cd2e6a2b7c4d28cdb03be3112066c0cd157907ae2bc81e983d207cc348858103f22a4c0f58ab5007e1a2c33b8ab10e56040410a8511145a2ae20f5c38103d507e655a81e903e61a4401f85110d162ae42c0867702022aeca3e86d10c02239497088b3091a17542dd971283e72aec0f981fd19b62a940fc86c715621cac08081e90cf62aa41bd884511961c0c11583f503fd07f60fe82158d662aea0feca9315621cac08081e9156a07f4555938b070200fc34f820d8af62aca0fec1f303d21e241a787652d1a1c6499b41f3956a2ac4395810103d22abc5f586bd03e62a4c55d904515561e241a7968d0af6039c55941f3956a2fac08081fd03e62aca0fecaaf0d7a2ac408081e90af600fc1fe81fd0d922aec552867b155207fe369883883fb07a42bd892927f216cc0fe85bb298e165ca0987212d1e375a0fecab515622abc2d98beb27f21cac08081e916c21a8455c8605285a504c555947906f22aa20fcc6bd0d7e2abc66d8aa483e7039c55d41eb997e2aaa0f4cabd156a04040f48aaf01962fac35e872f2a3a47e48998ab90b7616f43028ab30a6e1d248888c4b044a5cb454e896513e507a63638abd156a07ac01f8a0308222ae402981e883d71a24288805d157507a639785b103c72d9c55d41d986962fa20e8c06f16e2330a0b0c1610c0a29a20e4cb6d0861071e176836f1ba25d1c88b81fd29c6063402f8f3a81ef070407b40a99ae202a2016c02d1669070e07c9488837716a42a441b98d0a36c20dbc02d0d5505f61bf817c836718346a341af836a60ba0d6c02f129d066e39c8f6483275e14631418f864211ca0bec6bf04f905ee9798cce82e715f4037416592d61c54b26401d86f60072047c76500cf0d2c2be8579002500fe047817302f6004c2bc806702e605ec009803f173e1cec0378bc519722f7c35d816517ba0404933943306f205f20bdcbd9007e05cc5cf873b00de2f1465c8bdf0d760594033817b17ba0404933943728660de45ed817d8b763bc45d9417b811e055c107803f17be01bc5e2817319725f8c5f08743173e1cec3c387650cee473c5f1417382ae083c01f8bdf00ce023c4c1874706960bb4b488bd910e204e40a2814317c23714297817315fa2da45eb85a915a22f8a0b9c2ed011e0d2c0ab8067041e00fc5ef874710e22f844c19691028a050c29b8dc482b30bb419f834103f605646684157811e39540b98b8902f62f5c0ab803f17be1aec5cf873b00de2f1465c816500ce2f8c36994fb06f21e945d9417b82e62e2401f8067011e39545cf873b00de2f1465c8bdf124e092485b8be282e7023c72a8b9f00de2f141bf82cf2bc62f8a0abc5a917b100fe0378bc5011e00fc72a8b9f02ae2f840b98b8902f60dfc13d4173811e019c01f8e5502e6004c3a28b9f130617145ec806f178a059466d86c9045a2f5c2d486bd15364f0c5d9417380ce023c01f8e55173e01bc5e28165222e2ecc0b98b8919b624ec3648bd702021af454d4173807e023c18397fb0cee445c5d98e5502ae2f840378bc51db62f8a01fc08f00ce01bc5e2816504422e2401f86770c521a2cb7781011a92238201fc983043a019c1128173252e01bc5e2822117120dfc5ec816523fe2f5c2d486c50ede21540bd803f317105ce1108b89011e0d2c0098579020201bc5e28165197252520b2c72b17b1019e0338b9f02ca3954047406797b201bc5e28b0900ce2f742d3872b201a01bc5e2838d06222c241c0808f0ca21aec0ab8bde80cf2ab45ec8b09027a16ac0378bc50702023c2bc8bdb13fe226c42a88052e66573c1dd819b1766019c5cf416582ca3b7c11093b482cb2f640378bc5161234dc4268381011e573cb998a1d173e2ecc11081211465023e0478bd717c6) (ReplayFast.packedGroup 6 0x210446593f114ad0a0605b82810a1e0a7e1c58a0c8503025404c80971f4a3dfc144828124aa55ac7c38fa90de63e343af8fa685334b3463e92ac851f055c50f42878b66024493797f104aa14f4afe87a4827716cc0d280b1016e026404b8a2314a21af4143828f02765fc454085910da64fc4afe88cb13f2245caa9428f9446025404c80971776501c42088cb27e22a02143ca230122025404c8d9b0b3a166c29f853d0b76040412a8361177505160a2818902af025404c8093012e499444091db046e285ca038a28828b025404c8097143e295c9f888d710860624a038a0c80e70a0c04a8099012e1e1c2db81452dde01cc983828902ae3df40d3857d0af22df418741578f0e629cadb96ef051224ec04a8097050e164cc028f7b012e02547bc857d012a025c29a8f7f08a6055a143c7870b6e4c1c058809103ae46d40d28955006e1e62039c787314e24ec04c8093012e01cc958919b2b6e50640c485930af23a5cba78e630aa6288453a8a1314f20de41c5890f0da624120abca37146101ce3c398a71276026404980730afa106453f8ebc80e75bbc14380730f0e629cadb85b703ba06c43c398a712760254049857d2f2a17cc20c8dab02ae33ec73e40738312060c2c993e10af25d3c9c98787314e15e492a9125127601cc077849b035a0992039d5b7012612741f895ab134e0a2c147829900e639d214cc0930aa63b1c3be8eb0851f288453a8a13149e297c20185a90f1d0a2e7458ecf0c863b120a2c787050605142be828f25a20a2c4cf829885375d2413182f106190a66b4883ab0126025c2bc903316fa3aac18793912e92016c6d78e631d1e48ac000428f828a5bbc2db87870126025c2bc9033007e2df418783090e461c7417887650c524e441fb85f30bca5b8c8878ee1142905162be828f028a5bbc3c380990126025c14c8419083e12f4268828b1d26267c40942998f0e189c316857916fa62543b2428f82725bbc358857d051e00fc4b38987131625f41bf85a913f90a5622b803e851f15f481996ef012a02642bc8b7d03460a3c2618f8a851f02540498e7f1cfa36ac2f9910f19f600fa145c0990126025c4eb8a25150e05f49fa93f0850b26ec39d970285070a0c0b989b4850726d465f895d134e26644c58261132509fea8293f0849f169c2d28956846f0264049809724ca4fb49f8411385da08dc57389d4801f09fc60d8e552d22017c3a3834b198e4ccc1768283049e08645bd8343024a00e46fb953126ea0ddc3b8800f0f0e5b940ec828506ea315c0d3829702260a2a142d6e5050a5a84882828b88623a9c2bd8d28801f09fc60d824f0e8e0bb472a82192d220d2c5bd8343024a003a127c28304fe306c72a969100be1d1c980824f0e8e0d2c4f78afc850709fc60d8e552d221d1c1a5933305da08740b08b7b15f109fe1458b9504fe052447d885506fe0a0c1c382cf07710a0e13f82830196083c0a488f110460bb41b7824911a50a2e625828398263064254814884ff331c5e8427da17e236418c427586f22eda138c2ef1cad09b6136831704ce1844bee97e106921b94107980d14e6511c09c82ed004e09c408086c30e5e0524b9a90e123de23c41bd8711112615145508cf084e3040436182670c2220cc013874d04da5f7403797e106921b948a8820f301a04e44d08227070e080413891ef06f645948de88f10e22224c2a28cf10882434a136c83304da09c41bf8b070e9e20cc138837f0f1a0dec0138611187a46a45d84271804e0404361973484db064409686c304da0e0c013820f2e6a169cbee8bcd029223ec42a8a8284db0644096802707061b0c76885a722ca23c445d95b5181d09a61d08d4a84c31b54303425d9ff23fbc2318df484ab00e417d9856849b427485984611c79092e28e803e848f2f5458c8c551821090e29d82f90cd22b8a11bc56b27f908c659c978b19b65872116d8131c560a52115c511194508a637687110375085e3158a54842b131c291420da9f622d453d41ffa3fa38ac1e94133824e04cc9c941fd84420c1a0f9c37923a107ae86489191166586a07bc0f7034a349a0f4c72925b5068636088bb0b52100c4bd91f481a7088472a40cd8726596202ac0cd156e078c06981f303d22af402a878912ba2aec55c98a7041901560f181e9157a07f472a8aa703e607ac02a80d3019a2adc35d81a10e522aac55d85fd0f3e1dbc552867b108656fc55441fd83e607ac0668ab70342083cb1f8aba83d307a40f9c055020107ae02a8101019a2adc3428abd0d0e00fc02a8ab50d7606842bd8ab3010a2ac202ac0cd156e07ac0f981eb02e62aac06980cd156e078c3c3899f15522aec369808707162a9402a826e83d7033455b8abb0bfa034c35d81e3157a1a14369872f010e2bcc3f08aa481a72abc0ff8abb01a62ad40fe81a1019a2adc35d8729106222f4558913503d5034e0d080cd156e2abc2d281ff01a62acc558857b03f1034e0d080cd156e2abc55d8b4101a507fe0668ab70d7606843948abd0d0a459447888b503fb16a455841e3934a06840668ab70e521aec0f181fd156a07fc65f869f156508364528aa483ff07f40f341e3819a2adc35d89a50342078c55e41fd819a2adc4d28ab1034207a455e857d03f3185401f41f38d0e07aa0f4c0cd156e1aec0d081e38d0a5cd20d0cab10342033455b81e30cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee02a812197563014606815312d616f438a87828213042481786fb20ed042637886f32055031e3698b80817b03ac1d194d10679027e039810881331cac99140978b7e1b842ee40958e5e170471940938d6622d2048c3212d0501ce03980910eaa1cbc039409191e2461c04c809727e226b2039c28312fa02f404f809112560e044da8095012601cc4e985791392273c2d5813d0a6215143ff819c80e701cc14185d103cd024605e8381012a024c048819d0b56262a048c80310a602444b695cf0179024605e8381013e26d403982830122025404980970e8e0b3c0be82dd104a21441dc838706960bb47c28341067e071c9d040bd80e6251a056c7292569027e04f80730132025c05680bd12be09fc09040bd812a026404b85a7017a4f1440087fb1196476c9f89407142d02f614189b50132025c5048a2906fa243c8558393030e034c51240ad813e026404b80bd27e2235c4028843018e048409d80ac824301cc1418095012e2544a038952818f031c4da8283143e2d7c51140c78132025c9f888d7108626d404a940717762d7c50640bd8506027c4da8073012a025c4af8a1714522a04a038841110615f452280bd16be295a05ec099012616b4b6e409f80e6027c05e80c7135a01cc04c809727e2235c4658805122e5a1409089470277025404983810b5a0672090c9b500e629444f687870b5e55fc09040c7849e04ec3598237018e255a09dc95f14ae4f149de8f9e818f026404b8381278a200440288cb02ad02f604f82831452287c056c28300e6254c2d686b7136a0264049809727e208dc46a8a23110a1e1c2d784af096255fc2868a36813f0a0c4be89b50b6201cc365940d013e1c7c29e8537020202b45408a790b7a1ce405e40ad8202026404b93f10da6232c48b80ad0702256c98e8958815b026404b93f111521acc48790ab111e0e1c395873d0446299a04fc0ad013e060c39d8737134e031c3858705136a16c4365940d0132025c080957b0275027e4da8283012202540498033003e00d417e818d1bbe48dca12809f0289060e05685bb136a16c4365940d020201cc05ec099012e02f446793f0817b257c5408381034d02b64da85b100e61b2ca0685970b32062c05e8183015a257c54083810b4e069e9e287fb100a200c86588b710a61dfc88f85d8830716c44da86cb281a571c04b87050e161cdc39d89a7018e040409d86d319b904ee4da80730122257c5408a01278a0b9c40292b5150d02f62d88073136a1b2ca0695c7013202f439b873b0ef6269c0638101121e257c540915d2789031e4da807301220e044a696911caa017c48140bd8b6216640c58597136a01cc365940d015a257c54093c50b7a201453c88b70af608ac52240ad893216c436580910132025c35993f1269a1b4c8c3838711ba1cf405a80bd082602b426e86a90a12095cae58700817b26d403986cb281a02d414189e109ba105caf890c6815716cc17681892816154401682591cc20954a3c95eb018d01ce4da828300e604ec33d80bd069602f405580950132024c75481a71f1502f6055813b0132024c04b83ab017a060c4e089e3071a405475982cf206a0acc90d4183827602ac05e83ab012a0264049838b1f2a069475940bd812a270c5048a2313ca0dec1c991ed1086246c8a991f30b765c4c51040ab8276025405e85bb0156060c4e18a0913ca0dec8f692092651060e05580bd0b7604ec04a8093012e060c4ba9407108220940be4183812a025c14289c0815702ac05e85930e8e024404a80932d22050c1a582ed1caa39e4a9889e922a902ae05e8593015502f609d8095012e02f44e189c1280e20f44269732817b02f404c8093012e060c504817d1042432c4549285142d060e05e8095012e0dec1b1883d109a21044658099012e0eec9f88a2882af1abc383876e817b055c05e820b0306061c0d3c1a72d21060e1058183030d082e1c69230830f27941c589e28307024c04b834b1d19055e05e813b01263bac872958910ce03ac0c385951e521d143a3874302da603c4d381570516060c3be8e870c863ac20c1ceb91d8e39d42a9881682af04ec0d3829a82071d0c9d840bd827602ac872813b01563bac04a886704c603bc01b820b298a49d44d3980f017a040c8c080951f36055c2de82868207460477580950206190c3be8f708207460404a877d1f2502f67d58f750c863e8a055c0ab012e02547c192b102764b3416e8f7f0dea3dda055c095012e4ac428080ab259a3dfc37482b91eee1d7437d8f80815704ec28092b102065bdc26180ab0179055e04a8099012e288c5dd89d31502501c35c95050d5905161a58e78827704ec0a2953f0122062473f8095012e024c73b825902ae5a64b7385b303125fc43a285372ff1055e5629400828b051409d81570b6602440d88e7f04361264140415781221bf4ba986cb314e060c62e81570b2a12640cc87571aae444462c41578132024c7598ec90efa1de43698095012e285cb818a28828b04ec04a8093012e0a3c14c81451cee5dd473d8157053d051614781450533040404a809714a22eec5fb86bd06f2501c3959304851f0a3c511428794420e2c5094281860a066209dc1a5016e16cc09d82990b6602c405b80950132025c143828f05020a847d28f7f1f2e0af49f08adb01da540a150c0950132025c2878a0d280e) (q (ReplayFast.packedGroup 6 0x18419597771cbe00c452a808c80631c7c176803080c3397c1844023804604641768061061a0bb4011802f00ca0cbc52a4065a2c20186011802f05da018419d8ac680c3008c01782ed00c20ce45634061805e04941768061207a058c2c24061805e008c176832f158d008eba8802f003e01bc030806500460c9c0598005060a01e2059d75100c200bc0328023064e007c176806f016615ac2c240b38c4a500c03cc0cb0dc636444c8887a804701bc5f782dd2ea201840178065004640b479780cb0b0a18943a6811280cb007c1a58b6b0236228c092969080c31a6c3158e5480633634186402f805e0d2c03c869b00f200c4017834b003e0bb4037874b00ca5bf405995a50476193c03082ed00de314473640b3869601bc3a5832501461a742aa860523ca19d2032c065003e00bc018807901660bb43a58677069601bc92f8ac728ce032c05189b7116201d4805843b0d9e0e1c7978bd52c3a15b2059c0610e962d8c0a386052dd901e601882ed00f21d2c92f830d00c2491a046c06f309e2b1cb7e4079806200bc1a5801f05da324c2c2874d011a0d1c12080e100f1023664982ed00de626403cc30d069616143a6858905da018448485750bc62b1c6d696f080cb00c41ef4051a7920902018c02f069600c4019c74d0b0900c617680330c4a1c94019806f00626264017834b14fa1612018c02f00620d2c019862505da0d1ca6880e121e100ce1768a548063018c17693250c4a007c3159777047a19ac01880e30dd100c6312802f069643c2017c2ed00de00bc3a595df06826264183815d00621d0410b862516d62932018c74b05da05743a081610b0900be176802f06824ff403c402f805e1a6c1768030805f0bb401780318e8e0d0c8b88e54805f0bb4183802f000a5d1a017c2ed22e20d0c3a680632ea2007c08d806f31324c242aa80311b7a08740178035252e4b72018d751023607f419a80510eee17c42c3402f8fb2149a011c02701ad007e019802f00460f846e182ed00de019400f98991bee433401c401f80460f8403782ed1b86007c0178033006202341058448806301941f08dc305da01bc4ed8063006101961f0801f1b860bb40378065046a1554115834080cb007c1f08dc305da01bc032808d81de155422298bc80cb0f84b7f808d089100ce01183e11b860bb4019970100c900ce01185691daa00cc046c6050e8100be011801f07c2370c176806f005e1834103844b089215542b4834680cb15a4019c23501da059a017c033005e00841f082ed083e27a49b0834b1599007e1f08dc300de007c04680c300c9023604692f307c200cc01080b32cbd023605192d91ca9007e1f08dc3003e03742248447011a08645bf408d85da01bc032808d1cba324200fc3e102224bcc6e182ed00de007c1ba811706125bf40d6812f026a0614670411787c20014088d2f306965a44069819916c5007e1f092f31b860bb4037825900ca007c046872502220d2cb4892971f420ecc1e6411187c2370c12c806f00ca00140378ea10e810236037812b19225a447504065a5e60bb401c8df70063018472a96fc8047019401b82ed0062008c1f68e5126ea01e63a3858480cb01bc11180650fc602348ea940326110196032822302220bb403c80dd0892111c2ae8561032e4de472e83250a9a01bc984832706960c440028a8519ee093402a811f1c72139408b407980ca0d2c03c80a3044601bcc4c8079074e141428184df00ca0c9c192811106960c442c2854d088a04740078ca50d02001408bc15b1bf201cc1268dd51c7e06f408b82af23ba03fc99f8e0a82b701cc232846101fa09347f8909f023e3c040de82af3199047612e85050a0613f4188854d088a003c652815b023a426431e909a82b738ec31e8e38823b0d4c231824d216a42c40ad901f06d63e9c08e9539245a3fca0adc2af03ea1a948dd407980ca088c193832502220d2c176806f0622155422484470c7215342ae8561045a4464b9693791cba0974781823700f23da42318de080f3056c2318079037a09320adca851c7101e60358463049a42d480f84f31b9e2044407911d194201e40ad423780e60c4484d8e29212e3d6c15784f3037a015403c8910845b01bc1118555088e15842ae854d089218e40328327064a04441a582ed062208b4732946726f23c0c11b933100e62a1467b824d203640fc7f881bd09ca07d407f9550846f118422f8cf71bf238f43db81bd09ca38fc1538dff1b9e07d4407992f194237a407f92131c1508b63b384468447088c032822b86961612111cdc305da15a42ae834704161124077909082234c449b4811104170bb42b48e650cc25692088c06f022213dcc4c83a70be6400a0a2cd210c0a089a032c0650416370c9b49311028a01bcc4c824305da08ec334803921ae5302105cdc326d24c440a2806f3132090c17695df0ade082c7258306841701bc6db4065a06601920a2c2ed27fa051419f40658a3a019410586970896112407181611ca9082e28e8dc305da4464326865b25325be4aef81cf0ade059a032c51d1b860bb4037869b0d3a1814a33865b03fa4a64b7c82dd3132202453780651e5d071e70a822c834f28fcc2e419da20a2d0a0c3cc4d0ee26052022c34f12ba01120c1c18309e613948544183a14a139c856417db00215ec1a841578646518a0a2c56f0cd1) (ReplayFast.packedGroup 6 0x48c10580cf2731082e0598b84834320cc0a488fb10aa23c406782ed04162f240d08bc68417033c1058a831715082e05981a1171a3264a4e4207829223ec42a8c60816720cc0138611024602cc63a9734816702cc080412d8aee044a059c5c9016604b40a488f1230e22ec17a80270c224e54a8d848d0bf231d430b820704162474596420b825a009c1698b16840f048c096814911e2184463a80a50b562f2447d8855230e0efc167891d18d102ce059812d029223c444981e383c62c045b98b8c816704b4059814911f62154a3540b38246184409682f519521b0c0a488f1307204b40a4872f1a160134007874b029223ec42a82f516ae02cc1c3949c824720cc1038123009a30ea091c20718422c7c419814911e20bb401381a1024616e444988bb0eda082c18686650272050c2a2852f2f06240a105c20f2b6a313a103c5c916a907d6360860e83cb312c5ca40658fe201920d6c037035907269a49148800b01bc0178005135502aea0587a507ba095c05585c713e9071ea48892f1bf5070e03781b58ffa06620d9d6051dad067e10c8b6e832f01bc1779747026659fa031c41900c61d042da86cb09b1063e28d8712830730244198c0282cf0bb437297dd06924a8caef41638e8e1d920aec431007d023e3a18787011d056e340803e82b304e437c4155871e0ef2046d16511de432c47b87a70e5e509c56f86b32cc259cc1cb83950119052e1a48cc707361d2c0ac4013805e004a00fc2210b8a0aac36482ef222e007c61783d504b258ec0c781c6803f00fc037801f2c9504d6176834b195104c6bee822115125f7410c86e502623cecbee82190dca04c401c8221198e4c546e44131afba0884661821906925f8437286b105da049c09295d51b923324a3290d9026239442c14131aef60e8c0f2412f8e562ffa08fc6d31af104763698d8a82370de4c57411993fe549cae741178daa1cdc41894fb03d2541c93688c911ba06fc57286ff055a023208ac2cf2f0d044e037802f0031044636988d1122a57644d7407580ea271a07fc0df01c6173a06bc2511b9d01d631d858c80a34c0c0df86bf020e58b415182d109ca01441cc404d8daa19e42fd86bb062205240269303020e47bc54888f7124a23143d3880f20ce58b427180ff00e9032635e93de81874894065802f00360d24a40821d05da18143a580c3314639b2061c2ed005e006c1829481043a18143a585b726ee39b2059d6831ecd029639388b480a3211c028407380e6345a051c0730b8502760398794811b01ccbed407580e64072036c0730fa10196039922080c301cc43a405b80e64712028c0730f9d00ce039882880374d84302868d0066605c02897490c5e1dc462687750036009cc558a030e96019411d8075087e10f4adb866700b601b4046833100c227a202dc43d00b6575c01c82530111023623e924b251d01d611e868d0c0a311c6df406d9e5e0e7c8129001205240bc74d84a70d4a3592032c68d0c0a4d84c55874b2532556c21e89e880a318143468033302e1d2cb068051066e556c336843f23c90146302868d00664d843a5981705ea44aca33834304760c2402f87ea80671a34236840d003662ac20a8a5b0e9618140d993610c5a01848ce401ba6c21a340198051003613ec30280228037181434680332eee441483481b300a2006c24540338d1a00cc50195b720de019483a860508da18bc82f8771094231345f940658d1a280c22886050c2211d42358e172cca605c82f94171ff63ab2028c0330d1a1d2c6df84710d1a41d4302866d140656dc236868d20de280c30298170c5e417c4ec8771094237346268d64806700cc028860501961a340d9977720d208f4623801b8d1a441470b847b0c5a41d400d906f0a0232ea00dc0fd09c61a3403684510c72609c1ed886510d2470c43b87bd223a019417a852d267a0cc404e901120a6006c7c740658d1a18143a5946700ca28d404d8ead091e4b3c05281c280cb0c4408a8131026a5bb47a48f8f1dea06d40b7815480c35bb418440518d1a00cc3678605140610fc21e866708e2001c83a84510c220c4423684790c5e417c70b86b1093a010c83783d90942459420488f710be21843d3918b0f721fdc37f40338c0a032c3468a0308a218443a5907d0cda36fc882843f087a11c470b907509ce11b4c0b905f13b212740218dcd319e41ba018c143160900be00f803e80471d2cbbb91e70cd5007e01885f3005e00cc18280610696008c00f88e900de1a740a580cb0d923cbc16e8934806700c495b8033005e0194030834b0046007c028869d00e901e6277818280eb007c011803100c2321a028c6050c525ddc4748dbf047a47a2019c023005e0d2c018803300ca018400f82ed00de01e403a8225043a1a6c47485e10bde4ffc31191932d2a15acc4c8051068d01e6115802e80eb00bc1a580310046018400f8699190d0196017834b01910186017834b00de230a018c02f06961622017c023003e01bc0e487e326c1008e017801f05da008c3a580310c0a01841a5832b2ab618ac92f80cb014601948f08b3d19b626dc03a819f041101960188023003e1d2c0178061065610a4aad40618c0a1d2c8b082ed24be2cf4c558a6e8063008c3a582ed006201840328ac727ed0196018834b0d3901863a582ed042d00c6011801f005e0bb408c874b24be))) (q (ReplayFast.packedGroup 6 0x2ef462591f90d7e2e1200cc00f0ba2040400c803d8aae47e200cc00f0032174408091f90d7a00f450181128033003c2e88101009a006460981e50e5e2d2a00cc00f0e6219fc00c8f18807b01345f68c4b2c2d00662ab8c4b16a5003e026803d001e302c625967915be303a007c019022601c46258727029223c48c3800f00a22e1c5d886bf06f62f2445a85a9178e48045018bd3091a3c3c5e84051829223ec42a81131896014403b8577018501de0f28c61177d01460a488ef219623dc3d380272dbe1b549908b84801f0bb403880cb043a0894625835325e601dc049800f0ed6052447b87a70622547c08383b712f201445c34093828a030a03bc071029223c40138c4b01262e1c5e4872f0d7e596cc1c85a9160e01dc5e34093829223bc86588f70f4e23c48c382ed004e044c065821d18962d4c8fc809314060024007932128aa2e5a049ce5b017101c69f1804d0e5e2f3c47790cb00e22ef41c58f6a80e301340498b1313462f3c038837f01562e4a038c8f1009a024c589872700e237245f688b50b522fe2038c04d029e1f9c0388ba8812701345e783810fce2ea40a488f117f2155cc1c403d809a00f46058c4b17221afc08091f907060dec588867b177500f602a804d007a312c0ef8b13025a19f4601403d822615dc029805522ca23c44498093007a028c10e80ca814723c4449804d014a300a049c04d00ba2fe4601804d0126017611280ca807b1e2c026803d18062e3c35f80b5174a301c4c7916511de432cb39805d1f624e1c0df84e505a20b2c051403da2ca23c44498055009a00f4052cbf9012727fc0ef8b12807b4594478878b00aa1c9c06580bd062205e40a98c230b5e00f49db86b10c523d2418282ff014a2f045c2975b05363ec4049826b1e6902967a488931e3e030413981e3017239cc79e8277014902f68b288f111261e2c02a822f2c2e02d45d189ff03be2c0a05ac0c306920024bb340b3962a280c585404d906602d401386111b92052447888bb017a049408281310c2e083c06880b3009a3144055975a809b02cc05a80270c2237240a488f1117602f409281050262185c10780d10e9e048c44982ed0d465bf462881b70272151429780ab120601346734131824602d42fe8bf0824b02f40a488ef219623c48c388f3016a18443938dc9020a1cbc0918bf1024a20c4a138355135d0496013814911e21cbc47790cb230e1e84a138359135d048e0a488f1112622ec013874f045205640fa4105816a02f40a488f11176009c09197dd041e07d405982190dca0bb401386111b92052447888bb041e185c2fc8a59009a358c3a58e6c817b02f405a8be6817b02f408280b3266661f40554105817a0414092804d17f5049617680b30d46052447888bb004e0494bf097dd0286083c10c95b514da3cea092c2751791041617680bd01661a8c05a86bb029223c48c388bb004e1c9c5a088b517ee077c9378bfd2a2e56d4252820f27823604628824910e6082479d40bd816a1aec0a488f11176009c39380d1041e56d405e93f3116902f605a80d1017a009c0a488f11176083cada876d02cd02f601380b50d76052447888bb01a2083c30b85f9287a02cc10f8219001e1d2c54e40b5816a044c05986cb017a147c3ea40bd816620cc013814911e222ec8c382ed022602d420580bd0ffa2b3cbf08101031e04c205ec6b50bfa56d4107830d19062b3a05ac8330342044c17680b3029223c48c388bb004e1b2c3a780bd0d6a17f4a8b95b507ea083c641830d16de057c02780b5007204ac53582ed061a049436586b50bfa320c5b7804f2fba184424693c1049220640829351056a569434a918502a9057e3a78833004e052447888bb2b6a083cbee80b30226461ca8b83f5063a5f7436585b50a3e134c1e281b2817b20cc0d081130166052447790cb0372067c05e815f031f20cc0a5832d0165052ebee86e50295057e2d889dd00721cf48bb95c6817b02cc419814911e206840dc88fb10aa1b2c05e8c23293604c43b48b17307207ba098d49b03d223c205ec0b3106606840dc819f017a02d401c80b3015e1b2c3a792f70b621e34bf085df308502f605981130e9e20cc0d081b9033e1b2c02781310b621b2c0f6821f0072137497b818f0a421e34bf0834904d20494c21865d02be02f4bac41318166083c0a488fb10aa23c444988bb004e0fd430c861d0e221da4098854303df33ccb998d1883730bb405b81990d460d24ba98b3b060a086a0d0c0b3029223c445d80270d964ccc6468a3b041e56d450c8e4314565f84a8483d121d1059e67993b316e90556c0785830a3e122c94e90bc8247052447888bb004e0552059c0b3062e052447888bb004e048c0aac1552b69048e35d812301660c5c0a488f11176009c18886110e9e5f74bf086e50692083cc06822714e63c1430e800703de080406b90110d2a1d2c0b391510746068440a886d03721b3ca5f80288373009c808814911ee1e9c0dc90130d4e194c80441a1829223c445d8f05062208ca0aac20f2fb9048e13680b3062e1844067d7dd0ff20d240ef94c08167082c10b80cf1066052447b87a7264220cc0a488fb10aa23dc3d3820b04da17440d0849f0226114406782170166048c10390c1059e1b6c36c91370a320554443897100c1085e1058833029223c48c380b317a625145d8420b970e) (q (ReplayFast.packedGroup 6 0x14dc72e40a182aa1f1406880a1020e22d4426805d1506014a050d2f30a6e02843a482ef1bf60634a6a40a185de32a403780210aee54d455f825e813f0364019409180ba0e0c0524089803e009401e80a10cf6075c01987750d620bbc979968f019e589c06182dd018a02440c48dd101120e1c1d283291bae077407885c71db21234adb92590cea027a067c01f0cf6077c177801f0cf6075ca4c40c58036047a054c5770009028600f8210807b1dc400f803c80f7007c02e4025831216cc03d80d501be038407180252d8e36a203dc07b0b661ddc05085e90b31028603d80a1003e1c8c1ba960904b627d2050d6c70b66007c07685c70b323b64391848d09fa14041b89425006604c4b0483872016027eb00812c80f7007c33d402d8da6509c8c48d80803f062400f81df004a16dc1778551005a0dd412a82570a7a167424d89f4803f007c36591a90f1a0f4451d80c4803f16cc0c480a900f6076c04f801f1db2167407f8104803f045c1c38189015201ec0ed95d5003e052435d8033091a0284adb92592c022994096849b09fe033ca63871b0e3e0954aaa8674822f02a400f81490d7600cc2d9818906e21c8c2ce8599019e12342dd95ef025902a60c48dd1003e052435d85b303120e1c05483672cfe071408b8ed92a7e4aba08bc033091a5804096874b2a623f0a054c387006616cc0c483750e461c7439082f50b3a166424695b701523bf4b0082c10cea04b2082c7230a7a14fc3518254819f16cc03d81db013e57542ce85992b6e4964b3884ff006e182cafb87de813f14dc04f8598818b07540c4807b03b627c407884971db102a61ba837303a6514204fc5cd0b9636a2049c25701de0bbc06d80a92c0a0ec440c8219043e1b2c14b83750972132c29590fb0f1a024c09387612e8d024e3c692f3007214f42cb857b039900762a38093257e5244049812d0f1600cc067805100ba05240d0801d02aa267c03b4093820a0524a4880c500e6077c049815504ce1ca409683b5022e04746638051013e100c02540c5a92204b40a485fb0e5201cc02e80c50dda012a062c8bd018a077c05242118b920522105c06f0afa012c037857d03be082602a813d014905962de838d02c9081e5d5867917510806228840883f71144203407d88a201f201fc45b007d07d6230803e83df119401f41ed88ba00fa0f2c45f007d078e231803e8387144401f401fa5e6007a0dcc4f726cd06de2d18d38810b168c042411599464534bfb4081822a0e2c382870f01010686369826e831f4c3ca29942682f31e4c0964167827a01520afc50700a905661c6884d0775055605285ab0095053e5e5838d174905366028cb51819047e0609674801f003c08f4149801e305a097c00f025d031e00780c6828b003c1234131801e08c2096c00f1835049600789908247003c2b1411d801e2d12089c00f1691041e0078466820b003c1e140d1801e2742065c00f11610326007883e8187003c79740c1801e364205ec00f191502e6007961c816b003c59c40b3801e35aa055c00f196d02960078b188147003c6584097801e304204ac00f136d024e00789b0811b003c5ac4077801e2f0a039c00f17e501c60078c0880bb003c5cc4053801e2f52028c00f175d01360078b3e8097003c5ff403d801e17249688c168067003c60e40278daa047200ccb5b03f615c2007c0271896009c00c800f0ba200cc01e849f0d8e19ec2d8805322ca23dc3d38113082202cc5758b16807b003c01e93e311de432c4789187004e032c01980190ba219ec4a48b0116161b14177889f1e9e2c3c72e8b1528aa2c5a01ec019001e174433d8b0d00672d4c007872f125a00f40c880270032003c1c0838326f6258c0898a0314a6331c0f29179012a4fa404b951d2a3e041c28b8395006500f601e838317164f8c47c88b3238e003a01ec00f0b4e47e2013c053009a3054026803d00962c4c0138ba922ca23c4007872717da3a6403883b5133a0232013c04d007a2fb40078027029223dc60a87a719bd012e00c800f009a012c0a687ac809716ec2de8ef1180500f6026804b162600f41da899d0032003c2e8867b30fa014c60a8267011a2ea2025c04d27c600f41da88ef219623dc3d388f10aae267400787272a16014c0398c14807b01345e793e311e6155c00c800f0ba21d3c393878d23523f145894019801e17440268101003201444d18b13177a012c01e837906f62f3c5c998a7079e070a01ec00f0ba2040401e404b809a2fb4007872f0eaa23e445988f70f4e044c2e88dc90192143c71b8e4306f658b42dd85bd179e2e4c6098c03042208643a484410b66531c29b821f12aa15d402593a680a3003c2e881011896024c5c280510126003c5db93e311ee1e9c00c807702261dac7a78bb900ba1b1c2dc8a0308222efc0298aeb1781017600793e311f222cc47b87a70196087402e81130ba22ed42878e372c5a16ec0528bbe8127006403b8c4b001e024c3b5837b171a3d3c5c780a317164f8c47c88b311ee1e9c065821d00ba044c00785d10a1e38dcb1685bb03ca0296a638b5b0b66012a051d3e311ee1e9c62581130d8e16e45018411172a014c5758b9681271cbc625800f0ba204040298b530ea501de625800f0ba204044f98b0100a31afc8fc4019809a064400c89f306fa312c5de4019801e1744080804d0032) (ReplayFast.packedGroup 6 0x87c59d4011805e065a007c57b0009002e01c8494800b04bc00a8011000a01bc1a48025003604b436a87370dca5f8400f835300160064064800f00b253ec936820d070e16ec3b990fd27260ebc2cc4015802200140378349004a007c1a9800b0032032402c86770096005400e4025800a0044176834900160064654401180a2007c1a9800b003203240078011029207a4489873b0726509c0194011816a007c0158393000a002c1a98025025a015403780112c7a0064064800f00b20334a7d89150e5620dc43580b280570014005801f06a60094096805500de004400c80c900b2013405185070155009636a803c8033009400f8353001e002c01986d30032013c0158148809f001466483492fba01bc005801b0dc6404c0918160803300cc3698025000a01bc01e812d009e0524008c0190021013e01986d3003e003c005802b8056017201ec737003e003c005805900ba012c028837b0e56321201cc0eb229d00ae1bd87c6804b160c0ef8004803f012c03b800500de022400580a100b2024400ec07102be0292007c0050202077c0aa400b800a01bc02c802b012a01cc01e80510e7600e400f814904421e4c00e800b025a025c33b86d50a1e3a0c1c9800f00ed007e01c800500de007c2bb8096803f012c0158073080600e405d850f003e01542a58115112e224c29b80a5110622b42d984ad24d638da00fc04b005601cc201850f057604b401c803d00a202ec002806f003e01dc1c980550e92110409e80a5004a14dc2d985bb0151007e00f8208807300ac03980bb000a01c402781490072082c04b850f01ce00ca027c04b000a1e4c00e812d04c2025a01cc04b0a6200f4028873b005601cc05d812f000a01640dd88911132225486588eb0072047403b81df23e6025a01ec04b005601cc00297dd04420524bf08139041e372c019403985de0444019402b825e014c01e848d0056067c2d8807b0106026c0278039006a14f499a403980721e6429f913a809f00ac02985b1007a12340aa8059041e08840a4804f25760fd4040404f844205241078083015e026c002802b033e014c03d86cb184600cc0aa806f00b2142428d8de700ee5244052804b125e013c1be809700a202141a4826900e244fc32e40838b62014c01e848d000a00ac0cf81550d960164bc4939f041e08841fa81490103047404f407b8d96087c5bc4053807a1234002802b033e1b2c03790d9016a00cc17792f30b62003c10f82210292014c6e883750b360e1c1248af680a716c4979818b031a00e420592bb0126290a01ec03d016a4bcc00782210292087c107800502961b2c61185b100de00cc4b48d811196025c0288917219259cc0c185bb0a6e57140e3403d805605540028059007a00cc369807706fa211476688cb02923c3c0bc404f80b20df41c980bc807b0294015c6cb000a01bcc5383cf036a0f4451d40258baa31bcbcd401d8f260072002c04b000a0294029800502aa059c012808d00561caca4a805c80570e1c6e88177000a055402c872b27c9009602c8d37109a04941c083ba800b009405d8053000a01ec02c804b0e56046c03b400580a6001405c803306fe1b4c0408076804b00f40128005006600ac0568cdb02925244043402b806600bc0128a030292030436580b7010e325c33b86fd0056013c499820f0a3e42f404183f5091a3a72060c033015b032c029805d0da6020201ec077004b00f40124005815a001403b40ad815a014a05ec73b29f602d63698032815b014405680b5017701cc2d4804a816b0de41a983ab017a01641a88da124cd02b61a983ab017a016405a80ad01860b7466a40ad86f201641338cdb02921f1439d81e9015a53eca47883510861b4c13e40b586a60eac05e8101016a1b2c66d8c9706a20664547869d150a414a05ac0c306f2578c01940a9afe6166202cc6b30065003e046800f0316072a007c08d001e0e740bf400f811a007c03794030066003c3c9812d0182067c1e087370492180417786b3015208e44658917284e0e1c6e8818d131228d430d928714e2495a007c14905de0c1ca018139011a5f74019806f003e0f0412480b5001e016446889ae80b305240aa88950096152c1fa840300e61b2c2d88192801f0234124801f159e067c09c803302aa0a2402c8039131204ac6e88387027e16c405d80dd093a167c2dd80c7112a033c0078784819f151438690b6818f00cc45788d12d6e459c06340b5803e0234019814900de0bbc0aa80970aee033c05a804a819f58f408840b5912a50ec03840a991ba236c8c390cb031d0236054808d019e052401985fd016a1ca400f8155108a223c46590cb05de063c39d8050811b033c05a8033011a02a406781490e52007c0aa884511960bd42fe930f04920dbc1c381448153007c089408d811a033c0a4801f02aa044c0f4408d819e00cc0688bc905ea007c046814900aa02a45e5873913fe035644a811081a3007c06883810149034606781490e5202d400f8155108a232c48982f5006617f40c78739015201c2067c2ef03fa0d4411080330d9200bc0d98c2f049204b406080cf070e57fc11c40cf84421b240d9825705de50140fe801f1ba2262430d90f524ad03162788a9681430284002c089000902e6044802e8143028402e815500960244395812d006602e406094db2d362d92050c2ef0142)))) (q (q (ReplayFast.packedGroup 6 0x413482784452a31009e00e800320663834008806f002e00540808027209607d45e88bbf165e3032013c003003a009c826806f002a54fc9744027803a000c8198e0d002201bc00b8015007e2f445df8c0d06f204040fb4017802e007400586390006009c0049054804f18e401385050dd5009e00190331c1a18e4826803f2752413a00bc0050af6005c0058639048a001c00a810100ae30b40148027017e122423f8485009200ac2dd937f1c5a137c27f9747027200c4835906120ee41c42168043083a1284513887910ba07ec100915720f100c603582af0c863d0c832905720c603f40218a2710f221fc3d9806d02a201f2015c00b0c720914003806b2af210ac27982af0c863d0c8329057037a03f402d87b3042500a60038003004e5ed200bc057001618e41228017004f18e4003800308ee06e401390550c7a414a013c007004e18f483a933f0dea40b2013d07d267e042200bc00b0c72091400380bf091211fc242804900065ed400b906b20ca4cfc37a9026802f190c830836d20ed002e0028017003a0b1415e985f056e00540138cbf12ba3aac1ce8039157e01540058bbf175630348798c04801700143c4956b0d6216cc4ae8cbf0016252c05f871b301e165a005c005001632fc00186770d2211dc242804918da05bc0188c9502a606a46018acb058e1b547ac802a804f005c07583ab222e5d1c1779425031a017c0c48146803b01bc00883aa802f00140018015003a00e482880eb02d63cfc0de8069053a03bc06d80170f122c8400583d3032205ec70682b920aa13cc02a8da303524e4c7528f8901ea01940d7401d800a32fc00bc0152ee5002e00289210339000e0028015070e00743c48cbf07a6043c00b800b000a00744ae8cbf002e603c3c4806f00463aac0ff838707a6043c00181912ad616cc01487230e3a16644a58133034a19dc348848908fe1214187882b041e0a3416f9345053a009c57681bf0089009e002801d12ba32fc00b980f091a008c755803d004e10ac659403d800a1e2450380e5198100a60028003003a1e24ab586b10b66531c0c8895d197e005cc07802312de01bc755801502020e1c1e9810f060e0c24014820f2252369c09c81a303520b7c41583731e2e166414e82b90a5e1c6c1f7894b13d219dc23f8485008a012c2a28897117e175c002801d004632fc00a803c808b001400e895d197e005cc07878900463aac0ff838713be2bb403c804508460c5407c8f4100c21eec7e4404b800a1e2465580e5195900f6bf581b71965000e002801d0f120e1c1e9810f002a2afc16f8005003a1e241c383d3002a6194891801700060c3c1838acf0e46553a018c005004632fc00a8ba7174606dc5d24003800a007400a8789070e0f4c0cf927b30ca072c00b828d29524734a1685b10b1e012c18482f31be6001400e80150f120e1c89183d312ba17dc087852904ce32fc00b980f00463aac0ff804500063ebc01e802b0da600c2025c005002a00741c3878907a6448c00b9865159e553a01ec3871f5e41cc3be802a80632bb4807957901ad00ae215906b16ee3aba00bc005003a1e241c383d3197e00540158abf0866619400b859f0e4614fc18383091952087c0a3402b8b66001400e8015005632fc01c803102660c2439185968063001400e8015005632fc01c859a8057001400e8789070e0754011896f00de0f4c08780f1005610e40cc82de8057001400e8789070e0f4c08782df000a0074011896f00de0664014871d021611fc4a54029800a00743c4838707a60c1c184828d0409005e002801d0f120e1c1e9810f002e01ba011c1d1000900760028387002a00743a382ed005e0cfc1a0802b04761a3c2bd96911caa3e8402f802902865d9494b8a5d01da10f4011402b800a007417683870e8e0d04002802b005e15ec0ec402b800a00bc1768747003615ec34881630ee227dcb4880311f41007691e83870282374200ac0050afa005400e802b002248f200ac015003b05cc0024015800a00ac00a83ab0afa004200ac005003a00ac00a87870bda0e7c3bb40338afa0012015c0050afa00ba00ac005003a1e1c00a857d206617cc2f687770c5218b41254015800a00742bc8055002a009618488ed005500560028025003a08643c3857d0be6436c47f806300290096002801d0af21fe40b4802500563114811402ba20a2032012c005003a457c2be8e5f000a15e42be90330be6057412583eb26a90076002857d222e01bc017923d000a15e4017801d02d26004179830a803b40cc017911700de0eac02a880d272617942f68f56802b29fc8254011800a0054002857914660014037801105de00bc54b801d0e8a009429c8575246e5262012c01d05de00bc0378a9725e600942a8802b167614ecbb5402b8aa24bcc0a181a304a9009600289ef0039007e480867a803b001400ac02f16fa065a008c005002a500c00880130af20bbc037802f2cfe00660d181e6802b0014177801100261d149ba92f3060a006400a8005002615e433d8a3280330044002806f002615e4177802f152e14ec1828137030a079a008c00500de0bbc97983072e8e00443a2857926ea1574725814303cd004600282ef060e5d1c02f801100de00bc13892f300321d0c2268ed511420374950824a80334dd44738d972c5203b46299292802300143b18010802b) (q (ReplayFast.packedGroup 6 0x294c9f48939164d019e2dd8ed880cb1bdc9334061926e176a02ec6d31759000e0ab800280870294001403f80ce000a01dc981000500de713800280430184001401985fe000a006c0430005002e01f8002800b008c00e40018006010c01180010be6024c238806f0146627411f86e90c1a0192000c005009e16cc0118003010a0014051804f00d200fc02e807d0002604c017823f147e008401b860d05e221f41868777027206a435880030a5e040401880a3299621bc03c80ab1496435437b80408003000c0028031009e01f40518085299606440378069007e19ec045800f1d5602bc00c81c1012e209c03980f30eee0004374805d1a9e47ac949400180761ba4366841300aa00ac03c800b001a01fc3d887bd1f9200040b78e68815f022c0078eab000a01bc02780a300fa1ba402e8d4f0cda2b4c6578a5d052206c2045c005009e028c042867b00de022c374801325be0014037866f25ea53142cd408b800a01bc0189033010a028c03480190dd2353c1868dbd00f202c2042c00500de028c027805d0116008c979808505de15440438827030a1952045c003000a013c03780a300d200fc02e8023314e02cc0458c31016a1ba409480ae816b5124b7b40af80060014027805d00de022c35180a301221ba40578305028601f49a0829304064a4a057c003000a01bc05186e90122013c02e8023007e629c05981ad047e0994337866d13364bd438f85968117000c02780a300ba1c8c17f807d015e2984048808a815f008c9cb83cb015d02ce02e849d07d24e5ca9840b1816202cc0f281f51c4102ce70f81e3211902c68408e1b03de420a034c60500ba02c400280a300de008c05980130dd219b40348d4f18cd02ce011860500ba1ba403e873500d228fc2368db88163000c033804e815f10f4009406b80d6166200acb8d174600544378e6a815b499c1c68b82811702c404540358ad200d2047c1cf011e014201ac44b089a00d4076816c80e3029c2de809e806301c401840ab80ae2e8c5db80a130c5001e003814e811f001c0624005811e0012054c1030009029e00385ea814b001c0be40a3800e5dca050c0072925027e003967880cf019c002409b800e2db204bc00701ed02560038a408127001c6444091800e2bc2046c007032902260038c9e810f001cb3f4085800e09c2041c00716a90206003881680fb001cbb2407b800e2a5a03cc007247901de0038cca80e7001cc084071800e3ba2037c0072a7d01b6003864a80d7001cb834069a9a60012032d4b50009018e00391d880c31d6c002405f8e8a001202ec7430009016e0038bce80b3001c5e54057800e2f22029c007160d014600383aa809f001c0f3404d800e2f4a025c00705b901260038bcc808b001c5e840438ec60012020c007170d00fe3b08004807b001c5d84039860a000a015c02b007a0154002800700060c1409c80390ba204042ed88af0fd205c40ba8043007e36947de87610082079c9c98191035606a47cb87771d6a1ac407a8dbb04f2029c3dd87ef035d010e6e88019800e006201ec02b007a40cc01c85d10202010c3049101220a001484080030ec642342bd8fbd0f22656201fc007007d00f6003803d0072008c91e80070ba23bec70f805502de3d446f581e7298e207a021c007007a00fe011923c807b00e40038dd10ba206240f34039800e17440118ee90063001c9c1402f800e008c138402b800a001c02a802b004615ec2be8c0117ee2e9c5e682d902320e345888eab1ea25acc1d5402b800e001401180030026004400e9033005604045fb8ac31776387c02a8bcd0ec642340f681e3210e15a47a8816f0f52152a015c0050af2004e00980028053001c5ce40258202005c5fa4023800a0d2c001401b838607da00bc579000900565c686c317f1001e002834f00070014003802f0af6001400382ed000639548b08143004600bc3a38015160a271400d868f228e4414a59828116d237dc21e96a10915000e0028017000e008c0178003002a00948b08bef027221bc2bd8cbd0d76009c5e98bcb03d62c1a013cc55161a50bc5874025800a001c01782ed0e8e00942bd8afa804b0014003802f003604d200bc015020200140038015002e302c35d8023179a00bc176916117ee04e42bd8c010e7203a4a1d8379112a2eec0888c0e802f001400a800700462f3400180d305ba2e44b3c81011b3a5252006d031210a1bd4840400b9c46380c37a8e1e800f001c00b800b0006005402a96ad000a32fc4ae8120800f0014003857b002a003400b8003027500360028007000615ec02a800d004a0c3a006c005000e000c347800b0e86069c82998ab12ba005490281e720462b4c37d867108e2413a003c007003a000c006904b000a000c8198e0d002a009cc148523042a413426281ed1c9a414a006c01d000640cc7068015052a07d4826800d209d009e00190331c1a01bc82781ef007e414c82683eb1f322b749aa4007800a009c00e800320663834014904b000e413c0f7803f20a641342b4868b08863cfc72f8da300a9001e002800b004e000c00e8029209600ac003874300de005c00a935d0a46085426284c929de00c401c868b0c0a22747074039800a00542918215098a57c472692de8063000c752902311be3eda015c005147e08fc0c398b68053009c00e80032066383400a829503ea) (ReplayFast.packedGroup 5 0x1c0118139280601e41de884b21964bb45d580092aa500760008023006e38541864015807e0242008c007027200540f0802310de2fe400e80110066003c013401d8d76015c5d18bb7071200940f94015807e015c0808023003a013c00f8014803b0404050804b00ae008c03680512392367c876800b0d6230fc874804e8027011c91f87c2800f00740088013001e00cc0038901009d001e17780230aae32f4003802780ae2fdc5d1816517e9001e08080071802303c39c80d52875001e43780070c0e50bc369805d071a0132003c10100b22e940038c070e76009c0169433091a019a00ec0010046007401f802f00a201e400d86d50dc6423a00dc101003500be080815b00f2006e5df8045181a0de400d401d807e007402b8049004601e4a178038803b00745dd800f00460de45fb8101174e3004a1d889302b1007600e800f004600bc640816519d500be63c8bf4803b003c77c802301022ee41bc926100023012009c02f0066012c011802f0202004c02b801d013e003c02c80710a62181c02e86f51155007602b8023009200740cd8039801e016200eceed001e010c0448f3c8027040400980390e5600ec35d96bf0026008c01c803b0d761cac080803d013e2e0c0b2873b071a02b4a1980a7003a59ac041403d97221aec39581010046587c08d8381007a2c6c33d8c1e807b1aec39d838d28660ef403085bf0b822134427884b0a2e22ec44987e9106e432c2a585451c8a554c20283fb0e221c5429986db0de2185c89881f1013900ee39580951726040435f96bc807304040118013002900be0098023002200fc03c886f18ea0404055801d292a016c01e837b03f1007608080650081004e011804b005e004c008801d002e040403c80390dee00ec00d8b9080770b3c6cf94948073015c014803d008201244fd804c805f00bc0118029001e016402b815300721fb4a1d402f801e008c034802f0d7e0b3c01d807314c600cc08096030e5635a2039c00f174900ee01786bf00d2008c01d803901d22e8a01dc2cf071a07243849495007300cc080402f801e008c01780a717060594019809e805f01a4007804b004600e4614873b04f658940398c050d9e00bc30280a8807301a4025802300760e34613853100ee00e46ee961701f6309203bcc271dda066c0198c2a8077003c011804b00d21ce4039803b077255c442a86d300ee00e4b618ed280ef3774b0b8c690132317a039c05100ee0ee481b8ee71b3e55c442680390da61bbc45a8ddd18d216a462f406980460de403480730066007c5dd407386fe0e040198b2880d30de41bf800f0ba201a433d8b9b02ca30d2034c37f0702))) (q (q (ReplayFast.packedGroup 3 0x1bcc37d8005002a0e345c181e1040d00160118005006600c200ac02b000e04e400e80010be6026c080808d001e11c403a814c8007000c00a400b8046002c01f804f0062005c03c838d076e46a45d38f5f1741005e710816f1ea900560038139003a00040118eab00f6023c00b800f00f2023400d803500e900260118007027200540048019220a007c086807b011e01e481b401f802a00248828019000e04e400e8011027a007c0ad86d500020084019800f00de0234b578fd4803f00040118b1517560e3439d83bd109e212c41b90cb2aa61bc4015801f010e0604031401f975601445df8e0305d205bc18d40098002) (ReplayFast.packedGroup 2 0x124a1a80590b6614dc02f94330b7615d49d184fd07d2003c0008448800b000c0038011007e04f4029813902020124a1a80590b6614dc03540038046001c09c801d00120b3c001929d220a4404a01805100f24e0401586fb1d6e3fa47df881d03e2004a001c00300120b3c00080110e56008c00381390016)) (q (ReplayFast.packedGroup 1 0x1540038023002204f4001800100a20bbc0298189010d00060018007002204f402989b90006001c008813d0046014c01480790e7600149d3803f0202) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43026 : (runProg 6 (evenMask 217) (s43026,get4 s43026 0) p43026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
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
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h56 h63 h64 h76 h80 h84 h90 h94 h106 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s43026 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R Z7633 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4355 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R (R Z5158 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R Z6829 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z165 u20 20),Z3671,Z7771,(R Z165 u20 20)⟩,⟨Z1105,(R Z4659 u117 117),Z1105,Z1105⟩,⟨(R u108 Z1859 108),(R Z5421 u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2672 56),Z6950,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z361 71),Z3873,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1317 90),(R (R Z4904 u20 20) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u71 Z2019 71),Z5587,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7150,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z628,(R (R Z4142 u20 20) u84 84),Z628,Z628⟩,⟨(R u62 Z1516 62),(R Z5052 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),(R Z5812 u117 117),(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7341,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3527,Z7687,(R u65 Z22 65)⟩,⟨(R u90 Z908 90),Z4435,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1763 u106 106),Z5209,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2590,Z6854,Z2590,Z2590⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3719,Z7818,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4747 u76 76) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,Z5447,Z1925,Z1925⟩,⟨Z2726,Z6990,Z2726,Z2726⟩⟩,⟨⟨(R u1 Z402 1),Z3915,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1369,Z4925,Z1369,Z1369⟩,⟨Z2069,(R Z5648 u117 117),Z2069,Z2069⟩,⟨(R u121 Z2962 121),Z7204,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z678 u16 16),(R (R Z4167 u20 20) u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1584,(R (R Z5091 u20 20) u84 84),Z1584,Z1584⟩,⟨Z2348,(R Z6533 u28 28),Z2348,Z2348⟩,⟨Z3327,Z7378,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,Z7713,(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z4492,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1799,Z5235,Z1799,Z1799⟩,⟨Z2629,Z6884,Z2629,Z2629⟩⟩,⟨⟨Z298,Z3782,Z298,Z298⟩,⟨(R u71 Z1172 71),(R (R Z4774 u76 76) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1959,(R Z5499 u117 117),Z1959,Z1959⟩,⟨(R u62 Z2789 62),Z7014,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4036 u76 76) u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1390,Z4966,Z1390,Z1390⟩,⟨Z2141,(R Z5689 u117 117),Z2141,Z2141⟩,⟨(R u57 Z3034 57),(R Z7249 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4199,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1637,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1637,Z1637⟩,⟨(R u63 Z2411 63),Z6734,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3376,Z7538,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7747 u28 28),(R u65 Z70 65)⟩,⟨(R Z1073 u117 117),(R Z4556 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1831,(R Z5268 u106 106),Z1831,Z1831⟩,⟨Z2655,Z6904,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z3829,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),(R (R Z4834 u76 76) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1981 7),(R Z5532 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2842 63),Z7102,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z535,(R Z4108 u117 117),Z535,Z535⟩,⟨(R Z1470 u61 61),Z4996,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u108 Z2220 108),Z5741,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u108 Z3116 108),Z7275,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u80 Z804 80),Z4314,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1689 65),(R (R Z5133 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2485 108),Z6759,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3427,(R Z7594 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R Z7645 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),Z4371,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R (R Z5163 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z6834,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3690,Z7780,(R Z190 u84 84)⟩,⟨Z1112,(R Z4680 u117 117),Z1112,Z1112⟩,⟨(R u108 Z1864 108),Z5426,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u56 Z2683 56),Z6964,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3877,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z4909 u20 20) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2030,(R Z5594 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2937 57),Z7156,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u109 Z635 109),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1554,(R (R Z5061 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),(R Z5848 u117 117),(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨(R u126 Z3303 126),(R Z7353 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R Z7691 u28 28),(R u65 Z26 65)⟩,⟨Z917,(R Z4455 u117 117),Z917,Z917⟩,⟨Z1771,Z5213,Z1771,Z1771⟩,⟨Z2599,Z6858,Z2599,Z2599⟩⟩,⟨⟨Z269,Z3757,Z7826,Z269⟩,⟨(R u7 Z1143 7),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1936,(R Z5454 u106 106),Z1936,Z1936⟩,⟨(R Z2740 u61 61),(R Z6995 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1374,Z4930,Z1374,Z1374⟩,⟨(R Z2080 u120 120),Z5658,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7220,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4172 u20 20) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1600,(R (R Z5096 u20 20) u84 84),Z1600,Z1600⟩,⟨(R u62 Z2365 62),Z6713,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3337,Z7391,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7732,(R u1 Z42 1)⟩,⟨Z1023,(R Z4514 u106 106),Z1023,Z1023⟩,⟨Z1814,Z5240,Z1814,Z1814⟩,⟨Z2635,Z6889,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z309 7),Z3787,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R Z4800 u76 76),Z1182,Z1182⟩,⟨Z1963,Z5512,Z1963,Z1963⟩,⟨(R u126 Z2816 126),Z7026,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z493,(R (R Z4052 u20 20) u84 84),Z493,Z493⟩,⟨(R u90 Z1421 90),Z4974,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2161,(R Z5698 u117 117),Z2161,Z2161⟩,⟨(R u121 Z3058 121),(R Z7255 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4215 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1642 80),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2431 109),Z6739,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3384,Z7547,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3647,(R Z7752 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z4570 u106 106),Z1077,Z1077⟩,⟨(R Z1844 u44 44),(R (R Z5273 u106 106) u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2659,Z6908,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),Z3835,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R Z4842 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1990 7),(R Z5538 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7121,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4124 u20 20) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1485,Z5005,Z1485,Z1485⟩,⟨(R u108 Z2224 108),(R (R Z5757 u106 106) u117 117),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u62 Z3191 62),Z7285,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 Z808 80),Z4322,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1698 65),(R (R Z5139 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u80 Z2490 80),Z6777,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3434,Z7603,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R Z7650 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4386,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1750,(R (R Z5176 u20 20) u84 84),Z1750,Z1750⟩,⟨Z2560,(R Z6841 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z194,Z3707,Z7798,Z194⟩,⟨Z1121,(R Z4716 u117 117),Z1121,Z1121⟩,⟨Z1894,(R Z5433 u106 106),Z1894,Z1894⟩,⟨Z2706,Z6975,Z2706,Z2706⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3881,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1341,(R (R Z4914 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u56 Z2047 56),(R Z5604 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2945 57),Z7165,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z652,(R (R Z4154 u20 20) u84 84),Z652,Z652⟩,⟨Z1564,(R (R Z5066 u20 20) u84 84),Z1564,Z1564⟩,⟨(R u109 Z2332 109),(R Z5864 u117 117),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3318,(R Z7361 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,Z7697,(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z4471,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z5224,Z1788,Z1788⟩,⟨(R Z2608 u122 122),Z6864,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z290,Z3761,Z7835,Z290⟩,⟨(R u7 Z1149 7),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1949,(R Z5471 u106 106),Z1949,Z1949⟩,⟨Z2772,Z7002,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z428 65),(R Z3994 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,Z4952,Z1378,Z1378⟩,⟨(R u57 Z2086 57),(R Z5665 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z7227,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4181 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1604 u127 127),(R (R Z5102 u20 20) u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6720,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3352,Z7510,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R Z7738 u28 28),(R u65 Z62 65)⟩,⟨Z1046,Z4527,Z1046,Z1046⟩,⟨Z1818,Z5245,Z1818,Z1818⟩,⟨Z2644,Z6893,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z316 7),Z3805,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1198 56),(R Z4807 u76 76),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z1969,(R Z5517 u117 117),Z1969,Z1969⟩,⟨(R u56 Z2826 56),Z7036,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z500,Z4067,Z500,Z500⟩,⟨(R (R Z1445 u76 76) u84 84),Z4980,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2206,(R (R Z5713 u106 106) u117 117),Z2206,Z2206⟩,⟨(R (R Z3092 u44 44) u64 64),Z7260,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4220,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1652 80),(R (R Z5122 u20 20) u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2454,Z6743,Z2454,Z2454⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3656,(R Z7758 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z4584 u106 106),Z1082,Z1082⟩,⟨(R u108 Z1849 108),(R Z5294 u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2663,Z6912,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z333 71),Z3859,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4852 u76 76),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u7 Z1996 7),(R Z5546 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2884 56),(R Z7130 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z4133 u20 20) u84 84),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5014 u106 106),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2233,(R Z5772 u106 106),Z2233,Z2233⟩,⟨(R u126 Z3201 126),Z7323,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4330 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2497 108),Z6810,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3443,Z7610,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,Z7660,(R u1 Z18 1)⟩,⟨(R u90 Z895 90),(R Z4408 u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1759 u106 106),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2584,(R Z6847 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3713,Z7810,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),(R Z4740 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u109 Z1902 109),Z5438,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2716 u84 84),Z6980,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R (R Z4919 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2052,(R (R Z5613 u106 106) u117 117),Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z7181,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z670,(R (R Z4163 u20 20) u84 84),Z670,Z670⟩,⟨Z1574,(R (R Z5071 u20 20) u84 84),Z1574,Z1574⟩,⟨(R (R u109 Z2344 109) u125 125),Z6149,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3322,Z7367,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,Z7704,(R u65 Z34 65)⟩,⟨Z956,(R Z4476 u106 106),Z956,Z956⟩,⟨Z1792,Z5229,Z1792,Z1792⟩,⟨Z2613,Z6876,Z2613,Z2613⟩⟩,⟨⟨Z294,Z3775,Z294,Z294⟩,⟨(R u71 Z1165 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,Z5488,Z1954,Z1954⟩,⟨(R u62 Z2781 62),Z7008,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z440,(R (R Z4012 u76 76) u106 106),Z440,Z440⟩,⟨Z1386,(R Z4956 u106 106),Z1386,Z1386⟩,⟨(R u121 Z2123 121),(R Z5676 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7241,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z720 7),Z4194,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5106 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6725,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3359,(R Z7524 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R Z7742 u28 28),(R u65 Z66 65)⟩,⟨Z1054,(R Z4540 u117 117),Z1054,Z1054⟩,⟨Z1824,Z5256,Z1824,Z1824⟩,⟨Z2648,Z6898,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z320 71),Z3823,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z4817 u76 76),Z1222,Z1222⟩,⟨Z1974,Z5525,Z1974,Z1974⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7061,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z517,Z4087,Z517,Z517⟩,⟨Z1458,Z4989,Z1458,Z1458⟩,⟨(R Z2213 u44 44),Z5732,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u108 Z3105 108),Z7266,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u80 Z794 80),Z4234,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6751,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3417,(R Z7589 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,Z3665,(R Z7766 u28 28),Z159⟩,⟨Z1093,(R Z4607 u117 117),Z1093,Z1093⟩,⟨(R u108 Z1853 108),(R Z5303 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2667 56),(R Z6922 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z338 7),Z3863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2012 71),Z5566,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u56 Z2891 56),Z7138,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z620,(R (R Z4137 u20 20) u84 84),Z620,Z620⟩,⟨(R u62 Z1504 62),Z5023,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 Z2274 108),(R (R Z5784 u106 106) u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3229 63),Z7335,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u1 Z827 1),Z4343,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1717,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1717,Z1717⟩,⟨Z2507,Z6816,Z2507,Z2507⟩,⟨Z3449,Z7625,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,Z7634,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4356 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R (R Z5159 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z6830,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z166 u20 20),Z3675,Z7774,(R Z166 u20 20)⟩,⟨Z1106,Z4666,Z1106,Z1106⟩,⟨Z1860,Z5422,Z1860,Z1860⟩,⟨Z2674,Z6957,Z2674,Z2674⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3874,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u90 Z1322 90),(R (R Z4906 u20 20) u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u71 Z2021 71),(R Z5588 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7152,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4144 u20 20) u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u62 Z1520 62),(R (R Z5058 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R Z5839 u117 117),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7342,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7688 u28 28),(R u65 Z23 65)⟩,⟨Z909,Z4443,Z909,Z909⟩,⟨(R Z1764 u106 106),Z5210,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2593,Z6855,Z2593,Z2593⟩⟩,⟨⟨Z247,Z3722,Z7820,Z247⟩,⟨(R u7 Z1137 7),(R Z4749 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,Z5448,Z1928,Z1928⟩,⟨Z2729,Z6991,Z2729,Z2729⟩⟩,⟨⟨(R u1 Z405 1),Z3939,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1370,Z4926,Z1370,Z1370⟩,⟨(R Z2077 u120 120),(R Z5653 u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2963 121),Z7208,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4168 u20 20) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1585,(R (R (R Z5092 u20 20) u84 84) u106 106),Z1585,Z1585⟩,⟨(R u62 Z2360 62),(R Z6549 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3328,Z7380,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,Z7716,(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z4494,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1805,Z5236,Z1805,Z1805⟩,⟨Z2632,Z6885,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z3783,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z4778 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1960,Z5509,Z1960,Z1960⟩,⟨(R u62 Z2790 62),Z7017,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4042 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1391,Z4967,Z1391,Z1391⟩,⟨(R Z2157 u44 44),Z5691,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3046 121),(R Z7250 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4203,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1638 80),(R (R Z5113 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2423 u45 45),Z6735,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3378,Z7539,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R Z7748 u28 28),(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),(R Z4564 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1834,(R Z5270 u106 106),Z1834,Z1834⟩,⟨Z2656,Z6905,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z3830,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4838 u76 76),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1984 7),Z5533,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7104,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z538,(R (R Z4121 u20 20) u84 84),Z538,Z538⟩,⟨(R Z1471 u61 61),(R Z4998 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u108 Z2221 108),(R Z5743 u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u108 Z3117 108),Z7276,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4315,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2486 108),Z6762,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3428,(R Z7595 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7646 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),Z4374,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1739,(R (R Z5172 u20 20) u84 84),Z1739,Z1739⟩,⟨(R u121 Z2547 121),Z6837,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3691,Z7781,(R (R Z191 u76 76) u84 84)⟩,⟨Z1114,(R Z4694 u117 117),Z1114,Z1114⟩,⟨Z1867,Z5429,Z1867,Z1867⟩,⟨Z2694,Z6968,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z366 71),Z3878,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z4910 u20 20) u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u56 Z2036 56),Z5596,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2939 57),Z7157,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u63 Z1557 63),(R (R Z5062 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u109 Z2323 109),(R Z5853 u117 117),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3306 126),(R Z7356 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,(R Z7692 u28 28),(R u65 Z27 65)⟩,⟨Z932,(R Z4456 u117 117),Z932,Z932⟩,⟨Z1773,Z5215,Z1773,Z1773⟩,⟨Z2602,Z6860,Z2602,Z2602⟩⟩,⟨⟨Z270,Z3758,Z7830,Z270⟩,⟨(R u7 Z1145 7),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1937,(R Z5467 u106 106),Z1937,Z1937⟩,⟨(R Z2741 u61 61),(R Z6996 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3983 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z4932,Z1375,Z1375⟩,⟨(R Z2081 u120 120),(R Z5659 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7222,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1601 u127 127),(R (R Z5097 u20 20) u84 84),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2367 62),Z6715,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3339,Z7396,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R Z7733 u28 28),(R u1 Z43 1)⟩,⟨Z1032,(R Z4516 u106 106),Z1032,Z1032⟩,⟨Z1815,Z5241,Z1815,Z1815⟩,⟨Z2640,Z6890,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z312 7),Z3789,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u56 Z1186 56),(R Z4802 u76 76),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z1965,Z5514,Z1965,Z1965⟩,⟨(R u126 Z2818 126),Z7029,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,⟨(R u90 Z1424 90),(R Z4975 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2162 u44 44),(R Z5703 u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z3059 121),(R Z7256 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4216 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1649 80),(R (R Z5118 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2438 109),Z6740,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3385,Z7550,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3649,(R Z7753 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1078,(R (R Z4574 u106 106) u117 117),Z1078,Z1078⟩,⟨Z1845,(R Z5275 u106 106),Z1845,Z1845⟩,⟨Z2660,Z6909,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z330 71),Z3839,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1256 u26 26),(R Z4843 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u7 Z1992 7),(R Z5542 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7123,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4130 u20 20) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1487,Z5006,Z1487,Z1487⟩,⟨(R u108 Z2225 108),(R Z5759 u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u62 Z3192 62),Z7286,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4326,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u65 Z1700 65),(R (R Z5141 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2491 108),Z6798,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3437,Z7604,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z7651 u28 28),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z4387,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1751,(R (R Z5178 u20 20) u84 84),Z1751,Z1751⟩,⟨Z2576,(R Z6843 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3708,Z7800,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1895 u45 45),Z5434,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2713 u120 120),Z6976,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z3882,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,(R (R Z4915 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2048,(R Z5610 u106 106),Z2048,Z2048⟩,⟨(R u57 Z2946 57),Z7170,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z657,(R (R Z4155 u20 20) u84 84),Z657,Z657⟩,⟨(R u63 Z1566 63),(R (R Z5067 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u109 Z2336 109),Z5957,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3319,Z7363,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7698,(R u65 Z31 65)⟩,⟨(R Z941 u20 20),Z4472,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1789,(R Z5225 u106 106),Z1789,Z1789⟩,⟨(R Z2610 u122 122),Z6866,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z291,Z3762,Z7846,Z291⟩,⟨(R u71 Z1158 71),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1950,Z5475,Z1950,Z1950⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7003,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4002 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z4953,Z1379,Z1379⟩,⟨(R u57 Z2093 57),(R Z5666 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3021 57),(R Z7228 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z705,(R (R Z4182 u20 20) u84 84),Z705,Z705⟩,⟨(R Z1605 u127 127),(R (R Z5103 u20 20) u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6722,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3353,Z7513,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R Z7739 u28 28),(R u65 Z63 65)⟩,⟨Z1049,Z4528,Z1049,Z1049⟩,⟨Z1819,Z5247,Z1819,Z1819⟩,⟨Z2645,Z6894,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z317 7),Z3806,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1202 56),(R Z4813 u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1971,Z5519,Z1971,Z1971⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7042,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z503,Z4071,Z503,Z503⟩,⟨Z1447,(R Z4981 u106 106),Z1447,Z1447⟩,⟨Z2207,(R Z5715 u106 106),Z2207,Z2207⟩,⟨(R (R Z3093 u28 28) u64 64),Z7262,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4227,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1654 u94 94),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2456,Z6745,Z2456,Z2456⟩,⟨Z3412,(R Z7578 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3658,(R Z7760 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1087,Z4598,Z1087,Z1087⟩,⟨Z1850,Z5296,Z1850,Z1850⟩,⟨Z2664,Z6915,Z2664,Z2664⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4854 u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u7 Z1997 7),(R (R Z5547 u106 106) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2885 56),(R Z7132 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4134 u20 20) u84 84),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5015 u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2234,(R (R Z5775 u106 106) u117 117),Z2234,Z2234⟩,⟨(R u126 Z3202 126),Z7325,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4332 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R (R Z5146 u20 20) u84 84),Z1706,Z1706⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6811,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3445,Z7613,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7665,(R u65 Z19 65)⟩,⟨Z897,Z4414,Z897,Z897⟩,⟨(R Z1760 u106 106),(R (R Z5185 u20 20) u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2585,Z6848,Z2585,Z2585⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3715,Z7811,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z4741 u76 76) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u109 Z1908 109),Z5441,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6982 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z395 1),Z3886,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1364 u28 28),Z4922,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2057,Z5623,Z2057,Z2057⟩,⟨(R u121 Z2956 121),Z7183,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4164 u20 20) u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1580,(R (R Z5088 u20 20) u84 84),Z1580,Z1580⟩,⟨(R (R u109 Z2345 109) u125 125),Z6269,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3323,Z7369,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7705,Z35⟩,⟨Z958,Z4478,Z958,Z958⟩,⟨Z1793,Z5230,Z1793,Z1793⟩,⟨Z2619,Z6877,Z2619,Z2619⟩⟩,⟨⟨Z295,Z3776,Z295,Z295⟩,⟨(R u71 Z1167 71),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1955,(R Z5490 u117 117),Z1955,Z1955⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7009,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z444,(R Z4014 u76 76),Z444,Z444⟩,⟨Z1387,Z4957,Z1387,Z1387⟩,⟨(R u121 Z2125 121),Z5678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7243,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z722 7),Z4195,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5108 u20 20) u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2401,Z6726,Z2401,Z2401⟩,⟨Z3372,(R Z7530 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R Z7743 u28 28),(R u65 Z67 65)⟩,⟨Z1060,Z4546,Z1060,Z1060⟩,⟨Z1825,(R Z5258 u106 106),Z1825,Z1825⟩,⟨Z2649,Z6899,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z321 71),Z3826,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R Z4820 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1975,Z5526,Z1975,Z1975⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7090,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z518,Z4095,Z518,Z518⟩,⟨Z1461,Z4991,Z1461,Z1461⟩,⟨(R u108 Z2216 108),(R Z5734 u117 117),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u108 Z3107 108),Z7267,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u80 Z798 80),(R Z4240 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1672 1),(R (R Z5129 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z6754 u28 28),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3422,(R Z7590 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3666,(R Z7767 u28 28),(R Z162 u20 20)⟩,⟨Z1098,(R Z4608 u117 117),Z1098,Z1098⟩,⟨(R u108 Z1855 108),(R Z5308 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2668,Z6923,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),Z3864,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R (R Z4885 u76 76) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2013 71),(R Z5568 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u56 Z2897 56),Z7140,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4138 u20 20) u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u62 Z1509 62),(R Z5038 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 Z2276 108),(R Z5798 u117 117),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3230 63),Z7336,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z840 65),Z4344,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z6821,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,Z7630,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,Z7641,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4362,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1732,(R (R Z5160 u20 20) u84 84),Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z6831,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3677,Z7775,(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,Z4668,Z1108,Z1108⟩,⟨(R u108 Z1861 108),Z5424,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2677 56),(R Z6961 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z363 71),Z3875,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1328 90),(R (R Z4907 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u71 Z2022 71),Z5589,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2933 57),Z7153,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z631,(R (R Z4146 u20 20) u84 84),Z631,Z631⟩,⟨(R Z1521 u26 26),(R (R Z5059 u20 20) u84 84),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),Z5841,(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7343 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7689 u28 28),(R u65 Z24 65)⟩,⟨(R u90 Z910 90),Z4447,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1765,Z5211,Z1765,Z1765⟩,⟨Z2596,Z6856,Z2596,Z2596⟩⟩,⟨⟨Z267,Z3754,Z7824,Z267⟩,⟨(R u7 Z1139 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1929,(R Z5450 u117 117),Z1929,Z1929⟩,⟨Z2735,(R Z6992 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),Z3947,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R Z4927 u106 106),Z1372,Z1372⟩,⟨Z2078,Z5656,Z2078,Z2078⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7210,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4170 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1590,(R (R Z5093 u20 20) u84 84),Z1590,Z1590⟩,⟨(R u62 Z2362 62),Z6581,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3333,Z7383,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3603,Z7717,(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z4499 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1808,(R Z5237 u106 106),Z1808,Z1808⟩,⟨Z2633,Z6887,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z306 7),Z3784,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R Z4780 u76 76) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1961,Z5510,Z1961,Z1961⟩,⟨(R u62 Z2792 62),Z7019,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4050 u20 20) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1392,Z4968,Z1392,Z1392⟩,⟨(R Z2159 u44 44),(R Z5694 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3047 121),(R Z7252 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4212,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1639,(R (R Z5115 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u109 Z2428 109),Z6737,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3380,Z7541,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z7749 u28 28),Z88⟩,⟨(R Z1075 u117 117),(R Z4566 u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1837,(R Z5271 u106 106),Z1837,Z1837⟩,⟨Z2657,Z6906,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),Z3831,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4839 u76 76) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1986 7),Z5535,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7118 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4122 u20 20) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1472 u61 61),Z5000,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u108 Z2222 108),(R Z5748 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3119 u122 122),Z7278,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4319,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u65 Z1694 65),(R (R Z5136 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6763,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3430,(R Z7596 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z7647 u28 28),(R u1 Z12 1)⟩,⟨Z859,Z4379,Z859,Z859⟩,⟨Z1741,(R (R Z5173 u20 20) u84 84),Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z6839 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3696,Z7789,(R (R Z192 u76 76) u84 84)⟩,⟨Z1115,Z4702,Z1115,Z1115⟩,⟨Z1871,Z5431,Z1871,Z1871⟩,⟨Z2695,(R Z6972 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z367 71),Z3879,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u56 Z2042 56),(R Z5598 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2940 57),Z7158,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4152 u20 20) u84 84) u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u63 Z1560 63),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u109 Z2325 109),Z5855,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7357 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R Z7695 u28 28),(R u65 Z28 65)⟩,⟨Z935,Z4462,Z935,Z935⟩,⟨Z1779,Z5222,Z1779,Z1779⟩,⟨Z2605,Z6861,Z2605,Z2605⟩⟩,⟨⟨Z286,Z3759,Z7831,Z286⟩,⟨(R u7 Z1146 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1945,(R Z5468 u106 106),Z1945,Z1945⟩,⟨(R Z2743 u61 61),(R Z6999 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3984 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,(R Z4933 u117 117),Z1376,Z1376⟩,⟨(R Z2082 u120 120),Z5661,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3018,Z7224,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1602 u127 127),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 Z2368 62),Z6718,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R Z7734 u28 28),(R u1 Z44 1)⟩,⟨Z1041,Z4518,Z1041,Z1041⟩,⟨Z1816,Z5242,Z1816,Z1816⟩,⟨Z2642,(R Z6891 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z314 7),Z3801,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1191 56),(R (R Z4803 u76 76) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1966,Z5515,Z1966,Z1966⟩,⟨(R (R Z2821 u117 117) u120 120),Z7030,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z497,Z4063,Z497,Z497⟩,⟨Z1427,Z4977,Z1427,Z1427⟩,⟨Z2189,(R Z5710 u106 106),Z2189,Z2189⟩,⟨(R u121 Z3060 121),Z7257,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4218,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,(R (R Z5120 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u109 Z2440 109),Z6741,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3386,Z7559,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R Z7754 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z4576 u106 106) u117 117),Z1079,Z1079⟩,⟨(R u108 Z1846 108),Z5283,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2661,Z6910,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z331 71),Z3854,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4845 u76 76) u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u7 Z1993 7),(R Z5544 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7126,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z545,(R (R Z4131 u20 20) u84 84),Z545,Z545⟩,⟨Z1490,(R Z5008 u117 117),Z1490,Z1490⟩,⟨Z2226,(R Z5768 u106 106),Z2226,Z2226⟩,⟨(R u62 Z3193 62),Z7290,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4327,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u65 Z1701 65),(R (R Z5142 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 (R u80 Z2493 80) 108),Z6804,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3439,Z7605,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,Z7654,(R u1 Z16 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4402,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1754,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1754,Z1754⟩,⟨Z2581,(R Z6845 u28 28),Z2581,Z2581⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3710,Z7801,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),(R Z4736 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1897 u45 45),Z5436,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6977,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z387,Z3883,Z387,Z387⟩,⟨Z1358,(R (R Z4916 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u56 Z2049 56),(R Z5611 u106 106),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u57 Z2947 57),Z7175,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z659,(R (R Z4156 u20 20) u84 84),Z659,Z659⟩,⟨(R u63 Z1571 63),(R (R Z5068 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u109 Z2339 109),Z6005,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3320,Z7364,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,Z7699,(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R Z4474 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,Z5226,Z1790,Z1790⟩,⟨(R Z2611 u122 122),Z6867,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z292,Z3763,Z7848,Z292⟩,⟨(R u71 Z1161 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1951,Z5476,Z1951,Z1951⟩,⟨(R u62 Z2777 62),Z7004,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4006 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z4954,Z1381,Z1381⟩,⟨(R Z2105 u45 45),(R (R Z5668 u106 106) u117 117),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u57 Z3022 57),Z7236,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4183 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R (R Z5104 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u126 Z2388 126),Z6723,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3355,Z7520,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R Z7740 u28 28),(R u65 Z64 65)⟩,⟨Z1050,Z4530,Z1050,Z1050⟩,⟨Z1821,Z5252,Z1821,Z1821⟩,⟨Z2646,Z6895,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z318 71),Z3808,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),(R Z4815 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1972,Z5521,Z1972,Z1972⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7046,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z514,Z4074,Z514,Z514⟩,⟨Z1449,Z4986,Z1449,Z1449⟩,⟨(R Z2210 u44 44),(R Z5721 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7263,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z787 80),Z4228,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1659,(R (R Z5125 u20 20) u84 84),Z1659,Z1659⟩,⟨(R (R Z2475 u44 44) u64 64),Z6746,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3413,Z7587,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R Z7761 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z4599,Z1088,Z1088⟩,⟨Z1851,(R Z5299 u117 117),Z1851,Z1851⟩,⟨Z2665,Z6916,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R (R Z4855 u76 76) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2007 71),(R Z5549 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 Z2888 56),(R Z7135 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4135 u20 20) u84 84),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5017 u106 106) u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2241,(R Z5777 u106 106),Z2241,Z2241⟩,⟨(R u126 Z3207 126),Z7329,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4334,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R (R Z5148 u20 20) u84 84) u106 106),Z1712,Z1712⟩,⟨(R u108 (R u80 Z2499 80) 108),Z6813,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3446,Z7615,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,Z7668,(R u65 Z20 65)⟩,⟨(R u90 Z899 90),Z4416,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1761,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1761,Z1761⟩,⟨Z2586,Z6849,Z2586,Z2586⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3716,Z7815,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z4742 u76 76),Z1129,Z1129⟩,⟨(R Z1920 u117 117),Z5443,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6983,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3895 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),Z4923,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2061,(R Z5639 u117 117),Z2061,Z2061⟩,⟨(R u121 Z2957 121),Z7185,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4165 u20 20) u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1581,(R (R Z5089 u20 20) u84 84),Z1581,Z1581⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6493 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3324,Z7370,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7707,(R u1 Z36 1)⟩,⟨Z961,Z4490,Z961,Z961⟩,⟨Z1794,(R Z5231 u117 117),Z1794,Z1794⟩,⟨Z2620,Z6881,Z2620,Z2620⟩⟩,⟨⟨Z296,Z3778,Z296,Z296⟩,⟨(R u71 Z1169 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1956,Z5492,Z1956,Z1956⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7010,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z453,(R Z4022 u76 76),Z453,Z453⟩,⟨Z1388,Z4960,Z1388,Z1388⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5687,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3032 57),Z7246,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4196,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5109 u20 20) u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u63 Z2407 63),Z6729,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3373,Z7534,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R Z7745 u28 28),(R u65 Z68 65)⟩,⟨Z1070,(R Z4554 u106 106),Z1070,Z1070⟩,⟨Z1828,Z5262,Z1828,Z1828⟩,⟨Z2651,Z6900,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z3827,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4821 u76 76),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1976,(R Z5528 u117 117),Z1976,Z1976⟩,⟨(R u63 Z2836 63),(R Z7097 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z519,Z4102,Z519,Z519⟩,⟨Z1464,(R Z4992 u106 106),Z1464,Z1464⟩,⟨(R u108 Z2217 108),Z5736,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3114 108),Z7270,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u80 Z799 80),Z4246,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u1 Z1674 1),(R (R Z5131 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2481 108),Z6756,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3424,(R Z7591 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z163,Z3668,(R Z7768 u28 28),Z163⟩,⟨Z1100,Z4614,Z1100,Z1100⟩,⟨Z1856,Z5418,Z1856,Z1856⟩,⟨Z2669,Z6924,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z341 7),Z3866,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R (R Z4890 u76 76) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2016 71),Z5570,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7145,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4139 u20 20) u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u62 Z1510 62),(R Z5043 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u108 Z2285 108),(R Z5803 u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3231 63),Z7337,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z843 65),Z4350,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6822,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3452,Z7631,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R Z7643 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4363,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z6832,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z189 u76 76),Z3689,Z7777,(R Z189 u76 76)⟩,⟨Z1109,(R Z4679 u117 117),Z1109,Z1109⟩,⟨(R u108 Z1862 108),Z5425,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 Z2678 56),Z6962,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z364 71),Z3876,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z4908 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u71 Z2023 71),Z5592,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2935 57),Z7155,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4147 u20 20) u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1553,(R (R Z5060 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5843 u117 117),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u126 Z3302 126),Z7348,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3534,(R Z7690 u28 28),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),Z4450,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1768,(R Z5212 u106 106),Z1768,Z1768⟩,⟨Z2598,Z6857,Z2598,Z2598⟩⟩,⟨⟨Z268,Z3756,Z7825,Z268⟩,⟨(R u7 Z1141 7),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,Z5452,Z1931,Z1931⟩,⟨Z2738,(R Z6993 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z4928,Z1373,Z1373⟩,⟨(R Z2079 u120 120),Z5657,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z683,(R (R Z4171 u20 20) u84 84),Z683,Z683⟩,⟨Z1591,(R (R Z5095 u20 20) u84 84),Z1591,Z1591⟩,⟨(R u62 Z2364 62),Z6609,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3335,Z7390,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3611,Z7725,(R u1 Z41 1)⟩,⟨Z969,(R Z4500 u117 117),Z969,Z969⟩,⟨Z1813,Z5238,Z1813,Z1813⟩,⟨Z2634,Z6888,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z308 7),Z3786,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1177,(R Z4799 u76 76),Z1177,Z1177⟩,⟨Z1962,(R Z5511 u106 106),Z1962,Z1962⟩,⟨(R u126 Z2815 126),Z7021,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4051 u20 20) u84 84),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1393,(R Z4969 u106 106),Z1393,Z1393⟩,⟨(R Z2160 u44 44),Z5696,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z3048 121),(R Z7254 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4214 u106 106),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5116 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2429 109),(R Z6738 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3382,Z7544,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R Z7751 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z4567 u106 106),Z1076,Z1076⟩,⟨(R Z1839 u44 44),(R Z5272 u106 106),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2658,(R Z6907 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),Z3833,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z4840 u76 76),Z1235,Z1235⟩,⟨(R u7 Z1987 7),Z5537,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7119,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4123 u20 20) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1484,(R Z5002 u106 106),Z1484,Z1484⟩,⟨(R u108 Z2223 108),(R Z5755 u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u62 Z3189 62),Z7284,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z4320,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u65 Z1695 65),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2489 80),Z6772,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3433,Z7598,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R Z7649 u28 28),(R u1 Z13 1)⟩,⟨Z864,Z4380,Z864,Z864⟩,⟨Z1744,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1744,Z1744⟩,⟨(R Z2556 u117 117),(R Z6840 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3706,Z7796,(R (R Z193 u76 76) u84 84)⟩,⟨Z1118,(R Z4714 u117 117),Z1118,Z1118⟩,⟨(R Z1893 u45 45),Z5432,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2700,Z6973,Z2700,Z2700⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3880,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z4912 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u56 Z2044 56),Z5601,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2941 57),Z7164,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z646,(R (R Z4153 u20 20) u84 84),Z646,Z646⟩,⟨(R u63 Z1563 63),(R (R Z5064 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u109 Z2326 109),(R Z5858 u117 117),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R Z7360 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R Z7696 u28 28),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),Z4470,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,Z5223,Z1787,Z1787⟩,⟨(R Z2607 u122 122),Z6862,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z289,Z3760,Z7834,Z289⟩,⟨(R u7 Z1148 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1948,(R (R Z5469 u106 106) u117 117),Z1948,Z1948⟩,⟨(R Z2744 u61 61),(R Z7000 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3990 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,Z4935,Z1377,Z1377⟩,⟨Z2083,(R Z5663 u106 106),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7225,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z696,(R (R (R Z4176 u20 20) u84 84) u117 117),Z696,Z696⟩,⟨(R Z1603 u127 127),(R (R Z5100 u20 20) u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6719,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3351,Z7503,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R Z7736 u28 28),(R u1 Z45 1)⟩,⟨Z1044,Z4519,Z1044,Z1044⟩,⟨Z1817,(R Z5243 u117 117),Z1817,Z1817⟩,⟨Z2643,Z6892,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z315 7),Z3803,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1197 56),(R Z4804 u76 76),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1968,Z5516,Z1968,Z1968⟩,⟨Z2825,Z7035,Z2825,Z2825⟩⟩,⟨⟨Z499,Z4064,Z499,Z499⟩,⟨(R u90 Z1433 90),Z4979,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2200,(R Z5711 u106 106),Z2200,Z2200⟩,⟨Z3071,Z7258,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z748 71),Z4219,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1651 80),(R (R Z5121 u20 20) u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2452 u127 127),Z6742,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3388,Z7566,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3653,(R Z7757 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1081,(R Z4582 u106 106),Z1081,Z1081⟩,⟨Z1847,Z5292,Z1847,Z1847⟩,⟨Z2662,Z6911,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z332 71),Z3858,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4849 u76 76) u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u7 Z1995 7),(R Z5545 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2879 56),(R Z7128 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z548,(R (R Z4132 u20 20) u84 84),Z548,Z548⟩,⟨(R (R Z1495 u94 94) u125 125),Z5010,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2230,(R (R Z5770 u106 106) u117 117),Z2230,Z2230⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7322 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z811,Z4328,Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R Z5143 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2495 80),(R Z6808 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3441,Z7607,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,Z7659,(R u1 Z17 1)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z4407 u117 117),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1757,(R (R Z5181 u20 20) u84 84),Z1757,Z1757⟩,⟨Z2582,(R Z6846 u28 28),Z2582,Z2582⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3712,Z7809,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R Z4737 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u109 Z1899 109),Z5437,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6979,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1361,Z1361⟩,⟨(R u56 Z2050 56),(R Z5612 u106 106),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7179,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z669,(R (R Z4162 u20 20) u84 84),Z669,Z669⟩,⟨(R u63 Z1572 63),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6029,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3321,Z7365,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,Z7703,(R u65 Z33 65)⟩,⟨Z943,(R Z4475 u106 106),Z943,Z943⟩,⟨Z1791,Z5228,Z1791,Z1791⟩,⟨(R Z2612 u122 122),Z6875,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z293,Z3764,Z7852,Z293⟩,⟨(R u71 Z1163 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1953,Z5479,Z1953,Z1953⟩,⟨(R u62 Z2780 62),Z7007,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z436,(R (R Z4010 u76 76) u106 106),Z436,Z436⟩,⟨Z1384,Z4955,Z1384,Z1384⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5670 u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7238 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4184 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1608,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1608,Z1608⟩,⟨(R u126 Z2390 126),Z6724,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,(R Z7522 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R Z7741 u28 28),(R u65 Z65 65)⟩,⟨Z1051,(R Z4539 u117 117),Z1051,Z1051⟩,⟨Z1822,(R Z5254 u117 117),Z1822,Z1822⟩,⟨Z2647,Z6896,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),Z3809,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,(R (R Z4816 u76 76) u106 106),Z1210,Z1210⟩,⟨Z1973,(R Z5522 u106 106),Z1973,Z1973⟩,⟨(R u56 Z2832 56),Z7048,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z515,Z4079,Z515,Z515⟩,⟨Z1455,(R Z4987 u117 117),Z1455,Z1455⟩,⟨(R Z2212 u44 44),Z5723,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3104,Z7265,Z3104,Z3104⟩⟩,⟨⟨(R u80 Z788 80),Z4231,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u1 Z1663 1),(R (R Z5127 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6747,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3415,(R Z7588 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z156,Z3663,(R Z7762 u28 28),Z156⟩,⟨Z1090,Z4602,Z1090,Z1090⟩,⟨(R u108 Z1852 108),Z5301,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2666,Z6920,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z337 7),Z3862,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R Z4862 u76 76) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2010 71),Z5553,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u56 Z2890 56),(R Z7136 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z599,(R (R Z4136 u20 20) u84 84),Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z5019 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2273 108),(R (R Z5779 u106 106) u117 117),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7332,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4336,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1713,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1713,Z1713⟩,⟨(R u80 Z2500 80),Z6815,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3447,Z7616,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7680,(R u65 Z21 65)⟩,⟨(R u90 Z907 90),Z4427,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1762 u106 106),Z5208,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2589,Z6851,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3718,Z7817,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4745 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,(R Z5444 u106 106),Z1924,Z1924⟩,⟨Z2725,Z6987,Z2725,Z2725⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z3903 u20 20) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1368,Z4924,Z1368,Z1368⟩,⟨Z2067,Z5641,Z2067,Z2067⟩,⟨(R u121 Z2961 121),Z7203,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z677,(R (R Z4166 u20 20) u84 84),Z677,Z677⟩,⟨Z1582,(R (R Z5090 u20 20) u84 84),Z1582,Z1582⟩,⟨(R (R u109 Z2347 109) u125 125),Z6497,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3326,Z7372,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,Z7710,(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z4491,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1797,Z5233,Z1797,Z1797⟩,⟨Z2623,Z6883,Z2623,Z2623⟩⟩,⟨⟨Z297,Z3780,Z297,Z297⟩,⟨(R u71 Z1171 71),(R Z4769 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1957,(R Z5495 u117 117),Z1957,Z1957⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7011,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z455,(R Z4030 u76 76),Z455,Z455⟩,⟨Z1389,Z4964,Z1389,Z1389⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5688,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3033 57),(R Z7248 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4197,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5110 u20 20) u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u63 Z2409 63),Z6731,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3375,Z7537,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R Z7746 u28 28),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R Z4555 u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1830,(R Z5264 u117 117),Z1830,Z1830⟩,⟨Z2652,Z6903,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z3828,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4826 u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1977,Z5530,Z1977,Z1977⟩,⟨Z2838,Z7100,Z2838,Z2838⟩⟩,⟨⟨Z531,(R Z4107 u117 117),Z531,Z531⟩,⟨(R Z1469 u61 61),Z4993,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u108 Z2219 108),(R Z5739 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3115,Z7273,Z3115,Z3115⟩⟩,⟨⟨(R u80 Z800 80),Z4248,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1675 1),(R (R Z5132 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u80 Z2484 80),Z6757,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3425,(R Z7592 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3670,Z7769,(R Z164 u20 20)⟩,⟨Z1103,Z4654,Z1103,Z1103⟩,⟨(R u108 Z1858 108),Z5419,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2671 56),Z6926,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z344 7),Z3868,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1316 90),(R (R Z4899 u76 76) u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u71 Z2018 71),(R Z5573 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7147,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z626,(R (R Z4140 u20 20) u84 84),Z626,Z626⟩,⟨(R u62 Z1515 62),(R Z5047 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 (R Z2289 u106 106) 108),Z5805,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7338,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4352,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1724,Z1724⟩,⟨(R u57 Z2516 57),Z6827,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3454,Z7632,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43026 ok43026)
